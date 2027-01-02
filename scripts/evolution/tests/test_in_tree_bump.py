#!/usr/bin/env python3
"""Unit tests for the Whole-Tree Parallel Batch Evolution Engine (`in_tree_bump.py` + `batch_wave_open.py`)."""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
EVO_DIR = HERE.parent
BUMP_DIR = EVO_DIR.parent / "bump"
for _p in (str(EVO_DIR), str(BUMP_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import batch_wave_open as bwo
import in_tree_bump as itb
import isnad_tag
import tree_verify as tv


class TestWholeTreeBatchEvolution(unittest.TestCase):
    def _build_fixture_trees(self, root: Path) -> tuple[Path, Path, Path]:
        main_tree = root / "main-tree"
        evo_tree = root / "evo-tree"
        emissary = root / "emissary"

        (main_tree / "lean-toolchain").parent.mkdir(parents=True, exist_ok=True)
        (main_tree / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc2\n", encoding="utf-8")
        (evo_tree / "lean-toolchain").parent.mkdir(parents=True, exist_ok=True)
        (evo_tree / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n", encoding="utf-8")
        (evo_tree / "Tengoku" / "Seed" / "Algebra").mkdir(parents=True, exist_ok=True)
        (evo_tree / "Tengoku" / "Seed" / "Algebra" / "NewBasic.lean").write_text("-- seed\n", encoding="utf-8")
        (evo_tree / "Tengoku.lean").write_text("-- umbrella\n", encoding="utf-8")
        (evo_tree / "Tengoku" / "All.lean").write_text(
            "import Tengoku\nimport Tengoku.EquationalTheories\n",
            encoding="utf-8",
        )

        # Library 1: alpha-lib (has a moved Seed import + 1-component root theorem `root_thm` + tagged docstring)
        (main_tree / "Tengoku" / "AlphaLib").mkdir(parents=True, exist_ok=True)
        isnad_doc = "/--\n@isnad1 id=lt.1h1v.s4.e631271cce5e from=translated src=- shape=35bd48ee vocab=4aa3b9a0\n-/\n"
        (main_tree / "Tengoku" / "AlphaLib" / "Basic.lean").write_text(
            "import Tengoku.Seed.Algebra.OldBasic\n\n"
            f"{isnad_doc}theorem root_thm : 1 + 1 = 2 := rfl\n",
            encoding="utf-8",
        )
        (main_tree / "data" / "intake" / "alpha-lib").mkdir(parents=True, exist_ok=True)
        (main_tree / "data" / "intake" / "alpha-lib" / "manifest.jsonl").write_text(
            json.dumps(
                {
                    "name": "root_thm",
                    "statement": "theorem root_thm : 1 + 1 = 2",
                    "module": "Tengoku.AlphaLib.Basic",
                    "library": "alpha-lib",
                    "toolchain": "leanprover/lean4:v4.34.0-rc2",
                    "via": "equal",
                }
            )
            + "\n",
            encoding="utf-8",
        )

        # Library 2: beta-lib (imports Tengoku.AlphaLib.Basic + has broken glue `open OldMissingNs` + an unverified broken theorem to prune)
        (main_tree / "Tengoku" / "BetaLib").mkdir(parents=True, exist_ok=True)
        (main_tree / "Tengoku" / "BetaLib" / "Use.lean").write_text(
            "import Tengoku.AlphaLib.Basic\nopen OldMissingNs\nnamespace Beta\ntheorem use_alpha : 2 = 2 := rfl\n\ntheorem broken_aux : False := by exact nope\nend Beta\n",
            encoding="utf-8",
        )
        (main_tree / "data" / "intake" / "beta-lib").mkdir(parents=True, exist_ok=True)
        (main_tree / "data" / "intake" / "beta-lib" / "manifest.jsonl").write_text(
            json.dumps(
                {
                    "name": "Beta.use_alpha",
                    "statement": "theorem Beta.use_alpha : 2 = 2",
                    "module": "Tengoku.BetaLib.Use",
                    "library": "beta-lib",
                    "toolchain": "leanprover/lean4:v4.34.0-rc2",
                    "via": "equal",
                }
            )
            + "\n",
            encoding="utf-8",
        )

        # Exports in emissary
        for lib, sub, names in (("alpha-lib", "Basic", ["root_thm"]), ("beta-lib", "Use", ["Beta.use_alpha"])):
            edir = emissary / "data" / "exports" / lib
            edir.mkdir(parents=True, exist_ok=True)
            (edir / "setup.ci.json").write_text('{"roots": ["Basic"]}\n', encoding="utf-8")
            (edir / f"{sub}.ndjson").write_text('{"name":"x"}\n', encoding="utf-8")
            (edir / f"{sub}.names.json").write_text(json.dumps(names) + "\n", encoding="utf-8")

        return main_tree, evo_tree, emissary

    def test_end_to_end_plan_stage_qualify_pack_finalize_compose_verify_and_wave_open(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            main_tree, evo_tree, emissary = self._build_fixture_trees(root)
            plan_dir = root / "plan"
            moves_path = plan_dir / "moves.json"
            plan_dir.mkdir(parents=True, exist_ok=True)
            moves_path.write_text(
                json.dumps({"moves": {"Mathlib.Algebra.OldBasic": ["Mathlib.Algebra.NewBasic"]}}),
                encoding="utf-8",
            )

            # 1. Plan shards across the whole tree
            self.assertEqual(
                itb.main(["plan", "--main-tree", str(main_tree), "--evo-tree", str(evo_tree), "--shards", "1", "--out", str(plan_dir)]),
                0,
            )
            shard_meta = plan_dir / "tree-shard-0.json"
            self.assertTrue(shard_meta.is_file())

            # 2. Shard setup & staging (strips old @isnad1 tag, remaps moved Tengoku.Seed.* import, links exports)
            cfg_dir = root / "shard-cfg"
            self.assertEqual(itb.main(["shard-setup", "--shard-meta", str(shard_meta), "--out-dir", str(cfg_dir)]), 0)
            self.assertIn("Tengoku/AlphaLib", (cfg_dir / "roots.txt").read_text(encoding="utf-8"))

            exports_out = root / "tree-exports"
            in_tree_mf = root / "in-tree-manifest.jsonl"
            self.assertEqual(
                itb.main(
                    [
                        "stage-shard",
                        "--main-tree",
                        str(main_tree),
                        "--evo-tree",
                        str(evo_tree),
                        "--emissary",
                        str(emissary),
                        "--shard-meta",
                        str(shard_meta),
                        "--moves",
                        str(moves_path),
                        "--exports-out",
                        str(exports_out),
                        "--manifest-out",
                        str(in_tree_mf),
                    ]
                ),
                0,
            )
            staged_alpha = (evo_tree / "Tengoku" / "AlphaLib" / "Basic.lean").read_text(encoding="utf-8")
            self.assertIn("import Tengoku.Seed.Algebra.NewBasic", staged_alpha)
            self.assertNotIn("@isnad1", staged_alpha)
            self.assertTrue((exports_out / "Tengoku.AlphaLib.Basic.ndjson").is_file())

            # 3. Glue repair comments out broken `open OldMissingNs` without touching `theorem` lines
            glue_log = root / "glue.log"
            glue_log.write_text(
                "error: Tengoku/BetaLib/Use.lean:2:0: unknown namespace 'OldMissingNs'\n"
                "error: Tengoku/BetaLib/Use.lean:4:0: should never comment out theorem\n",
                encoding="utf-8",
            )
            self.assertEqual(
                itb.main(["repair-glue", "--evo-tree", str(evo_tree), "--log", str(glue_log), "--modules", str(cfg_dir / "build.txt")]),
                0,
            )
            beta_txt = (evo_tree / "Tengoku" / "BetaLib" / "Use.lean").read_text(encoding="utf-8")
            self.assertIn("-- tengoku-evo-glue-repair: open OldMissingNs", beta_txt)
            self.assertIn("\ntheorem use_alpha : 2 = 2 := rfl\n", beta_txt)

            # 4. Simulate compiled `.olean` + `.olean.ranges.json` and run `qualify-roots` on 1-component `root_thm`
            alpha_olean_dir = evo_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "AlphaLib"
            beta_olean_dir = evo_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "BetaLib"
            alpha_olean_dir.mkdir(parents=True, exist_ok=True)
            beta_olean_dir.mkdir(parents=True, exist_ok=True)
            (alpha_olean_dir / "Basic.olean").write_bytes(b"olean-alpha")
            (alpha_olean_dir / "Basic.olean.ranges.json").write_text('[["root_thm", 3, 3]]\n', encoding="utf-8")
            (beta_olean_dir / "Use.olean").write_bytes(b"olean-beta")
            (beta_olean_dir / "Use.olean.ranges.json").write_text('[["Beta.use_alpha", 4, 4]]\n', encoding="utf-8")

            qmods = root / "qmods.txt"
            self.assertEqual(
                itb.main(
                    [
                        "qualify-roots",
                        "--evo-tree",
                        str(evo_tree),
                        "--shard-meta",
                        str(shard_meta),
                        "--in-tree-manifest",
                        str(in_tree_mf),
                        "--out-modules",
                        str(qmods),
                    ]
                ),
                0,
            )
            self.assertIn("Tengoku.AlphaLib.Basic", qmods.read_text(encoding="utf-8"))
            # Update ranges after simulated rebuild of qualified root
            (alpha_olean_dir / "Basic.olean.ranges.json").write_text('[["Tengoku.AlphaLib.root_thm", 3, 3]]\n', encoding="utf-8")

            # 5. keep-input, pack-shard (recording `base_name` + `base_statement` for renamed root_thm!), and negative-control fail-closed guard
            passed_path = root / "passed.json"
            passed_path.write_text(
                json.dumps(
                    {
                        "Tengoku.AlphaLib.Basic": ["Tengoku.AlphaLib.root_thm"],
                        "Tengoku.BetaLib.Use": ["Beta.use_alpha"],
                    }
                ),
                encoding="utf-8",
            )
            keep_json = root / "bundle-keep.json"
            self.assertEqual(
                itb.main(
                    [
                        "keep-input",
                        "--evo-tree",
                        str(evo_tree),
                        "--shard-meta",
                        str(shard_meta),
                        "--passed",
                        str(passed_path),
                        "--out",
                        str(keep_json),
                    ]
                ),
                0,
            )
            self.assertEqual(json.loads(keep_json.read_text(encoding="utf-8"))["imports"][0], "Tengoku")

            tb_rep = root / "tb-final.json"
            tb_rep.write_text(
                json.dumps(
                    {
                        "status": {
                            "Tengoku.AlphaLib.Basic": {"state": "clean"},
                            "Tengoku.BetaLib.Use": {"state": "errors"},
                        }
                    }
                ),
                encoding="utf-8",
            )
            g2_log = root / "gate2.log"
            g2_killed = root / "gate2-killed.json"
            g2_killed.write_text("[]\n", encoding="utf-8")

            # Negative control WRONGLY_PASSED MUST fail closed
            g2_log.write_text("GATE2B_PASS old=A new=B via=equal\n", encoding="utf-8")
            with self.assertRaises(SystemExit):
                itb.main(
                    [
                        "pack-shard",
                        "--main-tree",
                        str(main_tree),
                        "--evo-tree",
                        str(evo_tree),
                        "--shard-meta",
                        str(shard_meta),
                        "--in-tree-manifest",
                        str(in_tree_mf),
                        "--tb-report",
                        str(tb_rep),
                        "--passed",
                        str(passed_path),
                        "--gate2-log",
                        str(g2_log),
                        "--gate2-killed",
                        str(g2_killed),
                        "--toolchain",
                        "leanprover/lean4:v4.38.0-rc2",
                        "--out",
                        str(root / "bad-pack"),
                    ]
                )

            g2_log.write_text(
                "GATE2B_PASS old=Tengoku.AlphaLib.root_thm new=Tengoku.AlphaLib.root_thm via=equal\n"
                "GATE2B_PASS old=Beta.use_alpha new=Beta.use_alpha via=entails\n"
                "GATE2B_FAIL old=Tengoku.AlphaLib.root_thm new=Beta.use_alpha reason=rejected\n",
                encoding="utf-8",
            )
            shards_root = root / "shards" / "shard-__evolution_tree__-0"
            pack_dir = shards_root / "shard-pack"
            self.assertEqual(
                itb.main(
                    [
                        "pack-shard",
                        "--main-tree",
                        str(main_tree),
                        "--evo-tree",
                        str(evo_tree),
                        "--shard-meta",
                        str(shard_meta),
                        "--in-tree-manifest",
                        str(in_tree_mf),
                        "--tb-report",
                        str(tb_rep),
                        "--passed",
                        str(passed_path),
                        "--gate2-log",
                        str(g2_log),
                        "--gate2-killed",
                        str(g2_killed),
                        "--toolchain",
                        "leanprover/lean4:v4.38.0-rc2",
                        "--out",
                        str(pack_dir),
                    ]
                ),
                0,
            )

            # Simulate @isnad1 tagging in evo_tree + clean ModuleAxioms log, then finalize-shard
            isnad_doc = "/--\n@isnad1 id=lt.1h1v.s4.e631271cce5e from=translated src=- shape=35bd48ee vocab=4aa3b9a0\n-/\n"
            alpha_p = evo_tree / "Tengoku" / "AlphaLib" / "Basic.lean"
            alpha_p.write_text(
                alpha_p.read_text(encoding="utf-8").replace(
                    "theorem _root_.Tengoku.AlphaLib.root_thm",
                    f"{isnad_doc}theorem _root_.Tengoku.AlphaLib.root_thm",
                ),
                encoding="utf-8",
            )
            axioms_log = root / "axioms.log"
            axioms_log.write_text("axioms: 2 declarations checked, 0 with non-standard axioms\n", encoding="utf-8")
            self.assertEqual(
                itb.main(
                    [
                        "finalize-shard",
                        "--evo-tree",
                        str(evo_tree),
                        "--pack-dir",
                        str(pack_dir),
                        "--axioms-log",
                        str(axioms_log),
                        "--pack-oleans",
                    ]
                ),
                0,
            )
            self.assertTrue((pack_dir / "src").is_dir())
            self.assertTrue((pack_dir / "oleans" / "Tengoku" / "AlphaLib" / "Basic.olean").is_file())

            # 6. Compose-all + tree_verify multi-library apply/collect/check
            composed = root / "composed"
            self.assertEqual(
                itb.main(
                    [
                        "compose-all",
                        "--main-tree",
                        str(main_tree),
                        "--shards-dir",
                        str(root / "shards"),
                        "--toolchain",
                        "leanprover/lean4:v4.38.0-rc2",
                        "--include-oleans",
                        "--out-dir",
                        str(composed),
                    ]
                ),
                0,
            )
            summary = json.loads((composed / "corpus-evolution-summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["bundles_written"], 2)
            self.assertEqual(summary["preserved_in_run"], 2)
            self.assertEqual(summary["missing_in_run"], 0)

            verify_tree = root / "verify-tree"
            verify_out = root / "verify-out"
            verify_tree.mkdir()
            tv.main(["apply", "--bundle", str(composed / "bundle-proposed"), "--tree", str(verify_tree), "--out", str(verify_out)])
            self.assertEqual((verify_out / "targets.txt").read_text(encoding="utf-8"), "")
            self.assertTrue((verify_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "AlphaLib" / "Basic.olean").is_file())
            build_log = verify_out / "build.log"
            build_log.write_text("Build completed successfully\n", encoding="utf-8")
            clashes_log = verify_out / "clashes.txt"
            clashes_log.write_text("clashes: 0 module pair(s), 0 name(s)\n", encoding="utf-8")
            tv.main(
                [
                    "collect",
                    "--new",
                    str(verify_out / "new.json"),
                    "--log",
                    str(build_log),
                    "--clashes",
                    str(clashes_log),
                    "--axioms",
                    str(axioms_log),
                    "--out",
                    str(verify_out),
                    "--bundle",
                    str(composed / "bundle-proposed"),
                ]
            )
            tv.main(
                [
                    "check",
                    "--bundle",
                    str(composed / "bundle-proposed"),
                    "--new",
                    str(verify_out / "new.json"),
                    "--ok",
                    str(verify_out / "ok.json"),
                ]
            )

            # 7. batch_wave_open refuses `main`, orders alpha-lib before beta-lib, and verifies canonical_text(tagged) == tar bytes
            with self.assertRaises(ValueError):
                bwo.plan_waves(
                    bundles_dir=composed / "bundles",
                    evo_tree=evo_tree,
                    base_branch="main",
                    run_id=999,
                )
            wave_plan_p = root / "wave-plan.json"
            self.assertEqual(
                bwo.main(
                    [
                        "plan",
                        "--bundles-dir",
                        str(composed / "bundles"),
                        "--evo-tree",
                        str(evo_tree),
                        "--base-branch",
                        "evolution",
                        "--run-id",
                        "12345",
                        "--out",
                        str(wave_plan_p),
                    ]
                ),
                0,
            )
            wp = json.loads(wave_plan_p.read_text(encoding="utf-8"))
            self.assertEqual(wp["waves"][0]["libraries"], ["alpha-lib", "beta-lib"])

            stage_tree = root / "stage-tree"
            stage_tree.mkdir()
            (stage_tree / "Tengoku").mkdir()
            (stage_tree / "Tengoku" / "All.lean").write_text("import Tengoku\n", encoding="utf-8")
            self.assertEqual(
                bwo.main(
                    [
                        "apply",
                        "--plan",
                        str(wave_plan_p),
                        "--wave",
                        "1",
                        "--tagged-dir",
                        str(composed / "tagged-overlay"),
                        "--tree",
                        str(stage_tree),
                    ]
                ),
                0,
            )
            staged_tagged = (stage_tree / "Tengoku" / "AlphaLib" / "Basic.lean").read_text(encoding="utf-8")
            self.assertIn("@isnad1", staged_tagged)
            self.assertEqual(
                isnad_tag.canonical_text(staged_tagged).encode("utf-8"),
                bwo._safe_tar_members(composed / "bundles" / "bundle-alpha-lib-proposed.tar")["Tengoku/AlphaLib/Basic.lean"],
            )
            alpha_mf_row = json.loads((stage_tree / "data" / "intake" / "alpha-lib" / "manifest.jsonl").read_text(encoding="utf-8").strip())
            self.assertEqual(alpha_mf_row["name"], "Tengoku.AlphaLib.root_thm")
            self.assertEqual(alpha_mf_row["base_name"], "root_thm")
            self.assertEqual(alpha_mf_row["base_statement"], "theorem root_thm : 1 + 1 = 2")
            beta_pruned = (stage_tree / "Tengoku" / "BetaLib" / "Use.lean").read_text(encoding="utf-8")
            self.assertIn("theorem use_alpha", beta_pruned)
            self.assertNotIn("broken_aux", beta_pruned)

    def test_in_tree_seed_isolation_helper_modules_dead_drop_patch_and_upstream_skip(self) -> None:
        import subprocess

        import gate2_batch as gb
        import tolerant_build as tb

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            main_tree = root / "main-tree"
            evo_tree = root / "evo-tree"
            for d in (main_tree, evo_tree):
                d.mkdir(parents=True)
            subprocess.run(["git", "-C", str(evo_tree), "init", "-q"], check=True)

            (main_tree / "lean-toolchain").write_text("leanprover/lean4:v4.34.0-rc2\n", encoding="utf-8")
            (evo_tree / "lean-toolchain").write_text("leanprover/lean4:v4.38.0-rc2\n", encoding="utf-8")
            (evo_tree / "Tengoku.lean").write_text("import Tengoku.Seed.Algebra.Basic\n", encoding="utf-8")
            (evo_tree / "Tengoku" / "Seed" / "Algebra").mkdir(parents=True)
            (evo_tree / "Tengoku" / "Seed" / "Algebra" / "Basic.lean").write_text("def seedVal := 1\n", encoding="utf-8")

            # Library 1: helper module `Util.lean` (0 theorems) + `Main.lean` (1 theorem importing `Util`)
            (main_tree / "Tengoku" / "GammaLib" / "GammaLib").mkdir(parents=True)
            (main_tree / "Tengoku" / "GammaLib" / "GammaLib" / "Util.lean").write_text(
                "import Tengoku\nimport Tengoku.Seed.Algebra.Basic\ndef gammaHelper : Nat := 7\n",
                encoding="utf-8",
            )
            (main_tree / "Tengoku" / "GammaLib" / "GammaLib" / "Main.lean").write_text(
                "import Tengoku.GammaLib.GammaLib.Util\ntheorem gamma_thm : gammaHelper = 7 := by\n  old_tactic\n",
                encoding="utf-8",
            )
            (main_tree / "data" / "intake" / "gamma-lib").mkdir(parents=True)
            old_sha = "a" * 40
            new_sha = "b" * 40
            (main_tree / "data" / "intake" / "gamma-lib" / "manifest.jsonl").write_text(
                json.dumps(
                    {
                        "name": "gamma_thm",
                        "statement": "theorem gamma_thm : gammaHelper = 7",
                        "module": "Tengoku.GammaLib.GammaLib.Main",
                        "library": "gamma-lib",
                        "source_url": f"https://github.com/example/gamma/blob/{old_sha}/GammaLib/Main.lean",
                        "toolchain": "leanprover/lean4:v4.34.0-rc2",
                        "via": "equal",
                    }
                )
                + "\n",
                encoding="utf-8",
            )

            # Library 2: `openai-math` moved upstream in `sources.json` (`old_sha -> new_sha`) -> automatically skipped!
            (main_tree / "Tengoku" / "OpenaiMath").mkdir(parents=True)
            (main_tree / "Tengoku" / "OpenaiMath" / "Foo.lean").write_text(
                "import Tengoku\ntheorem oai_thm : True := trivial\n", encoding="utf-8"
            )
            (main_tree / "data" / "intake" / "openai-math").mkdir(parents=True)
            (main_tree / "data" / "intake" / "openai-math" / "manifest.jsonl").write_text(
                json.dumps(
                    {
                        "name": "oai_thm",
                        "statement": "theorem oai_thm : True",
                        "module": "Tengoku.OpenaiMath.Foo",
                        "library": "openai-math",
                        "source_url": f"https://github.com/openai/math/blob/{old_sha}/lean/Foo.lean",
                        "toolchain": "leanprover/lean4:v4.34.0-rc2",
                        "via": "equal",
                    }
                )
                + "\n",
                encoding="utf-8",
            )

            sources_p = root / "sources.json"
            sources_p.write_text(
                json.dumps(
                    {
                        "sources": {
                            "gamma-lib": {"commit": old_sha},
                            "openai-math": {"commit": new_sha},
                        }
                    }
                ),
                encoding="utf-8",
            )

            plan_dir = root / "plan"
            self.assertEqual(
                itb.main(
                    [
                        "plan",
                        "--main-tree",
                        str(main_tree),
                        "--evo-tree",
                        str(evo_tree),
                        "--emissary-sources",
                        str(sources_p),
                        "--shards",
                        "2",
                        "--out",
                        str(plan_dir),
                    ]
                ),
                0,
            )
            tm = json.loads((plan_dir / "tree-mode.json").read_text(encoding="utf-8"))
            self.assertEqual(tm["selected_libraries"], ["gamma-lib"])
            self.assertEqual(tm["skipped_upstream_updated"], ["openai-math"])
            # Both Util.lean (0 theorems) and Main.lean must be owned as targets in shard 0!
            sh0 = json.loads((plan_dir / "tree-shard-0.json").read_text(encoding="utf-8"))
            self.assertEqual(
                set(sh0["targets"]),
                {"Tengoku.GammaLib.GammaLib.Util", "Tengoku.GammaLib.GammaLib.Main"},
            )

            # Dead-drop patch inside git-initialized `evo_tree` retargets `GammaLib/Main.lean` -> `Tengoku/GammaLib/GammaLib/Main.lean`
            dead_drop = root / "dead-drop"
            pdir = dead_drop / "patches" / "v4.38.0-rc2"
            pdir.mkdir(parents=True)
            (pdir / "gamma-lib.patch").write_text(
                "diff --git a/GammaLib/Main.lean b/GammaLib/Main.lean\n"
                "--- a/GammaLib/Main.lean\n"
                "+++ b/GammaLib/Main.lean\n"
                "@@ -1,3 +1,3 @@\n"
                " import Tengoku.GammaLib.GammaLib.Util\n"
                " theorem gamma_thm : gammaHelper = 7 := by\n"
                "-  old_tactic\n"
                "+  rfl\n",
                encoding="utf-8",
            )
            emissary_dir = root / "emissary"
            (emissary_dir / "data" / "exports" / "gamma-lib").mkdir(parents=True)
            self.assertEqual(
                itb.main(
                    [
                        "stage-shard",
                        "--main-tree",
                        str(main_tree),
                        "--evo-tree",
                        str(evo_tree),
                        "--emissary",
                        str(emissary_dir),
                        "--shard-meta",
                        str(plan_dir / "tree-shard-0.json"),
                        "--dead-drop-dir",
                        str(dead_drop),
                        "--bump-id",
                        "v4.38.0-rc2",
                        "--exports-out",
                        str(root / "exports"),
                        "--manifest-out",
                        str(root / "in-tree-mf.jsonl"),
                    ]
                ),
                0,
            )
            patched_main = (evo_tree / "Tengoku" / "GammaLib" / "GammaLib" / "Main.lean").read_text(encoding="utf-8")
            self.assertIn("rfl", patched_main)
            self.assertNotIn("old_tactic", patched_main)

            # Verify tolerant_build in-tree `Tengoku/Seed` exclusion
            roots = ["Tengoku/GammaLib"]
            mfiles = tb.module_files(evo_tree, roots, follow_imports=True)
            self.assertEqual(
                set(mfiles),
                {"Tengoku.GammaLib.GammaLib.Util", "Tengoku.GammaLib.GammaLib.Main"},
            )
            self.assertEqual(tb.library_roots(evo_tree, roots), ["Tengoku/GammaLib"])
            imps = {m: tb.header_imports(p.read_text()) for m, p in mfiles.items()}
            self.assertEqual(tb.internal_missing_imports(evo_tree, mfiles, imps, roots), [])

            # Verify gate2_batch.built_modules with `Tengoku/GammaLib` slash root
            seed_olean = evo_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "Seed" / "Algebra" / "Basic.olean"
            gamma_olean = evo_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "GammaLib" / "GammaLib" / "Main.olean"
            seed_olean.parent.mkdir(parents=True, exist_ok=True)
            gamma_olean.parent.mkdir(parents=True, exist_ok=True)
            seed_olean.write_bytes(b"seed")
            gamma_olean.write_bytes(b"gamma")
            self.assertEqual(gb.built_modules(evo_tree, roots), {"Tengoku.GammaLib.GammaLib.Main"})

            # Verify filter-clashes drops clashing module + its intra-shard importer
            pack_dir = root / "pack"
            pack_dir.mkdir()
            (pack_dir / "surviving-modules.txt").write_text(
                "Tengoku.GammaLib.GammaLib.Util\nTengoku.GammaLib.GammaLib.Main\n",
                encoding="utf-8",
            )
            (pack_dir / "shard-report.json").write_text('{"dropped_modules": {}}\n', encoding="utf-8")
            clashes_p = root / "clashes.log"
            clashes_p.write_text(
                "CLASH\tTengoku.GammaLib.GammaLib.Util\tTengoku.Seed.Algebra.Basic\t1\tseedVal\n"
                "clashes: 1 module pair(s), 1 name(s)\n",
                encoding="utf-8",
            )
            self.assertEqual(
                itb.main(
                    [
                        "filter-clashes",
                        "--evo-tree",
                        str(evo_tree),
                        "--pack-dir",
                        str(pack_dir),
                        "--clashes-log",
                        str(clashes_p),
                    ]
                ),
                0,
            )
            self.assertEqual((pack_dir / "surviving-modules.txt").read_text(encoding="utf-8"), "")

    def test_v438_migrations_homonym_qualification_and_line_sharding(self) -> None:
        import engine
        import gate2_batch as gb
        import intake_open as io_mod

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # 1. @file module list parsing for Gate 2 (>128 KB arg limit defense)
            tfile = root / "targets.txt"
            tfile.write_text("Tengoku.A.M1\nTengoku.B.M2\n", encoding="utf-8")
            self.assertEqual(gb._split_mod_arg(f"@{tfile}"), ["Tengoku.A.M1", "Tengoku.B.M2"])
            self.assertEqual(gb._split_mod_arg("Tengoku.A.M1,Tengoku.B.M2"), ["Tengoku.A.M1", "Tengoku.B.M2"])

            # 2. fix_deprecations only_files + fix_v438_api_migrations
            clean_f = root / "Clean.lean"
            clean_f.write_text("theorem c : 1 = 1 := old_dep\n", encoding="utf-8")
            err_f = root / "Err.lean"
            err_f.write_text(
                "abbrev End (R V : Type) := MultilinearMap R (fun _ : Fin 2 => V) V\n"
                "def sub : Submodule R M where\n"
                "  carrier := IsDegreeZero A M S\n"
                "theorem p : x <= y := by\n"
                "  apply Finset.prod_le_prod\n",
                encoding="utf-8",
            )
            log_txt = (
                "warning: Clean.lean:1:21: `old_dep` has been deprecated: Use `new_dep` instead\n"
                "error: Err.lean:1:42: Application type mismatch: The argument\n"
                "  R\n"
                "has type Type but is expected to have type ?m ->+* ?m2\n"
                "  R →+* S\n"
                "error: Err.lean:3:13: Type mismatch\n"
                "  IsDegreeZero A M S\n"
                "has type M → Prop\n"
                "but is expected to have type\n"
                "  Set M\n"
                "error: Err.lean:5:2: failed to synthesize\n"
                "  MulLeftMono ℝ\n"
            )
            n_dep, _ = engine.fix_deprecations(root, log_txt, only_files={"Err.lean"})
            self.assertEqual(n_dep, 0)
            self.assertIn("old_dep", clean_f.read_text(encoding="utf-8"))
            n_mig, f_mig = engine.fix_v438_api_migrations(root, log_txt)
            self.assertEqual((n_mig, f_mig), (3, 1))
            patched_err = err_f.read_text(encoding="utf-8")
            self.assertIn("MultilinearMap (RingHom.id R) (fun _ : Fin 2 => V) V", patched_err)
            self.assertIn("carrier := Set.ofPred (IsDegreeZero A M S)", patched_err)
            self.assertIn("apply Finset.prod_le_prod₀", patched_err)

            # 3. Homonym qualification (`has already been declared`) + manifest update + pack-shard missing-range guard
            evo_tree = root / "evo"
            flt_f = evo_tree / "Tengoku" / "Flt" / "GroupStuff.lean"
            flt_f.parent.mkdir(parents=True)
            flt_f.write_text(
                "namespace Subgroup\n"
                "lemma finiteIndex_bot_iff : True := trivial\n"
                "end Subgroup\n",
                encoding="utf-8",
            )
            mf_p = root / "in-tree-manifest.jsonl"
            mf_p.write_text(
                json.dumps(
                    {
                        "name": "Subgroup.finiteIndex_bot_iff",
                        "statement": "lemma finiteIndex_bot_iff : True",
                        "module": "Tengoku.Flt.GroupStuff",
                        "library": "flt",
                        "base_name": "Subgroup.finiteIndex_bot_iff",
                        "base_statement": "lemma finiteIndex_bot_iff : True",
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            hlog = root / "h.log"
            hlog.write_text(
                "error: Tengoku/Flt/GroupStuff.lean:2:6: `Subgroup.finiteIndex_bot_iff` has already been declared\n",
                encoding="utf-8",
            )
            self.assertEqual(
                itb.main(
                    [
                        "repair-glue",
                        "--evo-tree",
                        str(evo_tree),
                        "--log",
                        str(hlog),
                        "--in-tree-manifest",
                        str(mf_p),
                    ]
                ),
                0,
            )
            self.assertIn(
                "lemma _root_.Tengoku.Flt.Subgroup.finiteIndex_bot_iff : True := trivial",
                flt_f.read_text(encoding="utf-8"),
            )
            mf_row = json.loads(mf_p.read_text(encoding="utf-8").strip())
            self.assertEqual(mf_row["name"], "Tengoku.Flt.Subgroup.finiteIndex_bot_iff")
            self.assertEqual(mf_row["base_name"], "Subgroup.finiteIndex_bot_iff")

            # 4. Line-heavy component splitting in _plan_library_grouped_shards
            imp = {f"Tengoku.Big.M{i}": [] for i in range(20)}
            imp["Tengoku.Small.S0"] = []
            weight = {f"Tengoku.Big.M{i}": 100_000 for i in range(20)}  # 2.0M lines across only 20 modules!
            weight["Tengoku.Small.S0"] = 1_000
            mod_to_lib = {m: ("big" if ".Big." in m else "small") for m in imp}
            splan = itb._plan_library_grouped_shards(imp, weight, mod_to_lib, k=8)
            self.assertGreaterEqual(splan["k"], 4)

            # 5. intake_open razed-library MERGED PR filter
            class RazedGh:
                def evolution_bump_id(self):
                    return "v4.38.0-rc2"

                def evolution_cache_ready(self, _):
                    return True

                def prs(self):
                    return [
                        {
                            "number": 1119,
                            "state": "MERGED",
                            "headRefName": "intake/v4.38.0-rc2/openai-math-52815727948",
                            "title": "intake(evolution): openai-math — 995 theorems",
                            "isCrossRepository": False,
                            "author": {"login": "tengoku-intake"},
                        }
                    ]

                def runs(self):
                    from datetime import datetime, timezone

                    return [
                        {
                            "databaseId": 52833762479,
                            "displayTitle": "bump-sharded openai-math [evolution/v4.38.0-rc2]",
                            "conclusion": "success",
                            "createdAt": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                            "headBranch": "main",
                        }
                    ]

                def opened_since(self, _):
                    return 0

                def exists(self, path):
                    return False

                def unmanaged_in_tree(self, _):
                    return False

            args_io = itb.argparse.Namespace(
                target="competemath/tengoku",
                factory="competemath/emissary-archangel",
                author="app/tengoku-intake",
                max_open=10,
                daily_cap=100,
                per_tick=5,
                pace=0,
                keys="openai-math",
                auto_merge=True,
                auto_merge_first=True,
                dry_run=True,
                base_branch="evolution",
            )
            res_io = io_mod.tick(args_io, RazedGh())
            self.assertEqual(res_io["opened"], ["openai-math"])

    def test_pack_shard_build_closure_and_v438_repairs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            main_tree = root / "main-tree"
            evo_tree = root / "evo-tree"
            for tr in (main_tree, evo_tree):
                (tr / "schemas").mkdir(parents=True)
            for fn in ("allowed-options.json", "command-keywords.json"):
                shutil.copyfile(itb.LINT_DIR / fn, evo_tree / "schemas" / fn)

            # 1. A (target) -> B (non-target build dependency) -> C (dropped target):
            #    pack-shard MUST cascade C's drop through B to A so postprune-build-modules.txt is closed!
            mod_a = "Tengoku.Tau.A"
            mod_b = "Tengoku.Tau.B"
            mod_c = "Tengoku.Tau.C"
            mod_d = "Tengoku.Tau.D"
            for m, body in (
                (mod_a, f"import Tengoku\nimport {mod_b}\ntheorem thmA : True := trivial\n"),
                (mod_b, f"import Tengoku\nimport {mod_c}\ndef helperB : Nat := 1\n"),
                (mod_c, "import Tengoku\ntheorem thmC : True := trivial\n"),
                (mod_d, "import Tengoku\ntheorem thmD : True := trivial\n"),
            ):
                p = evo_tree / itb.mod_to_rel_lean(m)
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
                op = evo_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "Tau" / f"{m.rsplit('.', 1)[-1]}.olean"
                op.parent.mkdir(parents=True, exist_ok=True)
                op.write_bytes(b"olean")
                rp = evo_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "Tau" / f"{m.rsplit('.', 1)[-1]}.olean.ranges.json"
                thm_n = f"thm{m.rsplit('.', 1)[-1]}"
                rp.write_text(json.dumps([[thm_n, 2, 3]]), encoding="utf-8")

            smeta = root / "shard-meta.json"
            smeta.write_text(
                json.dumps(
                    {
                        "shard": 6,
                        "targets": [mod_c, mod_a, mod_d],
                        "build": [mod_c, mod_b, mod_a, mod_d],
                        "target_libraries": ["tau"],
                    }
                ),
                encoding="utf-8",
            )
            in_mf = root / "in-mf.jsonl"
            in_mf.write_text(
                "\n".join(
                    json.dumps({"name": n, "statement": f"theorem {n} : True", "module": m, "library": "tau"})
                    for m, n in ((mod_a, "thmA"), (mod_c, "thmC"), (mod_d, "thmD"))
                )
                + "\n",
                encoding="utf-8",
            )
            tb_rep = root / "tb.json"
            tb_rep.write_text(
                json.dumps(
                    {
                        "status": {
                            mod_a: {"state": "clean"},
                            mod_b: {"state": "clean"},
                            mod_c: {"state": "errors"},  # no passed theorem -> dropped!
                            mod_d: {"state": "clean"},
                        }
                    }
                ),
                encoding="utf-8",
            )
            passed_p = root / "passed.json"
            passed_p.write_text(json.dumps({mod_a: ["thmA"], mod_d: ["thmD"]}), encoding="utf-8")
            g2_log = root / "gate2.log"
            g2_log.write_text(
                "GATE2B_PASS old=thmA new=thmA via=equal\nGATE2B_PASS old=thmD new=thmD via=equal\n",
                encoding="utf-8",
            )
            g2_k = root / "killed.json"
            g2_k.write_text("[]", encoding="utf-8")
            pack_out = root / "pack"
            self.assertEqual(
                itb.main(
                    [
                        "pack-shard",
                        "--main-tree",
                        str(main_tree),
                        "--evo-tree",
                        str(evo_tree),
                        "--shard-meta",
                        str(smeta),
                        "--in-tree-manifest",
                        str(in_mf),
                        "--tb-report",
                        str(tb_rep),
                        "--passed",
                        str(passed_p),
                        "--gate2-log",
                        str(g2_log),
                        "--gate2-killed",
                        str(g2_k),
                        "--toolchain",
                        "leanprover/lean4:v4.38.0-rc2",
                        "--out",
                        str(pack_out),
                    ]
                ),
                0,
            )
            surv = (pack_out / "surviving-modules.txt").read_text(encoding="utf-8").splitlines()
            post_b = (pack_out / "postprune-build-modules.txt").read_text(encoding="utf-8").splitlines()
            self.assertEqual(surv, [mod_d])
            self.assertEqual(post_b, [mod_d])

            # 2. filter-clashes with --clean-tb-report and --axioms-log
            clean_tb = root / "tb-postprune.json"
            clean_tb.write_text(json.dumps({"status": {mod_d: {"state": "errors"}}}), encoding="utf-8")
            self.assertEqual(
                itb.main(
                    [
                        "filter-clashes",
                        "--evo-tree",
                        str(evo_tree),
                        "--pack-dir",
                        str(pack_out),
                        "--clean-tb-report",
                        str(clean_tb),
                    ]
                ),
                0,
            )
            self.assertEqual((pack_out / "surviving-modules.txt").read_text(encoding="utf-8").strip(), "")

            # 3. engine.py MvPolynomial.coeff, Set Function expected at, and CategoryTheory.Aut.hom
            import engine as eng_mod
            import portfolio as pf_mod

            elib = root / "elib"
            elib.mkdir()
            f_mv = elib / "Poly.lean"
            f_mv.write_text(
                "import Mathlib\nopen MvPolynomial\ndef c1 (m) (p : MvPolynomial Nat Int) := MvPolynomial.coeff m p + coeff m p\n"
                "def s1 (S : Set Nat) (x : Nat) := S x\n"
                "def a1 (f) := f.hom\n"
                "omit hp in\n"
                "theorem w1 : True := trivial\n"
                "omit h1 hp h2 in\n"
                "theorem w2 : True := trivial\n",
                encoding="utf-8",
            )
            elog = (
                "error: Poly.lean:3:41: Unknown constant `MvPolynomial.coeff`\n"
                "error: Poly.lean:3:66: Unknown identifier `coeff`\n"
                "error: Poly.lean:4:34: Function expected at\n  S\nbut this term has type\n  Set Nat\n"
                "error: Poly.lean:5:16: Invalid field `hom`: The environment does not contain `CategoryTheory.Aut.hom`\n"
                "error: Poly.lean:6:0: cannot omit referenced section variable `hp`\n"
                "error: Poly.lean:8:0: cannot omit referenced section variable `hp`\n"
            )
            n_exp, _ = eng_mod.fix_expired_deprecations(elib, elog)
            n_mig, _ = eng_mod.fix_v438_api_migrations(elib, elog)
            self.assertEqual(n_exp, 1)
            self.assertEqual(n_mig, 5)
            fixed_poly = f_mv.read_text(encoding="utf-8")
            self.assertEqual(fixed_poly.count("(fun m p => AddMonoidAlgebra.coeff p m)"), 2)
            self.assertIn("(_root_.Set.Mem S) x", fixed_poly)
            self.assertIn("f.asIso.hom", fixed_poly)
            self.assertNotIn("omit hp in", fixed_poly)
            self.assertIn("omit h1 h2 in", fixed_poly)

            # 4. portfolio.py let-in-statement & proof-body Type mismatch rewrite vs statement-header skip
            pfile = elib / "Pf.lean"
            pfile.write_text(
                "public lemma rfl_broke (x : Nat) : let y := x; y = x :=\n  rfl\n\n"
                "theorem bad_stmt (x : BadType) : x = x :=\n  rfl\n",
                encoding="utf-8",
            )
            plog = root / "pf.log"
            plog.write_text(
                "error: Pf.lean:2:2: Type mismatch\n"
                "error: Pf.lean:4:22: Unknown identifier `BadType`\n",
                encoding="utf-8",
            )
            pout = root / "pf-out.json"
            pf_mod.apply(
                itb.argparse.Namespace(
                    lib=str(elib),
                    log=str(plog),
                    out=str(pout),
                    tactics="grind,(ext; rfl)",
                    include_term_proofs=True,
                )
            )
            rewritten_pf = pfile.read_text(encoding="utf-8")
            self.assertIn("public lemma rfl_broke (x : Nat) : let y := x; y = x := by", rewritten_pf)
            self.assertIn('all_goals (ext; rfl); done; trace "PORTFOLIO-OK ext_rfl"', rewritten_pf)
            stripped_pf, n_tr = itb.strip_attrs.strip_portfolio_traces(rewritten_pf)
            self.assertEqual(n_tr, 2)
            self.assertNotIn("PORTFOLIO-OK", stripped_pf)
            self.assertIn("theorem bad_stmt (x : BadType) : x = x :=\n  rfl", rewritten_pf)

            # 5. Sub-namespace notation scoping + comment-safe import linting + born-tagged check
            raw_not = (
                "/-!\nWe import each helper below.\n-/\n"
                "namespace Matrix\n"
                "/-- A theorem-like notation doc. -/\n"
                'infixr:70 " :> " => vecCons\n'
                "end Matrix\n"
            )
            scoped_not, sc_list = itb._scope_module_notations_via_subns(raw_not, "LeanPool")
            self.assertEqual(sc_list, ["Matrix.TengokuScope_LeanPool"])
            opts = set(json.loads((itb.LINT_DIR / "allowed-options.json").read_text(encoding="utf-8"))["allowed"])
            cmds = set(json.loads((itb.LINT_DIR / "command-keywords.json").read_text(encoding="utf-8"))["commands"])
            self.assertEqual(itb._lint_tree_lean_text(scoped_not, opts, cmds), [])
            self.assertIn(
                "no @isnad1 tag",
                itb._born_tagged_error(
                    "theorem untagged_demo : True := trivial\n",
                    "theorem untagged_demo : True := trivial\n",
                    require_tags=True,
                ),
            )

            # 6. RingHomClass.toRingHom coercion, noncomputable modifier grammar, maxHeartbeats upgrade,
            #    generalized DFunLike.coe named arg, and `_root_.` homonym qualification in cmd_repair_glue
            f_mig2 = elib / "Mig2.lean"
            f_mig2.write_text(
                "import Mathlib\n"
                "def pdiv (v) := RingHom.ker (transition v)\n"
                "def mult (R : Type) := MultilinearMap R (fun _ : Fin 2 => R) R\n"
                "def dfun (f) (x) := DFunLike.coe (E := Nat) f x\n"
                "private def priv_nc (x : Real) : Real := x / x\n"
                "protected nonrec def nonrec_nc (x : Real) : Real := x / x\n"
                "set_option maxHeartbeats 400000 in\n"
                "theorem slow_thm : True := trivial\n"
                "def cball (E : Type) (r : Real) := Metric.closedBall (α := E) 0 r\n"
                "def aeq (e h) := { e with commutes' := h }\n",
                encoding="utf-8",
            )
            elog2 = (
                "error: Mig2.lean:2:28: Application type mismatch: The argument\n"
                "  transition v\n"
                "has type\n"
                "  level (v + 1) →ₐc[R] level v\n"
                "but is expected to have type\n"
                "  level (v + 1) →+* level v\n"
                "error: Mig2.lean:3:38: Application type mismatch: The argument\n"
                "  R\n"
                "has type\n"
                "  Type\n"
                "but is expected to have type\n"
                "  R →+* R\n"
                "error: Mig2.lean:4:34: Invalid argument name `E` for function `DFunLike.coe`\n"
                "error: Mig2.lean:5:0: failed to compile definition, consider marking it as 'noncomputable'\n"
                "error: Mig2.lean:6:0: failed to compile definition, consider marking it as 'noncomputable'\n"
                "error: Mig2.lean:8:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (400000) has been reached\n"
                "error: Mig2.lean:9:54: Invalid argument name `α` for function `Metric.closedBall`\n"
                "error: Mig2.lean:10:26: `commutes'` is not a field of structure `AlgEquiv`\n"
            )
            n_mig2, _ = eng_mod.fix_v438_api_migrations(elib, elog2)
            n_df2, _ = eng_mod.fix_dfunlike_named_f(elib, elog2)
            n_opt2, _ = eng_mod.fix_declaration_options(elib, elog2)
            self.assertEqual(n_mig2, 4)
            self.assertEqual(n_df2, 1)
            self.assertGreaterEqual(n_opt2, 4)
            fixed_mig2 = f_mig2.read_text(encoding="utf-8")
            self.assertIn("RingHom.ker (RingHomClass.toRingHom (transition v))", fixed_mig2)
            self.assertIn("MultilinearMap (RingHom.id R)", fixed_mig2)
            self.assertIn("DFunLike.coe (Nat) f x", fixed_mig2)
            self.assertIn("private noncomputable def priv_nc", fixed_mig2)
            self.assertIn("protected noncomputable nonrec def nonrec_nc", fixed_mig2)
            self.assertIn("set_option maxHeartbeats 6400000 in", fixed_mig2)
            self.assertNotIn("maxHeartbeats 400000", fixed_mig2)
            self.assertIn("Metric.closedBall (X := E) 0 r", fixed_mig2)
            self.assertIn("AlgEquiv.ofCommutes (e) (h)", fixed_mig2)

            hom_tree = root / "hom-tree"
            hom_file = hom_tree / "Tengoku" / "Tauceti" / "Hermite.lean"
            hom_file.parent.mkdir(parents=True)
            hom_file.write_text(
                "namespace TauCeti\ntheorem _root_.Polynomial.derivative_hermite : True := trivial\nend TauCeti\n",
                encoding="utf-8",
            )
            hom_mf = root / "hom-mf.jsonl"
            hom_mf.write_text(
                json.dumps({"name": "Polynomial.derivative_hermite", "statement": "theorem ...", "module": "Tengoku.Tauceti.Hermite"})
                + "\n",
                encoding="utf-8",
            )
            hom_log = root / "hom.log"
            hom_log.write_text(
                "error: Tengoku/Tauceti/Hermite.lean:2:8: `Polynomial.derivative_hermite` has already been declared\n",
                encoding="utf-8",
            )
            self.assertEqual(
                itb.main(
                    [
                        "repair-glue",
                        "--evo-tree",
                        str(hom_tree),
                        "--log",
                        str(hom_log),
                        "--in-tree-manifest",
                        str(hom_mf),
                    ]
                ),
                0,
            )
            self.assertIn(
                "theorem _root_.Tengoku.Tauceti.Polynomial.derivative_hermite",
                hom_file.read_text(encoding="utf-8"),
            )
            hom_rec = json.loads(hom_mf.read_text(encoding="utf-8").strip())
            self.assertEqual(hom_rec["name"], "Tengoku.Tauceti.Polynomial.derivative_hermite")
            self.assertEqual(hom_rec["base_name"], "Polynomial.derivative_hermite")

            # Wave 2 residual repairs: NullMeasurableSet, RingEquiv.ofClass, ofSetLike, ofLinearEquiv,
            # multiline AlgEquiv commutes', WfDvdMonoid where wf, renamed induction arms, End.asHom,
            # portfolio letI/haveI headers, docstring+comment option placement, and selective-import tactics.
            import portfolio as pf_mod

            f_mig3 = elib / "Mig3.lean"
            f_mig3.write_text(
                "module\n"
                "public import Tengoku.Seed.Algebra.GroupWithZero.Associated\n"
                "def cut (u hS S) := ((Lp.memLp u).indicator hS).toLp (S.indicator u)\n"
                "def meq (e y) := Ideal.mem_map_of_equiv (pathAlgebraEquiv e) y\n"
                "instance : PartialOrder (Subcoalgebra R C) := .ofSetLike (Subcoalgebra R C) C\n"
                "def bc (l h1 hm) := AlgEquiv.ofLinearEquiv l h1 hm\n"
                "def tw : A ≃ₐ[R] A where\n"
                "  toFun := id\n"
                "  invFun := id\n"
                "  commutes' r := by\n"
                "    exact rfl\n"
                "instance : WfDvdMonoid α where\n"
                "  wf := by\n"
                "    exact hwf\n"
                "theorem ind_t (n : Nat) : True := by\n"
                "  induction n using Nat.strong_induction_on with\n"
                "  | h n ih => trivial\n"
                "def end_hom (e) := e.toModuleCatHom\n"
                "def pmap (hf) := Measure.isProbabilityMeasure_map hf\n"
                "/-- Docstring before comment. -/\n"
                "-- Intervening line comment\n"
                "lemma doc_comment_slow : True := by\n"
                "  trivial\n"
                "theorem leti_stmt (x : Nat) :\n"
                "    letI := inst1\n"
                "    haveI : Fact True := ⟨trivial⟩\n"
                "    x = x := by\n"
                "  simp\n",
                encoding="utf-8",
            )
            elog3 = (
                "error: Mig3.lean:3:44: Application type mismatch: The argument\n"
                "  hS\n"
                "has type\n"
                "  MeasurableSet S\n"
                "but is expected to have type\n"
                "  NullMeasurableSet S μ\n"
                "error: Mig3.lean:4:40: Application type mismatch: The argument\n"
                "  pathAlgebraEquiv e\n"
                "has type\n"
                "  A ≃ₐ[k] B\n"
                "but is expected to have type\n"
                "  A ≃+* B\n"
                "error: Mig3.lean:5:46: Function expected at\n"
                "  PartialOrder.ofSetLike (Subcoalgebra R C)\n"
                "error: Mig3.lean:6:45: Application type mismatch: The argument\n"
                "  h1\n"
                "error: Mig3.lean:10:2: `commutes'` is not a field of structure `AlgEquiv`\n"
                "error: Mig3.lean:12:25: invalid {...} notation, structure type expected\n"
                "error: Mig3.lean:17:4: Invalid alternative name `h`: Expected `ind`\n"
                "error: Mig3.lean:18:21: Invalid field `toModuleCatHom`: The environment does not contain `CategoryTheory.End.toModuleCatHom`\n"
                "error: Mig3.lean:19:17: Unknown constant `MeasureTheory.Measure.isProbabilityMeasure_map`\n"
            )
            n_exp3, _ = eng_mod.fix_expired_deprecations(elib, elog3)
            n_alt3, _ = eng_mod.fix_renamed_alternatives(elib, elog3)
            n_mig3, _ = eng_mod.fix_v438_api_migrations(elib, elog3)
            # After multi-line migrations shift lines (+1 net line), next round reports timeout at line 24:
            n_opt3, _ = eng_mod.fix_declaration_options(
                elib,
                "error: Mig3.lean:24:2: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached\n",
            )
            self.assertEqual(n_exp3, 1)
            self.assertEqual(n_mig3, 7)
            self.assertEqual(n_alt3, 1)
            self.assertGreaterEqual(n_opt3, 2)
            fixed_mig3 = f_mig3.read_text(encoding="utf-8")
            self.assertIn("indicator hS.nullMeasurableSet", fixed_mig3)
            self.assertIn("(RingEquiv.ofClass (pathAlgebraEquiv e))", fixed_mig3)
            self.assertIn(".ofSetLike (Subcoalgebra R C)\n", fixed_mig3)
            self.assertIn("AlgEquiv.ofLinearEquiv l hm\n", fixed_mig3)
            self.assertIn(":= AlgEquiv.ofCommutes {", fixed_mig3)
            self.assertIn("fun r => by", fixed_mig3)
            self.assertIn("instance : WfDvdMonoid α := by\n", fixed_mig3)
            self.assertIn("| ind n ih => trivial", fixed_mig3)
            self.assertIn("e.asHom.toModuleCatHom", fixed_mig3)
            self.assertIn("isProbabilityMeasure_map_iff hf).mpr inferInstance", fixed_mig3)
            self.assertLess(
                fixed_mig3.index("set_option maxHeartbeats 6400000 in"),
                fixed_mig3.index("/-- Docstring before comment. -/"),
            )

            # Verify portfolio.py skips `letI`/`haveI` inside theorem statements and filters non-imported tactics!
            pf_lines = fixed_mig3.splitlines()
            pf_blocks = pf_mod.blocks(pf_lines)
            leti_ln = next(i + 1 for i, l in enumerate(pf_lines) if l.startswith("theorem leti_stmt"))
            leti_blk = next(b for b in pf_blocks if b[0] <= leti_ln <= b[1])
            filtered_tacs = pf_mod._tactics_for_file(pf_lines, pf_mod.TACTICS)
            self.assertNotIn("aesop", filtered_tacs)
            self.assertNotIn("linarith", filtered_tacs)
            self.assertIn("grind", filtered_tacs)
            rew = pf_mod.rewrite(pf_lines, leti_blk, filtered_tacs)
            self.assertIsNotNone(rew)
            rew_txt = "\n".join(rew[0])
            self.assertIn("letI := inst1\n    haveI : Fact True := ⟨trivial⟩\n    x = x := by\n  first", rew_txt)

    def test_wave3_pack_closure_import_all_typechanged_and_scoping(self) -> None:
        import engine as eng_mod

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # 1. remap_header_imports_for_seed preserves both `import all X` and `public import X`
            hdr_txt = (
                "module\n\n"
                "import all Tengoku.Compply.CompPoly.Univariate.Raw.Core\n"
                "public import Tengoku.Compply.CompPoly.Univariate.Raw.Core\n\n"
                "public section\n"
            )
            remapped = itb.remap_header_imports_for_seed(hdr_txt, set(), {})
            self.assertIn("import all Tengoku.Compply.CompPoly.Univariate.Raw.Core", remapped)
            self.assertIn("public import Tengoku.Compply.CompPoly.Univariate.Raw.Core", remapped)

            # 2. _scope_unscoped_notations_in_shard uses TengokuScope_<Ns> instead of pasting broken `local notation`
            s_tree = root / "scope-tree"
            dm_rel = Path("Tengoku/LeanPool/DirectedMap.lean")
            cn_rel = Path("Tengoku/LeanPool/Constructions.lean")
            (s_tree / dm_rel).parent.mkdir(parents=True)
            (s_tree / dm_rel).write_text(
                "module\n@[expose] public section\n"
                "namespace Tengoku.LeanPool end Tengoku.LeanPool open Tengoku.LeanPool\n"
                "structure _root_.Tengoku.LeanPool.DirectedMap (α β : Type) where\n  val : α → β\n"
                'notation "D("α","β")" => DirectedMap α β\n',
                encoding="utf-8",
            )
            (s_tree / cn_rel).write_text(
                "module\npublic import Tengoku.LeanPool.DirectedMap\n@[expose] public section\n"
                "namespace Tengoku.LeanPool end Tengoku.LeanPool open Tengoku.LeanPool\n"
                "def idD (α : Type) (f : D(α, α)) : D(α, α) := f\n",
                encoding="utf-8",
            )
            itb._scope_unscoped_notations_in_shard(
                s_tree,
                ["Tengoku.LeanPool.DirectedMap", "Tengoku.LeanPool.Constructions"],
                ["lean-pool"],
            )
            self.assertIn("scoped notation", (s_tree / dm_rel).read_text(encoding="utf-8"))
            self.assertNotIn("local notation", (s_tree / cn_rel).read_text(encoding="utf-8"))
            self.assertIn("open scoped TengokuScope_LeanPool", (s_tree / cn_rel).read_text(encoding="utf-8"))

            # 3. fix_deprecations skips +typeChanged warnings and cross-namespace dot projections;
            #    fix_v438_api_migrations fixes omit lines above theorem headers; fix_dfunlike_named_f handles α / E
            elib = root / "elib"
            elib.mkdir()
            f_dep = elib / "Dep.lean"
            f_dep.write_text(
                "import Mathlib\n"
                "def keep_tc (M p) := M.toSquareBlockProp p\n"
                "def keep_dot (p) := p.toFinsupp\n"
                "def safe_dot (s) := s.oldSameNs\n"
                "omit hp in\n"
                "@[simp] theorem om1 : True := trivial\n"
                "omit [Module A M] in\n"
                "lemma om2 : True := trivial\n"
                "def ucomp := ⇑(UniformCompletion.completeEquivSelf (α := S))\n"
                "def clm := (ContinuousLinearMap.apply ℝ ℝ (E := J)).flip\n",
                encoding="utf-8",
            )
            dlog = (
                "warning: Dep.lean:2:23: `Matrix.toSquareBlockProp` has been deprecated: Use `Matrix.toBlock` instead\n\n"
                "Note: The updated constant has a different type:\n  A\ninstead of\n  B\n"
                "warning: Dep.lean:3:22: `Polynomial.toFinsupp` has been deprecated: Use `id` instead\n"
                "warning: Dep.lean:4:22: `Finset.oldSameNs` has been deprecated: Use `Finset.newSameNs` instead\n"
                "error: Dep.lean:6:0: cannot omit referenced section variable `hp`\n"
                "error: Dep.lean:8:0: cannot omit referenced section variable `inst✝¹`\n"
                "error: Dep.lean:9:52: Invalid argument name `α` for function `DFunLike.coe`\n"
                "error: Dep.lean:10:43: Invalid argument name `E` for function `DFunLike.coe`\n"
            )
            n_d, _ = eng_mod.fix_deprecations(elib, dlog)
            n_df, _ = eng_mod.fix_dfunlike_named_f(elib, dlog)
            n_m, _ = eng_mod.fix_v438_api_migrations(elib, dlog)
            self.assertEqual(n_d, 1)
            self.assertEqual(n_df, 2)
            self.assertEqual(n_m, 2)
            dep_out = f_dep.read_text(encoding="utf-8")
            self.assertIn("M.toSquareBlockProp p", dep_out)
            self.assertIn("p.toFinsupp", dep_out)
            self.assertIn("s.newSameNs", dep_out)
            self.assertNotIn("omit hp in", dep_out)
            self.assertNotIn("omit [Module A M] in", dep_out)
            self.assertIn("UniformCompletion.completeEquivSelf (X := S)", dep_out)
            self.assertIn("(ContinuousLinearMap.apply ℝ ℝ).flip", dep_out)

            # 4. cmd_pack_shard on a 0-theorem `"errors"` support module (`Degree.lean`) referenced by a clean
            #    downstream module (`RiemannRoch.lean`) does not raise KeyError and preserves both modules!
            m_tree = root / "main-tree"
            e_tree = root / "evo-tree"
            m_tree.mkdir()
            for mod_rel, body in [
                (
                    "Tengoku/Tauceti/Degree.lean",
                    "import Tengoku\n\ndef placeDegree : Nat := 7\n\ndef ncHelper : Nat := 9\n\ntheorem broken_deg : False := sorry\n",
                ),
                (
                    "Tengoku/Tauceti/RiemannRoch.lean",
                    "import Tengoku.Tauceti.Degree\n\ntheorem rr_thm : placeDegree + ncHelper = 16 := rfl\n",
                ),
            ]:
                p = e_tree / mod_rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
            lean_dir = e_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "Tauceti"
            lean_dir.mkdir(parents=True)
            (lean_dir / "Degree.olean").write_bytes(b"olean")
            (lean_dir / "Degree.olean.ranges.json").write_text(
                json.dumps([["placeDegree", 3, 3], ["ncHelper", 5, 5], ["broken_deg", 7, 7]]),
                encoding="utf-8",
            )
            (lean_dir / "RiemannRoch.olean").write_bytes(b"olean")
            (lean_dir / "RiemannRoch.olean.ranges.json").write_text(
                json.dumps([["rr_thm", 3, 3]]),
                encoding="utf-8",
            )
            meta_p = root / "shard-meta.json"
            meta_p.write_text(
                json.dumps(
                    {
                        "shard": 10,
                        "targets": ["Tengoku.Tauceti.Degree", "Tengoku.Tauceti.RiemannRoch"],
                        "build": ["Tengoku.Tauceti.Degree", "Tengoku.Tauceti.RiemannRoch"],
                        "target_libraries": ["tauceti"],
                        "build_libraries": ["tauceti"],
                    }
                ),
                encoding="utf-8",
            )
            mf_p = root / "in-tree-mf.jsonl"
            mf_p.write_text(
                json.dumps(
                    {
                        "name": "rr_thm",
                        "statement": "theorem rr_thm : placeDegree + ncHelper = 16",
                        "module": "Tengoku.Tauceti.RiemannRoch",
                        "library": "tauceti",
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            tb_p = root / "tb.json"
            tb_p.write_text(
                json.dumps(
                    {
                        "status": {
                            "Tengoku.Tauceti.Degree": {"state": "errors"},
                            "Tengoku.Tauceti.RiemannRoch": {"state": "clean"},
                        }
                    }
                ),
                encoding="utf-8",
            )
            passed_p = root / "passed.json"
            passed_p.write_text(json.dumps({"Tengoku.Tauceti.RiemannRoch": ["rr_thm"]}), encoding="utf-8")
            g2_p = root / "gate2.log"
            g2_p.write_text(
                "GATE2B_PASS old=rr_thm new=rr_thm via=equal\n"
                "GATE2B_FAIL old=broken_deg new=broken_deg reason=uses_sorry\n",
                encoding="utf-8",
            )
            gk_p = root / "gk.json"
            gk_p.write_text("[]\n", encoding="utf-8")
            keep_p = root / "keep.log"
            keep_p.write_text('BUNDLE_KEEP [["Tengoku.Tauceti.RiemannRoch", "rr_thm"]] BUNDLE_END\n', encoding="utf-8")
            drops_p = root / "drops.txt"
            drops_p.write_text("", encoding="utf-8")
            err_p = root / "build-final.log"
            err_p.write_text(
                "error: Tengoku/Tauceti/Degree.lean:5:0: failed to compile definition, consider marking it as 'noncomputable'\n"
                "error: Tengoku/Tauceti/Degree.lean:7:29: unsolved goals\n",
                encoding="utf-8",
            )
            pack_out = root / "pack-out"
            rc_pk = itb.main(
                [
                    "pack-shard",
                    "--main-tree",
                    str(m_tree),
                    "--evo-tree",
                    str(e_tree),
                    "--shard-meta",
                    str(meta_p),
                    "--in-tree-manifest",
                    str(mf_p),
                    "--tb-report",
                    str(tb_p),
                    "--passed",
                    str(passed_p),
                    "--gate2-log",
                    str(g2_p),
                    "--gate2-killed",
                    str(gk_p),
                    "--keep-log",
                    str(keep_p),
                    "--keep-drops",
                    str(drops_p),
                    "--errors-log",
                    str(err_p),
                    "--toolchain",
                    "leanprover/lean4:v4.38.0-rc2",
                    "--out",
                    str(pack_out),
                ]
            )
            self.assertEqual(rc_pk, 0)
            surv_mods = (pack_out / "surviving-modules.txt").read_text(encoding="utf-8").splitlines()
            self.assertEqual(surv_mods, ["Tengoku.Tauceti.Degree", "Tengoku.Tauceti.RiemannRoch"])
            pruned_deg = (e_tree / "Tengoku/Tauceti/Degree.lean").read_text(encoding="utf-8")
            self.assertIn("def placeDegree : Nat := 7", pruned_deg)
            self.assertIn("noncomputable def ncHelper : Nat := 9", pruned_deg)
            self.assertNotIn("broken_deg", pruned_deg)

    def test_wave4_clean_taint_pruning_section_scoping_and_homonym_dot(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)

            # 1. Section-enclosed global notation re-opens after `end <section>`, and mid-file `open scoped`
            #    does not block `_insert_open_scoped_after_imports` at top of importer!
            clausen_src = (
                "module\n"
                "public import Tengoku\n"
                "section Field\n"
                "def genHyp (x : Nat) : Nat := x\n"
                'notation "₃F₂" => genHyp\n'
                "end Field\n"
                "theorem clausen_thm : ₃F₂ 3 = 3 := rfl\n"
            )
            scoped_clausen, scopes = itb._scope_module_notations_via_subns(clausen_src, "LeanPool")
            self.assertEqual(scopes, ["TengokuScope_LeanPool"])
            end_field_idx = scoped_clausen.index("end Field\n")
            after_end_field = scoped_clausen[end_field_idx + len("end Field\n") :]
            self.assertTrue(after_end_field.startswith("open scoped TengokuScope_LeanPool\n"), scoped_clausen)

            importer_with_midfile_scope = (
                "module\n"
                "public import Tengoku.LeanPool.Def61\n"
                "public import Tengoku\n"
                "namespace Domain.Neighborhood\n"
                "def earlyUse : Nat := 1\n"
                "namespace TengokuScope_LeanPool\n"
                'scoped notation "⊕⊕" => Nat.add\n'
                "end TengokuScope_LeanPool\n"
                "open scoped Domain.Neighborhood.TengokuScope_LeanPool\n"
                "end Domain.Neighborhood\n"
            )
            with_top_scope = itb._insert_open_scoped_after_imports(
                importer_with_midfile_scope, ["Domain.Neighborhood.TengokuScope_LeanPool"]
            )
            header_slice = "\n".join(with_top_scope.splitlines()[:6])
            self.assertIn("open scoped Domain.Neighborhood.TengokuScope_LeanPool", header_slice)

            # 2. `cmd_repair_glue` redirects receiver dot-notation (`G.IsBridge e`) on declaration signatures
            #    and emits projection aliases (`alias _root_.Tengoku.<Ns>.Graph.IsBridge.not_lies := IsBridge.not_lies`).
            e_hom = root / "evo-hom"
            cyc = e_hom / "Tengoku" / "LeanPool" / "Cycle.lean"
            cyc.parent.mkdir(parents=True)
            cyc.write_text(
                "import Tengoku\n"
                "namespace Graph\n"
                "def IsBridge (G : Nat) (e : Nat) : Prop := G = e\n"
                "theorem IsBridge.not_lies (h : G.IsBridge e) : G = e := h\n"
                "theorem use_proj (h : G.IsBridge e) : G = e :=\n"
                "  h.not_lies\n"
                "end Graph\n",
                encoding="utf-8",
            )
            err_hom = root / "hom.log"
            err_hom.write_text(
                "error: Tengoku/LeanPool/Cycle.lean:3:4: `Graph.IsBridge` has already been declared\n",
                encoding="utf-8",
            )
            self.assertEqual(itb.main(["repair-glue", "--evo-tree", str(e_hom), "--log", str(err_hom)]), 0)
            repaired_cyc = cyc.read_text(encoding="utf-8")
            self.assertIn("def _root_.Tengoku.LeanPool.Graph.IsBridge", repaired_cyc)
            self.assertIn("theorem IsBridge.not_lies (h : (_root_.Tengoku.LeanPool.Graph.IsBridge G) e)", repaired_cyc)
            self.assertIn(
                "alias _root_.Tengoku.LeanPool.Graph.IsBridge.not_lies := IsBridge.not_lies -- tengoku-homonym-alias",
                repaired_cyc,
            )

            # 3. `cmd_pack_shard` prunes a `state == "clean"` module when 1 theorem in it uses an upstream `sorry`
            #    lemma (`sorry_names` / `keep_tainted`), preserving its 2 clean theorems AND downstream `"clean"` importer!
            m_tree = root / "m-tree"
            e_tree = root / "e-tree"
            for tr in (m_tree, e_tree):
                (tr / "schemas").mkdir(parents=True)
            for fn in ("allowed-options.json", "command-keywords.json"):
                shutil.copyfile(itb.LINT_DIR / fn, e_tree / "schemas" / fn)

            liou_p = e_tree / "Tengoku" / "LeanPool" / "Liouville.lean"
            div_p = e_tree / "Tengoku" / "LeanPool" / "DivisionValues.lean"
            cm_p = e_tree / "Tengoku" / "LeanPool" / "ComplexMult.lean"
            liou_p.parent.mkdir(parents=True, exist_ok=True)
            liou_p.write_text(
                "import Tengoku\n"
                "theorem liou_good : True := trivial\n"
                "theorem liou_bad : True := by exact sorry\n",
                encoding="utf-8",
            )
            div_p.write_text(
                "import Tengoku\n"
                "import Tengoku.LeanPool.Liouville\n"
                "theorem div_good1 : True := liou_good\n"
                "theorem div_good2 : True := trivial\n"
                "theorem div_tainted : True := liou_bad\n",
                encoding="utf-8",
            )
            cm_p.write_text(
                "import Tengoku\n"
                "import Tengoku.LeanPool.DivisionValues\n"
                "theorem cm_good : True := div_good1\n",
                encoding="utf-8",
            )
            olean_dir = e_tree / ".lake" / "build" / "lib" / "lean" / "Tengoku" / "LeanPool"
            olean_dir.mkdir(parents=True, exist_ok=True)
            for stem, ranges in (
                ("Liouville", [["liou_good", 2, 2], ["liou_bad", 3, 3]]),
                ("DivisionValues", [["div_good1", 3, 3], ["div_good2", 4, 4], ["div_tainted", 5, 5]]),
                ("ComplexMult", [["cm_good", 3, 3]]),
            ):
                (olean_dir / f"{stem}.olean").write_bytes(b"olean")
                (olean_dir / f"{stem}.olean.ranges.json").write_text(json.dumps(ranges), encoding="utf-8")

            meta_p = root / "meta.json"
            mods = [
                "Tengoku.LeanPool.Liouville",
                "Tengoku.LeanPool.DivisionValues",
                "Tengoku.LeanPool.ComplexMult",
            ]
            meta_p.write_text(
                json.dumps({"shard": 5, "targets": mods, "build": mods, "target_libraries": ["lean-pool"]}),
                encoding="utf-8",
            )
            mf_p = root / "in-mf.jsonl"
            mf_p.write_text(
                "\n".join(
                    json.dumps({"name": n, "statement": f"theorem {n} : True", "module": m, "library": "lean-pool"})
                    for m, n in (
                        ("Tengoku.LeanPool.Liouville", "liou_good"),
                        ("Tengoku.LeanPool.Liouville", "liou_bad"),
                        ("Tengoku.LeanPool.DivisionValues", "div_good1"),
                        ("Tengoku.LeanPool.DivisionValues", "div_good2"),
                        ("Tengoku.LeanPool.DivisionValues", "div_tainted"),
                        ("Tengoku.LeanPool.ComplexMult", "cm_good"),
                    )
                )
                + "\n",
                encoding="utf-8",
            )
            tb_p = root / "tb.json"
            tb_p.write_text(
                json.dumps(
                    {
                        "status": {
                            "Tengoku.LeanPool.Liouville": {"state": "errors"},
                            "Tengoku.LeanPool.DivisionValues": {"state": "clean"},
                            "Tengoku.LeanPool.ComplexMult": {"state": "clean"},
                        }
                    }
                ),
                encoding="utf-8",
            )
            passed_p = root / "passed.json"
            passed_p.write_text(
                json.dumps(
                    {
                        "Tengoku.LeanPool.Liouville": ["liou_good"],
                        "Tengoku.LeanPool.DivisionValues": ["div_good1", "div_good2"],
                        "Tengoku.LeanPool.ComplexMult": ["cm_good"],
                    }
                ),
                encoding="utf-8",
            )
            g2_p = root / "gate2.log"
            g2_p.write_text(
                "GATE2B_PASS old=liou_good new=liou_good via=equal\n"
                "GATE2B_FAIL old=liou_bad new=liou_bad reason=uses_sorry\n"
                "GATE2B_PASS old=div_good1 new=div_good1 via=equal\n"
                "GATE2B_PASS old=div_good2 new=div_good2 via=equal\n"
                "GATE2B_FAIL old=div_tainted new=div_tainted reason=uses_sorry\n"
                "GATE2B_PASS old=cm_good new=cm_good via=equal\n",
                encoding="utf-8",
            )
            gk_p = root / "gk.json"
            gk_p.write_text("[]\n", encoding="utf-8")
            keep_p = root / "keep.log"
            keep_p.write_text(
                'BUNDLE_KEEP [["Tengoku.LeanPool.Liouville", "liou_good"], ["Tengoku.LeanPool.DivisionValues", "div_good1"], ["Tengoku.LeanPool.DivisionValues", "div_good2"], ["Tengoku.LeanPool.ComplexMult", "cm_good"]] BUNDLE_END\n'
                'BUNDLE_GRAPH {"nodes": [["Tengoku.LeanPool.Liouville", "liou_bad"], ["Tengoku.LeanPool.DivisionValues", "div_tainted"]], "edges": [[1, [0]]], "tainted": [0, 1]} BUNDLE_END\n',
                encoding="utf-8",
            )
            drops_p = root / "drops.txt"
            drops_p.write_text("", encoding="utf-8")
            err_p = root / "err.log"
            err_p.write_text("error: Tengoku/LeanPool/Liouville.lean:3:29: unsolved goals\n", encoding="utf-8")
            pack_out = root / "pack-out"
            self.assertEqual(
                itb.main(
                    [
                        "pack-shard",
                        "--main-tree",
                        str(m_tree),
                        "--evo-tree",
                        str(e_tree),
                        "--shard-meta",
                        str(meta_p),
                        "--in-tree-manifest",
                        str(mf_p),
                        "--tb-report",
                        str(tb_p),
                        "--passed",
                        str(passed_p),
                        "--gate2-log",
                        str(g2_p),
                        "--gate2-killed",
                        str(gk_p),
                        "--keep-log",
                        str(keep_p),
                        "--keep-drops",
                        str(drops_p),
                        "--errors-log",
                        str(err_p),
                        "--toolchain",
                        "leanprover/lean4:v4.38.0-rc2",
                        "--out",
                        str(pack_out),
                    ]
                ),
                0,
            )
            rep = json.loads((pack_out / "shard-report.json").read_text(encoding="utf-8"))
            self.assertEqual(rep["surviving_modules"], 3, rep)
            self.assertEqual(rep["preserved_theorems"], 4, rep)
            self.assertNotIn("div_tainted", div_p.read_text(encoding="utf-8"))
            self.assertIn("div_good1", div_p.read_text(encoding="utf-8"))
            self.assertIn("div_good2", div_p.read_text(encoding="utf-8"))

            # 4. `engine.fix_v438_api_migrations` upgrades 3-type `ContinuousLinearMap.smulRightL 𝕜 E F c`
            #    (both single-line and multi-line) to 5-type `ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 E F c`!
            import engine

            nse_dir = root / "nse"
            nse_dir.mkdir(parents=True, exist_ok=True)
            torus_p = nse_dir / "TorusInverse.lean"
            torus_p.write_text(
                "def liftX := ContinuousLinearMap.smulRightL ℝ Plane ℂ dx\n"
                "def paramLift :=\n"
                "  ContinuousLinearMap.smulRightL ℝ (Point P) ℂ\n"
                "    ((parameterCoord i).comp fst)\n",
                encoding="utf-8",
            )
            nse_log = (
                "error: TorusInverse.lean:1:54: Application type mismatch: The argument\n"
                "  dx\n"
                "has type\n"
                "  Plane →L[ℝ] ℝ\n"
                "but is expected to have type\n"
                "  Type u_1\n"
                "error: TorusInverse.lean:4:4: Application type mismatch: The argument\n"
                "  (parameterCoord i).comp fst\n"
                "has type\n"
                "  Point P →L[ℝ] ℝ\n"
                "but is expected to have type\n"
                "  Type u_2\n"
            )
            n_fix, f_fix = engine.fix_v438_api_migrations(nse_dir, nse_log)
            self.assertEqual((n_fix, f_fix), (2, 1))
            fixed_torus = torus_p.read_text(encoding="utf-8")
            self.assertIn("ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ dx", fixed_torus)
            self.assertIn("ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Point P) ℂ", fixed_torus)


if __name__ == "__main__":
    unittest.main()
