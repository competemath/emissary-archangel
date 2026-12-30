from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

EVO_DIR = Path(__file__).resolve().parents[1]
if str(EVO_DIR) not in sys.path:
    sys.path.insert(0, str(EVO_DIR))

import raze_open  # noqa: E402


class TestRazeOpen(unittest.TestCase):
    def _make_tree(self, root: Path) -> None:
        (root / "Tengoku").mkdir(parents=True)
        (root / "Tengoku" / "All.lean").write_text(
            "-- header\n"
            "import Tengoku.AlphaLib\n"
            "import Tengoku.BetaLib\n"
            "import Tengoku\n"
            "import Tengoku.GammaLib\n",
            encoding="utf-8",
        )
        for lib, ns, imp in (
            ("alpha-lib", "AlphaLib", "import Tengoku\n"),
            ("beta-lib", "BetaLib", "import Tengoku.AlphaLib.Basic\n"),
            ("gamma-lib", "GammaLib", "import Tengoku\n"),
        ):
            (root / "Tengoku" / f"{ns}.lean").write_text(f"import Tengoku.{ns}.Basic\n", encoding="utf-8")
            (root / "Tengoku" / ns).mkdir(parents=True)
            (root / "Tengoku" / ns / "Basic.lean").write_text(f"{imp}theorem t : True := trivial\n", encoding="utf-8")
            (root / "data" / "intake" / lib).mkdir(parents=True)
            (root / "data" / "intake" / lib / "manifest.jsonl").write_text(
                json.dumps({"name": f"{ns}.t", "module": f"Tengoku.{ns}.Basic", "library": lib}) + "\n",
                encoding="utf-8",
            )
            (root / "data" / "intake" / lib / "report.json").write_text('{"theorems":1}\n', encoding="utf-8")

    def test_refuses_main_and_non_evolution_branches(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._make_tree(root)
            for bad in ("main", "refs/heads/main", "feature/foo", "evolution/bad", ""):
                with self.assertRaises(ValueError):
                    raze_open.plan_wave(root, bad)

    def test_blocks_imported_library_and_applies_whole_raze_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self._make_tree(root)
            plan = raze_open.plan_wave(root, "evolution", id_prefix="evo-v4.38.0-rc2")
            self.assertEqual(plan["blocked_by_importers"], {"alpha-lib": ["beta-lib"]})
            cand_libs = [c["library"] for c in plan["candidates"]]
            self.assertEqual(cand_libs, ["beta-lib", "gamma-lib"])

            beta_item = plan["candidates"][0]
            raze_open.apply_whole_raze_files(root, beta_item)
            all_txt = (root / "Tengoku" / "All.lean").read_text(encoding="utf-8")
            self.assertNotIn("import Tengoku.BetaLib", all_txt)
            self.assertIn("import Tengoku.AlphaLib", all_txt)
            self.assertIn("import Tengoku.GammaLib", all_txt)
            marker = json.loads((root / beta_item["marker_path"]).read_text(encoding="utf-8"))
            self.assertEqual(marker["library"], "beta-lib")
            self.assertTrue(marker["all"])


if __name__ == "__main__":
    unittest.main()
