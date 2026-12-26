#!/usr/bin/env python3
"""Unified self-healing Evolution Controller for Tengoku Lean toolchain upgrades.

Replaces manual one-off upgrade audits with a deterministic state machine driving a protected
`evolution/<bump_id>` branch in `competemath/tengoku` from preflight parity proof through full
intake library migration, zero-trust Colab residual rescue, and 99.99%-enforced graduation to `main`.

Subcommands:
  - `plan`: classify every intake library in `tengoku` `main` (self-bump vs upstream-update,
    single-runner vs sharded, stepped minor hops) and emit `evolution-plan.json`.
  - `residuals`: compute exact integer basis-point preservation (`preserved * 10000 >= eligible * floor_bps`)
    between `main` and `evolution/<bump_id>` and emit prioritized `residuals.json` for Colab workers.
  - `seed-manifest`: generate exact `data/evolution/<bump_id>/seed.json` with recomputed
    `baseline_intake_counts` and embedded `feature_parity_proof`.
  - `graduation-manifest`: verify preservation >= floor (or explicit override) and generate exact
    `data/evolution/<bump_id>/graduation.json` bound to `tengoku_tree_sha` and `data_intake_tree_sha`.
  - `advance`: inspect current evolution state JSON and decide the exact next state-machine action.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import parity_proof  # noqa: E402

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
EVO_BRANCH_RE = re.compile(r"^evolution/(v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
BLOB_COMMIT_RE = re.compile(r"/blob/([0-9a-f]{40})/")

DEFAULT_PRESERVATION_FLOOR_BPS = 9999
SHARDED_THRESHOLD_THEOREMS = 250
SHARDED_THRESHOLD_MODULES = 25
MAX_ACTIVE_ORG_JOBS = 12


def _git(repo_dir: Path, *args: str, check: bool = True) -> str:
    r = subprocess.run(["git", "-C", str(repo_dir), *args], capture_output=True, text=True, check=False)
    if check and r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args[:4])} failed: {r.stderr.strip()[:250]}")
    return r.stdout


def _git_blob(repo_dir: Path, rev: str, path: str) -> bytes | None:
    r = subprocess.run(["git", "-C", str(repo_dir), "cat-file", "-e", f"{rev}:{path}"], capture_output=True, check=False)
    if r.returncode != 0:
        return None
    out = subprocess.run(["git", "-C", str(repo_dir), "show", f"{rev}:{path}"], capture_output=True, check=True)
    return out.stdout


def read_intake_manifests_from_git(repo_dir: Path, rev: str) -> dict[str, dict[str, Any]]:
    """Read every `data/intake/<lib>/manifest.jsonl` at `rev` -> `{lib: {names, modules_by_name, commits, toolchains}}`."""
    listing = _git(repo_dir, "ls-tree", "-r", "--name-only", rev, "data/intake", check=False)
    out: dict[str, dict[str, Any]] = {}
    for raw_path in listing.splitlines():
        m = re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", raw_path.strip())
        if not m:
            continue
        lib = m.group(1)
        data = _git_blob(repo_dir, rev, raw_path.strip()) or b""
        names: set[str] = set()
        name_to_path: dict[str, str] = {}
        commits: set[str] = set()
        toolchains: set[str] = set()
        for line in data.decode("utf-8", errors="replace").splitlines():
            s = line.strip()
            if not s:
                continue
            rec = json.loads(s)
            nm = rec.get("name")
            if isinstance(nm, str) and nm:
                names.add(nm)
                sp = rec.get("source_path")
                if isinstance(sp, str) and sp:
                    name_to_path[nm] = sp
            tc = rec.get("toolchain")
            if isinstance(tc, str) and tc:
                toolchains.add(tc)
            su = rec.get("source_url")
            if isinstance(su, str):
                cm = BLOB_COMMIT_RE.search(su)
                if cm:
                    commits.add(cm.group(1))
        out[lib] = {
            "names": names,
            "name_to_path": name_to_path,
            "commits": commits,
            "toolchains": toolchains,
        }
    return out


def compute_preservation_and_residuals(
    base_manifests: dict[str, dict[str, Any]],
    evo_manifests: dict[str, dict[str, Any]],
    upstream_excluded: set[str] | None = None,
    floor_bps: int = DEFAULT_PRESERVATION_FLOOR_BPS,
) -> dict[str, Any]:
    """Compute exact integer basis-point preservation and prioritized residuals matching `evolution_check.py`."""
    excluded = set(upstream_excluded or ())
    eligible = 0
    preserved = 0
    residuals: list[dict[str, Any]] = []

    for lib in sorted(base_manifests):
        if lib in excluded:
            continue
        base_names: set[str] = set(base_manifests[lib]["names"])
        evo_names: set[str] = set(evo_manifests.get(lib, {}).get("names", set()))
        eligible += len(base_names)
        kept = base_names & evo_names
        preserved += len(kept)
        missing = sorted(base_names - evo_names)
        if missing:
            name_to_path = base_manifests[lib].get("name_to_path") or {}
            failed_paths = sorted({name_to_path[n] for n in missing if n in name_to_path})
            failed_modules = [
                p[:-5].replace("/", ".") for p in failed_paths if p.endswith(".lean")
            ]
            residuals.append(
                {
                    "source": lib,
                    "baseline_theorems": len(base_names),
                    "preserved_theorems": len(kept),
                    "missing_count": len(missing),
                    "failed_files": failed_paths,
                    "failed_modules": failed_modules,
                    "sample_missing_theorems": missing[:25],
                }
            )

    residuals.sort(key=lambda r: (-r["missing_count"], r["source"]))
    missing_total = eligible - preserved
    meets_floor = eligible == 0 or (preserved * 10000 >= eligible * floor_bps)
    exact_bps = (preserved * 10000 // eligible) if eligible else 10000
    return {
        "schema": 1,
        "eligible_theorems": eligible,
        "preserved_theorems": preserved,
        "missing_theorems": missing_total,
        "excluded_upstream_libraries": sorted(excluded),
        "floor_bps": floor_bps,
        "actual_bps_floor": exact_bps,
        "meets_floor": meets_floor,
        "residuals": residuals,
    }


def _parse_minor(tc: str) -> int | None:
    m = re.search(r"v4\.(\d+)", tc or "")
    return int(m.group(1)) if m else None


def _assert_bump_matches_toolchain(bump_id: str, target_toolchain: str) -> None:
    if not BUMP_ID_RE.fullmatch(bump_id):
        raise ValueError(f"invalid bump_id: {bump_id!r}")
    if not TOOLCHAIN_RE.fullmatch(target_toolchain):
        raise ValueError(f"invalid target_toolchain: {target_toolchain!r}")
    expected_tc = f"leanprover/lean4:{bump_id}"
    if target_toolchain != expected_tc:
        raise ValueError(f"bump_id {bump_id!r} mismatches target_toolchain {target_toolchain!r} (expected {expected_tc!r})")


def build_evolution_plan(
    bump_id: str,
    base_toolchain: str,
    target_toolchain: str,
    base_manifests: dict[str, dict[str, Any]],
    emissary_sources: dict[str, Any],
    upstream_updated_libs: list[str] | None = None,
    step_minors: int = 2,
    allow_colab_patches: bool = True,
) -> dict[str, Any]:
    """Classify every intake library into the optimal automated Heavy Cannon route."""
    _assert_bump_matches_toolchain(bump_id, target_toolchain)

    up_set = set(upstream_updated_libs or ())
    base_minor = _parse_minor(base_toolchain) or 34
    target_minor = _parse_minor(target_toolchain) or base_minor
    hops = max(1, (max(0, target_minor - base_minor) + step_minors - 1) // max(1, step_minors))

    items: list[dict[str, Any]] = []
    for lib in sorted(base_manifests):
        names = base_manifests[lib]["names"]
        paths = set((base_manifests[lib].get("name_to_path") or {}).values())
        src_meta = emissary_sources.get(lib) if isinstance(emissary_sources.get(lib), dict) else {}
        src_tc = str(src_meta.get("toolchain") or "")
        src_minor = _parse_minor(src_tc)

        if lib in up_set or (src_minor is not None and src_minor > base_minor):
            strategy = "upstream_bump"
        else:
            strategy = "self_bump_from_main"

        is_heavy = len(names) >= SHARDED_THRESHOLD_THEOREMS or len(paths) >= SHARDED_THRESHOLD_MODULES
        workflow = "bump-sharded.yml" if is_heavy else "bump-library.yml"
        items.append(
            {
                "source": lib,
                "baseline_theorems": len(names),
                "baseline_modules": len(paths),
                "strategy": strategy,
                "workflow": workflow,
                "step_minors": step_minors,
                "planned_hops": hops,
                "frugal_fallback": "auto",
                "per_module_export": "on",
                "allow_colab_patches": allow_colab_patches,
                "registered_in_emissary": bool(src_meta),
            }
        )

    # Order smallest libraries first to warm evolution/* cache and validate end-to-end early, then heavy libraries.
    items.sort(key=lambda x: (x["workflow"] == "bump-sharded.yml", x["baseline_theorems"], x["source"]))
    return {
        "schema": 1,
        "bump_id": bump_id,
        "evolution_branch": f"evolution/{bump_id}",
        "base_toolchain": base_toolchain,
        "target_toolchain": target_toolchain,
        "step_minors": step_minors,
        "total_libraries": len(items),
        "total_baseline_theorems": sum(x["baseline_theorems"] for x in items),
        "libraries": items,
    }


def make_seed_manifest(
    bump_id: str,
    base_commit: str,
    base_toolchain: str,
    target_toolchain: str,
    base_manifests: dict[str, dict[str, Any]],
    parity_doc: dict[str, Any],
    parity_artifact_sha256: str | None = None,
) -> dict[str, Any]:
    """Create `data/evolution/<bump_id>/seed.json` matching `tengoku/scripts/ci/evolution_check.py`."""
    _assert_bump_matches_toolchain(bump_id, target_toolchain)
    if not SHA_RE.fullmatch(base_commit):
        raise ValueError(f"invalid base_commit: {base_commit!r}")
    errs = parity_proof.verify_proof_document(
        parity_doc, expected_toolchain=target_toolchain, expected_tengoku_commit=base_commit
    )
    if errs:
        raise ValueError("cannot create seed manifest with invalid parity proof: " + "; ".join(errs))
    raw_sha = parity_artifact_sha256 or parity_doc["sha256"]
    if not SHA256_RE.fullmatch(raw_sha):
        raise ValueError(f"invalid parity_artifact_sha256: {raw_sha!r}")
    return {
        "schema": 1,
        "bump_id": bump_id,
        "base_commit": base_commit,
        "base_toolchain": base_toolchain,
        "target_toolchain": target_toolchain,
        "target_mathlib": bump_id,
        "baseline_intake_counts": {lib: len(v["names"]) for lib, v in sorted(base_manifests.items())},
        "feature_parity_proof": {
            "repo": parity_doc["repo"],
            "run_id": parity_doc["run_id"],
            "head_sha": parity_doc["emissary_commit"],
            "tengoku_commit": parity_doc["tengoku_commit"],
            "tengoku_tools_sha256": parity_doc["tengoku_tools_sha256"],
            "sha256": raw_sha,
            "toolchain": parity_doc["toolchain"],
            "tools_verified": list(parity_doc["tools_verified"]),
        },
    }


def make_graduation_manifest(
    bump_id: str,
    target_toolchain: str,
    tengoku_tree_sha: str,
    data_intake_tree_sha: str,
    parity_doc: dict[str, Any],
    independent_check: dict[str, Any],
    preservation_report: dict[str, Any],
    allow_override: bool = False,
    parity_artifact_sha256: str | None = None,
) -> dict[str, Any]:
    """Create `data/evolution/<bump_id>/graduation.json` matching `tengoku/scripts/ci/evolution_check.py`."""
    _assert_bump_matches_toolchain(bump_id, target_toolchain)
    ic_commit = str(independent_check.get("commit") or "")
    errs = parity_proof.verify_proof_document(
        parity_doc, expected_toolchain=target_toolchain, expected_tengoku_commit=ic_commit or None
    )
    if errs:
        raise ValueError("cannot graduate with invalid parity proof: " + "; ".join(errs))
    if not SHA_RE.fullmatch(tengoku_tree_sha) or not SHA_RE.fullmatch(data_intake_tree_sha):
        raise ValueError("tengoku_tree_sha and data_intake_tree_sha must be 40-char git tree SHAs")
    if not preservation_report.get("meets_floor") and not allow_override:
        raise ValueError(
            f"refusing to generate graduation manifest: preserved {preservation_report['preserved_theorems']}/"
            f"{preservation_report['eligible_theorems']} < floor {preservation_report['floor_bps']} bps "
            "(explicit mikaelbashir14096545 override required)"
        )
    if (
        independent_check.get("verdict") != "PASS"
        or independent_check.get("sorry_axioms") != 0
        or independent_check.get("non_standard_axioms") != 0
        or independent_check.get("all_theorems") is not True
        or not isinstance(independent_check.get("run_id"), int)
        or isinstance(independent_check.get("run_id"), bool)
        or independent_check["run_id"] <= 0
        or not SHA_RE.fullmatch(ic_commit)
        or not SHA256_RE.fullmatch(str(independent_check.get("report_sha256") or ""))
    ):
        raise ValueError("refusing to generate graduation manifest without verified zero-sorry PASS independent_check (run_id + commit + report_sha256)")
    raw_sha = parity_artifact_sha256 or parity_doc["sha256"]
    if not SHA256_RE.fullmatch(raw_sha):
        raise ValueError(f"invalid parity_artifact_sha256: {raw_sha!r}")

    return {
        "schema": 1,
        "bump_id": bump_id,
        "evolution_branch": f"evolution/{bump_id}",
        "target_toolchain": target_toolchain,
        "tengoku_tree_sha": tengoku_tree_sha,
        "data_intake_tree_sha": data_intake_tree_sha,
        "feature_parity_proof": {
            "repo": parity_doc["repo"],
            "run_id": parity_doc["run_id"],
            "head_sha": parity_doc["emissary_commit"],
            "tengoku_commit": parity_doc["tengoku_commit"],
            "tengoku_tools_sha256": parity_doc["tengoku_tools_sha256"],
            "sha256": raw_sha,
            "toolchain": parity_doc["toolchain"],
            "tools_verified": list(parity_doc["tools_verified"]),
        },
        "independent_check": independent_check,
        "preservation_summary": {
            "eligible_theorems": preservation_report["eligible_theorems"],
            "preserved_theorems": preservation_report["preserved_theorems"],
            "missing_theorems": preservation_report["missing_theorems"],
            "actual_bps_floor": preservation_report["actual_bps_floor"],
            "floor_bps": preservation_report["floor_bps"],
        },
    }


def decide_next_action(state: dict[str, Any]) -> dict[str, Any]:
    """Pure, deterministic state machine returning the exact next evolution step."""
    bump_id = str(state.get("bump_id") or "")
    target_tc = str(state.get("target_toolchain") or "")
    main_tc = str(state.get("main_toolchain") or "")
    if main_tc == target_tc and target_tc:
        return {"action": "COMPLETE", "reason": f"main is already on {target_tc}", "dispatch": []}

    if not state.get("parity_proof_valid"):
        return {
            "action": "DISPATCH_PREFLIGHT",
            "reason": f"no valid 10-tool feature parity proof for {target_tc}",
            "dispatch": [{"workflow": "evolution-preflight.yml", "bump_id": bump_id, "toolchain": target_tc}],
        }

    if not state.get("evolution_branch_seeded"):
        if state.get("seed_pr_open"):
            return {
                "action": "WAIT_SEED_APPROVAL",
                "reason": "evolution-seed PR is open and awaiting CODEOWNER (@mikaelbashir14096545) approval",
                "dispatch": [],
            }
        return {
            "action": "OPEN_SEED_PR",
            "reason": f"parity proof verified; ready to seed evolution/{bump_id}",
            "dispatch": [],
        }

    active_jobs = int(state.get("active_runner_jobs") or 0)
    if active_jobs >= MAX_ACTIVE_ORG_JOBS:
        return {
            "action": "WAIT_RUNNER_HEADROOM",
            "reason": f"org runner headroom full ({active_jobs} >= {MAX_ACTIVE_ORG_JOBS})",
            "dispatch": [],
        }

    in_flight = set(state.get("in_flight_libraries") or [])
    attempted = set(state.get("attempted_libraries") or [])
    colab_patches = dict(state.get("available_colab_patches") or {})
    plan_libs: list[dict[str, Any]] = list(state.get("plan_libraries") or [])
    preservation = state.get("preservation") or {}
    residuals_by_lib = {r["source"]: r for r in (preservation.get("residuals") or [])}

    # First: any library with a freshly dropped validated Colab patch that hasn't been re-run yet
    re_dispatch: list[dict[str, Any]] = []
    for lib_spec in plan_libs:
        src = lib_spec["source"]
        if src in in_flight:
            continue
        if src not in residuals_by_lib:
            continue
        patch_sha = colab_patches.get(src)
        applied_sha = (state.get("applied_colab_patches") or {}).get(src)
        if patch_sha and patch_sha != applied_sha:
            re_dispatch.append({**lib_spec, "colab_patch_sha256": patch_sha, "mode": "colab-rescue"})
        elif src not in attempted:
            re_dispatch.append({**lib_spec, "mode": "initial-bump"})

    if re_dispatch:
        max_wave = max(1, int(state.get("max_concurrent_bumps") or 1))
        batch = re_dispatch[:max_wave]
        return {
            "action": "DISPATCH_BUMPS",
            "reason": f"dispatching {len(batch)} of {len(re_dispatch)} remaining library bump(s) onto evolution/{bump_id}",
            "dispatch": batch,
        }

    ready_to_open = sorted(set(state.get("ready_to_open_libraries") or []))
    if ready_to_open:
        return {
            "action": "OPEN_EVOLUTION_PRS",
            "reason": f"{len(ready_to_open)} completed bump bundle(s) ready to open against evolution/{bump_id}",
            "dispatch": [
                {
                    "workflow": "intake-open.yml",
                    "base_branch": f"evolution/{bump_id}",
                    "keys": ready_to_open,
                }
            ],
        }

    if in_flight:
        return {
            "action": "WAIT_IN_FLIGHT",
            "reason": f"{len(in_flight)} library bump/intake PR(s) still active on evolution/{bump_id}",
            "dispatch": [],
        }

    if not preservation.get("meets_floor") and not state.get("has_override"):
        return {
            "action": "NEED_RESIDUAL_REPAIR",
            "reason": (
                f"preservation {preservation.get('preserved_theorems')}/{preservation.get('eligible_theorems')} "
                f"({preservation.get('actual_bps_floor')} bps) < floor {preservation.get('floor_bps')} bps; "
                "publish residuals.json for zero-trust Colab Pro rescue or await @mikaelbashir14096545 override"
            ),
            "dispatch": [],
            "residuals_count": len(residuals_by_lib),
        }

    if not state.get("independent_check_passed"):
        return {
            "action": "DISPATCH_INDEPENDENT_CHECK",
            "reason": f"preservation floor met; dispatching full Rust nanoda+bookkeeper independent-check on evolution/{bump_id}",
            "dispatch": [{"workflow": "independent-check.yml", "repo": "competemath/tengoku", "branch": f"evolution/{bump_id}"}],
        }

    if state.get("promote_pr_open"):
        return {
            "action": "WAIT_GRADUATION_MERGE",
            "reason": f"evolution-promote PR targeting main is open for {bump_id}",
            "dispatch": [],
        }

    return {
        "action": "OPEN_GRADUATION_PR",
        "reason": f"all gates passed on evolution/{bump_id}; ready to open evolution-promote PR into main",
        "dispatch": [],
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Unified Tengoku Evolution Controller")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_plan = sub.add_parser("plan", help="Classify all intake libraries for an automated toolchain bump")
    p_plan.add_argument("--bump-id", required=True)
    p_plan.add_argument("--target-toolchain", required=True)
    p_plan.add_argument("--tengoku-dir", required=True)
    p_plan.add_argument("--base-ref", default="origin/main")
    p_plan.add_argument("--emissary-sources", default="sources.json")
    p_plan.add_argument("--upstream-updated", default="", help="comma-separated keys updated upstream")
    p_plan.add_argument("--step-minors", type=int, default=2)
    p_plan.add_argument("--out", required=True)

    p_res = sub.add_parser("residuals", help="Compute exact integer preservation & prioritized residuals.json")
    p_res.add_argument("--bump-id", required=True)
    p_res.add_argument("--tengoku-dir", required=True)
    p_res.add_argument("--base-ref", default="origin/main")
    p_res.add_argument("--evo-ref", required=True)
    p_res.add_argument("--upstream-excluded", default="")
    p_res.add_argument("--floor-bps", type=int, default=DEFAULT_PRESERVATION_FLOOR_BPS)
    p_res.add_argument("--out", required=True)

    p_seed = sub.add_parser("seed-manifest", help="Generate data/evolution/<bump_id>/seed.json")
    p_seed.add_argument("--bump-id", required=True)
    p_seed.add_argument("--target-toolchain", required=True)
    p_seed.add_argument("--tengoku-dir", required=True)
    p_seed.add_argument("--base-ref", default="origin/main")
    p_seed.add_argument("--parity-proof", required=True)
    p_seed.add_argument("--out", required=True)

    p_grad = sub.add_parser("graduation-manifest", help="Generate data/evolution/<bump_id>/graduation.json")
    p_grad.add_argument("--bump-id", required=True)
    p_grad.add_argument("--target-toolchain", required=True)
    p_grad.add_argument("--tengoku-dir", required=True)
    p_grad.add_argument("--base-ref", default="origin/main")
    p_grad.add_argument("--evo-ref", required=True)
    p_grad.add_argument("--parity-proof", required=True)
    p_grad.add_argument("--independent-check", required=True)
    p_grad.add_argument("--upstream-excluded", default="")
    p_grad.add_argument("--floor-bps", type=int, default=DEFAULT_PRESERVATION_FLOOR_BPS)
    p_grad.add_argument("--allow-override", action="store_true")
    p_grad.add_argument("--out", required=True)

    p_adv = sub.add_parser("advance", help="Evaluate evolution state JSON and print next state-machine action")
    p_adv.add_argument("--state", required=True)
    p_adv.add_argument("--out", default="")

    args = ap.parse_args(argv)

    if args.cmd == "plan":
        tg = Path(args.tengoku_dir).resolve()
        base_tc = (_git_blob(tg, args.base_ref, "lean-toolchain") or b"").decode("utf-8").strip()
        base_manifests = read_intake_manifests_from_git(tg, args.base_ref)
        em_sources = json.loads(Path(args.emissary_sources).read_text(encoding="utf-8")).get("sources", {})
        up = [x.strip() for x in args.upstream_updated.split(",") if x.strip()]
        plan = build_evolution_plan(
            bump_id=args.bump_id,
            base_toolchain=base_tc,
            target_toolchain=args.target_toolchain,
            base_manifests=base_manifests,
            emissary_sources=em_sources,
            upstream_updated_libs=up,
            step_minors=args.step_minors,
        )
        Path(args.out).write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"bump_id": plan["bump_id"], "libraries": plan["total_libraries"], "theorems": plan["total_baseline_theorems"]}))
        return 0

    if args.cmd == "residuals":
        tg = Path(args.tengoku_dir).resolve()
        base_m = read_intake_manifests_from_git(tg, args.base_ref)
        evo_m = read_intake_manifests_from_git(tg, args.evo_ref)
        excl = {x.strip() for x in args.upstream_excluded.split(",") if x.strip()}
        rep = compute_preservation_and_residuals(base_m, evo_m, upstream_excluded=excl, floor_bps=args.floor_bps)
        rep["bump_id"] = args.bump_id
        Path(args.out).write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8")
        print(
            f"preservation {args.bump_id}: {rep['preserved_theorems']}/{rep['eligible_theorems']} "
            f"({rep['actual_bps_floor']} bps, floor {rep['floor_bps']} bps, meets_floor={rep['meets_floor']})"
        )
        return 0

    if args.cmd == "seed-manifest":
        tg = Path(args.tengoku_dir).resolve()
        base_commit = _git(tg, "rev-parse", args.base_ref).strip()
        base_tc = (_git_blob(tg, args.base_ref, "lean-toolchain") or b"").decode("utf-8").strip()
        base_m = read_intake_manifests_from_git(tg, args.base_ref)
        parity_raw = Path(args.parity_proof).read_bytes()
        parity_doc = json.loads(parity_raw.decode("utf-8"))
        seed = make_seed_manifest(
            args.bump_id,
            base_commit,
            base_tc,
            args.target_toolchain,
            base_m,
            parity_doc,
            parity_artifact_sha256=hashlib.sha256(parity_raw).hexdigest(),
        )
        Path(args.out).write_text(json.dumps(seed, indent=2) + "\n", encoding="utf-8")
        print(f"wrote seed manifest for {args.bump_id} ({len(seed['baseline_intake_counts'])} libraries)")
        return 0

    if args.cmd == "graduation-manifest":
        tg = Path(args.tengoku_dir).resolve()
        base_m = read_intake_manifests_from_git(tg, args.base_ref)
        evo_m = read_intake_manifests_from_git(tg, args.evo_ref)
        excl = {x.strip() for x in args.upstream_excluded.split(",") if x.strip()}
        pres = compute_preservation_and_residuals(base_m, evo_m, upstream_excluded=excl, floor_bps=args.floor_bps)
        tengoku_tree = _git(tg, "rev-parse", f"{args.evo_ref}:Tengoku").strip()
        intake_tree = _git(tg, "rev-parse", f"{args.evo_ref}:data/intake").strip()
        parity_raw = Path(args.parity_proof).read_bytes()
        parity_doc = json.loads(parity_raw.decode("utf-8"))
        ic_doc = json.loads(Path(args.independent_check).read_text(encoding="utf-8"))
        grad = make_graduation_manifest(
            bump_id=args.bump_id,
            target_toolchain=args.target_toolchain,
            tengoku_tree_sha=tengoku_tree,
            data_intake_tree_sha=intake_tree,
            parity_doc=parity_doc,
            independent_check=ic_doc,
            preservation_report=pres,
            allow_override=args.allow_override,
            parity_artifact_sha256=hashlib.sha256(parity_raw).hexdigest(),
        )
        Path(args.out).write_text(json.dumps(grad, indent=2) + "\n", encoding="utf-8")
        print(f"wrote graduation manifest for {args.bump_id} (preserved {pres['preserved_theorems']}/{pres['eligible_theorems']})")
        return 0

    state = json.loads(Path(args.state).read_text(encoding="utf-8"))
    decision = decide_next_action(state)
    if args.out:
        Path(args.out).write_text(json.dumps(decision, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(decision, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
