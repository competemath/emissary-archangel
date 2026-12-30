#!/usr/bin/env python3
"""Unified self-healing Evolution Controller for Tengoku Lean toolchain upgrades.

Replaces manual one-off upgrade audits with a deterministic state machine driving the permanent
protected `evolution` branch (or legacy `evolution/<bump_id>`) in `competemath/tengoku` from
pre-bump synchronization and preflight parity proof through full intake library migration,
zero-trust Colab residual rescue, and conflict-free 99.99%-enforced graduation to `main`.

Subcommands:
  - `plan`: classify every intake library in `tengoku` `main` (self-bump vs upstream-update,
    single-runner vs sharded, stepped minor hops) and emit `evolution-plan.json`.
  - `residuals`: compute exact integer basis-point preservation (`preserved * 10000 >= eligible * floor_bps`)
    between `main` and `evolution` and emit prioritized `residuals.json` for Colab workers.
  - `seed-manifest`: generate exact `data/evolution/<bump_id>/seed.json` with recomputed
    `baseline_intake_counts` and embedded `feature_parity_proof`.
  - `graduation-manifest`: verify preservation >= floor (or explicit override) and generate exact
    `data/evolution/<bump_id>/graduation.json` bound to `tengoku_tree_sha` and `data_intake_tree_sha`.
  - `prepare-sync-branch`: create `evolution-sync/<bump_id>` parented on `origin/evolution` with
    tree byte-identical to `origin/main^{tree}` (blobless git plumbing).
  - `prepare-promote-branch`: create conflict-free `evolution-promote/<bump_id>` parented on `origin/main`
    overlaying ONLY `origin/evolution`'s evolution-allowed paths plus `graduation.json` (blobless git plumbing).
  - `advance`: inspect current evolution state JSON and decide the exact next state-machine action.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import parity_proof  # noqa: E402

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
EVO_BRANCH_RE = re.compile(r"^(?:evolution|evolution/(v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?))$")
PROMOTE_OVERLAY_EXACT_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "Tengoku.lean",
    "SEED.md",
    "LICENSE-THIRD-PARTY.md",
    "NOTICE",
    "lakefile.lean",
)


def is_valid_evolution_branch(branch: str, bump_id: str) -> bool:
    return bool(BUMP_ID_RE.fullmatch(bump_id)) and branch in ("evolution", f"evolution/{bump_id}")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
BLOB_COMMIT_RE = re.compile(r"/blob/([0-9a-f]{40})/")
OVERRIDE_LINE_RE = re.compile(r"^[ \t]*evolution-override:[ \t]*(?P<id>\S+)[ \t]*$", re.MULTILINE | re.IGNORECASE)

OVERRIDE_APPROVER = "mikaelbashir14096545"
MIN_OVERRIDE_REASON_CHARS = 20
DEFAULT_PRESERVATION_FLOOR_BPS = 9999
SHARDED_THRESHOLD_THEOREMS = 250
SHARDED_THRESHOLD_MODULES = 25
MAX_ACTIVE_ORG_JOBS = 14
SHARDED_JOB_FOOTPRINT = 7


def _is_int(v: Any) -> bool:
    return isinstance(v, int) and not isinstance(v, bool)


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
    """Read every `data/intake/<lib>/manifest.jsonl` at `rev` -> `{lib: {names, name_to_path, commits, toolchains}}`.

    Fails closed (`RuntimeError`) if `rev` cannot be resolved or any manifest is unreadable/malformed.
    """
    _git(repo_dir, "rev-parse", "--verify", f"{rev}^{{commit}}", check=True)
    listing = _git(repo_dir, "ls-tree", "-r", "--name-only", rev, "--", "data/intake", check=True)
    out: dict[str, dict[str, Any]] = {}
    for raw_path in listing.splitlines():
        m = re.fullmatch(r"data/intake/([^/]+)/manifest\.jsonl", raw_path.strip())
        if not m:
            continue
        lib = m.group(1)
        data = _git_blob(repo_dir, rev, raw_path.strip())
        if data is None:
            raise RuntimeError(f"failed to read git blob {rev}:{raw_path.strip()}")
        names: set[str] = set()
        name_to_path: dict[str, str] = {}
        commits: set[str] = set()
        toolchains: set[str] = set()
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise RuntimeError(f"{raw_path.strip()} at {rev}: invalid UTF-8 ({exc})") from exc
        for lineno, line in enumerate(text.splitlines(), start=1):
            s = line.strip()
            if not s:
                continue
            try:
                rec = json.loads(s)
            except ValueError as exc:
                raise RuntimeError(f"{raw_path.strip()}:{lineno} at {rev}: malformed JSON ({exc})") from exc
            if not isinstance(rec, dict):
                raise RuntimeError(f"{raw_path.strip()}:{lineno} at {rev}: expected JSON object")
            nm = rec.get("name")
            if not isinstance(nm, str) or not nm:
                raise RuntimeError(f"{raw_path.strip()}:{lineno} at {rev}: missing valid theorem 'name'")
            names.add(nm)
            bnm = rec.get("base_name")
            bst = rec.get("base_statement")
            if isinstance(bst, str) and bst.strip():
                names.add(bnm if isinstance(bnm, str) and bnm.strip() else nm)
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


def _verify_upstream_exclusion(
    lib: str,
    base_manifests: dict[str, dict[str, Any]],
    evo_manifests: dict[str, dict[str, Any]],
    upstream_updates: dict[str, Any] | None = None,
) -> None:
    """Verify concrete per-library old/new upstream commit evidence before excluding `lib` from preservation."""
    if lib not in base_manifests:
        raise ValueError(f"refusing upstream exclusion for {lib!r}: library not present in base manifests")
    base_commits = {c for c in (base_manifests[lib].get("commits") or ()) if isinstance(c, str) and SHA_RE.fullmatch(c)}
    evo_entry = evo_manifests.get(lib) or {}
    evo_commits = {c for c in (evo_entry.get("commits") or ()) if isinstance(c, str) and SHA_RE.fullmatch(c)}
    evo_names = set(evo_entry.get("names") or ())
    if not evo_names:
        raise ValueError(f"refusing upstream exclusion for {lib!r}: evolution manifest has zero theorems")

    if upstream_updates is not None:
        if not isinstance(upstream_updates, dict) or not isinstance(upstream_updates.get("libraries"), dict):
            raise ValueError("upstream_updates must be a dict with a 'libraries' mapping")
        rec = upstream_updates["libraries"].get(lib)
        if not isinstance(rec, dict):
            raise ValueError(f"refusing upstream exclusion for {lib!r}: missing entry in upstream-updates.json")
        old_c = rec.get("old_commit")
        new_c = rec.get("new_commit")
        if not isinstance(old_c, str) or not SHA_RE.fullmatch(old_c) or not isinstance(new_c, str) or not SHA_RE.fullmatch(new_c):
            raise ValueError(f"refusing upstream exclusion for {lib!r}: invalid old_commit/new_commit SHA")
        if old_c == new_c:
            raise ValueError(f"refusing upstream exclusion for {lib!r}: old_commit equals new_commit ({old_c[:10]})")
        if not base_commits or old_c not in base_commits:
            raise ValueError(f"refusing upstream exclusion for {lib!r}: old_commit {old_c[:10]} not verified in base manifest")
        if not evo_commits or new_c not in evo_commits or new_c in base_commits:
            raise ValueError(f"refusing upstream exclusion for {lib!r}: new_commit {new_c[:10]} not verified as new commit in evolution manifest")
        return

    if not base_commits or not evo_commits or evo_commits <= base_commits:
        raise ValueError(
            f"refusing unverified upstream exclusion for {lib!r}: requires distinct old/new 40-char commit evidence "
            f"(base={sorted(base_commits)}, evo={sorted(evo_commits)})"
        )


def compute_preservation_and_residuals(
    base_manifests: dict[str, dict[str, Any]],
    evo_manifests: dict[str, dict[str, Any]],
    upstream_excluded: set[str] | None = None,
    floor_bps: int = DEFAULT_PRESERVATION_FLOOR_BPS,
    upstream_updates: dict[str, Any] | None = None,
    target_toolchain: str | None = None,
) -> dict[str, Any]:
    """Compute exact integer basis-point preservation and prioritized residuals matching `evolution_check.py`.

    Fails closed when:
      - `floor_bps` is outside 0..10000
      - any library in `upstream_excluded` lacks verifiable old/new upstream commit evidence
      - baseline `eligible == 0` (`meets_floor` is strictly False, `actual_bps_floor` is 0)
    """
    if not _is_int(floor_bps) or not (0 <= floor_bps <= 10000):
        raise ValueError(f"invalid floor_bps: {floor_bps!r}")
    if target_toolchain is not None and not TOOLCHAIN_RE.fullmatch(target_toolchain):
        raise ValueError(f"invalid target_toolchain: {target_toolchain!r}")

    excluded = set(upstream_excluded or ())
    if upstream_updates is not None and isinstance(upstream_updates.get("libraries"), dict):
        excluded |= set(upstream_updates["libraries"].keys())
    for lib in sorted(excluded):
        _verify_upstream_exclusion(lib, base_manifests, evo_manifests, upstream_updates=upstream_updates)

    eligible = 0
    preserved = 0
    residuals: list[dict[str, Any]] = []
    completed_libraries: list[str] = []
    present_on_target_libraries: list[str] = []

    for lib in sorted(base_manifests):
        evo_rec = evo_manifests.get(lib) or {}
        evo_tcs = set(evo_rec.get("toolchains") or ())
        tc_matches = target_toolchain is None or evo_tcs == {target_toolchain}
        if tc_matches and evo_rec.get("names"):
            present_on_target_libraries.append(lib)
        if lib in excluded:
            if tc_matches and evo_rec.get("names"):
                completed_libraries.append(lib)
            continue
        base_names: set[str] = set(base_manifests[lib]["names"])
        evo_names: set[str] = set(evo_rec.get("names") or ()) if tc_matches else set()
        eligible += len(base_names)
        kept = base_names & evo_names
        preserved += len(kept)
        missing = sorted(base_names - evo_names)
        if not missing and base_names and tc_matches:
            completed_libraries.append(lib)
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
    meets_floor = eligible > 0 and (preserved * 10000 >= eligible * floor_bps)
    exact_bps = (preserved * 10000 // eligible) if eligible > 0 else 0
    return {
        "schema": 1,
        "eligible_theorems": eligible,
        "preserved_theorems": preserved,
        "missing_theorems": missing_total,
        "excluded_upstream_libraries": sorted(excluded),
        "completed_libraries": completed_libraries,
        "present_on_target_libraries": present_on_target_libraries,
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
    evolution_branch: str | None = None,
) -> dict[str, Any]:
    """Classify every intake library into the optimal automated Heavy Cannon route."""
    _assert_bump_matches_toolchain(bump_id, target_toolchain)
    evo_branch = evolution_branch if evolution_branch is not None else "evolution"
    if not is_valid_evolution_branch(evo_branch, bump_id):
        raise ValueError(f"invalid evolution_branch {evo_branch!r} for {bump_id!r}")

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
        "evolution_branch": evo_branch,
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
        parity_doc,
        expected_toolchain=target_toolchain,
        expected_tengoku_commit=base_commit,
        expected_bump_id=bump_id,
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


def verify_override_authorization(
    bump_id: str,
    evo_head_sha: str,
    preservation_report: dict[str, Any],
    override_doc: Any,
    override_reviews: Any,
) -> list[str]:
    """Authenticate an explicit `@mikaelbashir14096545` override document + active APPROVED review on `evo_head_sha`."""
    errs: list[str] = []
    if not BUMP_ID_RE.fullmatch(bump_id):
        errs.append(f"invalid bump_id: {bump_id!r}")
    if not SHA_RE.fullmatch(evo_head_sha):
        errs.append(f"invalid evo_head_sha: {evo_head_sha!r}")
    if not isinstance(override_doc, dict):
        return errs + ["override_doc must be a JSON object"]
    if override_doc.get("schema") != 1:
        errs.append("override.json schema must be 1")
    if override_doc.get("bump_id") != bump_id:
        errs.append(f"override.json bump_id mismatch ({override_doc.get('bump_id')!r} != {bump_id!r})")
    if override_doc.get("approved_by") != OVERRIDE_APPROVER:
        errs.append(f"override.json approved_by must be {OVERRIDE_APPROVER!r}")
    app_floor = override_doc.get("approved_floor_bps")
    if not _is_int(app_floor) or not (0 <= app_floor <= 10000):
        errs.append("override.json approved_floor_bps must be integer 0..10000")
    max_missing = override_doc.get("max_missing_theorems")
    if not _is_int(max_missing) or max_missing < 0:
        errs.append("override.json max_missing_theorems must be integer >= 0")
    reason = override_doc.get("reason")
    if not isinstance(reason, str) or len(reason.strip()) < MIN_OVERRIDE_REASON_CHARS:
        errs.append(f"override.json reason must be at least {MIN_OVERRIDE_REASON_CHARS} non-space chars")

    eligible = preservation_report.get("eligible_theorems")
    preserved = preservation_report.get("preserved_theorems")
    missing = preservation_report.get("missing_theorems")
    if not _is_int(eligible) or eligible <= 0 or not _is_int(preserved) or not _is_int(missing):
        errs.append("preservation_report has invalid or zero eligible_theorems")
    elif _is_int(app_floor) and _is_int(max_missing):
        if preserved * 10000 < eligible * app_floor:
            errs.append(f"preserved {preserved}/{eligible} is below override approved_floor_bps {app_floor}")
        if missing > max_missing:
            errs.append(f"missing_theorems {missing} exceeds override max_missing_theorems {max_missing}")

    if not isinstance(override_reviews, list):
        return errs + ["override_reviews must be a list of GitHub PR review objects"]
    approver_reviews = [
        r for r in override_reviews
        if isinstance(r, dict)
        and str(((r.get("user") or {}).get("login")) or "").lower() == OVERRIDE_APPROVER.lower()
    ]
    active_approved = False
    for r in approver_reviews:
        st = str(r.get("state") or "").upper()
        if st in ("CHANGES_REQUESTED", "DISMISSED"):
            active_approved = False
        elif st == "APPROVED":
            commit_id = str(r.get("commit_id") or "")
            body = str(r.get("body") or "")
            has_marker = any(m.group("id") == bump_id for m in OVERRIDE_LINE_RE.finditer(body))
            if commit_id == evo_head_sha and has_marker:
                active_approved = True
            else:
                active_approved = False
    if not active_approved:
        errs.append(
            f"missing active APPROVED review by @{OVERRIDE_APPROVER} on exact commit {evo_head_sha[:10]} "
            f"containing 'evolution-override: {bump_id}'"
        )
    return errs


def extract_independent_check_summary(rep: dict[str, Any]) -> tuple[dict[str, Any], list[str]]:
    """Extract strict fail-closed verdict, axiom counts, and full-coverage proof from an independent-check report.

    Supports both:
      1. `tengoku/scripts/ci/independent_check.py merge` reports (`axiom_scan.trusted_records` + `shards` with shard 0).
      2. Compact summary reports with explicit `all_theorems: true`, integer `axiom_scan.sorry_axioms == 0`,
         and list `axiom_scan.unexpected_axioms == []`.
    Fails closed whenever any required field is missing, has an unexpected type, or indicates partial coverage.
    """
    errs: list[str] = []
    if not isinstance(rep, dict):
        return (
            {"mode": "splitcheck", "verdict": "FAIL", "sorry_axioms": 1, "non_standard_axioms": 1, "all_theorems": False},
            ["independent_check report root must be a JSON object"],
        )

    checker_key = str(rep.get("checker") or ("warrant" if isinstance(rep.get("warrant"), dict) and "nanoda" not in rep else "nanoda"))
    checker_block = rep.get(checker_key) if checker_key in ("nanoda", "warrant") else None
    nanoda_ok = isinstance(checker_block, dict) and _is_int(checker_block.get("errors")) and checker_block["errors"] == 0
    if not nanoda_ok:
        errs.append(f"independent_check report {checker_key}.errors must be integer 0")

    ax = rep.get("axiom_scan")
    if not isinstance(ax, dict) or ax.get("passed") is not True:
        errs.append("independent_check report axiom_scan.passed must be true")
        return (
            {
                "mode": str(rep.get("mode") or "splitcheck"),
                "verdict": "FAIL",
                "sorry_axioms": 1,
                "non_standard_axioms": 1,
                "all_theorems": False,
            },
            errs,
        )

    if "trusted_records" in ax:
        # Real `tengoku/scripts/ci/independent_check.py merge` schema
        if not isinstance(checker_block, dict) or not _is_int(checker_block.get("declarations_checked")) or checker_block["declarations_checked"] <= 0:
            errs.append(f"independent_check report {checker_key}.declarations_checked must be a positive integer")
        failures = ax.get("failures")
        if not isinstance(failures, list) or len(failures) != 0:
            errs.append("independent_check report axiom_scan.failures must be an empty list")
        resting = ax.get("resting_on_other_axioms")
        if not isinstance(resting, dict):
            errs.append("independent_check report axiom_scan.resting_on_other_axioms must be an object")
            sorry_count = 1
            other_count = 1
        else:
            if len(resting) != 0:
                errs.append(f"independent_check report axiom_scan.resting_on_other_axioms must be empty (got {sorted(resting)})")
            sorry_users = resting.get("sorryAx")
            sorry_count = len(sorry_users) if isinstance(sorry_users, list) else (1 if "sorryAx" in resting else 0)
            other_count = len(resting)

        tr = ax.get("trusted_records")
        tr_full = False
        if not isinstance(tr, dict):
            errs.append("independent_check report axiom_scan.trusted_records must be an object")
        else:
            total = tr.get("total")
            in_export = tr.get("in_export")
            std_only = tr.get("resting_only_on_standard_axioms")
            resting_more = tr.get("resting_on_more")
            missing_comp = tr.get("missing_from_compiled_libraries")
            not_under_name = tr.get("intake_not_under_manifest_name")
            not_compiled = tr.get("not_in_export_libraries_not_compiled")
            if not _is_int(total) or total <= 0:
                errs.append("independent_check report trusted_records.total must be a positive integer")
            if not _is_int(in_export) or in_export != total:
                errs.append(f"independent_check report trusted_records.in_export ({in_export!r}) != total ({total!r})")
            if not _is_int(std_only) or std_only != total:
                errs.append(f"independent_check report trusted_records.resting_only_on_standard_axioms ({std_only!r}) != total ({total!r})")
            if not isinstance(resting_more, list) or len(resting_more) != 0:
                errs.append("independent_check report trusted_records.resting_on_more must be an empty list")
                other_count += len(resting_more) if isinstance(resting_more, list) else 1
            if not isinstance(missing_comp, list) or len(missing_comp) != 0:
                errs.append("independent_check report trusted_records.missing_from_compiled_libraries must be an empty list")
            if not isinstance(not_under_name, list) or len(not_under_name) != 0:
                errs.append("independent_check report trusted_records.intake_not_under_manifest_name must be an empty list")
            if not isinstance(not_compiled, dict) or len(not_compiled) != 0:
                errs.append("independent_check report trusted_records.not_in_export_libraries_not_compiled must be empty")
            tr_full = (
                _is_int(total)
                and total > 0
                and in_export == total
                and std_only == total
                and isinstance(resting_more, list)
                and len(resting_more) == 0
                and isinstance(missing_comp, list)
                and len(missing_comp) == 0
                and isinstance(not_under_name, list)
                and len(not_under_name) == 0
                and isinstance(not_compiled, dict)
                and len(not_compiled) == 0
            )

        shards = rep.get("shards")
        shards_full = False
        if not isinstance(shards, list) or len(shards) == 0:
            errs.append("independent_check report shards must be a non-empty list covering shard 0")
        else:
            has_seed_shard = any(isinstance(s, dict) and s.get("shard") == 0 for s in shards)
            all_shards_checked = all(
                isinstance(s, dict) and _is_int(s.get("declarations_checked")) and s["declarations_checked"] > 0
                for s in shards
            )
            if not has_seed_shard:
                errs.append("independent_check report shards missing shard 0 (seed coverage)")
            if not all_shards_checked:
                errs.append("independent_check report shards must each have positive integer declarations_checked")
            shards_full = has_seed_shard and all_shards_checked

        all_theorems = tr_full and shards_full
    else:
        # Compact report schema: require explicit typed axiom fields AND explicit all_theorems=True
        if "sorry_axioms" not in ax or not _is_int(ax["sorry_axioms"]):
            errs.append("independent_check report axiom_scan.sorry_axioms must be an explicit integer")
            sorry_count = 1
        else:
            sorry_count = int(ax["sorry_axioms"])
            if sorry_count != 0:
                errs.append("independent_check report axiom_scan.sorry_axioms must be 0")

        if "unexpected_axioms" not in ax or not isinstance(ax["unexpected_axioms"], list):
            errs.append("independent_check report axiom_scan.unexpected_axioms must be an explicit list")
            other_count = 1
        else:
            other_count = len(ax["unexpected_axioms"])
            if other_count != 0:
                errs.append("independent_check report axiom_scan.unexpected_axioms must be empty")

        if rep.get("all_theorems") is not True:
            errs.append("independent_check report must explicitly assert full theorem coverage (all_theorems: true)")
            all_theorems = False
        else:
            all_theorems = True

    verdict = "PASS" if (not errs and nanoda_ok and sorry_count == 0 and other_count == 0 and all_theorems) else "FAIL"
    return (
        {
            "mode": str(rep.get("mode") or "splitcheck"),
            "verdict": verdict,
            "sorry_axioms": sorry_count,
            "non_standard_axioms": other_count,
            "all_theorems": all_theorems,
        },
        errs,
    )


def verify_independent_check_report(
    independent_check: dict[str, Any],
    report_bytes: bytes,
    *,
    expected_commit: str,
    expected_toolchain: str,
    expected_tengoku_tree_sha: str,
    expected_data_intake_tree_sha: str,
) -> list[str]:
    """Verify independent-check report digest, contents, commit, toolchain, full coverage, and tree bindings."""
    errs: list[str] = []
    if not isinstance(report_bytes, (bytes, bytearray)) or not report_bytes:
        return ["missing independent_check_report_bytes"]
    actual_sha = hashlib.sha256(report_bytes).hexdigest()
    claimed_sha = str(independent_check.get("report_sha256") or "")
    if not SHA256_RE.fullmatch(claimed_sha) or actual_sha != claimed_sha:
        errs.append(f"independent_check report_sha256 mismatch ({claimed_sha[:12]} != {actual_sha[:12]})")
    try:
        rep = json.loads(bytes(report_bytes).decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        return errs + [f"independent_check report is not valid UTF-8 JSON: {exc}"]
    if not isinstance(rep, dict):
        return errs + ["independent_check report root must be a JSON object"]
    if rep.get("commit") != expected_commit:
        errs.append(f"independent_check report commit {rep.get('commit')!r} != {expected_commit!r}")
    if rep.get("toolchain") != expected_toolchain:
        errs.append(f"independent_check report toolchain {rep.get('toolchain')!r} != {expected_toolchain!r}")
    if "tengoku_tree_sha" in rep and rep.get("tengoku_tree_sha") != expected_tengoku_tree_sha:
        errs.append("independent_check report tengoku_tree_sha mismatch")
    if "data_intake_tree_sha" in rep and rep.get("data_intake_tree_sha") != expected_data_intake_tree_sha:
        errs.append("independent_check report data_intake_tree_sha mismatch")
    _, summary_errs = extract_independent_check_summary(rep)
    errs.extend(summary_errs)
    return errs


def make_graduation_manifest(
    bump_id: str,
    target_toolchain: str,
    tengoku_tree_sha: str,
    data_intake_tree_sha: str,
    parity_doc: dict[str, Any],
    independent_check: dict[str, Any],
    preservation_report: dict[str, Any],
    *,
    evo_head_sha: str,
    independent_check_report_bytes: bytes,
    override_doc: dict[str, Any] | None = None,
    override_reviews: list[dict[str, Any]] | None = None,
    parity_artifact_sha256: str | None = None,
    evolution_branch: str | None = None,
) -> dict[str, Any]:
    """Create `data/evolution/<bump_id>/graduation.json` matching `tengoku/scripts/ci/evolution_check.py`."""
    _assert_bump_matches_toolchain(bump_id, target_toolchain)
    evo_branch = evolution_branch if evolution_branch is not None else f"evolution/{bump_id}"
    if not is_valid_evolution_branch(evo_branch, bump_id):
        raise ValueError(f"invalid evolution_branch {evo_branch!r} for {bump_id!r}")
    if not SHA_RE.fullmatch(evo_head_sha):
        raise ValueError(f"invalid evo_head_sha: {evo_head_sha!r}")
    if not SHA_RE.fullmatch(tengoku_tree_sha) or not SHA_RE.fullmatch(data_intake_tree_sha):
        raise ValueError("tengoku_tree_sha and data_intake_tree_sha must be 40-char git tree SHAs")
    ic_commit = str(independent_check.get("commit") or "")
    if ic_commit != evo_head_sha:
        raise ValueError(f"independent_check commit ({ic_commit!r}) must match evolution HEAD ({evo_head_sha!r})")
    errs = parity_proof.verify_proof_document(
        parity_doc,
        expected_toolchain=target_toolchain,
        expected_tengoku_commit=evo_head_sha,
        expected_bump_id=bump_id,
    )
    if errs:
        raise ValueError("cannot graduate with invalid parity proof: " + "; ".join(errs))

    eligible = preservation_report.get("eligible_theorems")
    if not _is_int(eligible) or eligible <= 0:
        raise ValueError("refusing to generate graduation manifest with zero eligible baseline theorems")
    if not preservation_report.get("meets_floor"):
        ov_errs = verify_override_authorization(
            bump_id=bump_id,
            evo_head_sha=evo_head_sha,
            preservation_report=preservation_report,
            override_doc=override_doc,
            override_reviews=override_reviews,
        )
        if ov_errs:
            raise ValueError(
                f"refusing to generate graduation manifest: preserved {preservation_report.get('preserved_theorems')}/"
                f"{eligible} < floor {preservation_report.get('floor_bps')} bps; override invalid: " + "; ".join(ov_errs)
            )
    if (
        independent_check.get("verdict") != "PASS"
        or independent_check.get("sorry_axioms") != 0
        or independent_check.get("non_standard_axioms") != 0
        or independent_check.get("all_theorems") is not True
        or not _is_int(independent_check.get("run_id"))
        or independent_check["run_id"] <= 0
        or not SHA256_RE.fullmatch(str(independent_check.get("report_sha256") or ""))
    ):
        raise ValueError("refusing to generate graduation manifest without verified zero-sorry PASS independent_check (run_id + commit + report_sha256)")
    ic_errs = verify_independent_check_report(
        independent_check,
        independent_check_report_bytes,
        expected_commit=evo_head_sha,
        expected_toolchain=target_toolchain,
        expected_tengoku_tree_sha=tengoku_tree_sha,
        expected_data_intake_tree_sha=data_intake_tree_sha,
    )
    if ic_errs:
        raise ValueError("refusing to generate graduation manifest: invalid independent_check report: " + "; ".join(ic_errs))
    raw_sha = parity_artifact_sha256 or parity_doc["sha256"]
    if not SHA256_RE.fullmatch(raw_sha):
        raise ValueError(f"invalid parity_artifact_sha256: {raw_sha!r}")

    return {
        "schema": 1,
        "bump_id": bump_id,
        "evolution_branch": evo_branch,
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


def build_sync_commit(
    tengoku_dir: Path,
    *,
    bump_id: str,
    evo_ref: str = "origin/evolution",
    main_ref: str = "origin/main",
    author_name: str = "emissary-evolution[bot]",
    author_email: str = "emissary-evolution[bot]@users.noreply.github.com",
) -> tuple[str, str]:
    """Create local branch `evolution-sync/<bump_id>` parented on `evo_ref` with tree byte-identical to `main_ref^{tree}`."""
    if not BUMP_ID_RE.fullmatch(bump_id):
        raise ValueError(f"invalid bump_id: {bump_id!r}")
    tg = tengoku_dir.resolve()
    evo_sha = _git(tg, "rev-parse", "--verify", f"{evo_ref}^{{commit}}").strip()
    main_tree = _git(tg, "rev-parse", "--verify", f"{main_ref}^{{tree}}").strip()
    if not SHA_RE.fullmatch(evo_sha) or not SHA_RE.fullmatch(main_tree):
        raise RuntimeError(f"failed to resolve evo_sha ({evo_sha!r}) or main_tree ({main_tree!r})")
    msg = f"evolution-sync: {bump_id} (sync evolution to main)\n\nSigned-off-by: {author_name} <{author_email}>\n"
    env = {
        **os.environ,
        "GIT_AUTHOR_NAME": author_name,
        "GIT_AUTHOR_EMAIL": author_email,
        "GIT_COMMITTER_NAME": author_name,
        "GIT_COMMITTER_EMAIL": author_email,
    }
    res = subprocess.run(
        ["git", "-C", str(tg), "commit-tree", main_tree, "-p", evo_sha],
        input=msg,
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    if res.returncode != 0 or not SHA_RE.fullmatch(res.stdout.strip()):
        raise RuntimeError(f"git commit-tree failed for evolution-sync: {res.stderr.strip()[:250]}")
    commit_sha = res.stdout.strip()
    sync_branch = f"evolution-sync/{bump_id}"
    _git(tg, "update-ref", f"refs/heads/{sync_branch}", commit_sha)
    return sync_branch, commit_sha


def build_promote_commit(
    tengoku_dir: Path,
    *,
    bump_id: str,
    target_toolchain: str,
    graduation_json_bytes: bytes,
    main_ref: str = "origin/main",
    evo_ref: str = "origin/evolution",
    author_name: str = "emissary-evolution[bot]",
    author_email: str = "emissary-evolution[bot]@users.noreply.github.com",
) -> tuple[str, str]:
    """Create conflict-free `evolution-promote/<bump_id>` parented directly on `main_ref`.

    Overlays ONLY `evo_ref`'s evolution-allowed files (`PROMOTE_OVERLAY_EXACT_FILES`, `Tengoku/`,
    `data/intake/`, `data/evolution/<bump_id>/`, deleting `widget/` if absent on `evo_ref`) plus
    `data/evolution/<bump_id>/graduation.json` using pure git index plumbing (zero blob downloads,
    zero concurrent-main conflicts, never pushes to protected `evolution` or `main`).
    """
    _assert_bump_matches_toolchain(bump_id, target_toolchain)
    tg = tengoku_dir.resolve()
    main_sha = _git(tg, "rev-parse", "--verify", f"{main_ref}^{{commit}}").strip()
    evo_sha = _git(tg, "rev-parse", "--verify", f"{evo_ref}^{{commit}}").strip()
    if not SHA_RE.fullmatch(main_sha) or not SHA_RE.fullmatch(evo_sha):
        raise RuntimeError(f"failed to resolve main_sha ({main_sha!r}) or evo_sha ({evo_sha!r})")

    with tempfile.TemporaryDirectory() as td:
        idx_path = str(Path(td) / "promote.index")
        idx_env = {**os.environ, "GIT_INDEX_FILE": idx_path}

        def _git_idx(*args: str, stdin_text: str | None = None) -> str:
            r = subprocess.run(
                ["git", "-C", str(tg), *args],
                input=stdin_text,
                capture_output=True,
                text=True,
                env=idx_env,
                check=False,
            )
            if r.returncode != 0:
                raise RuntimeError(f"git {' '.join(args[:4])} failed: {r.stderr.strip()[:250]}")
            return r.stdout

        _git_idx("read-tree", main_sha)

        # Overlay exact root files from evo_sha (or remove if deleted on evo_sha, e.g. optional lakefile.lean)
        index_updates: list[str] = []
        for rel in PROMOTE_OVERLAY_EXACT_FILES:
            ls_out = _git(tg, "ls-tree", evo_sha, "--", rel).strip()
            if ls_out:
                index_updates.append(ls_out)
            else:
                _git_idx("rm", "--cached", "-q", "--ignore-unmatch", "--", rel)

        # Replace evolution-owned directory trees completely from evo_sha
        for prefix in ("Tengoku", "data/intake", f"data/evolution/{bump_id}"):
            _git_idx("rm", "-r", "--cached", "-q", "--ignore-unmatch", "--", prefix)
            ls_dir = _git(tg, "ls-tree", "-r", evo_sha, "--", prefix)
            for line in ls_dir.splitlines():
                if line.strip():
                    index_updates.append(line)

        # Remove stale widget/ if evo_sha dropped it (never add/modify widget/)
        if not _git(tg, "ls-tree", evo_sha, "--", "widget").strip():
            _git_idx("rm", "-r", "--cached", "-q", "--ignore-unmatch", "--", "widget")

        # Write graduation.json blob into git object database and stage it
        h_res = subprocess.run(
            ["git", "-C", str(tg), "hash-object", "-w", "--stdin"],
            input=graduation_json_bytes,
            capture_output=True,
            check=False,
        )
        grad_blob = h_res.stdout.decode("utf-8", errors="replace").strip()
        if h_res.returncode != 0 or not SHA_RE.fullmatch(grad_blob):
            raise RuntimeError(f"git hash-object failed for graduation.json: {h_res.stderr.decode('utf-8', 'replace')[:200]}")
        index_updates.append(f"100644 blob {grad_blob}\tdata/evolution/{bump_id}/graduation.json")

        _git_idx("update-index", "--index-info", stdin_text="\n".join(index_updates) + "\n")
        tree_sha = _git_idx("write-tree").strip()
        if not SHA_RE.fullmatch(tree_sha):
            raise RuntimeError(f"git write-tree returned invalid SHA: {tree_sha!r}")

    # Fail-closed invariant check: Tengoku/ and data/intake/ trees MUST match evo_sha identically
    evo_tg_tree = _git(tg, "rev-parse", "--verify", f"{evo_sha}:Tengoku").strip()
    evo_in_tree = _git(tg, "rev-parse", "--verify", f"{evo_sha}:data/intake").strip()
    out_tg_tree = _git(tg, "rev-parse", "--verify", f"{tree_sha}:Tengoku").strip()
    out_in_tree = _git(tg, "rev-parse", "--verify", f"{tree_sha}:data/intake").strip()
    if out_tg_tree != evo_tg_tree or out_in_tree != evo_in_tree:
        raise RuntimeError("promote overlay tree mismatch against evolution branch (refusing to commit)")

    msg = f"evolution-promote: {bump_id} ({target_toolchain})\n\nSigned-off-by: {author_name} <{author_email}>\n"
    c_env = {
        **os.environ,
        "GIT_AUTHOR_NAME": author_name,
        "GIT_AUTHOR_EMAIL": author_email,
        "GIT_COMMITTER_NAME": author_name,
        "GIT_COMMITTER_EMAIL": author_email,
    }
    c_res = subprocess.run(
        ["git", "-C", str(tg), "commit-tree", tree_sha, "-p", main_sha],
        input=msg,
        capture_output=True,
        text=True,
        env=c_env,
        check=False,
    )
    if c_res.returncode != 0 or not SHA_RE.fullmatch(c_res.stdout.strip()):
        raise RuntimeError(f"git commit-tree failed for evolution-promote: {c_res.stderr.strip()[:250]}")
    commit_sha = c_res.stdout.strip()
    promote_branch = f"evolution-promote/{bump_id}"
    _git(tg, "update-ref", f"refs/heads/{promote_branch}", commit_sha)
    return promote_branch, commit_sha


def decide_next_action(state: dict[str, Any]) -> dict[str, Any]:
    """Pure, deterministic state machine returning the exact next evolution step."""
    bump_id = str(state.get("bump_id") or "")
    target_tc = str(state.get("target_toolchain") or "")
    main_tc = str(state.get("main_toolchain") or "")
    evo_branch = str(state.get("evolution_branch") or f"evolution/{bump_id}")
    if main_tc == target_tc and target_tc:
        return {"action": "COMPLETE", "reason": f"main is already on {target_tc}", "dispatch": []}

    if evo_branch == "evolution" and state.get("evolution_branch_exists") is False:
        return {
            "action": "NEED_EVOLUTION_BRANCH_SETUP",
            "reason": "permanent protected branch 'evolution' does not exist yet in target repository (create once at main with permanent merge-queue ruleset)",
            "dispatch": [],
        }

    # Before seeding a new bump on permanent `evolution`, sync `evolution^{tree}` to `origin/main^{tree}` first
    # so `evolution-preflight` and `evolution-seed` bind to the freshly synced commit SHA with zero stale drift.
    if not state.get("evolution_branch_seeded") and state.get("evolution_needs_sync"):
        if state.get("sync_pr_open"):
            return {
                "action": "WAIT_SYNC_APPROVAL",
                "reason": f"evolution-sync PR targeting {evo_branch} is open and awaiting merge",
                "dispatch": [],
            }
        return {
            "action": "OPEN_SYNC_PR",
            "reason": f"{evo_branch} tree differs from origin/main; opening evolution-sync PR before seeding {bump_id}",
            "dispatch": [],
        }

    if not state.get("evolution_branch_seeded"):
        seed_open = bool(state.get("seed_pr_open"))
        seed_ejected = bool(state.get("seed_pr_ejected"))
        seed_needs_refresh = bool(state.get("seed_pr_needs_refresh"))
        if seed_open and not seed_ejected:
            return {
                "action": "WAIT_SEED_APPROVAL",
                "reason": "evolution-seed PR is open and awaiting CODEOWNER (@mikaelbashir14096545) approval",
                "dispatch": [],
            }
        if not state.get("parity_proof_valid"):
            if state.get("preflight_in_flight"):
                return {
                    "action": "WAIT_IN_FLIGHT",
                    "reason": f"pre-seed evolution-preflight is already running for {target_tc}",
                    "dispatch": [],
                }
            return {
                "action": "DISPATCH_PREFLIGHT",
                "reason": f"no valid 10-tool feature parity proof for {target_tc}",
                "dispatch": [{"workflow": "evolution-preflight.yml", "bump_id": bump_id, "toolchain": target_tc}],
            }
        if seed_open and seed_ejected and not seed_needs_refresh:
            return {
                "action": "WAIT_SEED_APPROVAL",
                "reason": "ejected evolution-seed PR already carries the latest verified parity proof and awaits CODEOWNER (@mikaelbashir14096545) approval",
                "dispatch": [],
            }
        return {
            "action": "OPEN_SEED_PR",
            "reason": (
                f"refreshing ejected evolution-seed PR on {evo_branch} with newly verified parity proof for {bump_id}"
                if (seed_open and seed_ejected)
                else f"parity proof verified; ready to seed {evo_branch} for {bump_id}"
            ),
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
    completed = set(
        state.get("completed_libraries")
        if state.get("completed_libraries") is not None
        else (preservation.get("completed_libraries") or [])
    )

    # First: dispatch any planned library not yet completed on evolution branch (initial bump or fresh Colab rescue)
    re_dispatch: list[dict[str, Any]] = []
    for lib_spec in plan_libs:
        src = lib_spec["source"]
        if src in in_flight or src in completed:
            continue
        patch_sha = colab_patches.get(src)
        applied_sha = (state.get("applied_colab_patches") or {}).get(src)
        if src in residuals_by_lib and patch_sha and patch_sha != applied_sha:
            re_dispatch.append({**lib_spec, "colab_patch_sha256": patch_sha, "mode": "colab-rescue"})
        elif src not in attempted:
            re_dispatch.append({**lib_spec, "mode": "initial-bump"})

    if re_dispatch:
        max_wave = max(1, int(state.get("max_concurrent_bumps") or 1))
        avail_jobs = max(0, MAX_ACTIVE_ORG_JOBS - active_jobs)
        batch: list[dict[str, Any]] = []
        used_jobs = 0
        for item in re_dispatch:
            if len(batch) >= max_wave:
                break
            cost = SHARDED_JOB_FOOTPRINT if item.get("workflow") == "bump-sharded.yml" else 1
            if used_jobs + cost > avail_jobs and not (active_jobs == 0 and not batch):
                continue
            batch.append(item)
            used_jobs += cost
            if used_jobs >= avail_jobs:
                break
        if not batch:
            return {
                "action": "WAIT_RUNNER_HEADROOM",
                "reason": f"insufficient runner headroom ({avail_jobs} free slot(s) for remaining sharded bump(s))",
                "dispatch": [],
            }
        return {
            "action": "DISPATCH_BUMPS",
            "reason": f"dispatching {len(batch)} of {len(re_dispatch)} remaining library bump(s) onto {evo_branch}",
            "dispatch": batch,
        }

    ready_to_open = sorted(set(state.get("ready_to_open_libraries") or []))
    if ready_to_open:
        return {
            "action": "OPEN_EVOLUTION_PRS",
            "reason": f"{len(ready_to_open)} completed bump bundle(s) ready to open against {evo_branch}",
            "dispatch": [
                {
                    "workflow": "intake-open.yml",
                    "base_branch": evo_branch,
                    "keys": ready_to_open,
                }
            ],
        }

    if in_flight:
        return {
            "action": "WAIT_IN_FLIGHT",
            "reason": f"{len(in_flight)} library bump/intake PR(s) still active on {evo_branch}",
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
        if state.get("independent_check_in_flight"):
            return {
                "action": "WAIT_IN_FLIGHT",
                "reason": f"independent-check is already running on {evo_branch}",
                "dispatch": [],
            }
        return {
            "action": "DISPATCH_INDEPENDENT_CHECK",
            "reason": f"preservation floor met; dispatching full independent-check on {evo_branch}",
            "dispatch": [{"workflow": "independent-check.yml", "repo": "competemath/tengoku", "branch": evo_branch}],
        }

    if state.get("promote_pr_open"):
        return {
            "action": "WAIT_GRADUATION_MERGE",
            "reason": f"evolution-promote PR targeting main is open for {bump_id}",
            "dispatch": [],
        }

    if not state.get("parity_proof_valid"):
        if state.get("preflight_in_flight"):
            return {
                "action": "WAIT_IN_FLIGHT",
                "reason": f"pre-graduation evolution-preflight is already running for {target_tc}",
                "dispatch": [],
            }
        return {
            "action": "DISPATCH_PREFLIGHT",
            "reason": f"running final pre-graduation 10-tool feature parity proof for {target_tc} bound to {evo_branch} HEAD",
            "dispatch": [{"workflow": "evolution-preflight.yml", "bump_id": bump_id, "toolchain": target_tc}],
        }

    return {
        "action": "OPEN_GRADUATION_PR",
        "reason": f"all gates passed on {evo_branch}; ready to open evolution-promote PR into main",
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
    p_plan.add_argument("--evolution-branch", default="evolution", help="protected evolution branch name (default: evolution)")
    p_plan.add_argument("--out", required=True)

    p_res = sub.add_parser("residuals", help="Compute exact integer preservation & prioritized residuals.json")
    p_res.add_argument("--bump-id", required=True)
    p_res.add_argument("--tengoku-dir", required=True)
    p_res.add_argument("--base-ref", default="origin/main")
    p_res.add_argument("--evo-ref", required=True)
    p_res.add_argument("--target-toolchain", default="", help="if set, only count evolution manifests matching this toolchain")
    p_res.add_argument("--upstream-excluded", default="")
    p_res.add_argument("--upstream-updates", default="", help="optional path to upstream-updates.json")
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
    p_grad.add_argument("--independent-check-report", required=True, help="raw independent-check report JSON whose sha256 matches independent_check.report_sha256")
    p_grad.add_argument("--upstream-excluded", default="")
    p_grad.add_argument("--upstream-updates", default="", help="optional path to upstream-updates.json (defaults to data/evolution/<bump_id>/upstream-updates.json on evo-ref if present)")
    p_grad.add_argument("--floor-bps", type=int, default=DEFAULT_PRESERVATION_FLOOR_BPS)
    p_grad.add_argument("--override-json", default="", help="optional path to override.json (or read from evo-ref if present)")
    p_grad.add_argument("--override-reviews-json", default="", help="GitHub PR reviews JSON authenticating @mikaelbashir14096545 override on exact evo_head_sha")
    p_grad.add_argument("--evolution-branch", default="", help="protected evolution branch recorded in graduation.json (default: derived from --evo-ref or evolution)")
    p_grad.add_argument("--out", required=True)

    p_sync = sub.add_parser("prepare-sync-branch", help="Create evolution-sync/<bump_id> parented on evo-ref matching main-ref tree")
    p_sync.add_argument("--bump-id", required=True)
    p_sync.add_argument("--tengoku-dir", required=True)
    p_sync.add_argument("--main-ref", default="origin/main")
    p_sync.add_argument("--evo-ref", default="origin/evolution")

    p_prom = sub.add_parser("prepare-promote-branch", help="Create conflict-free evolution-promote/<bump_id> overlay branch parented on main-ref")
    p_prom.add_argument("--bump-id", required=True)
    p_prom.add_argument("--target-toolchain", required=True)
    p_prom.add_argument("--tengoku-dir", required=True)
    p_prom.add_argument("--main-ref", default="origin/main")
    p_prom.add_argument("--evo-ref", default="origin/evolution")
    p_prom.add_argument("--graduation-json", required=True)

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
            evolution_branch=args.evolution_branch,
        )
        Path(args.out).write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({"bump_id": plan["bump_id"], "libraries": plan["total_libraries"], "theorems": plan["total_baseline_theorems"]}))
        return 0

    if args.cmd == "residuals":
        tg = Path(args.tengoku_dir).resolve()
        base_m = read_intake_manifests_from_git(tg, args.base_ref)
        evo_m = read_intake_manifests_from_git(tg, args.evo_ref)
        excl = {x.strip() for x in args.upstream_excluded.split(",") if x.strip()}
        up_updates: dict[str, Any] | None = None
        if args.upstream_updates:
            up_updates = json.loads(Path(args.upstream_updates).read_text(encoding="utf-8"))
        else:
            raw_up = _git_blob(tg, args.evo_ref, f"data/evolution/{args.bump_id}/upstream-updates.json")
            if raw_up is not None:
                up_updates = json.loads(raw_up.decode("utf-8"))
        rep = compute_preservation_and_residuals(
            base_m,
            evo_m,
            upstream_excluded=excl,
            floor_bps=args.floor_bps,
            upstream_updates=up_updates,
            target_toolchain=args.target_toolchain or None,
        )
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
        up_updates_g: dict[str, Any] | None = None
        if args.upstream_updates:
            up_updates_g = json.loads(Path(args.upstream_updates).read_text(encoding="utf-8"))
        else:
            raw_up_g = _git_blob(tg, args.evo_ref, f"data/evolution/{args.bump_id}/upstream-updates.json")
            if raw_up_g is not None:
                up_updates_g = json.loads(raw_up_g.decode("utf-8"))
        pres = compute_preservation_and_residuals(
            base_m,
            evo_m,
            upstream_excluded=excl,
            floor_bps=args.floor_bps,
            upstream_updates=up_updates_g,
            target_toolchain=args.target_toolchain,
        )
        evo_head = _git(tg, "rev-parse", f"{args.evo_ref}^{{commit}}").strip()
        tengoku_tree = _git(tg, "rev-parse", f"{evo_head}:Tengoku").strip()
        intake_tree = _git(tg, "rev-parse", f"{evo_head}:data/intake").strip()
        parity_raw = Path(args.parity_proof).read_bytes()
        parity_doc = json.loads(parity_raw.decode("utf-8"))
        ic_doc = json.loads(Path(args.independent_check).read_text(encoding="utf-8"))
        ic_report_bytes = Path(args.independent_check_report).read_bytes()
        override_doc = None
        if args.override_json:
            override_doc = json.loads(Path(args.override_json).read_text(encoding="utf-8"))
        else:
            raw_ov = _git_blob(tg, evo_head, f"data/evolution/{args.bump_id}/override.json")
            if raw_ov is not None:
                override_doc = json.loads(raw_ov.decode("utf-8"))
        override_reviews = (
            json.loads(Path(args.override_reviews_json).read_text(encoding="utf-8"))
            if args.override_reviews_json
            else None
        )
        evo_branch_arg = args.evolution_branch.strip()
        if not evo_branch_arg:
            stripped = args.evo_ref.removeprefix("origin/").removeprefix("refs/heads/")
            evo_branch_arg = stripped if is_valid_evolution_branch(stripped, args.bump_id) else "evolution"
        grad = make_graduation_manifest(
            bump_id=args.bump_id,
            target_toolchain=args.target_toolchain,
            tengoku_tree_sha=tengoku_tree,
            data_intake_tree_sha=intake_tree,
            parity_doc=parity_doc,
            independent_check=ic_doc,
            preservation_report=pres,
            evo_head_sha=evo_head,
            independent_check_report_bytes=ic_report_bytes,
            override_doc=override_doc,
            override_reviews=override_reviews,
            parity_artifact_sha256=hashlib.sha256(parity_raw).hexdigest(),
            evolution_branch=evo_branch_arg,
        )
        Path(args.out).write_text(json.dumps(grad, indent=2) + "\n", encoding="utf-8")
        print(f"wrote graduation manifest for {args.bump_id} (preserved {pres['preserved_theorems']}/{pres['eligible_theorems']})")
        return 0

    if args.cmd == "prepare-sync-branch":
        br, sha = build_sync_commit(
            Path(args.tengoku_dir),
            bump_id=args.bump_id,
            evo_ref=args.evo_ref,
            main_ref=args.main_ref,
        )
        print(json.dumps({"branch": br, "commit": sha}))
        return 0

    if args.cmd == "prepare-promote-branch":
        grad_bytes = Path(args.graduation_json).read_bytes()
        br, sha = build_promote_commit(
            Path(args.tengoku_dir),
            bump_id=args.bump_id,
            target_toolchain=args.target_toolchain,
            graduation_json_bytes=grad_bytes,
            main_ref=args.main_ref,
            evo_ref=args.evo_ref,
        )
        print(json.dumps({"branch": br, "commit": sha}))
        return 0

    state = json.loads(Path(args.state).read_text(encoding="utf-8"))
    decision = decide_next_action(state)
    if args.out:
        Path(args.out).write_text(json.dumps(decision, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(decision, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
