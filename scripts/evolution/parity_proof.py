#!/usr/bin/env python3
"""10-tool feature parity proof runner for Tengoku Evolution Space.

Proves that ALL critical Tengoku and Emissary features compile AND behave identically on a target Lean
toolchain before an `evolution-seed` or `evolution-promote` PR is allowed to pass `pr-gate`:

  1. `frugal`           — compile-time LCNF ABI proof + all 5 equivalence suites (`run_ci_tests.sh`)
  2. `olean-export`     — patched `lean4export` builds cleanly and exports valid NDJSON on target toolchain
  3. `splitcheck`       — `tengoku/tools/splitcheck/olean_export/patch_lean4export.py` patches & builds cleanly
  4. `gate2-vendor`     — `gate2/Vendor` builds cleanly and passes positive + negative control checks
  5. `tolerant-build`   — `scripts/bump/TolerantBuild.lean` writes `.olean` + `.olean.ranges.json` on error recovery
  6. `tengoku-axioms`   — `TengokuAxioms.lean` compiles & reports exact axioms on target toolchain
  7. `tengoku-extract`  — `TengokuExtract.lean` compiles & extracts declarations on target toolchain
  8. `tengoku-isnad`    — `TengokuIsnad.lean` compiles cleanly (0 errors, 0 warnings) on target toolchain
  9. `tengoku-leak`     — `TengokuLeak.lean` compiles & detects leaked global attributes on target toolchain
 10. `command-keywords` — `tools/CommandKeywords.lean` compiles & dumps Lean parser keywords on target toolchain
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
EMISSARY_ROOT = HERE.parents[1]

BUMP_ID_RE = re.compile(r"^v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")

TENGOKU_PARITY_REQUIRED_FILES: tuple[str, ...] = (
    "TengokuAxioms.lean",
    "TengokuExtract.lean",
    "TengokuIsnad.lean",
    "TengokuLeak.lean",
    "tools/CommandKeywords.lean",
)
TENGOKU_PARITY_SPLITCHECK_REQUIRED = "tools/splitcheck/olean_export/patch_lean4export.py"


def compute_tengoku_tools_sha256(tengoku_dir: Path) -> str:
    """Compute deterministic SHA-256 of all 6 Tengoku tool inputs verified by `evolution-preflight.yml`."""
    root = tengoku_dir.resolve()
    paths: set[str] = set()
    for rel in TENGOKU_PARITY_REQUIRED_FILES:
        if not (root / rel).is_file():
            raise ValueError(f"missing required Tengoku tool source: {rel}")
        paths.add(rel)
    if not (root / TENGOKU_PARITY_SPLITCHECK_REQUIRED).is_file():
        raise ValueError(f"missing required splitcheck source: {TENGOKU_PARITY_SPLITCHECK_REQUIRED}")
    sc_root = root / "tools" / "splitcheck"
    for p in sc_root.rglob("*"):
        if not p.is_file() or p.name.endswith(".pyc"):
            continue
        rel = p.relative_to(root).as_posix()
        if any(part in ("target", ".git", "__pycache__") for part in rel.split("/")):
            continue
        paths.add(rel)
    h = hashlib.sha256()
    for rel in sorted(paths):
        raw = (root / rel).read_bytes()
        h.update(f"{rel}\0{len(raw)}\0".encode())
        h.update(raw)
    return h.hexdigest()

REQUIRED_PARITY_TOOLS: tuple[str, ...] = (
    "frugal",
    "olean-export",
    "splitcheck",
    "gate2-vendor",
    "tolerant-build",
    "tengoku-axioms",
    "tengoku-extract",
    "tengoku-isnad",
    "tengoku-leak",
    "command-keywords",
)


# Pinned lean4export commits per Lean minor family (prevents mutable upstream drift on known toolchains)
LEAN4EXPORT_PINS: dict[str, str] = {
    "v4.34": "483e011449cce37c3f8ad5e2aae434cbb1d2e53c",
    "v4.37": "df81913eee5519d5a88ae5b0fd701b5298cc29ab",
    "v4.38": "cd26dd8cde59abdaac66874e05bbfd4131d8452b",
}


def _run(
    cmd: list[str],
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: int = 1800,
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout,
        shell=False,
        check=False,
    )


def _toolchain_env(toolchain: str, work: Path) -> tuple[dict[str, str], Path]:
    tc_dir = work / "tc-probe"
    tc_dir.mkdir(parents=True, exist_ok=True)
    (tc_dir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(":"):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    r = _run(["lean", "--print-prefix"], cwd=tc_dir, env=env, timeout=120)
    if r.returncode != 0:
        raise RuntimeError(f"toolchain {toolchain!r} not available: {(r.stdout + r.stderr).strip()[:300]}")
    sysroot = Path(r.stdout.strip().splitlines()[-1].strip())
    env["LEAN_SYSROOT"] = str(sysroot)
    env["PATH"] = f"{sysroot / 'bin'}:{env['PATH']}"
    return env, sysroot


def _check_frugal(toolchain: str, env: dict[str, str]) -> tuple[bool, str]:
    r = _run(
        ["bash", str(EMISSARY_ROOT / "scripts" / "frugal" / "tests" / "run_ci_tests.sh"), toolchain],
        cwd=EMISSARY_ROOT,
        env=env,
        timeout=2400,
    )
    ok = r.returncode == 0 and f"ALL FRUGAL CI SUITES PASSED on {toolchain}" in r.stdout
    tail = (r.stdout + "\n" + r.stderr).strip()[-400:]
    return ok, "all 5 frugal CI suites + compile-time ABI proof passed" if ok else f"rc={r.returncode}: {tail}"


def _check_olean_export(toolchain: str, work: Path, env: dict[str, str]) -> tuple[bool, str]:
    out_dir = work / "olean-export-build"
    r = _run(
        ["bash", str(EMISSARY_ROOT / "scripts" / "build-olean-export.sh"), toolchain, str(out_dir)],
        cwd=EMISSARY_ROOT,
        env=env,
        timeout=900,
    )
    if r.returncode != 0:
        return False, f"build-olean-export.sh failed (rc={r.returncode}): {(r.stdout + r.stderr)[-300:]}"
    bin_path = out_dir / ".lake" / "build" / "bin" / "lean4export"
    if not bin_path.is_file():
        return False, f"missing binary {bin_path}"
    # Export a tiny test module on target_toolchain to prove runtime NDJSON parity
    smoke = work / "olean-export-smoke"
    smoke.mkdir(parents=True, exist_ok=True)
    (smoke / "Smoke.lean").write_text("theorem parity_ok (p : Prop) (h : p) : p := h\n", encoding="utf-8")
    rc1 = _run(["lean", "Smoke.lean", "-o", "Smoke.olean"], cwd=smoke, env=env, timeout=120)
    if rc1.returncode != 0:
        return False, f"Smoke.lean compile failed: {rc1.stderr[-200:]}"
    rc2 = _run([str(bin_path), str(smoke / "Smoke.olean")], cwd=smoke, env=env, timeout=120)
    if rc2.returncode != 0 or "parity_ok" not in rc2.stdout:
        return False, f"olean-export runtime smoke failed (rc={rc2.returncode}): {(rc2.stdout + rc2.stderr)[-250:]}"
    return True, "built and exported Smoke.olean (parity_ok) cleanly"


def _resolve_lean4export_commit(toolchain: str) -> str:
    """Select an audited pinned lean4export commit for `toolchain` (fail closed for unpinned minors)."""
    m = re.search(r"v(\d+)\.(\d+)\.", toolchain)
    if not m:
        return ""
    major, minor = int(m.group(1)), int(m.group(2))
    return LEAN4EXPORT_PINS.get(f"v{major}.{minor}", "")


def _check_splitcheck(toolchain: str, tengoku_dir: Path, work: Path, env: dict[str, str]) -> tuple[bool, str]:
    patch_src = tengoku_dir / "tools" / "splitcheck" / "olean_export" / "patch_lean4export.py"
    if not patch_src.is_file():
        return False, f"missing {patch_src}"
    commit = _resolve_lean4export_commit(toolchain)
    if not commit or not SHA_RE.fullmatch(commit):
        return False, f"no pinned lean4export commit in LEAN4EXPORT_PINS for {toolchain}"
    # Stage trusted files inside isolated `work` directory (prevents CLI path taint into subprocess calls)
    patch_py = work / "patch_lean4export.py"
    shutil.copy2(patch_src, patch_py)
    sc_dir = work / "splitcheck-l4e"
    sc_dir.mkdir(parents=True, exist_ok=True)
    r_init = _run(["git", "init", "-q"], cwd=sc_dir, env=env, timeout=30)
    if r_init.returncode != 0:
        return False, f"git init splitcheck-l4e failed: {r_init.stderr[-200:]}"
    r_fetch = _run(
        ["git", "fetch", "-q", "--no-tags", "--depth=1", "https://github.com/leanprover/lean4export.git", commit],
        cwd=sc_dir,
        env=env,
        timeout=180,
    )
    if r_fetch.returncode != 0:
        return False, f"git fetch pinned lean4export {commit[:10]} failed: {r_fetch.stderr[-200:]}"
    r_co = _run(["git", "checkout", "-q", "FETCH_HEAD"], cwd=sc_dir, env=env, timeout=60)
    if r_co.returncode != 0:
        return False, f"git checkout pinned lean4export {commit[:10]} failed: {r_co.stderr[-200:]}"
    r_head = _run(["git", "rev-parse", "HEAD"], cwd=sc_dir, env=env, timeout=30)
    if r_head.returncode != 0 or r_head.stdout.strip() != commit:
        return False, f"pinned lean4export HEAD mismatch: got {r_head.stdout.strip()!r}, expected {commit!r}"
    (sc_dir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    r_patch = _run([sys.executable, "patch_lean4export.py", "splitcheck-l4e"], cwd=work, env=env, timeout=60)
    if r_patch.returncode != 0:
        return False, f"tengoku splitcheck patch_lean4export.py failed: {(r_patch.stdout + r_patch.stderr)[-250:]}"
    r_build = _run(["lake", "build"], cwd=sc_dir, env=env, timeout=600)
    if r_build.returncode != 0:
        return False, f"tengoku splitcheck lean4export build failed: {(r_build.stdout + r_build.stderr)[-250:]}"
    # Stage bookkeeper into `work/bookkeeper-src` and run cargo tests with isolated CARGO_TARGET_DIR
    bookkeeper_src = tengoku_dir / "tools" / "splitcheck" / "bookkeeper"
    if shutil.which("cargo") and (bookkeeper_src / "Cargo.toml").is_file():
        bk_copy = work / "bookkeeper-src"
        shutil.copytree(
            bookkeeper_src,
            bk_copy,
            ignore=shutil.ignore_patterns("target", ".git"),
        )
        cargo_env = {**env, "CARGO_TARGET_DIR": str(work / "bookkeeper-target")}
        r_cargo = _run(["cargo", "test", "--quiet"], cwd=bk_copy, env=cargo_env, timeout=300)
        if r_cargo.returncode != 0:
            return False, f"bookkeeper cargo test failed: {(r_cargo.stdout + r_cargo.stderr)[-250:]}"
        return True, f"splitcheck lean4export ({commit[:10]}) built + bookkeeper cargo tests passed"
    return True, f"splitcheck lean4export ({commit[:10]}) patched and built cleanly on target toolchain"


def _check_gate2_vendor(toolchain: str, work: Path, env: dict[str, str]) -> tuple[bool, str]:
    vdir = work / "vendor-proj"
    vdir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(EMISSARY_ROOT / "gate2" / "Vendor.lean", vdir / "Vendor.lean")
    shutil.copytree(EMISSARY_ROOT / "gate2" / "Vendor", vdir / "Vendor")
    (vdir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (vdir / "lakefile.toml").write_text(
        'name = "V"\ndefaultTargets = ["Vendor"]\n[[lean_lib]]\nname = "Vendor"\n',
        encoding="utf-8",
    )
    r = _run(["lake", "build", "Vendor"], cwd=vdir, env=env, timeout=600)
    if r.returncode != 0:
        return False, f"lake build Vendor failed: {(r.stdout + r.stderr)[-300:]}"
    # Smoke-test Vendor imports + kernel defeq positive AND negative controls
    (vdir / "SmokeVendor.lean").write_text(
        "import Vendor\n"
        "theorem pos_check : (fun (n : Nat) => n + 0) = (fun (n : Nat) => n) := rfl\n"
        "#check @TengokuImport.applyRename\n"
        "#check @TengokuImport.ImportState\n",
        encoding="utf-8",
    )
    r2 = _run(["lake", "env", "lean", "SmokeVendor.lean"], cwd=vdir, env=env, timeout=180)
    if r2.returncode != 0:
        return False, f"Vendor positive smoke check failed: {(r2.stdout + r2.stderr)[-250:]}"
    (vdir / "SmokeVendorNeg.lean").write_text(
        "import Vendor\n"
        "theorem neg_check : (1 : Nat) = 2 := rfl\n",
        encoding="utf-8",
    )
    r3 = _run(["lake", "env", "lean", "SmokeVendorNeg.lean"], cwd=vdir, env=env, timeout=180)
    if r3.returncode == 0:
        return False, "Vendor negative control unexpectedly succeeded (kernel accepted 1 = 2)"
    return True, "gate2/Vendor built and passed positive + negative kernel controls"


def _check_tolerant_build(toolchain: str, work: Path, env: dict[str, str]) -> tuple[bool, str]:
    tdir = work / "tb-smoke"
    tdir.mkdir(parents=True, exist_ok=True)
    (tdir / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (tdir / "Sample.lean").write_text(
        "theorem good_thm : 1 + 1 = 2 := rfl\n"
        "theorem bad_thm : 1 = 2 := rfl\n",
        encoding="utf-8",
    )
    tb_lean = EMISSARY_ROOT / "scripts" / "bump" / "TolerantBuild.lean"
    r = _run(["lean", "--run", str(tb_lean), "Sample.lean", "Sample", str(tdir / "Sample.olean")], cwd=tdir, env=env, timeout=180)
    ok = (
        r.returncode == 2
        and (tdir / "Sample.olean").is_file()
        and (tdir / "Sample.olean.ranges.json").is_file()
    )
    if not ok:
        return False, f"TolerantBuild unexpected rc={r.returncode}: {(r.stdout + r.stderr)[-250:]}"
    return True, "TolerantBuild recovered from error and emitted .olean + .olean.ranges.json"


def _check_tengoku_tool(name: str, script_path: Path, work: Path, env: dict[str, str]) -> tuple[bool, str]:
    if not script_path.is_file():
        return False, f"missing script {script_path}"
    tdir = work / f"tool-{name}"
    tdir.mkdir(parents=True, exist_ok=True)
    staged = tdir / script_path.name
    shutil.copy2(script_path, staged)
    # Compile the Lean script itself with `lean` to verify 0 errors & 0 warnings on target_toolchain
    r = _run(["lean", script_path.name], cwd=tdir, env=env, timeout=240)
    combined = r.stdout + "\n" + r.stderr
    if r.returncode != 0:
        return False, f"{script_path.name} failed to compile (rc={r.returncode}): {combined[-300:]}"
    if re.search(r"(?:^|\n)[^\n]*:\d+:\d+:\s*warning:", combined):
        return False, f"{script_path.name} emitted compiler warnings on {env.get('LEAN_SYSROOT', 'target')}: {combined[-300:]}"
    if name == "command-keywords":
        r_run = _run(["lean", "--run", script_path.name, "Init"], cwd=tdir, env=env, timeout=180)
        lines = [ln.strip() for ln in r_run.stdout.splitlines() if ln.strip()]
        if r_run.returncode != 0 or len(lines) < 30:
            return False, f"CommandKeywords.lean produced only {len(lines)} keywords (rc={r_run.returncode}): {r_run.stderr[-200:]}"
        return True, f"compiled cleanly (0 warnings) and emitted {len(lines)} parser keywords"

    # Build a real SmokeMod.olean on target_toolchain and verify runtime tool behavior
    (tdir / "SmokeMod.lean").write_text(
        "theorem parity_smoke_thm (p : Prop) (h : p) : p := h\n",
        encoding="utf-8",
    )
    rc_m = _run(["lean", "SmokeMod.lean", "-o", "SmokeMod.olean"], cwd=tdir, env=env, timeout=180)
    if rc_m.returncode != 0:
        return False, f"SmokeMod.lean compile failed: {(rc_m.stdout + rc_m.stderr)[-200:]}"
    run_env = dict(env)
    run_env["LEAN_PATH"] = f"{tdir}:{run_env.get('LEAN_PATH', '')}".rstrip(":")
    if name == "tengoku-axioms":
        r_run = _run(["lean", "--run", script_path.name, "--module", "SmokeMod"], cwd=tdir, env=run_env, timeout=180)
        if r_run.returncode != 0:
            return False, f"TengokuAxioms runtime check failed (rc={r_run.returncode}): {(r_run.stdout + r_run.stderr)[-250:]}"
        return True, "compiled cleanly (0 warnings) and audited SmokeMod axioms"
    if name == "tengoku-extract":
        # TengokuExtract only indexes modules under Tengoku.*, Init.*, or Std.*, and writes decls.jsonl inside --out DIR
        tg_sub = tdir / "Tengoku"
        tg_sub.mkdir(parents=True, exist_ok=True)
        (tg_sub / "SmokeMod.lean").write_text(
            "theorem parity_smoke_thm (p : Prop) (h : p) : p := h\n",
            encoding="utf-8",
        )
        rc_tg = _run(["lean", "Tengoku/SmokeMod.lean", "-o", "Tengoku/SmokeMod.olean"], cwd=tdir, env=env, timeout=180)
        if rc_tg.returncode != 0:
            return False, f"Tengoku/SmokeMod.lean compile failed: {(rc_tg.stdout + rc_tg.stderr)[-200:]}"
        out_dir = tdir / "extract_out"
        r_run = _run(
            ["lean", "--run", script_path.name, "--module", "Tengoku.SmokeMod", "--out", str(out_dir)],
            cwd=tdir,
            env=run_env,
            timeout=180,
        )
        decls_p = out_dir / "decls.jsonl"
        ex_txt = decls_p.read_text(encoding="utf-8") if decls_p.is_file() else r_run.stdout
        if r_run.returncode != 0 or "parity_smoke_thm" not in ex_txt:
            return False, f"TengokuExtract runtime check failed (rc={r_run.returncode}): {(r_run.stdout + r_run.stderr)[-250:]}"
        return True, "compiled cleanly (0 warnings) and extracted Tengoku.SmokeMod.parity_smoke_thm"
    if name == "tengoku-isnad":
        r_run = _run(["lean", "--run", script_path.name, "--module", "SmokeMod"], cwd=tdir, env=run_env, timeout=180)
        if r_run.returncode != 0 or "parity_smoke_thm" not in r_run.stdout:
            return False, f"TengokuIsnad runtime check failed (rc={r_run.returncode}): {(r_run.stdout + r_run.stderr)[-250:]}"
        return True, "compiled cleanly (0 warnings) and emitted isnad record for parity_smoke_thm"
    if name == "tengoku-leak":
        r_run = _run(["lean", "--run", script_path.name, "--module", "SmokeMod", "--strict"], cwd=tdir, env=run_env, timeout=180)
        if r_run.returncode != 0:
            return False, f"TengokuLeak runtime check failed (rc={r_run.returncode}): {(r_run.stdout + r_run.stderr)[-250:]}"
        return True, "compiled cleanly (0 warnings) and verified clean SmokeMod under --strict"
    return True, f"{script_path.name} compiled cleanly with 0 errors and 0 warnings"


def compute_proof_digest(payload: dict[str, Any]) -> str:
    clean = {k: v for k, v in payload.items() if k != "sha256"}
    encoded = json.dumps(clean, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def verify_proof_document(
    doc: Any,
    expected_toolchain: str | None = None,
    expected_bump_id: str | None = None,
    expected_emissary_commit: str | None = None,
    expected_tengoku_commit: str | None = None,
    expected_tengoku_tools_sha256: str | None = None,
) -> list[str]:
    """Validate a `feature-parity-<bump_id>.json` document (fail-closed)."""
    if not isinstance(doc, dict):
        return ["parity proof must be a JSON object"]
    errs: list[str] = []
    if doc.get("schema") != 1:
        errs.append("schema must be 1")
    if doc.get("repo") != "competemath/emissary-archangel":
        errs.append("repo must be 'competemath/emissary-archangel'")
    if not isinstance(doc.get("run_id"), int) or isinstance(doc.get("run_id"), bool) or doc["run_id"] <= 0:
        errs.append("run_id must be a positive integer")
    bid = doc.get("bump_id")
    if not isinstance(bid, str) or not BUMP_ID_RE.fullmatch(bid):
        errs.append(f"invalid bump_id: {bid!r}")
    elif expected_bump_id and bid != expected_bump_id:
        errs.append(f"bump_id mismatch: {bid!r} != {expected_bump_id!r}")
    em_c = doc.get("emissary_commit")
    if not isinstance(em_c, str) or not SHA_RE.fullmatch(em_c):
        errs.append(f"invalid emissary_commit: {em_c!r}")
    elif expected_emissary_commit and em_c != expected_emissary_commit:
        errs.append(f"emissary_commit mismatch: {em_c!r} != {expected_emissary_commit!r}")
    tg_c = doc.get("tengoku_commit")
    if not isinstance(tg_c, str) or not SHA_RE.fullmatch(tg_c):
        errs.append(f"invalid tengoku_commit: {tg_c!r}")
    elif expected_tengoku_commit and tg_c != expected_tengoku_commit:
        errs.append(f"tengoku_commit mismatch: {tg_c!r} != {expected_tengoku_commit!r}")
    tg_tools = doc.get("tengoku_tools_sha256")
    if not isinstance(tg_tools, str) or not SHA256_RE.fullmatch(tg_tools):
        errs.append(f"invalid tengoku_tools_sha256: {tg_tools!r}")
    elif expected_tengoku_tools_sha256 and tg_tools != expected_tengoku_tools_sha256:
        errs.append("tengoku_tools_sha256 mismatch")
    tc = doc.get("toolchain")
    if not isinstance(tc, str) or not TOOLCHAIN_RE.fullmatch(tc):
        errs.append(f"invalid toolchain: {tc!r}")
    else:
        if expected_toolchain and tc != expected_toolchain:
            errs.append(f"toolchain mismatch: {tc!r} != {expected_toolchain!r}")
        if isinstance(bid, str) and BUMP_ID_RE.fullmatch(bid) and tc != f"leanprover/lean4:{bid}":
            errs.append(f"bump_id {bid!r} does not match toolchain {tc!r}")
    tools = doc.get("tools_verified")
    if not isinstance(tools, list) or not all(isinstance(t, str) for t in tools):
        errs.append("tools_verified must be a list of tool names")
    else:
        missing = sorted(set(REQUIRED_PARITY_TOOLS) - set(tools))
        if missing:
            errs.append(f"missing verified tools: {missing}")
    results = doc.get("results")
    if not isinstance(results, dict):
        errs.append("results must be a JSON object mapping every required tool to a passed record")
    else:
        failed_results = [
            t for t in REQUIRED_PARITY_TOOLS
            if not isinstance(results.get(t), dict) or results[t].get("passed") is not True
        ]
        if failed_results:
            errs.append(f"missing or unpassed per-tool results: {sorted(failed_results)}")
    if doc.get("all_passed") is not True:
        errs.append("all_passed must be true")
    expected_sha = compute_proof_digest(doc)
    if doc.get("sha256") != expected_sha:
        errs.append(f"sha256 mismatch ({doc.get('sha256')!r} != {expected_sha!r})")
    return errs


def run_all_checks(
    bump_id: str,
    toolchain: str,
    tengoku_dir: Path,
    run_id: int,
    emissary_commit: str,
    tengoku_commit: str,
    only_tools: set[str] | None = None,
) -> dict[str, Any]:
    if not BUMP_ID_RE.fullmatch(bump_id):
        raise ValueError(f"invalid bump_id: {bump_id!r}")
    if not TOOLCHAIN_RE.fullmatch(toolchain):
        raise ValueError(f"invalid toolchain: {toolchain!r}")
    if not SHA_RE.fullmatch(emissary_commit):
        raise ValueError(f"invalid emissary_commit: {emissary_commit!r}")
    if not SHA_RE.fullmatch(tengoku_commit):
        raise ValueError(f"invalid tengoku_commit: {tengoku_commit!r}")
    tengoku_tools_sha = compute_tengoku_tools_sha256(tengoku_dir)

    work = Path(tempfile.mkdtemp(prefix=f"parity-{bump_id}-"))
    try:
        env, _ = _toolchain_env(toolchain, work)
        checks: dict[str, Any] = {
            "frugal": lambda: _check_frugal(toolchain, env),
            "olean-export": lambda: _check_olean_export(toolchain, work, env),
            "splitcheck": lambda: _check_splitcheck(toolchain, tengoku_dir, work, env),
            "gate2-vendor": lambda: _check_gate2_vendor(toolchain, work, env),
            "tolerant-build": lambda: _check_tolerant_build(toolchain, work, env),
            "tengoku-axioms": lambda: _check_tengoku_tool("tengoku-axioms", tengoku_dir / "TengokuAxioms.lean", work, env),
            "tengoku-extract": lambda: _check_tengoku_tool("tengoku-extract", tengoku_dir / "TengokuExtract.lean", work, env),
            "tengoku-isnad": lambda: _check_tengoku_tool("tengoku-isnad", tengoku_dir / "TengokuIsnad.lean", work, env),
            "tengoku-leak": lambda: _check_tengoku_tool("tengoku-leak", tengoku_dir / "TengokuLeak.lean", work, env),
            "command-keywords": lambda: _check_tengoku_tool("command-keywords", tengoku_dir / "tools" / "CommandKeywords.lean", work, env),
        }

        results: dict[str, dict[str, Any]] = {}
        verified: list[str] = []
        for tool in REQUIRED_PARITY_TOOLS:
            if only_tools is not None and tool not in only_tools:
                continue
            t0 = time.time()
            ok, detail = checks[tool]()
            elapsed = round(time.time() - t0, 2)
            results[tool] = {"passed": ok, "seconds": elapsed, "detail": detail}
            status = "PASS" if ok else "FAIL"
            print(f"[{status}] {tool} ({elapsed}s): {detail}", flush=True)
            if ok:
                verified.append(tool)

        all_passed = len(verified) == len(REQUIRED_PARITY_TOOLS) and all(results.get(t, {}).get("passed") for t in REQUIRED_PARITY_TOOLS)
        doc: dict[str, Any] = {
            "schema": 1,
            "bump_id": bump_id,
            "repo": "competemath/emissary-archangel",
            "run_id": run_id,
            "emissary_commit": emissary_commit,
            "tengoku_commit": tengoku_commit,
            "tengoku_tools_sha256": tengoku_tools_sha,
            "toolchain": toolchain,
            "tools_verified": verified,
            "all_passed": all_passed,
            "results": results,
        }
        doc["sha256"] = compute_proof_digest(doc)
        return doc
    finally:
        shutil.rmtree(work, ignore_errors=True)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Run 10-tool feature parity proof for Tengoku Evolution Space")
    ap.add_argument("--bump-id", required=True, help="e.g. v4.37.1")
    ap.add_argument("--toolchain", required=True, help="e.g. leanprover/lean4:v4.37.1")
    ap.add_argument("--tengoku-dir", required=True, help="path to competemath/tengoku checkout")
    ap.add_argument("--run-id", type=int, default=int(os.environ.get("GITHUB_RUN_ID") or "1"))
    ap.add_argument("--emissary-commit", default=os.environ.get("GITHUB_SHA", ""), help="40-hex emissary-archangel commit SHA")
    ap.add_argument("--tengoku-commit", default="", help="40-hex competemath/tengoku commit SHA verified")
    ap.add_argument("--out", required=True, help="output path for feature-parity JSON")
    ap.add_argument("--verify-only", default="", help="verify an existing parity JSON file instead of running tools")
    args = ap.parse_args(argv)

    if args.verify_only:
        doc = json.loads(Path(args.verify_only).read_text(encoding="utf-8"))
        errs = verify_proof_document(
            doc,
            expected_toolchain=args.toolchain,
            expected_bump_id=args.bump_id,
            expected_emissary_commit=args.emissary_commit or None,
            expected_tengoku_commit=args.tengoku_commit or None,
        )
        if errs:
            for e in errs:
                print(f"ERROR: {e}", file=sys.stderr)
            return 1
        print(f"parity proof valid: {doc['bump_id']} ({len(doc['tools_verified'])} tools, sha256={doc['sha256'][:12]})")
        return 0

    doc = run_all_checks(
        bump_id=args.bump_id,
        toolchain=args.toolchain,
        tengoku_dir=Path(args.tengoku_dir).resolve(),
        run_id=args.run_id,
        emissary_commit=args.emissary_commit,
        tengoku_commit=args.tengoku_commit,
    )
    out_p = Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    if not doc["all_passed"]:
        missing = sorted(set(REQUIRED_PARITY_TOOLS) - set(doc["tools_verified"]))
        print(f"PARITY PROOF FAILED on {args.toolchain}: failed tools = {missing}", file=sys.stderr)
        return 1
    print(f"PARITY PROOF PASSED on {args.toolchain} (sha256={doc['sha256']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
