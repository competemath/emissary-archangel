#!/usr/bin/env python3
"""Zero-trust Google Colab Pro (or untrusted workstation) worker for Tengoku Evolution Space.

SECURITY INVARIANT:
  This script NEVER asks for, reads, or uses any GitHub write token, GitHub App private key, or
  signing credential. It reads ONLY public repositories and public artifacts, and emits ONLY
  small plain-text unified `.patch` + `.meta.json` files validated against `safe_patch.py` —
  NEVER `.olean` binaries, NEVER archives, NEVER workflow/CI edits.

  Every emitted patch is independently re-validated, compiled from scratch inside GitHub Actions
  (`unshare --net` / no secrets), kernel-checked by Gate 2 (`Vendor`), attested by GitHub OIDC SLSA,
  and audited by Rust `nanoda` + `bookkeeper` before anything can enter `evolution/*` or `main`.

Modes:
  1. `repair-residuals`: Clone a library at its pinned commit, retarget to `target_toolchain`, run
     high-RAM stepped mechanical repair + portfolio (plus optional frugal OOM fallback), filter diff
     to modules that compiled cleanly, validate via `safe_patch.py`, and emit `<bump_id>/<key>.patch`
     + `<bump_id>/<key>.meta.json` for PR submission to `competemath/dead-drop/patches/<bump_id>/`.
  2. `parity-check`: Run `scripts/evolution/parity_proof.py` locally on `target_toolchain` to test
     all 10 Tengoku/Emissary tools (including `frugal`, `olean-export`, `splitcheck`, `gate2-vendor`).
  3. `shadow-audit`: Inspect a public `evolution/*` branch checkout against `main` manifests and
     emit prioritized `residuals.json` (sorted by missing theorem count) for rapid triage.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import safe_patch  # noqa: E402

SECURITY_BANNER = (
    "============================================================================\n"
    "TENGOKU EVOLUTION — ZERO-TRUST COLAB WORKER\n"
    "  * NEVER paste GitHub write tokens, App keys, or Tengoku secrets here.\n"
    "  * Output is strictly plain-text .lean unified diffs (.patch + .meta.json).\n"
    "  * CI recompiles, Gate-2 kernel-verifies, and SLSA-attests everything fresh.\n"
    "============================================================================"
)


FORBIDDEN_ENV_VARS: tuple[str, ...] = (
    "GITHUB_TOKEN",
    "GH_TOKEN",
    "ACTIONS_RUNTIME_TOKEN",
    "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
    "GITHUB_PRIVATE_KEY",
    "GITHUB_APP_PRIVATE_KEY",
    "TENGOKU_TOKEN",
    "INTAKE_APP_KEY",
    "DEAD_DROP_LEDGER_TOKEN",
    "EMISSARY_TOKEN",
)

SAFE_SUBPROCESS_ENV_KEYS: frozenset[str] = frozenset(
    {
        "PATH",
        "HOME",
        "USER",
        "LOGNAME",
        "SHELL",
        "TMPDIR",
        "TEMP",
        "TMP",
        "LANG",
        "LC_ALL",
        "LC_CTYPE",
        "ELAN_HOME",
        "LEAN_PATH",
        "CARGO_HOME",
        "RUSTUP_HOME",
        "XDG_CACHE_HOME",
        "XDG_CONFIG_HOME",
        "TERM",
    }
)


def _scrubbed_env(isolated_home: Path | None = None) -> dict[str, str]:
    """Return a minimal allowlisted environment for untrusted library build subprocesses.

    Explicitly disables Git global/system config and credential helpers and isolates `HOME`
    (preserving `ELAN_HOME` so installed Lean toolchains remain reachable) so untrusted builds
    can never read `~/.gitconfig`, `~/.git-credentials`, or user tokens.
    """
    env = {k: v for k, v in os.environ.items() if k in SAFE_SUBPROCESS_ENV_KEYS}
    elan_home = env.get("ELAN_HOME") or str(Path.home() / ".elan")
    env["ELAN_HOME"] = elan_home
    if isolated_home is not None:
        isolated_home.mkdir(parents=True, exist_ok=True)
        env["HOME"] = str(isolated_home)
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_ASKPASS"] = "/bin/true"
    return env


def _sh(
    cmd: list[str],
    cwd: Path | None = None,
    check: bool = True,
    isolated_home: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=_scrubbed_env(isolated_home=isolated_home),
        capture_output=True,
        text=True,
        shell=False,
        check=False,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(f"command failed ({proc.returncode}): {' '.join(cmd[:6])}\n{(proc.stdout + proc.stderr)[-800:]}")
    return proc


def _check_no_privileged_env() -> None:
    """Refuse to run if a user accidentally exported any GitHub/Tengoku/Emissary credential into Colab."""
    leaked = [k for k in FORBIDDEN_ENV_VARS if os.environ.get(k, "").strip()]
    if leaked:
        raise SystemExit(
            f"REFUSED: privileged credential env var(s) detected in untrusted worker environment: {leaked}. "
            "Never place GitHub tokens, Actions tokens, or App keys in Colab!"
        )


def emit_validated_patch_drop(
    lib_dir: Path,
    out_dir: Path,
    bump_id: str,
    source_key: str,
    base_commit: str,
    target_toolchain: str,
    allowed_roots: list[str],
    rescued_files: list[str],
    rescued_modules: list[str],
    generator: str = "colab-pro-evolution-worker/1",
) -> tuple[Path, Path]:
    """Generate a validated `<bump_id>/<key>.patch` + `<bump_id>/<key>.meta.json` pair from `git diff` in `lib_dir`."""
    if not rescued_files or not rescued_modules:
        raise ValueError("nothing rescued: refusing to emit an empty patch drop")
    proc = _sh(["git", "diff", "--no-ext-diff", "--no-renames", "--", *rescued_files], cwd=lib_dir)
    diff_bytes = proc.stdout.encode("utf-8")
    touched, errs = safe_patch.validate_patch_bytes(diff_bytes, allowed_roots=allowed_roots, ctx=f"{source_key}.patch")
    if errs:
        raise ValueError("generated diff failed zero-trust safe_patch check:\n  " + "\n  ".join(errs))

    drop_dir = out_dir / bump_id
    drop_dir.mkdir(parents=True, exist_ok=True)
    patch_path = drop_dir / f"{source_key}.patch"
    meta_path = drop_dir / f"{source_key}.meta.json"
    patch_path.write_bytes(diff_bytes)

    digest = hashlib.sha256(diff_bytes).hexdigest()
    meta = {
        "version": 1,
        "bump_id": bump_id,
        "source": source_key,
        "base_commit": base_commit,
        "target_toolchain": target_toolchain,
        "patch_sha256": digest,
        "rescued_modules": sorted(set(rescued_modules)),
        "generator": generator[:120],
    }
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")

    _, _, verify_errs = safe_patch.validate_patch_drop(
        patch_path=patch_path,
        meta_path=meta_path,
        expected_bump_id=bump_id,
        expected_source=source_key,
        expected_base_commit=base_commit,
        expected_toolchain=target_toolchain,
        allowed_roots=allowed_roots,
    )
    if verify_errs:
        patch_path.unlink(missing_ok=True)
        meta_path.unlink(missing_ok=True)
        raise ValueError("post-write drop validation failed:\n  " + "\n  ".join(verify_errs))
    return patch_path, meta_path


def _module_to_rel_path(mod: str) -> str:
    parts = [m.group(0).strip("«»") for m in re.finditer(r"«[^»]*»|[^.]+", mod)]
    return "/".join(parts) + ".lean"


def _validated_subpath(base: Path, name: str) -> Path:
    if not re.fullmatch(r"[A-Za-z0-9._-]{1,120}", name) or ".." in name:
        raise ValueError(f"unsafe directory component: {name!r}")
    target = (base / name).resolve()
    base_res = base.resolve()
    if target != base_res and base_res not in target.parents:
        raise ValueError(f"path escapes base directory: {name!r}")
    return target


def run_repair_residuals(args: argparse.Namespace) -> int:
    if not safe_patch.BUMP_ID_RE.fullmatch(args.bump_id):
        raise SystemExit(f"invalid --bump-id: {args.bump_id!r}")
    if not safe_patch.TOOLCHAIN_RE.fullmatch(args.toolchain):
        raise SystemExit(f"invalid --toolchain: {args.toolchain!r}")
    bump_id = args.bump_id
    toolchain = args.toolchain
    jobs = max(1, min(64, int(args.jobs)))
    timeout_min = max(1, min(360, int(args.timeout_min)))
    repair_rounds = max(0, min(20, int(args.repair_rounds)))
    portfolio_rounds = max(0, min(20, int(args.portfolio_rounds)))
    frugal_fallback = args.frugal_fallback if args.frugal_fallback in ("off", "auto", "on") else "auto"

    sources_doc = json.loads((ROOT / "sources.json").read_text(encoding="utf-8"))["sources"]
    key = args.key
    target_modules: list[str] = [m.strip() for m in args.modules.split(",") if m.strip()]

    if args.residuals:
        res_doc = json.loads(Path(args.residuals).resolve().read_text(encoding="utf-8"))
        entries = res_doc.get("residuals") or []
        if not key and entries:
            key = entries[0]["source"]
        if not target_modules:
            for item in entries:
                if item.get("source") == key:
                    target_modules = list(item.get("failed_modules") or [])
                    break

    if not key or not safe_patch.KEY_RE.fullmatch(key):
        raise SystemExit(f"unknown or missing library key {key!r} (must exist in sources.json)")
    # Resolve canonical key and metadata from sources.json via allowlist lookup (zero raw CLI string flows to subprocess)
    canonical_key: str | None = None
    meta: dict[str, Any] | None = None
    for reg_key, reg_meta in sources_doc.items():
        if reg_key == key and isinstance(reg_meta, dict):
            canonical_key = reg_key
            meta = reg_meta
            break
    if canonical_key is None or meta is None:
        raise SystemExit(f"unknown or missing library key {key!r} (must exist in sources.json)")
    key = canonical_key
    repo_url = str(meta["repo"])
    commit = str(meta["commit"])
    if not safe_patch.SHA_RE.fullmatch(commit):
        raise SystemExit(f"sources.json[{key}] has invalid commit SHA {commit!r}")
    roots = [str(r) for r in (meta.get("roots") or []) if isinstance(r, str) and re.fullmatch(r"[A-Za-z0-9_.-]+", r)]
    if not roots:
        raise SystemExit(f"sources.json[{key}] has no valid roots")

    work_base = Path(args.work_dir).resolve()
    work_base.mkdir(parents=True, exist_ok=True)
    work = _validated_subpath(work_base, f"{bump_id}-{key}")
    work.mkdir(parents=True, exist_ok=True)
    iso_home = work / ".isolated-home"
    lib_dir = work / "lib"
    if not lib_dir.exists():
        _sh(["git", "clone", "--filter=blob:none", repo_url, "lib"], cwd=work, isolated_home=iso_home)
    _sh(["git", "checkout", "-f", commit], cwd=lib_dir, isolated_home=iso_home)

    sub = str(meta.get("subdir") or "").strip("/")
    if sub:
        if ".." in sub.split("/") or not re.fullmatch(r"[A-Za-z0-9_./-]+", sub):
            raise SystemExit(f"sources.json[{key}] has invalid subdir {sub!r}")
        proj_rel = f"lib/{sub}"
        proj_dir = (work / proj_rel).resolve()
    else:
        proj_rel = "lib"
        proj_dir = lib_dir

    # Link configured `srcdir` modules into the project layout (matching bump-library.yml / bump-sharded.yml)
    _sh([sys.executable, str(ROOT / "scripts" / "bump" / "link_srcdir.py"), key, proj_rel], cwd=work, isolated_home=iso_home)

    # Retarget to target Mathlib/toolchain using existing factory script (relative paths under cwd=work)
    _sh(
        [
            sys.executable,
            str(ROOT / "scripts" / "trial-library-build.py"),
            "retarget",
            proj_rel,
            bump_id,
            toolchain,
        ],
        cwd=work,
        isolated_home=iso_home,
    )
    _sh([sys.executable, str(ROOT / "scripts" / "bump" / "lake_fetch.py"), proj_rel], cwd=work, isolated_home=iso_home)

    roots_csv = ",".join(roots)
    target_mod_set = set(target_modules)

    # Build full roots in topological order so dependency closures are always satisfied;
    # emitted diff is filtered strictly to newly rescued modules (and target_modules if specified).
    def run_tb(tag: str) -> dict[str, Any]:
        log_name = f"build-{tag}.log"
        rep_name = f"tb-{tag}.json"
        _sh(
            [
                sys.executable,
                str(ROOT / "scripts" / "bump" / "tolerant_build.py"),
                "--lib",
                proj_rel,
                "--roots",
                roots_csv,
                "--jobs",
                str(jobs),
                "--timeout",
                str(timeout_min),
                "--log",
                log_name,
                "--report",
                rep_name,
                "--cache",
                f"{proj_rel}/.bump-cache",
                "--frugal-fallback",
                frugal_fallback,
            ],
            cwd=work,
            isolated_home=iso_home,
        )
        return json.loads((work / rep_name).read_text(encoding="utf-8"))

    baseline = run_tb("s0")
    baseline_clean = {m for m, st in baseline["status"].items() if st.get("state") == "clean"}
    last_tag = "s0"
    (work / "moves.json").write_text('{"moves":{}}\n', encoding="utf-8")

    for r in range(1, repair_rounds + 1):
        out_name = f"repair-{r}.json"
        _sh(
            [
                sys.executable,
                str(ROOT / "scripts" / "bump" / "engine.py"),
                "repair",
                "--lib",
                proj_rel,
                "--log",
                f"build-{last_tag}.log",
                "--roots",
                roots_csv,
                "--moves",
                "moves.json",
                "--state",
                "state.json",
                "--round",
                str(r),
                "--out",
                out_name,
                "--deprecations",
            ],
            cwd=work,
            isolated_home=iso_home,
        )
        if not json.loads((work / out_name).read_text(encoding="utf-8")).get("changed"):
            break
        run_tb(f"r{r}")
        last_tag = f"r{r}"

    for p in range(1, portfolio_rounds + 1):
        out_name = f"portfolio-{p}.json"
        _sh(
            [
                sys.executable,
                str(ROOT / "scripts" / "bump" / "portfolio.py"),
                "apply",
                "--lib",
                proj_rel,
                "--log",
                f"build-{last_tag}.log",
                "--out",
                out_name,
            ],
            cwd=work,
            isolated_home=iso_home,
        )
        pd = json.loads((work / out_name).read_text(encoding="utf-8"))
        if pd.get("theorems_rewritten", 0) + pd.get("superfluous_tactics_deleted", 0) == 0:
            break
        run_tb(f"p{p}")
        last_tag = f"p{p}"

    final_rep = json.loads((work / f"tb-{last_tag}.json").read_text(encoding="utf-8"))
    final_clean = {m for m, st in final_rep["status"].items() if st.get("state") == "clean"}
    rescued_mods = sorted(final_clean - baseline_clean)
    if target_mod_set:
        rescued_mods = [m for m in rescued_mods if m in target_mod_set]
    if not rescued_mods:
        print(f"No additional modules rescued cleanly for {key} (baseline clean={len(baseline_clean)}, final={len(final_clean)}).")
        return 0

    rescued_files = [f for f in (_module_to_rel_path(m) for m in rescued_mods) if (proj_dir / f).is_file()]
    if len(rescued_files) > safe_patch.MAX_FILES_PER_PATCH:
        print(
            f"NOTE: capping emitted patch to {safe_patch.MAX_FILES_PER_PATCH} of {len(rescued_files)} rescued files "
            "(run another round after merging to ship remaining files)."
        )
        rescued_files = rescued_files[: safe_patch.MAX_FILES_PER_PATCH]
        keep_file_set = set(rescued_files)
        rescued_mods = [m for m in rescued_mods if _module_to_rel_path(m) in keep_file_set]

    patch_p, meta_p = emit_validated_patch_drop(
        lib_dir=proj_dir,
        out_dir=Path(args.out_dir).resolve(),
        bump_id=bump_id,
        source_key=key,
        base_commit=commit,
        target_toolchain=toolchain,
        allowed_roots=roots,
        rescued_files=rescued_files,
        rescued_modules=rescued_mods,
    )
    print(f"Rescued {len(rescued_mods)} module(s) for {key}:")
    print(f"  patch: {patch_p}")
    print(f"  meta:  {meta_p}")
    print("Open a PR to competemath/dead-drop placing those two files under patches/" + bump_id + "/.")
    return 0


def run_parity_check(args: argparse.Namespace) -> int:
    if not args.tengoku_dir:
        raise SystemExit("parity-check requires --tengoku-dir pointing to a competemath/tengoku checkout")
    tg_dir = Path(args.tengoku_dir).resolve()
    em_sha = _sh(["git", "rev-parse", "HEAD"], cwd=ROOT).stdout.strip()
    tg_sha = _sh(["git", "rev-parse", "HEAD"], cwd=tg_dir).stdout.strip()
    if not safe_patch.SHA_RE.fullmatch(em_sha) or not safe_patch.SHA_RE.fullmatch(tg_sha):
        raise SystemExit(f"could not resolve 40-hex commit SHAs (emissary={em_sha!r}, tengoku={tg_sha!r})")
    cmd = [
        sys.executable,
        str(HERE / "parity_proof.py"),
        "--toolchain",
        args.toolchain,
        "--bump-id",
        args.bump_id,
        "--tengoku-dir",
        str(tg_dir),
        "--emissary-commit",
        em_sha,
        "--tengoku-commit",
        tg_sha,
        "--out",
        args.out,
    ]
    return subprocess.run(cmd, env=_scrubbed_env(), check=False).returncode


def run_shadow_audit(args: argparse.Namespace) -> int:
    cmd = [
        sys.executable,
        str(HERE / "controller.py"),
        "residuals",
        "--tengoku-dir",
        args.tengoku_dir,
        "--base-ref",
        args.base_ref,
        "--evo-ref",
        args.evo_ref,
        "--bump-id",
        args.bump_id,
        "--out",
        args.out,
    ]
    return subprocess.run(cmd, env=_scrubbed_env(), check=False).returncode


def main(argv: list[str] | None = None) -> int:
    _check_no_privileged_env()
    print(SECURITY_BANNER)

    ap = argparse.ArgumentParser(description="Zero-trust Colab Pro Evolution Worker")
    sub = ap.add_subparsers(dest="mode", required=True)

    r = sub.add_parser("repair-residuals", help="High-RAM repair of failing residual modules -> plain-text .patch drop")
    r.add_argument("--bump-id", required=True, help="e.g. v4.37.1")
    r.add_argument("--toolchain", required=True, help="e.g. leanprover/lean4:v4.37.1")
    r.add_argument("--key", default="", help="registered source key from sources.json")
    r.add_argument("--residuals", default="", help="optional residuals.json from evolution-controller")
    r.add_argument("--modules", default="", help="optional comma-separated list of target modules")
    r.add_argument("--work-dir", default="/tmp/tengoku-colab-work")
    r.add_argument("--out-dir", default="dead-drop-patches")
    r.add_argument("--jobs", type=int, default=max(2, (os.cpu_count() or 4) // 2))
    r.add_argument("--timeout-min", type=int, default=60)
    r.add_argument("--repair-rounds", type=int, default=6)
    r.add_argument("--portfolio-rounds", type=int, default=4)
    r.add_argument("--frugal-fallback", default="auto", choices=["off", "auto", "on"])

    p = sub.add_parser("parity-check", help="Run full 10-tool feature parity proof locally on target_toolchain")
    p.add_argument("--bump-id", required=True)
    p.add_argument("--toolchain", required=True)
    p.add_argument("--tengoku-dir", default="")
    p.add_argument("--out", default="feature-parity.json")

    s = sub.add_parser("shadow-audit", help="Compute exact preservation and prioritized residuals.json from public git refs")
    s.add_argument("--bump-id", required=True)
    s.add_argument("--tengoku-dir", required=True)
    s.add_argument("--base-ref", default="origin/main")
    s.add_argument("--evo-ref", required=True)
    s.add_argument("--out", default="residuals.json")

    args = ap.parse_args(argv)
    if args.mode == "repair-residuals":
        return run_repair_residuals(args)
    if args.mode == "parity-check":
        return run_parity_check(args)
    return run_shadow_audit(args)


if __name__ == "__main__":
    sys.exit(main())
