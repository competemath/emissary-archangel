#!/usr/bin/env python3
"""build_rounds.py: a shard's build, then its repair rounds and portfolio rounds, inside the job's time (bump-shard.yml).

Every round edits sources (engine.py repair, portfolio.py apply) and rebuilds what the edits touch. Until 10 Nov 2026 the rounds
ran whatever the time: flt-anthropic's build-once job 28 (run 42678283150) built for 172 minutes, then its rounds took 163 more,
and the job ended 2 minutes inside its 345-minute limit. A job that runs out of time loses everything, and in a build-once also
the pack every later wave restores from.

Now every build gets the job's deadline (tolerant_build.py --deadline). A round that runs out of time is undone: before it starts,
the files it can change are saved (the job's own modules' sources and build outputs, their build-cache entries, the repair state),
and they are put back exactly, so the shard goes on with the last finished build, as if the round had never been tried. No guess
of how long a round takes is needed. A first build that runs out of time keeps what it built (modules it did not finish are left
unbuilt: no olean, no cache key) and no round is tried.

  build_rounds.py --lib DIR --roots R,R --modules build.txt [--own own.txt] --deadline EPOCH --timeout MIN --repair-rounds 4 --portfolio-rounds 3
Writes build-final.log, tb-final.json and rounds.json (what ran, what was undone) in the working directory.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tolerant_build as tb  # noqa: E402
from wave_pack import OUT  # noqa: E402

SUFFIXES = tb.SUFFIXES

OUT_OF_TIME = 3  # tolerant_build.py's exit when its deadline stopped it


class OutOfTime(Exception):
    """an edit (engine.py repair, portfolio.py apply) that the deadline stopped: the round is put back like one whose build ran out of time"""


def module_paths(lib: Path, roots: list[str], modules: list[str]) -> list[str]:
    """Every file a round can change for these modules, relative to the library: the source, everything Lean writes for it, its build-cache entry"""
    sources = tb.module_files(lib, roots, follow_imports=True)
    out: list[str] = []
    for m in modules:
        if m not in sources:
            raise SystemExit(f"pipeline error: {m} is in the module list but no source of it is found under {roots}: a round could edit it and it would not be put back")
        out.append(str(sources[m].relative_to(lib)))
        stem = OUT.joinpath(*tb.split_mod(m))
        out += [f"{stem}{s}" for s in SUFFIXES]
        out += [f".bump-cache/{m}.key", f".bump-cache/{m}.log.json"]
    return out


def linkable(rel: str) -> bool:
    """A build output: tolerant_build.py removes it before Lean writes a new one, so a hard link keeps the old content (a source or a cache entry is rewritten in place: copied)"""
    return rel.endswith(SUFFIXES) and rel.startswith(str(OUT) + "/")


def _keep(src: Path, dst: Path, rel: str) -> None:
    if linkable(rel):
        try:
            os.link(src, dst)
            return
        except OSError:  # another file system: a copy is as good, only slower
            pass
    shutil.copy2(src, dst)


def save(lib: Path, paths: list[str], extra: list[Path], into: Path) -> dict:
    """The files that exist now (build outputs by hard link, the rest copied), and the list of those that do not (a round may create them; putting back removes them).
    Hard links: a deep job's own build outputs are hundreds of MB and a shard's closure several GB, saved before each of up to 7 rounds."""
    if into.exists():
        shutil.rmtree(into)
    into.mkdir(parents=True)
    had: list[str] = []
    for rel in paths:
        f = lib / rel
        if f.exists():
            dst = into / "lib" / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            _keep(f, dst, rel)
            had.append(rel)
    kept_extra: list[str] = []
    for i, f in enumerate(extra):
        if f.exists():
            shutil.copy2(f, into / f"extra-{i}")
            kept_extra.append(str(f))
    manifest = {"paths": paths, "had": had, "extra": [str(f) for f in extra], "had_extra": kept_extra}
    (into / "manifest.json").write_text(json.dumps(manifest))
    return manifest


def put_back(lib: Path, into: Path) -> int:
    """The files exactly as save() found them: saved ones copied back, ones that did not exist removed. Returns how many files were restored or removed."""
    m = json.loads((into / "manifest.json").read_text())
    had, n = set(m["had"]), 0
    for rel in m["paths"]:
        f = lib / rel
        if rel in had:
            f.parent.mkdir(parents=True, exist_ok=True)
            if linkable(rel):
                f.unlink(missing_ok=True)
                _keep(into / "lib" / rel, f, rel)
            else:  # written back in place, through a symlink when it is one (a `srcdir` library links its sources): the link stays, the file it points to gets its text back
                shutil.copyfile(into / "lib" / rel, f)
            n += 1
        elif f.exists() or f.is_symlink():
            f.unlink()
            n += 1
    had_extra = set(m["had_extra"])
    for i, name in enumerate(m["extra"]):
        f = Path(name)
        if name in had_extra:
            shutil.copy2(into / f"extra-{i}", f)
        else:
            f.unlink(missing_ok=True)
    return n


def run_rounds(build, edit, snapshot, restore, repair_rounds: int, portfolio_rounds: int, clock=time.time, deadline: float = 0) -> dict:
    """The round loop. build(name) -> exit code (0, or OUT_OF_TIME); edit(kind, n, last) -> True when it changed a source; snapshot() before a round, restore() after one that ran out of time.
    Returns {"last": the name of the last finished build, "rounds": [...], "stopped": None | where the deadline stopped the work}."""
    log: list[dict] = []
    rc = build("s0")
    if rc not in (0, OUT_OF_TIME):
        raise SystemExit(f"tolerant_build failed with exit {rc} on the first build")
    if rc == OUT_OF_TIME:
        return {"last": "s0", "rounds": log, "stopped": "s0: the first build ran out of time; what it finished is kept, no round is tried"}
    last = "s0"
    for kind, count, prefix in (("repair", repair_rounds, "r"), ("portfolio", portfolio_rounds, "p")):
        for n in range(1, count + 1):
            if deadline and clock() >= deadline:
                return {"last": last, "rounds": log, "stopped": f"{kind} {n}: not started, the deadline has passed"}
            snapshot()
            t0 = clock()
            try:
                changed = edit(kind, n, last)
            except OutOfTime:
                restore()
                log.append({"round": f"{prefix}{n}", "changed": True, "undone": True, "minutes": round((clock() - t0) / 60, 1)})
                return {"last": last, "rounds": log, "stopped": f"{kind} {n}: its edit ran out of time and was undone; the shard keeps build {last}"}
            if not changed:
                log.append({"round": f"{prefix}{n}", "changed": False})
                break
            rc = build(f"{prefix}{n}")
            if rc not in (0, OUT_OF_TIME):
                raise SystemExit(f"tolerant_build failed with exit {rc} in round {prefix}{n}")
            if rc == OUT_OF_TIME:
                restore()
                log.append({"round": f"{prefix}{n}", "changed": True, "undone": True, "minutes": round((clock() - t0) / 60, 1)})
                return {"last": last, "rounds": log, "stopped": f"{kind} {n}: ran out of time and was undone; the shard keeps build {last}"}
            log.append({"round": f"{prefix}{n}", "changed": True, "minutes": round((clock() - t0) / 60, 1)})
            last = f"{prefix}{n}"
    return {"last": last, "rounds": log, "stopped": None}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--roots", required=True)
    ap.add_argument("--modules", required=True, help="build.txt")
    ap.add_argument("--own", default="", help="own.txt of a build-once job (only these are built, edited and saved)")
    ap.add_argument("--deadline", type=float, required=True, help="epoch seconds by which every build of this step is done")
    ap.add_argument("--timeout", required=True, help="minutes per module")
    ap.add_argument("--repair-rounds", type=int, default=4)
    ap.add_argument("--portfolio-rounds", type=int, default=3)
    ap.add_argument("--snapshot", default="../round-snapshot")
    ap.add_argument("--frugal-fallback", default="off")
    ap.add_argument("--frugal-bin", default="", help="optional path to compiled frugal binary (defaults to $FRUGAL_BIN)")
    ap.add_argument("--colab-patch", default="", help="optional zero-trust Colab rescue patch drop (<bump_id>/<key>@<sha256>)")
    ap.add_argument("--colab-reserve-min", type=float, default=15.0, help="minutes reserved before --deadline for Colab rescue when --colab-patch is set")
    ap.add_argument("--key", default="", help="registered source key (used with --colab-patch)")
    ap.add_argument("--toolchain", default="", help="target Lean toolchain (used with --colab-patch)")
    a = ap.parse_args()
    if a.frugal_fallback not in ("off", "auto", "on"):
        raise SystemExit(f"build_rounds: --frugal-fallback must be off, auto, or on, got {a.frugal_fallback!r}")
    lib = Path(a.lib)
    roots = [r for r in a.roots.split(",") if r]
    names = [ln.strip() for ln in Path(a.own or a.modules).read_text().splitlines() if ln.strip()]
    paths = module_paths(lib.resolve(), roots, names)
    extra = [Path("moves.json"), Path("state.json")]
    snap = Path(a.snapshot)
    plan_moves = Path("../plan/moves.json")
    if plan_moves.is_file():
        shutil.copyfile(plan_moves, "moves.json")
    else:
        Path("moves.json").write_text('{"moves":{}}')
    own = ["--own", a.own] if a.own else []
    frugal_bin_args = ["--frugal-bin", a.frugal_bin] if a.frugal_bin else []
    py = sys.executable

    # Reserve dedicated budget before `a.deadline` when a Colab rescue patch is configured so ordinary repair/portfolio
    # rounds never starve the rescue while the rescue itself still finishes strictly before `a.deadline`.
    rounds_deadline = a.deadline
    if a.colab_patch and a.deadline and a.colab_reserve_min > 0:
        reserve_sec = a.colab_reserve_min * 60.0
        if a.deadline - time.time() > reserve_sec:
            rounds_deadline = a.deadline - reserve_sec

    def build(name: str, deadline_override: float | None = None) -> int:
        dl = rounds_deadline if deadline_override is None else deadline_override
        n_jobs = "3" if a.key == "__evolution_tree__" else "4"
        mem_args = ["--max-worker-mem-mb", "11264"] if a.key == "__evolution_tree__" else []
        cmd = [py, str(HERE / "tolerant_build.py"), "--lib", a.lib, "--roots", a.roots, "--modules", a.modules, "--log", f"build-{name}.log", "--report", f"tb-{name}.json",
               "--jobs", n_jobs, *mem_args, "--cache", str(lib / ".bump-cache"), "--timeout", a.timeout, "--deadline", str(dl), "--frugal-fallback", a.frugal_fallback, *frugal_bin_args, *own]
        return subprocess.run(cmd).returncode

    def bounded(cmd: list[str], deadline_override: float | None = None) -> None:
        dl = rounds_deadline if deadline_override is None else deadline_override
        left = dl - time.time()
        if dl and left <= 0:
            raise OutOfTime
        try:
            subprocess.run(cmd, check=True, timeout=max(1.0, left) if dl else None)
        except subprocess.TimeoutExpired as e:
            raise OutOfTime from e

    def edit(kind: str, n: int, last: str) -> bool:
        if kind == "repair":
            bounded([py, str(HERE / "engine.py"), "repair", "--lib", a.lib, "--log", f"build-{last}.log", "--roots", a.roots, "--moves", "moves.json", "--state", "state.json",
                     "--round", str(n), "--out", f"repair-{n}.json", "--deprecations"])
            changed = bool(json.loads(Path(f"repair-{n}.json").read_text())["changed"])
            if a.key == "__evolution_tree__":
                import contextlib
                import io

                evo_dir = str(HERE.parent / "evolution")
                if evo_dir not in sys.path:
                    sys.path.insert(0, evo_dir)
                import in_tree_bump as _itb

                _buf = io.StringIO()
                with contextlib.redirect_stdout(_buf):
                    _itb.cmd_repair_glue(
                        argparse.Namespace(
                            evo_tree=a.lib,
                            log=f"build-{last}.log",
                            modules=a.own or a.modules,
                            in_tree_manifest="../in-tree-manifest.jsonl",
                        )
                    )
                _glue_res = json.loads(_buf.getvalue())
                changed = changed or bool(_glue_res.get("repaired_lines") or _glue_res.get("qualified_homonyms"))
            return changed
        bounded([py, str(HERE / "portfolio.py"), "apply", "--lib", a.lib, "--log", f"build-{last}.log", "--out", f"portfolio-{n}.json"])
        d = json.loads(Path(f"portfolio-{n}.json").read_text())
        return d["theorems_rewritten"] + d.get("superfluous_tactics_deleted", 0) != 0

    res = run_rounds(build, edit, lambda: save(lib, paths, extra, snap), lambda: put_back(lib, snap), a.repair_rounds, a.portfolio_rounds, deadline=rounds_deadline)
    if a.key == "__evolution_tree__":
        shard_id = os.environ.get("SHARD", "")
        shard_meta_p = Path(f"../plan/tree-shard-{shard_id}.json")
        in_tree_mf_p = Path("../in-tree-manifest.jsonl")
        if shard_id != "" and shard_meta_p.is_file() and in_tree_mf_p.is_file():
            evo_dir = str(HERE.parent / "evolution")
            if evo_dir not in sys.path:
                sys.path.insert(0, evo_dir)
            import in_tree_bump as _itb

            qmods_p = Path("qualified-roots-modules.txt")
            qextra = [*extra, in_tree_mf_p]
            save(lib, paths, qextra, snap)
            _itb.cmd_qualify_roots(
                argparse.Namespace(
                    evo_tree=a.lib,
                    shard_meta=str(shard_meta_p),
                    in_tree_manifest=str(in_tree_mf_p),
                    out_modules=str(qmods_p),
                )
            )
            if qmods_p.is_file() and qmods_p.read_text(encoding="utf-8").strip():
                rc_qr = build("qroots", deadline_override=rounds_deadline)
                if rc_qr == 0:
                    res["last"] = "qroots"
                    res["qualified_roots_rebuilt"] = True
                else:
                    put_back(lib, snap)
                    res["stopped"] = res.get("stopped") or "qualify_roots rebuild ran out of time and was undone"
    if a.colab_patch:
        import hashlib as _hashlib
        import re as _re
        m_cp = _re.fullmatch(r"(v4\.(?:3[3-9]|[4-9][0-9])\.[0-9]+(?:-rc[0-9]+)?)/([a-z0-9][a-z0-9-]{0,127})@([0-9a-f]{64})", a.colab_patch)
        if not m_cp:
            raise SystemExit(f"invalid --colab-patch (must include @<64-hex-sha256>): {a.colab_patch!r}")
        bump_id, pkey, pinned_sha = m_cp.group(1), m_cp.group(2), m_cp.group(3)
        if a.key and pkey != a.key:
            raise SystemExit(f"--colab-patch key {pkey!r} != --key {a.key!r}")
        sources_p = Path("sources.json")
        base_commit = json.loads(sources_p.read_text(encoding="utf-8"))["sources"][pkey]["commit"]
        drop_dir = Path("colab-drop")
        drop_dir.mkdir(exist_ok=True)
        save(lib, paths, extra, snap)
        try:
            for ext in (".patch", ".meta.json"):
                left = a.deadline - time.time()
                if a.deadline and left <= 0:
                    raise OutOfTime
                curl_max = str(max(1, int(min(60.0, left)))) if a.deadline else "60"
                bounded(
                    ["curl", "--proto", "=https", "--tlsv1.2", "-sSfL", "--max-time", curl_max,
                     f"https://raw.githubusercontent.com/competemath/dead-drop/main/patches/{bump_id}/{pkey}{ext}",
                     "-o", str(drop_dir / f"{pkey}{ext}")],
                    deadline_override=a.deadline,
                )
            actual_sha = _hashlib.sha256((drop_dir / f"{pkey}.patch").read_bytes()).hexdigest()
            if actual_sha != pinned_sha:
                raise SystemExit(f"colab patch digest mismatch (pinned {pinned_sha[:12]} != downloaded {actual_sha[:12]})")
            rep = json.loads(Path(f"tb-{res['last']}.json").read_text(encoding="utf-8"))
            owned_mods = set(names)
            mod_files = tb.module_files(lib.resolve(), roots, follow_imports=True)
            failed_files, passed_files = [], []
            for mod, st in rep.get("status", {}).items():
                if mod not in owned_mods:
                    continue
                if mod in mod_files:
                    rel = str(mod_files[mod].relative_to(lib.resolve()))
                else:
                    rel = "/".join(tb.split_mod(mod)) + ".lean"
                (passed_files if st.get("state") == "clean" else failed_files).append(rel)
            (drop_dir / "failed.txt").write_text("\n".join(sorted(set(failed_files))) + "\n", encoding="utf-8")
            (drop_dir / "passed.txt").write_text("\n".join(sorted(set(passed_files))) + "\n", encoding="utf-8")
            receipt_path = drop_dir / "receipt.json"
            bounded(
                [py, str(HERE.parent / "evolution" / "safe_patch.py"), "apply",
                 "--lib", a.lib, "--patch", str(drop_dir / f"{pkey}.patch"), "--meta", str(drop_dir / f"{pkey}.meta.json"),
                 "--bump-id", bump_id, "--source", pkey, "--base-commit", base_commit, "--toolchain", a.toolchain,
                 "--roots", a.roots, "--baseline-failed", str(drop_dir / "failed.txt"),
                 "--baseline-passed", str(drop_dir / "passed.txt"), "--receipt", str(receipt_path)],
                deadline_override=a.deadline,
            )
            receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
            if receipt.get("failed_to_apply"):
                put_back(lib, snap)
                raise SystemExit(f"colab rescue failed to apply patch hunks: {receipt['failed_to_apply']}")
            if not receipt.get("applied_files"):
                put_back(lib, snap)
                res["colab_rescue"] = {"applied": [], "skipped": True, "reason": "no baseline-failing files modified by patch"}
            else:
                rc_colab = build("colab", deadline_override=a.deadline)
                if rc_colab == OUT_OF_TIME:
                    put_back(lib, snap)
                    res["stopped"] = "colab rescue round ran out of time and was undone"
                elif rc_colab == 0:
                    res["last"] = "colab"
                    res["colab_rescue"] = {"applied": receipt["applied_files"], "skipped": False}
                else:
                    put_back(lib, snap)
                    raise SystemExit(f"tolerant_build failed with exit {rc_colab} in colab rescue round")
        except OutOfTime:
            put_back(lib, snap)
            res["stopped"] = "colab rescue round ran out of time before completing and was undone"
    shutil.rmtree(snap, ignore_errors=True)
    shutil.copy(f"build-{res['last']}.log", "build-final.log")
    shutil.copy(f"tb-{res['last']}.json", "tb-final.json")
    Path("rounds.json").write_text(json.dumps(res, indent=1))
    d = json.loads(Path("tb-final.json").read_text())
    print(d["by_state"], d["seconds"], "s")
    if res["stopped"]:
        print(f"::warning::{res['stopped']}")


if __name__ == "__main__":
    main()
