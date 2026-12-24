#!/usr/bin/env python3
"""Export a compiled library one module at a time, each from its own files, loading nothing else.

    export_modules.py --lib DIR [--lib DIR ...] --root Init [--root Std ...] --exporter BIN --out DIR [--jobs 4]
    (or pass JSON config path via EMISSARY_EXPORT_MODULES_JOB)

Each DIR holds compiled files (Foo/Bar.olean, and Foo/Bar.olean.server / .olean.private for module-system
files). Writes OUT/<Module>.ndjson for the roots and everything they import, and OUT/modules.list with the
files in import order, ready for `splitter ingest-modules`. The exporter is lean4export after
scripts/olean-export/patch_lean4export.py; `--jobs` of them run side by side, each working through its
share of the modules one at a time.
"""
import argparse
import json
import os
import subprocess
import sys
import time
import unicodedata


def is_plain_component(comp: str) -> bool:
    """Match setup-source.mjs `PLAIN_COMPONENT = /^[\\p{L}_][\\p{L}\\p{N}_'!?]*$/u`."""
    if not comp:
        return False
    c0 = comp[0]
    if not (c0 == "_" or unicodedata.category(c0).startswith("L")):
        return False
    for ch in comp[1:]:
        cat = unicodedata.category(ch)
        if not (cat.startswith(("L", "N")) or ch in "_'!?"):
            return False
    return True


def escaped_module_of_parts(parts: list[str] | tuple[str, ...]) -> str:
    return ".".join(p if is_plain_component(p) else f"«{p}»" for p in parts)


def _validate_executable(path: str) -> str:
    real = os.path.realpath(path)
    if not os.path.isfile(real) or not os.access(real, os.X_OK):
        raise SystemExit(f"export_modules: exporter binary is not an executable file: {real}")
    return real


def _run_exporter_shards(exporter_bin: str, mode_flag: str, list_paths: list[str]) -> list[tuple[bytes, float, int]]:
    """Run `exporter_bin <mode_flag> <list_path>` side by side. Returns [(stdout, seconds, peak_rss_bytes)]."""
    if mode_flag not in ("--imports", "--batch", "--gate2-batch"):
        raise ValueError(f"unsupported exporter flag: {mode_flag}")
    exe = _validate_executable(exporter_bin)
    start = time.time()
    procs = [subprocess.Popen([exe, mode_flag, os.path.realpath(lp)], stdout=subprocess.PIPE, stderr=subprocess.PIPE) for lp in list_paths]
    outs: list[tuple[bytes, float, int]] = []
    for p, lp in zip(procs, list_paths):
        assert p.stdout is not None and p.stderr is not None
        out, err = p.stdout.read(), p.stderr.read()
        p.stdout.close()
        p.stderr.close()
        _, status, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        if p.returncode:
            tail = err.decode(errors="replace").strip()[-400:]
            raise SystemExit(f"export_modules: {mode_flag} {lp} failed: {tail}")
        rss = ru.ru_maxrss if sys.platform == "darwin" else ru.ru_maxrss * 1024
        outs.append((out, time.time() - start, rss))
    return outs


def export_library(libs: list[str], roots: list[str], exporter: str, out_dir: str, jobs: int = 4) -> dict:
    if jobs < 1 or jobs > 64:
        raise SystemExit(f"export_modules: --jobs must be between 1 and 64, got {jobs}")
    out_real = os.path.realpath(out_dir)
    os.makedirs(out_real, exist_ok=True)
    exe = _validate_executable(exporter)

    # Every compiled module on disk (the first directory that has a module wins, as on a search path).
    files: dict[str, str] = {}
    for lib in libs:
        lib_real = os.path.realpath(lib)
        if not os.path.isdir(lib_real):
            continue
        for dirpath, _, names in os.walk(lib_real):
            for n in names:
                if not n.endswith(".olean"):
                    continue
                rel_no_ext = os.path.relpath(os.path.join(dirpath, n[: -len(".olean")]), lib_real)
                parts = rel_no_ext.split(os.sep)
                # Ignore transient frugal slice scratch modules if any were left behind.
                if len(parts) >= 2 and parts[-2] == "_frugal" and parts[-1] == "slice":
                    continue
                module = escaped_module_of_parts(parts)
                files.setdefault(module, os.path.join(dirpath, n))

    missing = [r for r in roots if r not in files]
    if missing:
        raise SystemExit(f"export_modules: no compiled file for {missing}")

    def write_lists(items: list[str], tag: str) -> list[str]:
        paths: list[str] = []
        for j in range(jobs):
            shard_items = items[j::jobs]
            if not shard_items:
                continue
            p = os.path.join(out_real, f".{tag}-{j}.list")
            with open(p, "w", encoding="utf-8") as f:
                f.write("".join(x + "\n" for x in shard_items))
            paths.append(p)
        return paths

    # Read direct imports of each compiled `.olean` header (unmapping after each file).
    start = time.time()
    modules = sorted(files)
    imports: dict[str, list[str]] = {}
    imp_lists = write_lists([files[m] for m in modules], "imports")
    outs = _run_exporter_shards(exe, "--imports", imp_lists)
    for j, (out_bytes, _, _) in enumerate(outs):
        shard_mods = modules[j::jobs]
        lines = out_bytes.decode("utf-8").splitlines()
        if len(lines) != len(shard_mods):
            raise SystemExit(f"export_modules: expected {len(shard_mods)} import lines on shard {j}, got {len(lines)}")
        for module, line in zip(shard_mods, lines):
            imports[module] = json.loads(line)
    t_imports = time.time() - start

    # Topological post-order: roots and everything they import, each after what it imports.
    order: list[str] = []
    state: dict[str, int] = {}
    for root in roots:
        if state.get(root):
            continue
        state[root] = 1
        stack = [(root, iter(imports[root]))]
        while stack:
            module, it = stack[-1]
            nxt = next((d for d in it if not state.get(d)), None)
            if nxt is None:
                order.append(module)
                stack.pop()
            elif nxt not in imports:
                raise SystemExit(f"export_modules: {module} imports {nxt}, which has no compiled file")
            else:
                state[nxt] = 1
                stack.append((nxt, iter(imports[nxt])))

    def row(module: str) -> tuple[str, int]:
        base = files[module]
        parts = [base] + [p for p in (base + ".server", base + ".private") if os.path.exists(p)]
        if len(parts) == 2:
            raise SystemExit(f"export_modules: {module} has only one of .olean.server / .olean.private")
        dest = os.path.realpath(os.path.join(out_real, module + ".ndjson"))
        if os.path.dirname(dest) != out_real:
            raise SystemExit(f"export_modules: invalid module name {module!r}")
        return "\t".join([dest] + parts), sum(os.path.getsize(p) for p in parts)

    rows = [row(m) for m in order]
    start = time.time()
    batch_lists = write_lists([r[0] for r in rows], "export")
    outs = _run_exporter_shards(exe, "--batch", batch_lists)
    wall = time.time() - start

    dests = [os.path.join(out_real, m + ".ndjson") for m in order]
    sizes = [os.path.getsize(d) for d in dests]
    with open(os.path.join(out_real, "modules.list"), "w", encoding="utf-8") as f:
        f.write("".join(d + "\n" for d in dests))
    big = max(range(len(order)), key=lambda i: sizes[i]) if order else 0
    stats = {
        "compiled_modules_on_disk": len(files),
        "modules": len(order),
        "export_bytes": sum(sizes),
        "compiled_bytes": sum(r[1] for r in rows),
        "largest_export": {"module": order[big], "bytes": sizes[big]} if order else None,
        "peak_rss_bytes_of_any_exporter": max((o[2] for o in outs), default=0),
        "seconds": {"reading_imports": round(t_imports, 1), "exporting": round(wall, 1)},
        "jobs": jobs,
    }
    with open(os.path.join(out_real, "modules.stats.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=1)
    print(json.dumps(stats))
    return stats


def main() -> None:
    job_file = os.environ.get("EMISSARY_EXPORT_MODULES_JOB")
    if job_file:
        with open(os.path.realpath(job_file), encoding="utf-8") as f:
            cfg = json.load(f)
        export_library(
            libs=list(cfg["libs"]),
            roots=list(cfg["roots"]),
            exporter=str(cfg["exporter"]),
            out_dir=str(cfg["out"]),
            jobs=int(cfg.get("jobs", 4)),
        )
        return

    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", action="append", required=True, help="directory of compiled .olean files; repeatable")
    ap.add_argument("--root", action="append", required=True, help="root module name; repeatable")
    ap.add_argument("--exporter", required=True, help="patched olean-export binary")
    ap.add_argument("--out", required=True, help="output directory")
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    export_library(libs=args.lib, roots=args.root, exporter=args.exporter, out_dir=args.out, jobs=args.jobs)


if __name__ == "__main__":
    main()
