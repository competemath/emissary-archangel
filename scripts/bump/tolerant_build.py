#!/usr/bin/env python3
"""tolerant_build.py — build a Lean library's modules in dependency order, writing every module's .olean even when it has errors.

`lake build` stops a module at its first error and blocks everything that imports it; after a toolchain or Mathlib bump one
failing proof then hides the rest of its module and all downstream modules from every later step. This runs each module
through scripts/bump/TolerantBuild.lean (the toolchain's own frontend, saving the environment Lean's error recovery leaves)
so a failing declaration costs that declaration. Only a bad import (a module that no longer exists) or a crash stops a module.
The checks that make this safe are elsewhere: gate2_batch.py rejects every declaration whose axioms include `sorryAx`.

Modules are scheduled by their `import` lines (the library's own and the dependencies', the latter found on LEAN_PATH),
N at a time, and a module is skipped when its source and the oleans of its imports are byte-identical to the last run
(--cache), which is what makes the repair rounds cheap: only edited modules and their dependents are rebuilt.

  tolerant_build.py --lib DIR --roots R,R [--jobs N] [--timeout MIN] [--log build.log] [--report tb.json] [--cache DIR]

The log is in Lake's format (`error: path:line:col: message`) so scripts/trial-library-build.py's parser reads it.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
DRIVER = HERE / "TolerantBuild.lean"
MSG = re.compile(r"^(\S+?\.lean):(\d+):(\d+): (error|warning|info)(?:\([^)]*\))?: ?(.*)$")
CORE = ("Init", "Std", "Lean", "Lake")
# everything Lean writes for a module (writeModule). `.ir.sig` is not optional: Lean loads a module's IR only if it exists, and a module reached only through a `meta import` has nothing else, so without it
# the importer stops with `missing data file for module` (PrimeCert.SieveBase and PrimeCert.Meta.Pocklington on the first real run, 9 Nov 2026)
# `.olean.ranges.json` is TolerantBuild.lean's own: where each declaration is in the source (records.py, shard_pack.py and bundle.py read it). It belongs to the olean it
# sits next to: a round put back with an old olean and a new ranges file would place records at the wrong lines
SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir.sig", ".ir", ".olean.ranges.json")


def lake_env(lib: Path) -> dict[str, str]:
    r = subprocess.run(["lake", "env", sys.executable, "-c", "import os,json;print(json.dumps(dict(os.environ)))"], cwd=lib, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f"lake env failed: {r.stderr[:300]}")
    return json.loads(r.stdout.splitlines()[-1])


def esc(part: str) -> str:
    """A path component as Lean writes it in a module name: `1102.4662` is «1102.4662»."""
    return part if re.fullmatch(r"[^\W\d][\w']*", part) else f"«{part}»"


def split_mod(mod: str) -> list[str]:
    return [m.group(0).strip("«»") for m in re.finditer(r"«[^»]*»|[^.]+", mod)]


def _under_roots(lib: Path, roots: list[str]) -> dict[str, Path]:
    found: dict[str, Path] = {}
    for r in roots:
        top = lib / f"{r}.lean"
        if top.is_file():
            found[r] = top
        if (lib / r).is_dir():
            for p in sorted(x for x in (lib / r).rglob("*.lean") if x.is_file()):  # a DIRECTORY can be named X.lean (leanbridge: LeanBridge/Mathlib/Units.lean/unitmk.lean)
                found[".".join(esc(x) for x in p.relative_to(lib).with_suffix("").parts)] = p
    return found


# top-level names of modules that come from the toolchain or a Lake dependency, never from the library: a directory of the library called like one is not followed
NOT_OUR_ROOTS = frozenset({"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "LeanSearchClient", "ImportGraph", "Cli"})


def _is_in_tree_external(roots: list[str], parts: list[str]) -> bool:
    """When building in-tree subtrees (`roots` are `Tengoku/<Ns>`), `Tengoku` itself, `Tengoku.Seed.*`, and any other `Tengoku.<OtherNs>.*`
    outside `roots` are prebuilt tree modules on `LEAN_PATH`, not source modules of this shard."""
    if not parts or not roots or not all(r.startswith("Tengoku/") and "/" in r for r in roots):
        return False
    if parts[0] != "Tengoku":
        return False
    allowed_ns = {r.split("/", 1)[1] for r in roots}
    return len(parts) == 1 or parts[1] not in allowed_ns


def module_files(lib: Path, roots: list[str], follow_imports: bool = False) -> dict[str, Path]:
    """The library's modules: every .lean file under the roots, AND (with `follow_imports`) every module of the library that those import from OUTSIDE the roots, and what those import, and so on:
    exactly the imported files, not the packages around them. flt-anthropic (6 Nov 2026): roots Theorems and Definitions, but each of its 29,511 Theorems modules imports its proof `P2M.Sol.S_...`
    and a tactic from `P2M.Util`; they were not library modules, so every shard called those imports bad (424 of 584 modules), the repair dropped them, the proofs became sorry and Gate 2 passed 320
    names of 23,500. The default is the old roots-only view (vendor_deps asks which modules the library itself defines to find clashes with its dependencies' modules); the build, the plan, the shard
    packs, the import graph and the leak scan ask for `follow_imports=True`."""
    found = _under_roots(lib, roots)
    if not follow_imports:
        return found
    todo = list(found)
    while todo:
        nxt: list[str] = []
        for m in todo:
            for d in header_imports(found[m].read_text(errors="replace")):
                parts = split_mod(d)
                key = ".".join(esc(x) for x in parts)
                if key in found or parts[0] in NOT_OUR_ROOTS or parts[0].startswith(".") or _is_in_tree_external(roots, parts):
                    continue
                f = lib.joinpath(*parts[:-1], parts[-1] + ".lean")
                if f.is_file():
                    found[key] = f
                    nxt.append(key)
        todo = nxt
    return found


def library_roots(lib: Path, roots: list[str]) -> list[str]:
    """The roots plus the top-level packages of the modules the roots import from the rest of the library: the names to filter built modules and prefixes by (bundle keep-input, leak scan)."""
    if roots and all(r.startswith("Tengoku/") and "/" in r for r in roots):
        return list(roots)
    extra: list[str] = []
    for m in module_files(lib, roots, follow_imports=True):
        top = split_mod(m)[0]
        if top not in roots and top not in extra:
            extra.append(top)
    return list(roots) + sorted(extra)


MODNAME = r"(?:«[^»]*»|[^\s«»])+"
HEADER_IMPORT = re.compile(r"(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(" + MODNAME + ")")
HEADER_KEYWORD = re.compile(r"(?:module|prelude)\b")


def header_imports(text: str) -> list[str]:
    """The imports of a file: the `import` lines of its header, after any comments (`/- … -/`, nested, and `--`) and a
    `module` / `prelude` keyword, up to the first command."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
        else:
            m = HEADER_KEYWORD.match(text, i) or HEADER_IMPORT.match(text, i)
            if not m:
                break
            if m.re is HEADER_IMPORT:
                out.append(m.group(1))
            i = m.end()
    return out


def internal_missing_imports(lib: Path, mods: dict, imports: dict[str, list[str]], roots: list[str] | None = None) -> list[tuple[str, str]]:
    """(module, import) for every import that names a module the LIBRARY itself has as a file but that is not in the module set. That is never the library's fault: a root that imports another package
    of the library (flt-anthropic: `P2M.Sol.S_...` from every Theorems module) was not followed, a shard's module list was not closed under imports, or the plan left something out. Such a module used to
    be called `bad_import`, its import was dropped by the repair, its proofs became sorry and the bump looked like a library that does not compile. It is a pipeline error and must stop the run."""
    out = []
    rts = roots or []
    for m, imps in imports.items():
        for d in imps:
            if d in mods:
                continue
            parts = split_mod(d)
            top = parts[0]
            if top in NOT_OUR_ROOTS or top.startswith(".") or _is_in_tree_external(rts, parts):
                continue
            if lib.joinpath(*parts[:-1], parts[-1] + ".lean").is_file():
                out.append((m, d))
    return out


def _proc_group_footprint_kb(group_leader: int) -> int:
    """Own anonymous heap + swap footprint (`RssAnon + VmSwap`, excluding shared mmapped `.olean` `RssFile`)
    of process group `group_leader` in KB."""
    out = subprocess.run(["ps", "-o", "pid=,rss=", "-g", str(group_leader)], capture_output=True, text=True).stdout
    total = 0
    for ln in out.splitlines():
        parts = ln.split()
        if len(parts) != 2 or not all(x.isdigit() for x in parts):
            continue
        try:
            fields: dict[str, int] = {}
            for sln in Path(f"/proc/{parts[0]}/status").read_text().splitlines():
                name, _, rest = sln.partition(":")
                if name in ("VmRSS", "RssAnon", "VmSwap") and rest.split():
                    fields[name] = int(rest.split()[0])
            own = fields["RssAnon"] if "RssAnon" in fields else fields.get("VmRSS", 0)
            total += own + fields.get("VmSwap", 0)
            continue
        except OSError:
            pass
        total += int(parts[1])
    return total


def _run_pgroup(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    timeout: float,
    max_mem_kb: int = 0,
    out_file: Path | None = None,
) -> subprocess.CompletedProcess[str]:
    """Run `cmd` in its own process group so timeouts and memory limits kill all descendants cleanly."""
    if max_mem_kb <= 0 and out_file is None:
        p = subprocess.Popen(
            cmd,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        try:
            stdout, stderr = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                p.communicate(timeout=10)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait()
            raise
        return subprocess.CompletedProcess(cmd, p.returncode, stdout, stderr)

    tmp_out = out_file or (cwd / f".tb-run-{os.getpid()}-{threading.get_ident()}.out")
    tmp_out.parent.mkdir(parents=True, exist_ok=True)
    t_start = time.monotonic()
    timed_out = False
    mem_killed = False
    try:
        with open(tmp_out, "wb") as f:
            p = subprocess.Popen(
                cmd,
                cwd=cwd,
                env=env,
                stdout=f,
                stderr=subprocess.STDOUT,
                start_new_session=True,
            )
            while p.poll() is None:
                if max_mem_kb > 0 and _proc_group_footprint_kb(p.pid) > max_mem_kb:
                    mem_killed = True
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                if time.monotonic() - t_start > timeout:
                    timed_out = True
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    break
                time.sleep(0.25)
            p.wait()
        combined = tmp_out.read_text(encoding="utf-8", errors="replace") if tmp_out.is_file() else ""
    finally:
        if out_file is None:
            tmp_out.unlink(missing_ok=True)
    if timed_out:
        raise subprocess.TimeoutExpired(cmd, timeout, output=combined)
    rc = -9 if mem_killed else p.returncode
    return subprocess.CompletedProcess(cmd, rc, combined, "")


class Builder:
    def __init__(self, a: argparse.Namespace):
        self.lib = Path(a.lib).resolve()
        self.roots = [r for r in a.roots.split(",") if r]
        self.env = lake_env(self.lib)
        self.search = [Path(p) for p in self.env.get("LEAN_PATH", "").split(":") if p]
        self.out = self.lib / ".lake" / "build" / "lib" / "lean"
        self.out.mkdir(parents=True, exist_ok=True)
        self.cache = Path(a.cache) if a.cache else self.lib / ".bump-cache"
        self.cache.mkdir(parents=True, exist_ok=True)
        self.timeout = a.timeout * 60
        # the job's clock: past it no module is started and a running one is stopped; such a module is left unbuilt (no olean, no cache key) and the run
        # exits 3, so the caller can put the state from before the round back (build_rounds.py). 0: no deadline
        self.deadline = float(getattr(a, "deadline", 0) or 0)
        self.out_of_time: list[str] = []
        self.frugal_fallback = str(getattr(a, "frugal_fallback", "off") or "off")
        if self.frugal_fallback not in ("off", "auto", "on"):
            sys.exit(f"tolerant_build: --frugal-fallback must be off, auto, or on, got {self.frugal_fallback!r}")
        raw_frugal_bin = str(getattr(a, "frugal_bin", "") or os.environ.get("FRUGAL_BIN", ""))
        self.frugal_bin = str(Path(raw_frugal_bin).expanduser().resolve()) if raw_frugal_bin else ""
        self.frugal_lock = threading.Lock()
        self.max_worker_mem_kb = max(0, int(getattr(a, "max_worker_mem_mb", 0) or 0)) * 1024
        self.mem_lock = threading.Lock()
        self.active_pids: set[int] = set()
        self.solo_active = False
        self.jobs = a.jobs or os.cpu_count() or 2
        self.mods = module_files(self.lib, self.roots, follow_imports=True)
        if a.modules:  # a shard: only these (a dependency-closed set: everything they import is in it)
            keep = {ln.strip() for ln in Path(a.modules).read_text().splitlines() if ln.strip()}
            self.mods = {m: p for m, p in self.mods.items() if m in keep}
        self.own = {ln.strip() for ln in Path(a.own).read_text().splitlines() if ln.strip()} if getattr(a, "own", "") else None
        self.lock = threading.Lock()
        self.status: dict[str, dict] = {}
        self.log_lines: list[str] = []
        self.sha: dict[str, str] = {}  # module -> olean hash, once built
        self.done = {m: threading.Event() for m in self.mods}
        self.imports = {m: header_imports(p.read_text(errors="replace")) for m, p in self.mods.items()}
        self.ext_cache: dict[str, bool] = {}
        missing = internal_missing_imports(self.lib, self.mods, self.imports, self.roots)
        if missing:
            sys.exit(
                f"pipeline error: {len(missing)} imports name modules the library has but that are not in the module set (first: {missing[:3]}): the roots, the plan or the shard's module list is not closed under the library's own imports"
            )

    def olean_of(self, mod: str, base: Path | None = None) -> Path:
        parts = split_mod(mod)
        return (base or self.out).joinpath(*parts[:-1], parts[-1] + ".olean")

    def external_exists(self, mod: str) -> bool:
        if split_mod(mod)[0] in CORE:
            return True
        if mod not in self.ext_cache:
            self.ext_cache[mod] = any(self.olean_of(mod, d).exists() for d in self.search)
        return self.ext_cache[mod]

    def external_sha(self, mod: str) -> str:
        if split_mod(mod)[0] in CORE:
            return "core"
        for d in self.search:
            f = self.olean_of(mod, d)
            if f.exists():
                st = f.stat()
                return f"{st.st_size}:{int(st.st_mtime)}"  # an external olean only changes with the dependency's rebuild
        return "missing"

    def emit(self, lines: list[str]) -> None:
        with self.lock:
            self.log_lines += lines

    def restored(self, mod: str) -> None:
        """A module an earlier job of a build-once built (--own names this job's modules). It is never built here: a second build would give its importers in other jobs a different olean, and a module
        that crashed would burn its time limit again in every later job. Its log stays out of this job's build log, or the repair rounds would edit a module this job does not own."""
        lf, olean = self.cache / f"{mod}.log.json", self.olean_of(mod)
        if lf.exists() and olean.exists():
            st = json.loads(lf.read_text())
            st.pop("log", None)
            self.status[mod] = {**st, "restored": True}
            self.sha[mod] = hashlib.sha256(olean.read_bytes()).hexdigest()
        else:
            self.status[mod] = {"state": "blocked", "behind": ["its own job left no olean"], "errors": 0}

    def time_left(self) -> float:
        return float("inf") if not self.deadline else self.deadline - time.time()

    def outputs(self, olean: Path) -> list[Path]:
        stem = str(olean)[: -len(".olean")]
        return [Path(stem + s) for s in SUFFIXES]

    def stopped(self, mod: str, olean: Path, kf: Path) -> None:
        """A module the deadline stopped (or never started) is NOT built: its outputs and its cache key go, so nothing reads a half-written olean as built"""
        for f in (*self.outputs(olean), kf):
            f.unlink(missing_ok=True)
        with self.lock:
            self.out_of_time.append(mod)
        self.status[mod] = {"state": "crashed", "errors": 0, "out_of_time": True, "tail": "tolerant_build: the job's deadline came first"}

    def build_one(self, mod: str) -> None:
        src = self.mods[mod]
        rel = str(src.relative_to(self.lib))
        try:
            for dep in self.imports[mod]:
                if dep in self.mods:
                    self.done[dep].wait()
            if self.own is not None and mod not in self.own:
                self.restored(mod)
                return
            bad = [d for d in self.imports[mod] if (d not in self.mods and not self.external_exists(d))]
            blocked = [d for d in self.imports[mod] if d in self.mods and self.status[d]["state"] in ("blocked", "bad_import", "crashed")]
            if bad:
                self.emit([f"error: {rel}: bad import '{d}'" for d in bad])
                self.status[mod] = {"state": "bad_import", "bad": bad, "errors": 0}
                return
            if blocked:
                self.status[mod] = {"state": "blocked", "behind": blocked, "errors": 0}
                return
            h = hashlib.sha256()
            tc = self.lib / "lean-toolchain"
            if tc.is_file():
                h.update(tc.read_bytes())
            h.update(src.read_bytes())
            h.update(DRIVER.read_bytes())
            for dep in self.imports[mod]:
                h.update((self.sha[dep] if dep in self.mods else self.external_sha(dep)).encode())
            key = h.hexdigest()
            kf, lf, olean = self.cache / f"{mod}.key", self.cache / f"{mod}.log.json", self.olean_of(mod)
            if kf.exists() and kf.read_text() == key and lf.exists() and olean.exists():
                st = json.loads(lf.read_text())
                st["cached"] = True
                self.status[mod] = st
                self.sha[mod] = hashlib.sha256(olean.read_bytes()).hexdigest()
                self.emit(st.pop("log", []))
                return
            olean.parent.mkdir(parents=True, exist_ok=True)
            # every output goes before Lean writes new ones: Lean then creates new files and never writes into an old one, so a copy of the old ones made by
            # hard link (build_rounds.py, before a round) stays as it was; and a module that crashes leaves no stale .ilean or .ir behind
            for f in self.outputs(olean):
                f.unlink(missing_ok=True)
            left = self.time_left()
            if left <= 0:
                self.stopped(mod, olean, kf)
                return
            limit = min(self.timeout, left)
            t0 = time.time()
            try:
                if self.max_worker_mem_kb > 0:
                    # Throttle launching another heavy Lean process while active workers already exceed `max_worker_mem_kb`
                    while self.time_left() > 0:
                        with self.mem_lock:
                            solo_now = self.solo_active
                            pids_now = list(self.active_pids)
                        if not solo_now and (not pids_now or sum(_proc_group_footprint_kb(pid) for pid in pids_now) < self.max_worker_mem_kb):
                            break
                        time.sleep(0.5)
                    if self.time_left() <= 0:
                        self.stopped(mod, olean, kf)
                        return
                    limit = min(self.timeout, self.time_left())
                    tmp_log = self.cache / f".tb-{mod}.{threading.get_ident()}.out"
                    t_start = time.monotonic()
                    mem_killed = False
                    timed_out = False
                    try:
                        with open(tmp_log, "wb") as f_out:
                            p = subprocess.Popen(
                                ["lean", "--run", str(DRIVER), rel, mod, str(olean)],
                                cwd=self.lib,
                                env=self.env,
                                stdout=f_out,
                                stderr=subprocess.STDOUT,
                                start_new_session=True,
                            )
                            with self.mem_lock:
                                self.active_pids.add(p.pid)
                            try:
                                while p.poll() is None:
                                    if _proc_group_footprint_kb(p.pid) > self.max_worker_mem_kb:
                                        mem_killed = True
                                        try:
                                            os.killpg(p.pid, signal.SIGKILL)
                                        except ProcessLookupError:
                                            pass
                                        break
                                    if time.monotonic() - t_start > limit:
                                        timed_out = True
                                        try:
                                            os.killpg(p.pid, signal.SIGKILL)
                                        except ProcessLookupError:
                                            pass
                                        break
                                    time.sleep(0.25)
                                p.wait()
                            finally:
                                with self.mem_lock:
                                    self.active_pids.discard(p.pid)
                        combined_out = tmp_log.read_text(encoding="utf-8", errors="replace") if tmp_log.is_file() else ""
                    finally:
                        tmp_log.unlink(missing_ok=True)
                    if timed_out:
                        raise subprocess.TimeoutExpired(["lean", "--run", str(DRIVER)], limit, output=combined_out)
                    code = -9 if mem_killed else p.returncode
                    out = combined_out
                else:
                    r = subprocess.run(["lean", "--run", str(DRIVER), rel, mod, str(olean)], cwd=self.lib, env=self.env, capture_output=True, text=True, timeout=limit)
                    code, out = r.returncode, r.stdout + r.stderr
            except subprocess.TimeoutExpired as e:
                if limit < self.timeout:  # the deadline stopped it, not the module's own time limit
                    self.stopped(mod, olean, kf)
                    return
                code, out = 124, ((e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")) + f"\n{rel}:1:0: error: tolerant_build: timeout after {self.timeout // 60} min"
            lines, nerr, nwarn = [], 0, 0
            for ln in out.splitlines():
                m = MSG.match(ln)
                if m:
                    kind = m.group(4)
                    nerr += kind == "error"
                    nwarn += kind == "warning"
                    lines.append(f"{kind}: {m.group(1)}:{m.group(2)}:{m.group(3)}: {m.group(5)}")
                else:
                    lines.append(ln)
            state = "clean" if code == 0 and olean.exists() else "errors" if code == 2 and olean.exists() else "crashed"
            if (
                state == "crashed"
                and code in (-9, 137)
                and self.frugal_fallback in ("auto", "on")
                and self.frugal_bin
                and Path(self.frugal_bin).is_file()
            ):
                # OOM rescue: serialize per-module bounded-memory frugal retries (and solo 2x-cap TolerantBuild fallback
                # for modules with partial errors that strict `frugal` refuses to emit `.olean` on)
                with self.frugal_lock:
                    with self.mem_lock:
                        self.solo_active = True
                    job_file = self.lib / ".lake" / "build" / "emissary-frugal-job.json"
                    try:
                        while self.time_left() > 0:
                            with self.mem_lock:
                                rem_pids = list(self.active_pids)
                            if not rem_pids:
                                break
                            time.sleep(0.5)
                        rescue_left = self.time_left()
                        if rescue_left <= 0:
                            self.stopped(mod, olean, kf)
                            return
                        rescue_limit = min(float(self.timeout), rescue_left)
                        for f in self.outputs(olean):
                            f.unlink(missing_ok=True)
                        solo_mem_kb = (self.max_worker_mem_kb * 2) if self.max_worker_mem_kb > 0 else 0
                        if os.environ.get("EMISSARY_FAKE_FRUGAL") == "1":
                            lake_mod = HERE.parent / "frugal" / "lake_module.py"
                            job_file.parent.mkdir(parents=True, exist_ok=True)
                            job_file.write_text(
                                json.dumps(
                                    {
                                        "frugal_bin": self.frugal_bin,
                                        "module": mod,
                                        "olean": str(olean.relative_to(self.lib)),
                                        "src_file": rel,
                                    }
                                ),
                                encoding="utf-8",
                            )
                            fr_cmd = [sys.executable, str(lake_mod)]
                            fr_env = self.env
                        else:
                            frugal_drv = HERE.parent / "frugal" / "driver.py"
                            fr_cmd = [sys.executable, str(frugal_drv)]
                            fr_env = dict(self.env)
                            fr_env["FRUGAL_DRIVER_BIN"] = self.frugal_bin
                            fr_env["FRUGAL_DRIVER_ARGS"] = json.dumps(["-R", ".", "-o", str(olean), rel])
                            fr_env.setdefault("FRUGAL_PLAIN_BYTES", "0")
                            fr_env.setdefault("FRUGAL_MAX_MB", "3500")
                            fr_env.setdefault("FRUGAL_ROLL", "1")
                            fr_env.setdefault("FRUGAL_PRUNE", "1")
                            fr_env.setdefault("FRUGAL_WINDOW", "20000")
                            fr_env.setdefault("FRUGAL_TERM_BYTES", "2000")
                            fr_env.setdefault("FRUGAL_LAZY_BYTES", "2000")
                        fr = _run_pgroup(
                            fr_cmd,
                            cwd=self.lib,
                            env=fr_env,
                            timeout=rescue_limit,
                            max_mem_kb=solo_mem_kb,
                        )
                        if fr.returncode == 0 and olean.exists():
                            ranges_p = Path(f"{olean}.ranges.json")
                            dump_script = HERE / "DumpRanges.lean"
                            ranges_ok = ranges_p.is_file()
                            if not ranges_ok and dump_script.is_file():
                                dr_left = self.time_left()
                                if dr_left <= 0:
                                    self.stopped(mod, olean, kf)
                                    return
                                dr_limit = min(120.0, dr_left)
                                dr = _run_pgroup(
                                    ["lean", "--run", str(dump_script), mod, str(olean)],
                                    cwd=self.lib,
                                    env=self.env,
                                    timeout=dr_limit,
                                )
                                if dr.returncode == 0 and ranges_p.is_file():
                                    ranges_ok = True
                                else:
                                    out = out + "\n" + dr.stdout + dr.stderr
                            if ranges_ok:
                                code, out = 0, out + "\n" + fr.stdout + fr.stderr
                                state = "clean"
                                lines.append(f"info: {rel}:1:0: tolerant_build: rescued OOM module via frugal bounded-memory front end")
                            else:
                                for f in self.outputs(olean):
                                    f.unlink(missing_ok=True)
                                ranges_p.unlink(missing_ok=True)
                                nerr += 1
                                lines.append(f"error: {rel}:1:0: tolerant_build: frugal rescue failed to emit .olean.ranges.json sidecar")
                        elif os.environ.get("EMISSARY_FAKE_FRUGAL") != "1" and solo_mem_kb > 0:
                            # `frugal` is strict and exits non-zero when `mod` contains even 1 broken proof; run `TolerantBuild.lean`
                            # solo (with 0 sibling workers and 2x memory cap) so partial-error heavy modules emit `.olean` and do not block importers!
                            solo_left = self.time_left()
                            if solo_left <= 0:
                                self.stopped(mod, olean, kf)
                                return
                            for f in self.outputs(olean):
                                f.unlink(missing_ok=True)
                            sr = _run_pgroup(
                                ["lean", "--run", str(DRIVER), rel, mod, str(olean)],
                                cwd=self.lib,
                                env=self.env,
                                timeout=min(float(self.timeout), solo_left),
                                max_mem_kb=solo_mem_kb,
                            )
                            code, out = sr.returncode, sr.stdout + sr.stderr
                            lines, nerr, nwarn = [], 0, 0
                            for ln in out.splitlines():
                                m = MSG.match(ln)
                                if m:
                                    kind = m.group(4)
                                    nerr += kind == "error"
                                    nwarn += kind == "warning"
                                    lines.append(f"{kind}: {m.group(1)}:{m.group(2)}:{m.group(3)}: {m.group(5)}")
                                else:
                                    lines.append(ln)
                            state = "clean" if code == 0 and olean.exists() else "errors" if code == 2 and olean.exists() else "crashed"
                            if state in ("clean", "errors"):
                                lines.append(f"info: {rel}:1:0: tolerant_build: rescued heavy module via solo {solo_mem_kb // 1024}MB TolerantBuild")
                    except subprocess.TimeoutExpired:
                        if rescue_limit < float(self.timeout) or self.time_left() <= 0:
                            self.stopped(mod, olean, kf)
                            return
                        for f in self.outputs(olean):
                            f.unlink(missing_ok=True)
                        Path(f"{olean}.ranges.json").unlink(missing_ok=True)
                        nerr += 1
                        lines.append(f"error: {rel}:1:0: tolerant_build: frugal rescue timed out")
                    finally:
                        with self.mem_lock:
                            self.solo_active = False
                        job_file.unlink(missing_ok=True)
            st = {"state": state, "errors": nerr, "warnings": nwarn, "seconds": round(time.time() - t0, 1), "exit": code}
            if state == "crashed":
                st["tail"] = out[-600:]
            if olean.exists():
                self.sha[mod] = hashlib.sha256(olean.read_bytes()).hexdigest()
                kf.write_text(key)
                lf.write_text(json.dumps({**st, "log": lines}))
            self.status[mod] = st
            self.emit(lines)
        finally:
            self.status.setdefault(mod, {"state": "crashed", "errors": 0, "tail": "scheduler error"})
            self.done[mod].set()

    def run(self) -> dict:
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=self.jobs) as ex:
            # submit in an order where a module's imports come first, so waiting workers are never starved
            order, seen = [], set()

            def visit(m: str) -> None:
                if m in seen:
                    return
                seen.add(m)
                for d in self.imports[m]:
                    if d in self.mods:
                        visit(d)
                order.append(m)

            sys.setrecursionlimit(100000)
            for m in sorted(self.mods):
                visit(m)
            list(ex.map(self.build_one, order))
        counts: dict[str, int] = {}
        for st in self.status.values():
            counts[st["state"]] = counts.get(st["state"], 0) + 1
        # what `lake build` would have produced: a module is only built if every import was built without error
        strict, memo = 0, {}

        def lake_ok(m: str) -> bool:
            if m not in memo:
                memo[m] = self.status[m]["state"] == "clean" and all(lake_ok(d) for d in self.imports[m] if d in self.mods)
            return memo[m]

        strict = sum(lake_ok(m) for m in self.mods)
        return {"modules": len(self.mods), "by_state": counts, "lake_would_build": strict, "seconds": round(time.time() - t0, 1), "out_of_time": sorted(self.out_of_time), "status": self.status}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    ap.add_argument("--roots", required=True)
    ap.add_argument("--jobs", type=int, default=0)
    ap.add_argument("--timeout", type=int, default=90, help="minutes per module")
    ap.add_argument("--log", default="build.log")
    ap.add_argument("--report", default="tb.json")
    ap.add_argument("--cache", default="")
    ap.add_argument("--modules", default="", help="file with one module per line: build only these (a dependency-closed set)")
    ap.add_argument("--deadline", type=float, default=0, help="epoch seconds: past it nothing more is built and the run exits 3 (0: none)")
    ap.add_argument("--own", default="", help="file with one module per line: a build-once job builds only these; the other --modules were built by earlier jobs and restored (wave_pack.py)")
    ap.add_argument("--frugal-fallback", default="off", help="OOM-only bounded-memory rescue via frugal (off | auto | on)")
    ap.add_argument("--frugal-bin", default="", help="path to compiled frugal binary (defaults to $FRUGAL_BIN)")
    ap.add_argument("--max-worker-mem-mb", type=int, default=0, help="per-worker RssAnon+VmSwap limit in MB before killing worker for serialized frugal rescue (0: unlimited)")
    a = ap.parse_args()
    b = Builder(a)
    res = b.run()
    Path(a.log).write_text("\n".join(b.log_lines) + "\n")
    Path(a.report).write_text(json.dumps(res, indent=1))
    print(f"- Modules: {res['modules']}: {res['by_state']}; lake build would have produced {res['lake_would_build']} of them; {res['seconds']} s")
    if res["out_of_time"]:
        print(f"- The deadline stopped {len(res['out_of_time'])} modules (first: {res['out_of_time'][:3]})")
        sys.exit(3)


if __name__ == "__main__":
    main()
