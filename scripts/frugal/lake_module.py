#!/usr/bin/env python3
"""UNTRUSTED fallback helper: compile a single Lake module via frugal + driver.py.

Usage (run with the Lake repository as the working directory, after writing
`.lake/build/emissary-frugal-job.json`):
    lake_module.py

Runs `<real>/bin/lake build <module_name>` inside `<repo_dir>` with a temporary
LEAN_SYSROOT shim (`LAKE_OVERRIDE_LEAN=true`). The shim intercepts ONLY the
`-o <target_olean_path>` invocation for `<module_name>` and delegates it to
`driver.py <frugal_bin> ...`; every other invocation (`--githash`, `--version`,
or any dependency module) executes the real toolchain `lean` binary directly.
This preserves Lake's `.trace` hashes so neither dependencies nor downstream
stock `lake build` calls rebuild already-compiled modules.
"""
import glob
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DRIVER = os.path.join(HERE, "driver.py")

DECL_START = re.compile(
    rb"^(?:@\[|private |protected |noncomputable |theorem |lemma |def |abbrev |example |instance |structure |class |inductive |opaque |axiom |namespace |section |end |open |variable |set_option |#)"
)

JOB_REL = os.path.join(".lake", "build", "emissary-frugal-job.json")

SHIM_TEMPLATE = """#!/usr/bin/env python3
import json, os, sys

REAL = %(real_lean)r
DRIVER = %(driver)r
FRUGAL = %(frugal_bin)r
TARGET = %(target_norm)r


def norm_nonexistent(p):
    ap = os.path.abspath(p)
    tail = []
    cur = ap
    while not os.path.exists(cur):
        parent, base = os.path.split(cur)
        if parent == cur:
            break
        tail.append(base)
        cur = parent
    return os.path.join(os.path.realpath(cur), *reversed(tail))


args = sys.argv[1:]
if "-o" in args and any(a.endswith(".lean") for a in args):
    idx = args.index("-o")
    if idx + 1 < len(args) and norm_nonexistent(args[idx + 1]) == TARGET:
        os.environ["FRUGAL_DRIVER_BIN"] = FRUGAL
        os.environ["FRUGAL_DRIVER_ARGS"] = json.dumps(args)
        os.execv(sys.executable, [sys.executable, DRIVER])
os.execv(REAL, [REAL] + args)
"""


def norm_nonexistent(p: str) -> str:
    ap = os.path.abspath(p)
    tail = []
    cur = ap
    while not os.path.exists(cur):
        parent, base = os.path.split(cur)
        if parent == cur:
            break
        tail.append(base)
        cur = parent
    return os.path.join(os.path.realpath(cur), *reversed(tail))


def largest_command_bytes(lean_file: str) -> int:
    if not lean_file or not os.path.isfile(lean_file):
        return 0
    best, last, pos, bol_pos = 0, 0, 0, 0
    bol_buf = bytearray()
    bol_checked = False
    with open(lean_file, "rb") as h:
        while True:
            block = h.read(65536)
            if not block:
                break
            i = 0
            n = len(block)
            while i < n:
                nl = block.find(b"\n", i)
                end = n if nl == -1 else nl
                if not bol_checked:
                    take = min(end - i, 16 - len(bol_buf))
                    if take > 0:
                        bol_buf.extend(block[i : i + take])
                    if nl != -1 or len(bol_buf) >= 16:
                        if DECL_START.match(bol_buf):
                            best = max(best, bol_pos - last)
                            last = bol_pos
                        bol_checked = True
                        bol_buf.clear()
                if nl == -1:
                    pos += n - i
                    break
                pos += (nl - i) + 1
                i = nl + 1
                bol_pos = pos
                bol_buf.clear()
                bol_checked = False
    if not bol_checked and bol_buf and DECL_START.match(bol_buf):
        best = max(best, bol_pos - last)
        last = bol_pos
    return max(best, pos - last)


def clean_state(target_olean: str) -> None:
    state = os.environ.get("FRUGAL_STATE") or (target_olean + ".state")
    for p in [state] + glob.glob(glob.escape(state) + ".*"):
        try:
            if os.path.isdir(p) and not os.path.islink(p):
                shutil.rmtree(p, ignore_errors=True)
            elif os.path.lexists(p):
                os.remove(p)
        except OSError:
            pass


def parts_dir_of(target_olean: str) -> str:
    stem = os.path.splitext(os.path.basename(target_olean))[0]
    return os.path.join(os.path.dirname(target_olean), stem, "_frugal")


def clean_partial_outputs(target_olean: str) -> None:
    clean_state(target_olean)
    shutil.rmtree(parts_dir_of(target_olean), ignore_errors=True)
    base = os.path.splitext(target_olean)[0]
    for ext in (".olean", ".olean.server", ".olean.private", ".olean.hash", ".ilean", ".ilean.hash", ".trace", ".hash"):
        p = base + ext
        if os.path.lexists(p):
            try:
                os.remove(p)
            except OSError:
                pass


def make_shim(real_prefix: str, frugal_bin: str, target_norm: str) -> str:
    shim = tempfile.mkdtemp(prefix="emissary-frugal-shim-")
    os.makedirs(os.path.join(shim, "bin"), exist_ok=True)
    for entry in os.listdir(real_prefix):
        if entry != "bin":
            os.symlink(os.path.join(real_prefix, entry), os.path.join(shim, entry))
    real_bin = os.path.join(real_prefix, "bin")
    for b in os.listdir(real_bin):
        if b != "lean":
            os.symlink(os.path.join(real_bin, b), os.path.join(shim, "bin", b))
    lean_wrapper = os.path.join(shim, "bin", "lean")
    with open(lean_wrapper, "w", encoding="utf-8") as f:
        f.write(
            SHIM_TEMPLATE
            % {
                "real_lean": os.path.join(real_bin, "lean"),
                "driver": DRIVER,
                "frugal_bin": frugal_bin,
                "target_norm": target_norm,
            }
        )
    os.chmod(lean_wrapper, 0o755)
    return shim


def is_valid_module_name(name: str) -> bool:
    if not name or name.startswith(".") or name.endswith("."):
        return False
    i, n = 0, len(name)
    while i < n:
        if name[i] == "«":
            end = name.find("»", i + 1)
            if end == -1:
                return False
            comp = name[i + 1 : end]
            if not comp or comp in (".", "..") or any(c in comp for c in ("/", "\\", "\0", "\r", "\n", "«")):
                return False
            i = end + 1
        else:
            dot = name.find(".", i)
            end = n if dot == -1 else dot
            comp = name[i:end]
            if not comp or not (comp[0].isalpha() or comp[0] == "_"):
                return False
            if not all(c.isalnum() or c in "_'!?" for c in comp[1:]):
                return False
            i = end
        if i < n:
            if name[i] != ".":
                return False
            i += 1
            if i == n:
                return False
    return True


def read_job(repo_dir: str) -> tuple[str, str, str, str, str] | None:
    job_path = os.path.join(repo_dir, JOB_REL)
    if not os.path.isfile(job_path):
        print(f"frugal: missing job file {job_path}", file=sys.stderr)
        return None
    try:
        with open(job_path, encoding="utf-8") as h:
            job = json.load(h)
    except (OSError, ValueError) as e:
        print(f"frugal: unreadable job file {job_path}: {e}", file=sys.stderr)
        return None
    finally:
        try:
            os.remove(job_path)
        except OSError:
            pass
    if not isinstance(job, dict):
        print("frugal: job file must contain a JSON object", file=sys.stderr)
        return None
    raw_bin = job.get("frugal_bin")
    module_name = job.get("module")
    raw_olean = job.get("olean")
    src_rel = job.get("src_file", "")
    raw_max = job.get("max_mb", "")
    if not (
        isinstance(raw_bin, str)
        and isinstance(module_name, str)
        and isinstance(raw_olean, str)
        and isinstance(src_rel, str)
    ):
        print("frugal: invalid job file fields", file=sys.stderr)
        return None
    max_mb = str(raw_max) if isinstance(raw_max, int) and raw_max > 0 else (raw_max if isinstance(raw_max, str) else "")
    return raw_bin, module_name, raw_olean, src_rel, max_mb


def main() -> int:
    repo_dir = os.path.realpath(os.getcwd())
    loaded = read_job(repo_dir)
    if loaded is None:
        return 2
    raw_bin, module_name, raw_olean, src_rel, max_mb = loaded

    frugal_bin = os.path.abspath(raw_bin)
    if os.path.basename(frugal_bin) != "frugal" or not os.path.isfile(frugal_bin):
        print(f"frugal: expected executable named 'frugal', got {frugal_bin}", file=sys.stderr)
        return 2
    if not is_valid_module_name(module_name):
        print(f"frugal: invalid module name {module_name!r}", file=sys.stderr)
        return 2
    target_olean = norm_nonexistent(os.path.join(repo_dir, raw_olean))
    if not target_olean.startswith(repo_dir + os.sep):
        print(f"frugal: target olean {target_olean} is outside {repo_dir}", file=sys.stderr)
        return 2
    src_file = os.path.realpath(os.path.join(repo_dir, src_rel)) if src_rel else ""
    if src_file and not src_file.startswith(repo_dir + os.sep):
        src_file = ""

    shim = None
    succeeded = False
    clean_partial_outputs(target_olean)
    try:
        if os.environ.get("EMISSARY_FAKE_FRUGAL") == "1":
            fake_env = dict(os.environ)
            if max_mb and max_mb.isdigit():
                fake_env["FRUGAL_MAX_MB"] = max_mb
            fake_env["PATH"] = os.path.dirname(frugal_bin) + os.pathsep + fake_env.get("PATH", "")
            fake_env["EMISSARY_FAKE_ARGS"] = json.dumps([module_name, target_olean, src_file])
            rc = subprocess.call(["frugal"], cwd=repo_dir, env=fake_env)
            if rc == 0 and os.path.isfile(target_olean):
                succeeded = True
                return 0
            return rc if rc != 0 else 1

        pr = subprocess.run(["lean", "--print-prefix"], cwd=repo_dir, capture_output=True, text=True)
        if pr.returncode != 0 or not pr.stdout.strip():
            print(f"frugal: lean --print-prefix failed ({pr.returncode}): {pr.stderr.strip()}", file=sys.stderr)
            return 1
        real_prefix = pr.stdout.strip().splitlines()[-1].strip()
        real_lake = os.path.join(real_prefix, "bin", "lake")
        if not os.path.isfile(real_lake):
            print(f"frugal: lake not found under {real_prefix}", file=sys.stderr)
            return 1

        target_norm = norm_nonexistent(target_olean)
        shim = make_shim(real_prefix, frugal_bin, target_norm)

        base_env = dict(os.environ)
        base_env["PATH"] = os.path.join(real_prefix, "bin") + os.pathsep + base_env.get("PATH", "")
        base_env["LAKE_OVERRIDE_LEAN"] = "true"
        base_env["LEAN_SYSROOT"] = shim
        if max_mb and max_mb.isdigit():
            base_env["FRUGAL_MAX_MB"] = max_mb
        base_env.setdefault("FRUGAL_MAX_MB", "2500")
        base_env.setdefault("FRUGAL_ROLL", "1")
        base_env.setdefault("FRUGAL_PRUNE", "1")
        base_env.setdefault("FRUGAL_WINDOW", "20000")
        base_env.setdefault("FRUGAL_TERM_BYTES", "2000")
        base_env.setdefault("FRUGAL_LAZY_BYTES", "2000")

        rc = subprocess.call(["lake", "build", module_name], cwd=repo_dir, env=base_env)
        if rc == 0 and os.path.isfile(target_olean):
            succeeded = True
            return 0

        # Chain rung for a single command >= 1 MB (e.g. giant auto-generated proof terms):
        # split finished sub-terms across processes without windowed pruning.
        chain_min = int(os.environ.get("FRUGAL_CHAIN_MIN_BYTES", str(1 << 20)))
        big_cmd = largest_command_bytes(src_file)
        if big_cmd >= chain_min:
            print(
                f"frugal: {module_name} has a {big_cmd}-byte command and rung 1 exited {rc}; retrying with FRUGAL_SPLIT=1",
                file=sys.stderr,
            )
            clean_partial_outputs(target_olean)
            chain_env = dict(base_env)
            chain_env["FRUGAL_PRUNE"] = "0"
            chain_env["FRUGAL_SPLIT"] = "1"
            chain_env.setdefault("FRUGAL_STMT_BYTES", "2000")
            rc = subprocess.call(["lake", "build", module_name], cwd=repo_dir, env=chain_env)
            if rc == 0 and os.path.isfile(target_olean):
                succeeded = True
                return 0

        return rc if rc != 0 else 1
    finally:
        if succeeded:
            clean_state(target_olean)
        else:
            clean_partial_outputs(target_olean)
        if shim and os.path.isdir(shim):
            shutil.rmtree(shim, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
