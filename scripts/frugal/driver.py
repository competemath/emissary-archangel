#!/usr/bin/env python3
"""UNTRUSTED. Runs the frugal front end on one file, one fresh process after another.

    driver.py <frugal binary> <frugal's own arguments...>

The front end exits 75 to be started again (a pause), 76 to ask which earlier parts its next stretch of the file
needs (FRUGAL_PRUNE=1; see "Pruned imports" in Frugal.lean), anything else to end. This program:

* starts it again while it exits 75 or 76;
* keeps the index of the names the parts define, on disk (SQLite, `<state>.index.sqlite`): word -> part, from the
  `<state>.keys.<k>` file each part leaves; so a lookup costs a few disk reads whatever the file's size;
* answers a plan (`<state>.want`, one word a line, or `*` for everything) by writing `<state>.load`: every part that
  defines a constant whose last name component is one of the words. If those parts are more than a process may
  load (FRUGAL_LOAD_MB, default half of FRUGAL_MAX_MB), it has the window planned again at half the length,
  down to one command;
* rolls a file plainly (`<state>.load` = `whole`) once it has FRUGAL_WHOLE_MIN_PARTS parts (default 16) and
  FRUGAL_WHOLE_SHARE of their size (default 0.8) is in global parts, which every process loads anyway: there a
  window that ends at every command that is not neutral is pure cost (`whole_instead`);
* compiles a small file in one go (`.load` = `whole` from the start; `plain_start`) when its text is at most
  FRUGAL_PLAIN_BYTES (default 4 MB) and slicing would leave out at most FRUGAL_PLAIN_BELOW (default 16) project
  modules: then windows, slices and parts have nothing to skip;
* gives each process only its stretch of the text: once, a copy of the file with line endings made `\n` (what Lean
  reads) is written beside the state (`<state>.src`, with the file's first bytes for the header in `<state>.head`
  and a digest of the file in FRUGAL_SOURCE_ID); before each process it cuts that process's window out of the
  copy into `<state>.win` (a plan gets FRUGAL_PLAN_BYTES from where the front end stands, default 8 MB, twice as
  much each time not one whole command fits; a run gets exactly its planned window). So no process holds the
  file, however long it is. The front end says where it stands in `<state>.pos`;
* commits each window (see "Commit" in Frugal.lean): a process leaves its cursor, part count and position as
  `<state>.next.*` and lists the quotation contexts it took (`<state>.quot.new`); if none was taken by an earlier
  window (table `quot` of the index), they become the state; else nothing of it is kept and the window runs again
  with the clashing ones given (`<state>.quot`), exactly as one long run would have kept them apart. So no process
  holds the whole file's list of them either;
* writes one JSON line per process to $FRUGAL_PROCS_LOG (what it did, how long, its peak memory);
* removes the index when the file is done;
* with FRUGAL_PROJECT_DB (one SQLite file for the whole project, shared by every file's driver): slices imports
  (see "Sliced imports" in Frugal.lean). The front end first names the file's imports (`<state>.imports`); the
  driver answers with its slice base (`<state>.slicebase`: modules outside the project, and project modules below
  it that carry shared state, in import order) and, with each window's plan, the project constants to copy into a
  slice (`<state>.slice`): those named by a word of the window and below the file, the `<name>.*` constants of their
  modules, and what their types (and definitions' values) mention, transitively; the earlier parts those mention
  are loaded too. When the file is done its constants (with what they mention), whether it carries shared state,
  its base and its imports go into the project index for the files above it.

Nothing here decides what is accepted: a wrong answer only makes a process load too little, which the front end
turns into a full load (an error under a pruned load is never reported, the window is run again with every part).
"""
import argparse
import glob
import json
import os
import random
import sqlite3
import subprocess
import sys
import time


def state_of(args):
    s = os.environ.get("FRUGAL_STATE")
    if s:
        return s
    return args[args.index("-o") + 1] + ".state"


HEAD_BYTES = 1 << 20


def utf8_cut(data, eof):
    """`data` without a last character that was cut in two (unless it ends the file)."""
    if eof:
        return data
    i = len(data)
    while i > 0 and len(data) - i < 4 and (data[i - 1] & 0xC0) == 0x80:
        i -= 1
    if i > 0 and data[i - 1] >= 0xC0:
        need = 2 if data[i - 1] < 0xE0 else 3 if data[i - 1] < 0xF0 else 4
        if len(data) - (i - 1) < need:
            return data[: i - 1]
    return data


def source_digest(src_file):
    """Normalized SHA-256 of `src_file` with CRLF turned into LF, matching `prepare_source`."""
    import hashlib
    h = hashlib.sha256()
    with open(src_file, "rb") as f:
        carry = b""
        while True:
            block = f.read(1 << 22)
            if not block:
                if carry:
                    h.update(carry)
                break
            block = carry + block
            carry = b"\r" if block.endswith(b"\r") else b""
            if carry:
                block = block[:-1]
            h.update(block.replace(b"\r\n", b"\n"))
    return h.hexdigest()


_HEADER_WORDS = {b"module", b"prelude", b"public", b"meta", b"all", b"import"}


def header_snapshot_bytes(norm_src_path):
    """Upper bound on the Lean header (comments, `module`, `prelude`, `import`s), at least HEAD_BYTES."""
    size = os.path.getsize(norm_src_path)
    if size <= HEAD_BYTES:
        return size
    pos = 0
    depth = 0
    in_line_comment = False
    in_guillemet = False
    expect_mod_ident = False
    buf = b""
    with open(norm_src_path, "rb") as f:
        while True:
            chunk = f.read(262144)
            if not chunk:
                return size
            data = buf + chunk
            limit = len(data) - (0 if len(chunk) < 262144 else 64)
            i = 0
            while i < limit:
                b = data[i]
                if in_line_comment:
                    if b == 10:
                        in_line_comment = False
                    i += 1
                    continue
                if depth > 0:
                    if b == 47 and i + 1 < len(data) and data[i + 1] == 45:
                        depth += 1
                        i += 2
                    elif b == 45 and i + 1 < len(data) and data[i + 1] == 47:
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                    continue
                if in_guillemet:
                    if data[i : i + 2] == "»".encode("utf-8"):
                        in_guillemet = False
                        i += 2
                    else:
                        i += 1
                    continue
                if b in (9, 10, 11, 12, 13, 32):
                    i += 1
                    continue
                if b == 45 and i + 1 < len(data) and data[i + 1] == 45:
                    in_line_comment = True
                    i += 2
                    continue
                if b == 47 and i + 1 < len(data) and data[i + 1] == 45:
                    depth = 1
                    i += 2
                    continue
                if data[i : i + 2] == "«".encode("utf-8") and expect_mod_ident:
                    in_guillemet = True
                    i += 2
                    continue
                if b == 46 and expect_mod_ident:
                    i += 1
                    continue
                j = i
                while j < len(data) and (
                    (48 <= data[j] <= 57) or (65 <= data[j] <= 90) or (97 <= data[j] <= 122)
                    or data[j] in (95, 39) or data[j] >= 128
                ):
                    j += 1
                if j == i:
                    return min(size, max(HEAD_BYTES, pos + i + 65536))
                tok = data[i:j]
                if tok in _HEADER_WORDS:
                    expect_mod_ident = tok == b"import"
                    i = j
                    continue
                if expect_mod_ident:
                    i = j
                    if j < len(data) and data[j] == 46:
                        continue
                    expect_mod_ident = False
                    continue
                return min(size, max(HEAD_BYTES, pos + i + 65536))
            pos += i
            buf = data[i:]


def prepare_source(src_file, state):
    """The text the front end reads, line endings as Lean makes them, written once; and the file's digest."""
    import hashlib
    h = hashlib.sha256()
    tmp = state + ".src.tmp"
    with open(src_file, "rb") as f, open(tmp, "wb") as out:
        carry = b""
        while True:
            block = f.read(1 << 22)
            if not block:
                if carry:
                    h.update(carry)
                    out.write(carry)
                break
            block = carry + block
            carry = b"\r" if block.endswith(b"\r") else b""
            if carry:
                block = block[:-1]
            norm = block.replace(b"\r\n", b"\n")
            h.update(norm)
            out.write(norm)
    os.replace(tmp, state + ".src")
    src_size = os.path.getsize(state + ".src")
    head_len = header_snapshot_bytes(state + ".src")
    with open(state + ".src", "rb") as f:
        head = f.read(head_len)
    with open(state + ".head", "wb") as out:
        out.write(utf8_cut(head, src_size <= head_len))
    with open(state + ".srcid", "w") as out:
        out.write(h.hexdigest())


def cut_window(state, plan_bytes):
    """Writes `<state>.win` for the next process from where the front end stands, or nothing yet."""
    for f in (state + ".win", state + ".winstart"):
        if os.path.exists(f):
            os.remove(f)
    if not os.path.exists(state + ".pos"):
        return None
    with open(state + ".pos") as h:
        start = int(h.read().split()[0])
    size = os.path.getsize(state + ".src")
    load = open(state + ".load").read().strip() if os.path.exists(state + ".load") else None
    if load == "whole":
        return None
    if load is None:
        end = min(size, start + plan_bytes)
    else:
        with open(state + ".window") as h:
            e = int(h.read().split()[0])
        end = size if e == 0 else e
    # copied a block at a time (a window can be one command of hundreds of megabytes); where it ends is found
    # first, from its last 4 bytes alone (`utf8_cut` looks no further back than that)
    with open(state + ".src", "rb") as f:
        tail_at = max(start, end - 4)
        f.seek(tail_at)
        end = tail_at + len(utf8_cut(f.read(end - tail_at), end >= size))
        f.seek(start)
        n = 0
        with open(state + ".win", "wb") as out:
            while n < end - start:
                data = f.read(min(8 << 20, end - start - n))
                if not data:
                    break
                out.write(data)
                n += len(data)
    eof = start + n >= size
    with open(state + ".winstart", "w") as out:
        out.write(f"{start} {start + n} {1 if eof else 0}")
    return {"from": start, "bytes": n, "eof": eof}


def open_index(state):
    db = sqlite3.connect(state + ".index.sqlite")
    db.execute("create table if not exists names (word text not null, part integer not null)")
    db.execute("create index if not exists names_word on names (word)")
    db.execute("create table if not exists parts (part integer primary key, consts integer, mb real, global integer)")
    db.execute("create table if not exists quot (n integer primary key)")
    return db


def read_nums(path):
    if not os.path.exists(path):
        return []
    with open(path) as h:
        return [int(x) for x in h.read().split()]


def write_nums(path, nums):
    with open(path, "w") as h:
        h.write("\n".join(str(n) for n in nums))


def settle(db, state, rc, out, project=None):
    """After a process under pruning: commit what it staged, or have its window run again. Returns (rc, note)."""
    new_f = state + ".quot.new"
    staged = os.path.exists(state + ".next.cursor")
    final = rc == 0 and os.path.exists(new_f)
    if not (staged or final):
        return rc, None
    taken = read_nums(new_f)
    clash = set()
    for i in range(0, len(taken), 500):
        chunk = taken[i : i + 500]
        clash.update(r[0] for r in db.execute("select n from quot where n in (%s)" % ",".join("?" * len(chunk)), chunk))
    if clash:
        for f in (glob.glob(glob.escape(state) + ".next.*") + glob.glob(glob.escape(state) + ".keys.*") +
                  glob.glob(glob.escape(state) + ".consts.*") + glob.glob(glob.escape(state) + ".final.*") +
                  glob.glob(glob.escape(state) + ".pimports.*") + glob.glob(glob.escape(state) + ".shared.*") + [new_f]):
            os.remove(f)
        if final and out and os.path.exists(out):
            os.remove(out)
        write_nums(state + ".quot", sorted(set(read_nums(state + ".quot")) | clash))
        return 75, {"clash": sorted(clash)[:10], "clashes": len(clash)}
    with db:
        db.executemany("insert or ignore into quot values (?)", ((n,) for n in taken))
    os.remove(new_f)
    if final:
        return 0, {"quot": len(taken)}
    for ext in ("cursor", "cursor.base", "parts", "pos"):
        os.replace(state + ".next." + ext, state + "." + ext)
    with open(state + ".next.global") as h:
        is_global = h.read().strip() == "1"
    os.remove(state + ".next.global")
    with open(state + ".parts") as h:
        k = int(h.read().strip())
    if is_global:
        with open(state + ".globals", "a") as h:
            h.write(f"{k}\n")
    ingest(db, state)
    if project is not None and os.path.exists(state + f".consts.{k}"):
        project.ingest_consts(state + f".consts.{k}", k)
        project.note_part(k, is_global)
    for ext in ("load", "want", "window", "wsize", "quot", "slice"):
        if os.path.exists(state + "." + ext):
            os.remove(state + "." + ext)
    return 75, {"part": k, "quot": len(taken), "global": is_global}


# A file whose parts are nearly all global gains nothing from pruning (global parts are always loaded) and pays for
# it at every command that is not neutral, which ends a window: one process, one plan and one part per such command,
# each loading every part before. 12-06: the stepped copy of `compute 22`, whose every line is a command of its own
# (`stepper_piece`), made ~1,700 processes of 0-7 s in 3 h (6 min before windows). Such a file is rolled plainly from
# then on (`.load` = `whole`: every part loaded, cut only when memory fills), which loads no more than pruning would.
WHOLE_MIN_PARTS = int(os.environ.get("FRUGAL_WHOLE_MIN_PARTS", "16"))
WHOLE_SHARE = float(os.environ.get("FRUGAL_WHOLE_SHARE", "0.8"))  # above 1: never


def whole_instead(db, state):
    """Why the next process should load every part and run on, instead of planning a window; None if it should plan."""
    if os.path.exists(state + ".load"):
        return None
    n, g, mb, gmb = db.execute("select count(*), coalesce(sum(global), 0), coalesce(sum(mb), 0), "
                               "coalesce(sum(case when global = 1 then mb else 0 end), 0) from parts").fetchone()
    if n < WHOLE_MIN_PARTS:
        return None
    share = gmb / mb if mb > 0 else g / n
    return f"{g} of {n} parts are global ({share:.0%} of their size): pruning skips nothing" if share >= WHOLE_SHARE else None


# Pruning and slicing exist to leave things out of a process: earlier parts of a long file, modules below it. A short
# file in a project whose files nearly all carry shared state has neither, and pays for windows twice: a process per
# command that is not neutral, and a part per window, each of which every file above then loads. 12-06, `compute 22`:
# 295 files of 3 MB, each importing the one before; even with `whole_instead` every file made 16 parts first, so the
# step was at 1,043 of ~5,000 modules after 28 min and slowing (65 a minute, then 19). In one go: 295 processes, 4 min.
# Real libraries look like this too (small files, `notation`, `attribute`, `instance` everywhere). If memory fills,
# the process still writes a part and goes on as any file does, so nothing here is unbounded.
PLAIN_BYTES = int(os.environ.get("FRUGAL_PLAIN_BYTES", str(4 << 20)))  # 0: never
PLAIN_BELOW = int(os.environ.get("FRUGAL_PLAIN_BELOW", "16"))
PLAIN_REACH = int(os.environ.get("FRUGAL_PLAIN_REACH", "20000"))


def plain_start(db, state, project):
    """Why this file, not begun yet (or already selected for plain mode), should be compiled with `.load = whole`; None if windowed."""
    plain_f = state + ".plain"
    if os.path.exists(plain_f):
        return None if os.path.exists(state + ".load") else open(plain_f, encoding="utf-8").read().strip()
    if project is None or os.path.exists(state + ".load") or os.path.exists(state + ".cursor"):
        return None
    if not os.path.exists(state + ".src") or os.path.getsize(state + ".src") > PLAIN_BYTES:
        return None
    if db.execute("select 1 from parts limit 1").fetchone():
        return None
    n = project.left_out(PLAIN_BELOW)
    if n is None or n > PLAIN_BELOW:
        return None
    why = f"a short file, and slicing would leave out {n} modules"
    with open(plain_f, "w", encoding="utf-8") as h:
        h.write(why)
    return why


def ingest(db, state):
    """Adds every part's words left since the last look; returns how many parts were added."""
    added = 0
    for f in sorted(glob.glob(glob.escape(state) + ".keys.*")):
        head, words = {}, []
        with open(f, encoding="utf-8") as h:
            for line in h:
                line = line.rstrip("\n")
                if line.startswith("#"):
                    k, _, v = line[1:].partition(" ")
                    head[k] = v
                elif line:
                    words.append(line)
        k = int(head["part"])
        with db:
            db.execute("delete from names where part = ?", (k,))
            db.executemany("insert into names values (?, ?)", ((w, k) for w in words))
            db.execute("insert or replace into parts values (?, ?, ?, ?)", (k, int(head["consts"]), float(head["mb"]), int(head["global"])))
        os.remove(f)
        added += 1
    return added


REACH_MAX = int(os.environ.get("FRUGAL_REACH_MAX", "200000"))
SLICE_MAX = int(os.environ.get("FRUGAL_SLICE_MAX", "200000"))
NO_SLICE = "-"


def part_mod(m, k):
    """The encoded name of part `k` of module `m` (`M._frugal.p<k>`, as `partName` in Frugal.lean)."""
    return f"{m}\x1fs_frugal\x1fsp{k:06d}"


def split_part(enc, pdb=None):
    """(module, part) for an encoded generated part name, else None."""
    head, sep, tail = enc.rpartition("\x1fs_frugal\x1fsp")
    if not (sep and len(tail) >= 6 and tail.isdigit()):
        return None
    k = int(tail)
    if pdb is not None:
        if pdb.execute("select 1 from modules where name = ?", (enc,)).fetchone():
            return None
        if not pdb.execute("select 1 from mparts where module = ? and part = ?", (head, k)).fetchone():
            return None
    return (head, k)


def open_project(path):
    """The project index, shared by every file's driver at once (the scheduler runs N). Switching the file to WAL
    mode needs it to itself and SQLite does not wait for that (12-04: "database is locked" when ten drivers started
    together), so the switch is made only if needed and tried again until it goes; the scheduler also opens the
    index once before any job starts."""
    for attempt in range(600):
        try:
            pdb = sqlite3.connect(path, timeout=3600)
            if pdb.execute("pragma journal_mode").fetchone()[0].lower() != "wal":
                pdb.execute("pragma journal_mode=wal")
            return _project_tables(pdb)
        except sqlite3.OperationalError as e:
            if "locked" not in str(e) and "busy" not in str(e):
                raise
            time.sleep(0.2 + random.random())
    raise SystemExit(f"frugal driver: the project index {path} stayed locked")


def _project_tables(pdb):
    pdb.execute("create table if not exists modules (name text primary key, level integer, global integer, bases text)")
    pdb.execute("create table if not exists mimports (mod text not null, imp text not null)")
    pdb.execute("create index if not exists mimports_mod on mimports (mod)")
    pdb.execute("create table if not exists consts (name text primary key, word text, module text, part integer)")
    pdb.execute("create index if not exists consts_word on consts (word)")
    pdb.execute("create index if not exists consts_module on consts (module)")
    pdb.execute("create table if not exists crefs (name text not null, ref text not null)")
    pdb.execute("create index if not exists crefs_name on crefs (name)")
    # a compiled file's parts (under sliced imports the module itself only imports them): whether each carries
    # shared state, and which parts of the same file it imports
    pdb.execute("create table if not exists mparts (module text not null, part integer not null, global integer, imps text)")
    pdb.execute("create index if not exists mparts_module on mparts (module)")
    # the namespaces registered below each compiled file: name -> one part that registers it (JSON); merged from
    # the file's imports, so its size follows the number of namespaces, not of files
    pdb.execute("create table if not exists mnsb (module text primary key, nsb text)")
    pdb.execute("create table if not exists pns (module text not null, name text not null, src text not null)")
    pdb.execute("create index if not exists pns_module on pns (module)")
    pdb.commit()
    return pdb


class Project:
    """The project index as one file's driver sees it: its module, its imports, its base, and which modules are below it."""

    def __init__(self, pdb, state):
        self.pdb, self.state = pdb, state
        self.self_mod, self.module_system, self.imports = None, False, []
        with open(state + ".imports", encoding="utf-8") as h:
            for line in h.read().split("\n"):
                if line.startswith("#self\t"):
                    self.self_mod = line[len("#self\t"):]
                elif line == "#module":
                    self.module_system = True
                elif line:
                    self.imports.append(line)
        self.levels, self.memo = {}, {}
        self.proj_imports = [m for m in dict.fromkeys(l.split("\t")[0] for l in self.imports) if self.level(m) is not None]
        self.base = self.compute_base()
        self.base_mods = {l.split("\t")[0] for l in self.base}
        self._closure = False
        self._needs = None
        self._nsb = None

    def base_closure(self):
        """What the slice base loads of the project: (whole modules, parts as (module, part)): the project modules
        in it and all they import, its parts and the parts of the same file they import. None if that takes more
        than FRUGAL_REACH_MAX steps to find out. With it, a slice can leave out what is loaded already without the
        front end importing the base once more just to ask (the slice is then marked exact)."""
        if self._closure is not False:
            return self._closure
        seen, stack = set(), [m for m in self.base_mods if self.level(m) is not None]
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            if len(seen) > REACH_MAX:
                self._closure = None
                return None
            stack.extend(r[0] for r in self.pdb.execute("select imp from mimports where mod = ?", (m,)))
        parts, todo = set(), [split_part(m, self.pdb) for m in self.base_mods]
        todo = [p for p in todo if p is not None]
        while todo:
            m, k = todo.pop()
            if (m, k) in parts:
                continue
            parts.add((m, k))
            if len(parts) > REACH_MAX:
                self._closure = None
                return None
            r = self.pdb.execute("select imps from mparts where module = ? and part = ?", (m, k)).fetchone()
            todo.extend((m, int(x)) for x in (r[0].split() if r and r[0] else []))
        self._closure = (seen, parts)
        return self._closure

    def left_out(self, limit):
        """How many project modules below this file its slice base does not load in full (a file written as parts is
        loaded in full when every part of it is), counted no further than limit + 1; None if that takes more than
        FRUGAL_PLAIN_REACH steps to find out."""
        closure = self.base_closure()
        if closure is None:
            return None
        whole, parts = closure
        n, seen, stack = 0, set(), list(self.proj_imports)
        while stack and n <= limit:
            m = stack.pop()
            if m in seen or m in whole:
                continue
            seen.add(m)
            if len(seen) > PLAIN_REACH:
                return None
            own = [r[0] for r in self.pdb.execute("select part from mparts where module = ?", (m,))]
            if not own or any((m, k) not in parts for k in own):
                n += 1
            stack.extend(r[0] for r in self.pdb.execute("select imp from mimports where mod = ?", (m,)))
        return n

    def needs(self, loaded_mods, loaded_parts):
        """What the loaded parts' constants mention that is not loaded (a constant of the file they come from that
        sits in a part not loaded, or one that was copied into that file's slice): it is copied into every slice of
        this file, so nothing loaded points at nothing."""
        if self._needs is None:
            out = set()
            for m, k in loaded_parts:
                for (ref,) in self.pdb.execute("select distinct r.ref from consts c join crefs r on r.name = c.name "
                                               "where c.module = ? and c.part = ?", (m, k)):
                    out.add(ref)
            self._needs = out
        return self._needs

    def nsb_below(self):
        """The namespaces the files below register: name -> a part that registers it (encoded)."""
        if self._nsb is None:
            out = {}
            for m in self.proj_imports:
                r = self.pdb.execute("select nsb from mnsb where module = ?", (m,)).fetchone()
                if r:
                    for name, src in json.loads(r[0]).items():
                        out.setdefault(name, src)
            self._nsb = out
        return self._nsb

    def note_part(self, k, is_global):
        """A part of this file is committed: into the index, with the parts of this file it imports. For the files
        after this one, a part is shared only for shared state other than namespaces (`<state>.shared.<k>`, written
        by the front end): its namespaces reach them through their slices."""
        f = self.state + f".pimports.{k}"
        imps = " ".join(open(f).read().split()) if os.path.exists(f) else ""
        if os.path.exists(f):
            os.remove(f)
        sf = self.state + f".shared.{k}"
        if os.path.exists(sf):
            lines = open(sf, encoding="utf-8").read().split("\n")
            os.remove(sf)
            is_global = lines[0].strip() == "1"
            with self.pdb:
                self.pdb.executemany("insert into pns values (?, ?, ?)",
                                     ((self.self_mod, n, part_mod(self.self_mod, k)) for n in lines[1:] if n))
        with self.pdb:
            self.pdb.execute("delete from mparts where module = ? and part = ?", (self.self_mod, k))
            self.pdb.execute("insert into mparts values (?, ?, ?, ?)", (self.self_mod, k, 1 if is_global else 0, imps))

    def level(self, m):
        if m not in self.levels:
            r = self.pdb.execute("select level from modules where name = ?", (m,)).fetchone()
            self.levels[m] = r[0] if r else None
        return self.levels[m]

    def compute_base(self):
        base = []
        for line in self.imports:
            m = line.split("\t")[0]
            r = self.pdb.execute("select global, bases from modules where name = ?", (m,)).fetchone()
            if r is None:
                base.append(line)  # outside the project (or not indexed): loaded as it is
            else:
                base.extend(json.loads(r[1]))
                parts = self.pdb.execute("select part from mparts where module = ? and global = 1 order by part", (m,)).fetchall()
                if self.pdb.execute("select 1 from mparts where module = ? limit 1", (m,)).fetchone():
                    # written as parts: only those that carry shared state, never the file whole (with the
                    # import's own flags)
                    flags = line.split("\t", 1)[1] if "\t" in line else ""
                    base.extend(f"{part_mod(m, k)}\t{flags}" for (k,) in parts)
                elif r[0]:
                    base.append(line)
        return list(dict.fromkeys(base))

    def below(self, target):
        """Whether module `target` is below this file (imported by it, directly or not); None if not found out
        within FRUGAL_REACH_MAX steps."""
        if target in self.memo:
            return self.memo[target]
        lt = self.level(target)
        if lt is None:
            return False
        seen, stack, steps = set(), list(self.proj_imports), 0
        while stack:
            m = stack.pop()
            if m == target:
                self.memo[target] = True
                return True
            if m in seen:
                continue
            seen.add(m)
            steps += 1
            if steps > REACH_MAX:
                return None
            lm = self.level(m)
            if lm is None or lm <= lt:
                continue
            stack.extend(r[0] for r in self.pdb.execute("select imp from mimports where mod = ?", (m,)))
        self.memo[target] = False
        return False

    def start(self):
        """A fresh compile of this file: whatever the index held of it goes."""
        with self.pdb:
            names = [r[0] for r in self.pdb.execute("select name from consts where module = ?", (self.self_mod,))]
            for i in range(0, len(names), 500):
                chunk = names[i : i + 500]
                self.pdb.execute("delete from crefs where name in (%s)" % ",".join("?" * len(chunk)), chunk)
            self.pdb.execute("delete from consts where module = ?", (self.self_mod,))
            self.pdb.execute("delete from modules where name = ?", (self.self_mod,))
            self.pdb.execute("delete from mimports where mod = ?", (self.self_mod,))
            self.pdb.execute("delete from mparts where module = ?", (self.self_mod,))
            self.pdb.execute("delete from mnsb where module = ?", (self.self_mod,))
            self.pdb.execute("delete from pns where module = ?", (self.self_mod,))
        with open(self.state + ".slicebase", "w", encoding="utf-8") as h:
            h.write(NO_SLICE + "\n" if self.module_system else "".join(l + "\n" for l in self.base))

    def ingest_consts(self, path, part):
        rows, refs = [], []
        with open(path, encoding="utf-8") as h:
            for line in h:
                f = line.rstrip("\n").split("\t")
                if len(f) < 2:
                    continue
                rows.append((f[0], f[1], self.self_mod, part))
                refs.extend((f[0], r) for r in f[2:])
        with self.pdb:
            self.pdb.executemany("insert or replace into consts values (?, ?, ?, ?)", rows)
            self.pdb.executemany("insert into crefs values (?, ?)", refs)
        os.remove(path)
        return len(rows)

    def finish(self, any_part_global):
        """The file compiled: it goes into the index for the files above it."""
        n = 0
        # under sliced imports the last stretch is a part too (`<state>.final.part`); else it is in the module
        fp = self.state + ".final.part"
        last = int(open(fp).read().strip()) if os.path.exists(fp) else 0
        if os.path.exists(fp):
            os.remove(fp)
        if os.path.exists(self.state + ".consts.final"):
            n = self.ingest_consts(self.state + ".consts.final", last)
        glob_ = any_part_global
        last_global = False
        if os.path.exists(self.state + ".final.global"):
            last_global = open(self.state + ".final.global").read().strip() == "1"
            glob_ = glob_ or last_global
        if last:
            self.note_part(last, last_global)
        nsb = dict(self.nsb_below())
        for name, src in self.pdb.execute("select name, src from pns where module = ? order by rowid", (self.self_mod,)):
            nsb.setdefault(name, src)
        lv = 1 + max((self.level(m) for m in self.proj_imports), default=-1)
        with self.pdb:
            self.pdb.execute("insert or replace into modules values (?, ?, ?, ?)", (self.self_mod, lv, 1 if glob_ else 0, json.dumps(self.base)))
            self.pdb.executemany("insert into mimports values (?, ?)", ((self.self_mod, m) for m in self.proj_imports))
            self.pdb.execute("insert or replace into mnsb values (?, ?)", (self.self_mod, json.dumps(nsb)))
        return {"module_level": lv, "global": glob_, "base": len(self.base), "consts_last": n}

    def slice_for(self, words):
        """The project constants a window naming `words` needs copied, and the earlier parts of this file their
        statements mention. None: could not be decided (have everything loaded)."""
        q = self.pdb
        found = []
        for i in range(0, len(words), 500):
            chunk = words[i : i + 500]
            found.extend(q.execute("select name, module, part from consts where word in (%s)" % ",".join("?" * len(chunk)), chunk))
        spec, parts, todo, seen = {}, set(), [], set()
        closure = self.base_closure()
        loaded_mods, loaded_parts = closure if closure else (self.base_mods, set())
        if os.environ.get("FRUGAL_TEST_WRONG_SLICE") == "1":
            # test of the safety net only (slice_cases.sh): copy what the base loads already and still say exact,
            # so the real import refuses the duplicates; every file must still come out identical
            loaded_mods, loaded_parts = set(), set()

        part_mods = {m for m, _ in loaded_parts}

        def is_loaded(mod, part):
            return mod in loaded_mods or (mod, part) in loaded_parts

        def take(name, mod, part):
            if name in seen:
                return True
            seen.add(name)
            if mod == self.self_mod:
                if part:
                    parts.add(part)
                todo.append(name)
                return True
            if is_loaded(mod, part):
                return True  # loaded already, with all it mentions
            # the compiled file that holds it: the module itself, or one of its parts (`M._frugal.p<k>`)
            spec[name] = mod if not part else part_mod(mod, part)
            todo.append(name)
            return len(spec) <= SLICE_MAX

        for name, mod, part in found:
            if mod != self.self_mod and not is_loaded(mod, part):
                b = True if mod in self.base_mods or mod in part_mods else self.below(mod)
                if b is None:
                    return None
                if not b:
                    continue  # not below this file: a full compile could not see it either
                # with it, the constants named `<it>.*` of its module (constructors, equations, auxiliary proofs)
                for r in q.execute("select name, module, part from consts where module = ? and name > ? and name < ?",
                                   (mod, name + "\x1f", name + "\x20")):
                    if not take(*r):
                        return {"too_big": True}
            if not take(name, mod, part):
                return {"too_big": True}
        # what the loaded parts mention and is not loaded comes along in every slice
        for ref in sorted(self.needs(loaded_mods, loaded_parts)):
            r = q.execute("select name, module, part from consts where name = ?", (ref,)).fetchone()
            if r is not None and r[1] != self.self_mod and not take(*r):
                return {"too_big": True}
        while todo:
            name = todo.pop()
            for (ref,) in q.execute("select ref from crefs where name = ?", (name,)).fetchall():
                r = q.execute("select name, module, part from consts where name = ?", (ref,)).fetchone()
                if r is not None and not take(*r):
                    return {"too_big": True}
        return {"spec": spec, "parts": parts, "exact": self._closure is not None, "ns": self.ns_sources()}

    def ns_sources(self):
        """The parts to take namespaces from: one for each namespace the files below register, unless the base
        loads it already."""
        closure = self.base_closure()
        loaded_mods, loaded_parts = closure if closure else (self.base_mods, set())
        out = set()
        for src in self.nsb_below().values():
            sp = split_part(src, self.pdb)
            if sp and (sp[0] in loaded_mods or sp in loaded_parts):
                continue
            out.add(src)
        return sorted(out)


def quot_given(db, state):
    """Plays through Lean's choice of quotation-context numbers for the planned window (`<state>.hints`: where each
    one starts looking, in order; see `quotHints` in Frugal.lean): from each start, the first number neither used by
    an earlier window (table `quot`) nor taken earlier in this window. The earlier ones met on the way are given to
    the process (`<state>.quot`), so it steps past them exactly as one long run would, and the window does not have
    to run again. A start the planner could not see only risks a clash, which the commit check still catches."""
    hf = state + ".hints"
    if not os.path.exists(hf):
        return 0
    starts = read_nums(hf)
    os.remove(hf)
    mine, given = set(), set()
    for n in starts:
        while True:
            if n in mine:
                n += 1
            elif db.execute("select 1 from quot where n = ?", (n,)).fetchone():
                given.add(n)
                n += 1
            else:
                break
        mine.add(n)
    write_nums(state + ".quot", sorted(given | set(read_nums(state + ".quot"))))
    return len(given)


def answer(db, state, load_mb, project=None):
    """Turns a plan into the list of parts to load (or a shorter window, or more text). Returns a note for the log."""
    with open(state + ".want", encoding="utf-8") as h:
        words = [w for w in h.read().split("\n") if w]
    os.remove(state + ".want")
    if words == ["+"]:
        return {"more_text": True}
    if "*" in words:
        with open(state + ".load", "w") as h:
            h.write("all")
        return {"load": "all"}
    parts = set()
    for i in range(0, len(words), 500):
        chunk = words[i : i + 500]
        q = "select distinct part from names where word in (%s)" % ",".join("?" * len(chunk))
        parts.update(r[0] for r in db.execute(q, chunk))
    sl = None
    if project is not None and not project.module_system:
        sl = project.slice_for(words)
        if sl is None:
            with open(state + ".load", "w") as h:
                h.write("all")
            return {"load": "all", "why": "could not tell which modules are below this file"}
        if sl.get("too_big"):
            with open(state + ".window") as h:
                window = int(h.read().split()[1])
            if window > 1:
                with open(state + ".wsize", "w") as h:
                    h.write(str(window // 2))
                os.remove(state + ".window")
                return {"words": len(words), "slice": "too big", "window": window, "halved": True}
            with open(state + ".load", "w") as h:
                h.write("all")
            return {"load": "all", "why": "the slice of one command is too big"}
        parts |= sl["parts"]
        with open(state + ".slice", "w", encoding="utf-8") as h:
            h.write(("#exact\n" if sl.get("exact") else "") + "".join(f"{m}\t{n}\n" for n, m in sl["spec"].items()) +
                    "".join(f"#ns\t{m}\n" for m in sl.get("ns", [])))
    mb = 0.0
    for i in range(0, len(parts), 500):
        chunk = sorted(parts)[i : i + 500]
        q = "select coalesce(sum(mb), 0) from parts where part in (%s) and global = 0" % ",".join("?" * len(chunk))
        mb += db.execute(q, chunk).fetchone()[0]
    with open(state + ".window") as h:
        window = int(h.read().split()[1])
    if mb > load_mb and window > 1:
        with open(state + ".wsize", "w") as h:
            h.write(str(window // 2))
        os.remove(state + ".window")
        return {"words": len(words), "parts": len(parts), "parts_mb": round(mb, 1), "window": window, "halved": True}
    with open(state + ".load", "w") as h:
        h.write(" ".join(str(p) for p in sorted(parts)))
    note = {"words": len(words), "parts": len(parts), "parts_mb": round(mb, 1), "window": window}
    if sl is not None:
        note["slice"] = len(sl["spec"])
    return note


def parse_cli(raw_argv=None):
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("frugal_bin")
    ap.add_argument("-o", dest="olean", default=None)
    ap.add_argument("-i", dest="ilean", default=None)
    ap.add_argument("-c", dest="c_file", default=None)
    ap.add_argument("--setup", dest="setup", default=None)
    ap.add_argument("--module", dest="module", default=None)
    ap.add_argument("-D", dest="defs", action="append", default=[])
    for opt in ("-R", "-j", "-t", "-T", "-M", "-s", "-b", "--plugin", "--load-dynlib", "--threads", "--tstack", "--memory", "--timeout", "--trust", "--root"):
        ap.add_argument(opt, dest="_ignored_opts", action="append", default=[])
    ap.add_argument("positional", nargs="*")
    cli, _ = ap.parse_known_args(raw_argv)
    lean_files = [p for p in cli.positional if p.endswith(".lean")]
    src_file = lean_files[-1] if lean_files else None
    cmd = ["frugal"]
    if src_file:
        cmd.append(src_file)
    if cli.olean:
        cmd.extend(["-o", cli.olean])
    if cli.ilean:
        cmd.extend(["-i", cli.ilean])
    if cli.c_file:
        cmd.extend(["-c", cli.c_file])
    if cli.setup:
        cmd.extend(["--setup", cli.setup])
    if cli.module:
        cmd.extend(["--module", cli.module])
    for d in cli.defs:
        cmd.extend(["-D", d])
    return cli, src_file, cmd


def main():
    cli, src_file, frugal_cmd = parse_cli()
    frugal_path = os.path.abspath(cli.frugal_bin)
    if os.path.basename(frugal_path) != "frugal" or not os.path.isfile(frugal_path):
        raise SystemExit(f"frugal driver: expected executable named 'frugal', got {frugal_path}")
    state = os.environ.get("FRUGAL_STATE") or ((cli.olean or (src_file + ".olean")) + ".state")
    prune = os.environ.get("FRUGAL_PRUNE") == "1" and os.environ.get("FRUGAL_ROLL") == "1"
    max_mb = int(os.environ.get("FRUGAL_MAX_MB", "3000"))
    load_mb = float(os.environ.get("FRUGAL_LOAD_MB", str(max_mb / 2)))
    max_procs = int(os.environ.get("FRUGAL_MAX_PROCS", "0"))
    log = os.environ.get("FRUGAL_PROCS_LOG")
    out = cli.olean
    env = dict(os.environ)
    env["PATH"] = os.path.dirname(frugal_path) + os.pathsep + env.get("PATH", "")
    plan_bytes = int(os.environ.get("FRUGAL_PLAN_BYTES", str(8 << 20)))
    windows = prune and src_file is not None and os.environ.get("FRUGAL_WINDOWED", "1") == "1"
    if windows:
        have_snapshot = os.path.exists(state + ".src") and os.path.exists(state + ".srcid")
        if have_snapshot and open(state + ".srcid").read().strip() != source_digest(src_file):
            for f in [state] + glob.glob(glob.escape(state) + ".*"):
                if os.path.isfile(f) or os.path.islink(f):
                    os.remove(f)
            have_snapshot = False
        if not have_snapshot:
            prepare_source(src_file, state)
        env["FRUGAL_SOURCE_ID"] = open(state + ".srcid").read().strip()
    db = open_index(state) if prune else None
    pdb_path = os.environ.get("FRUGAL_PROJECT_DB")
    pdb = open_project(pdb_path) if prune and pdb_path else None
    project = None
    if prune:
        # a commit that never happened (the driver stopped between a process and its check): run that window again
        for f in glob.glob(glob.escape(state) + ".next.*") + glob.glob(glob.escape(state) + ".quot.new"):
            os.remove(f)
    grow = 1
    rc, procs = 75, 0
    while rc in (75, 76):
        if max_procs and procs >= max_procs:
            print(f"frugal driver: stopped after {procs} processes", file=sys.stderr)
            rc = 3
            break
        if pdb is not None and project is None and os.path.exists(state + ".imports"):
            # the front end has named the file's imports: its slice base (once per compile of the file)
            project = Project(pdb, state)
            if not os.path.exists(state + ".slicebase"):
                project.start()
        chosen = (plain_start(db, state, project) or whole_instead(db, state)) if db is not None else None
        if chosen:
            with open(state + ".load", "w") as h:
                h.write("whole")
        cut = cut_window(state, plan_bytes * grow) if windows else None
        if project is not None and not project.module_system and not os.path.exists(state + ".load"):
            # a plan runs the file's `open`s and `namespace`s too: it gets the namespaces of the files below
            ns = project.ns_sources()
            if ns:
                with open(state + ".slice", "w", encoding="utf-8") as h:
                    h.write("".join(f"#ns\t{m}\n" for m in ns))
        given = open(state + ".load").read().strip() if db is not None and os.path.exists(state + ".load") else None
        if given in ("whole", "all"):
            # plain rolling or full-part fallback: seed every quotation context already taken by earlier parts
            prior = {r[0] for r in db.execute("select n from quot")} | set(read_nums(state + ".quot"))
            write_nums(state + ".quot", sorted(prior))
        t = time.time()
        p = subprocess.Popen(frugal_cmd, env=env)
        _, status, ru = os.wait4(p.pid, 0)
        rc = os.waitstatus_to_exitcode(status)
        procs += 1
        rec = {"out": out, "rc": rc, "seconds": round(time.time() - t, 1),
               "peak_mb": ru.ru_maxrss // (1 << 20 if sys.platform == "darwin" else 1 << 10)}
        if chosen:
            rec["whole"] = chosen  # plain rolling, chosen: not a fallback
        elif given in ("all", "whole"):
            rec["fallback"] = given  # every part loaded (an error under a pruned load), or plain rolling
        if cut:
            rec["text"] = cut
        if os.path.exists(state + ".cursor"):
            rec["cursor_kb"] = os.path.getsize(state + ".cursor") // 1024
        if os.path.exists(state + ".loaded"):
            with open(state + ".loaded") as h:
                f = h.read().split()
            os.remove(state + ".loaded")
            rec["modules_loaded"], rec["sliced"] = int(f[0]), int(f[1])
        if os.path.exists(state + ".memory"):
            # what writing this process's part cost (Frugal.lean measuredWrite), in MB: held at its start, held
            # before the write, peak before and after the write, and the file's size
            with open(state + ".memory") as h:
                f = h.read().split()
            os.remove(state + ".memory")
            if len(f) >= 5:
                rec["write"] = dict(zip(("base_mb", "held_mb", "peak_before_mb", "peak_after_mb", "file_mb", "pieces"), map(int, f)))
        if db is not None:
            rc, note = settle(db, state, rc, out, project)
            if rc == 0 and project is not None:
                globals_f = state + ".globals"
                anyg = os.path.exists(globals_f) and open(globals_f).read().strip() != ""
                rec["module"] = project.finish(anyg)
            if note:
                rec["commit"] = note
                if "part" in note:
                    grow = 1
            if rc == 76:
                rec["plan"] = answer(db, state, load_mb, project)
                if os.path.exists(state + ".load"):
                    rec["plan"]["quot_given"] = quot_given(db, state)
                if rec["plan"].get("more_text"):
                    grow *= 2
        if log:
            with open(log, "a") as h:
                h.write(json.dumps(rec) + "\n")
    if pdb is not None:
        pdb.close()
    if db is not None:
        db.close()
        if rc not in (75, 76):
            # done, well or badly: the state goes (the parts stay: they are the output)
            for f in glob.glob(glob.escape(state) + ".*"):
                os.remove(f)
    return rc


if __name__ == "__main__":
    sys.exit(main())
