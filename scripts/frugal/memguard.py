#!/usr/bin/env python3
"""UNTRUSTED helper. A job may run short of memory, but it must never take the machine down with it.

Why: on 12-03 two relay cases (bigfile 1e7, bigproof 1e7) each ran for hours and then starved their runner of
memory. GitHub lost the runner, nothing was saved, and the next leg began again from nothing. Under the relay
no memory group can be used (a frozen job must not have one in its process tree), and the kernel's own
out-of-memory killer acts too late: the runner's agent stops answering first.

So one watcher thread runs beside every stage. It reads how much memory the machine still has (free RAM plus
free disk-as-memory, from /proc/meminfo) twice a second:

  * when that falls below a floor and growing is allowed, it adds disk as extra memory, a chunk at a time, while
    the disk can spare it, so a stage that only needs more than RAM gets it without starting again;
  * when it can grow no more, it kills the stage's process group: the stage fails, the caller's next rung or
    retry takes over, and the machine and its agent live on.

It also holds a stage to its own memory limit, if given one (`cap_mb`): the memory the stage's processes really
hold (their private RAM plus what of it is on disk-as-memory; not the files they merely map, which the machine can
drop and read again) is summed over the stage's process group, and over the limit the group is killed. This is
what a memory group (cgroup) did before, done instead by a thread inside the job itself, so it holds the same on
an ordinary runner, under the relay, and after a frozen job is thawed on another machine (a memory group would
have to be in the process tree, and a thawed job comes back outside it).

Anything can use it: `Guard(pgid, work).start()` ... `.stop()` returns what happened. Linux only (no-op
elsewhere). Settings from the environment, each optional:
  MEMGUARD_FLOOR_MB      headroom kept for the machine itself (default 2048)
  MEMGUARD_GROW          0 to never add disk as memory (default 1)
  MEMGUARD_STEP_GB       chunk size (default 8)
  MEMGUARD_MAX_SWAP_GB   most disk-as-memory in all, counting what is already there
                         (default $RELAY_SWAP_GB, else 64; under the relay the disk must also hold the frozen job)
  MEMGUARD_KEEP_DISK_GB  disk always left free (default 12)
  MEMGUARD_FREEZE_MARGIN_GB  under the relay, room kept beyond what a freeze needs (default 6); see swap_room_gb
  MEMGUARD_SWAP_DIR      where disk-as-memory files go and whose free disk counts (default: `work`). Under the
                         relay the job's folder is a disk image that travels (relay.py disk_make), and disk-as-memory
                         must not be on it: it does not travel, and memory paged out through an image can lock up
                         the machine. So the relay legs point this at a folder on the machine's own disk.
Chunks are files named swapfile-g<N> there; whoever moves that folder elsewhere must leave them out.
"""
import os
import signal
import subprocess
import sys
import threading
import time


def ram_swap_kb():
    """(size, used) in kB of the swap that lives in RAM itself (compressed memory, /dev/zram*). It is no room
    beyond RAM: what it holds is taken from RAM, and MemAvailable already shows that. 12-04: a 96 GB compressed
    device made a 16 GB runner look as if it had 104 GB of swap, so the guard would never have added disk or
    stopped a job in time. Kept in kB, the unit the kernel reports, so sums and differences are exact (rounding
    each figure to MB first made the totals drift by 1 MB, which the selftest caught on 12-04)."""
    size = used = 0
    try:
        with open("/proc/swaps") as f:
            for line in f.readlines()[1:]:
                parts = line.split()
                if parts and parts[0].startswith("/dev/zram"):
                    size += int(parts[2])
                    used += int(parts[3])
    except (OSError, ValueError, IndexError):
        pass
    return size, used


def ram_swap_mb():
    size, used = ram_swap_kb()
    return size // 1024, used // 1024


def meminfo():
    """(available RAM, free swap, total swap) in MB, or None where there is no /proc/meminfo. Swap here is only
    swap beyond RAM (on disk): compressed memory in RAM is left out (ram_swap_kb). All arithmetic in kB; one
    rounding to MB at the end."""
    try:
        vals = {}
        with open("/proc/meminfo") as f:
            for line in f:
                k, v = line.split(":", 1)
                vals[k] = int(v.split()[0])
        size, used = ram_swap_kb()
        return (vals["MemAvailable"] // 1024, max(0, vals.get("SwapFree", 0) - (size - used)) // 1024,
                max(0, vals.get("SwapTotal", 0) - size) // 1024)
    except (OSError, KeyError, ValueError):
        return None


def mem_total_mb():
    try:
        with open("/proc/meminfo") as f:
            for line in f:
                if line.startswith("MemTotal:"):
                    return int(line.split()[1]) // 1024
    except OSError:
        pass
    return 0


def swap_dir(work):
    """Where disk-as-memory files go, and whose free space counts: $MEMGUARD_SWAP_DIR if set; else, when `work` is on
    a disk image (a loop device, as a relay job's folder is), a folder beside the image file on the machine's own
    disk; else `work`. Found from the mount itself, so nothing depends on a setting being passed along (12-05: the
    relay self-test did not set it, read the free space of its 2 GB image, and refused to freeze)."""
    d = os.environ.get("MEMGUARD_SWAP_DIR")
    if not d:
        d = work
        try:
            src = subprocess.run(["findmnt", "-n", "-o", "SOURCE", "--target", work], capture_output=True, text=True).stdout.strip()
            if src.startswith("/dev/loop"):
                back = subprocess.run(["losetup", "-n", "-O", "BACK-FILE", src], capture_output=True, text=True).stdout.strip()
                if back.startswith("/"):
                    d = os.path.join(os.path.dirname(back), "relay-swap")
        except OSError:
            pass
    os.makedirs(d, exist_ok=True)
    return d


def swap_room_gb(path, keep_disk_gb=None):
    """How many more GB of disk may be made into memory now, on the disk that holds `path`.

    Always: leave MEMGUARD_KEEP_DISK_GB free. Under the relay ($RELAY_EXIT set) also: the job must stay freezable
    at any moment. A frozen job is written out while its disk-as-memory still exists, and it is at most all of
    RAM (R) plus all of the disk-as-memory (S); so with F free now and g more made into memory,
    F - g >= R + S + g + margin, that is g <= (F - R - S - margin) / 2. (On 12-04 a relay leg of `bigproof 1e7`
    was lost with its runner at freeze time: 36 GB of disk had been made into memory up front, and that plus a
    frozen image of RAM and swap did not fit on the ~89 GB disk.)"""
    try:
        st = os.statvfs(path)
    except OSError:
        return 0
    free = st.f_bavail * st.f_frsize / (1 << 30)
    keep = _env_num("MEMGUARD_KEEP_DISK_GB", 12) if keep_disk_gb is None else keep_disk_gb
    room = free - keep
    if os.environ.get("RELAY_EXIT"):
        m = meminfo()
        swap_total = (m[2] if m else 0) / 1024
        room = min(room, (free - mem_total_mb() / 1024 - swap_total - _env_num("MEMGUARD_FREEZE_MARGIN_GB", 6)) / 2)
    return max(0, int(room))


CGROOT = "/sys/fs/cgroup"


def fence(pids, name="relayjob", reserve_mb=None):
    """Hold a job to what the machine can spare less a reserve (line_mb), in a memory group made for it: past that line the kernel puts the
    job's own pages on disk-as-memory instead of squeezing everything else on the machine, the runner's agent
    above all. (12-04: a relay leg of `bigproof 1e7` left the machine 100-300 MB of RAM for four hours, and a
    later leg was lost with its runner.) The line is `memory.high`, which slows and swaps the job but never
    kills it; stopping a job that cannot be served is left to the Guard, which reads the same line (fenced()).
    Made with plain writes to the cgroup files, no process of its own in the job's tree, so the job can still
    be frozen; after a thaw the caller fences the thawed processes again. Processes the job starts later are
    inside it by inheritance. Returns the group's path, or None where it cannot be made (not Linux, no sudo)."""
    if meminfo() is None:
        return None
    path = f"{CGROOT}/{name}"
    script = (f"grep -qw memory {CGROOT}/cgroup.subtree_control || echo +memory > {CGROOT}/cgroup.subtree_control; "
              f"mkdir -p {path} && "
              + " ".join(f"(echo {int(p)} > {path}/cgroup.procs 2>/dev/null || true);" for p in pids))
    r = subprocess.run(["sudo", "sh", "-c", script], capture_output=True, text=True)
    if r.returncode != 0:
        return None
    return path if set_line(path, reserve_mb) else None


def line_mb(held_mb, reserve_mb=None):
    """Where the line goes: what the job holds now plus what the machine still has free, less a reserve. Not
    total RAM less a reserve: that ignores what everything else on the machine already uses (12-04 self-test on
    a runner: a line at RAM - 1.5 GB left the machine 666 MB). The sum is steady as the job grows (what it takes
    is what the machine loses) and falls when anything else grows, so set again now and then it follows."""
    reserve = reserve_mb or _env_num("MEMGUARD_RESERVE_MB", 2048)
    return max(1024, int(held_mb + meminfo()[0] - reserve))


def _group_held_mb(path):
    held = 0
    for line in open(path + "/memory.stat"):
        k, v = line.split()
        if k in ("anon", "shmem"):
            held += int(v)
    return held // (1 << 20)


def set_line(path, reserve_mb=None):
    """Set (or set again) a fenced group's line from what it and the machine hold now. True if written."""
    try:
        high = line_mb(_group_held_mb(path), reserve_mb)
    except (OSError, ValueError, TypeError):
        return False
    return subprocess.run(["sudo", "sh", "-c", f"echo {high}M > {path}/memory.high"], capture_output=True).returncode == 0


def unfence(name="relayjob"):
    """Lift the line (memory.high = max) and keep the group. Before a freeze: the checkpoint tool reads every page
    of the job, pages on disk-as-memory included, and under the line each page read back would push another
    out, slowing the freeze to a crawl. True if lifted."""
    if meminfo() is None:
        return False
    r = subprocess.run(["sudo", "sh", "-c", f"[ -d {CGROOT}/{name} ] && echo max > {CGROOT}/{name}/memory.high"],
                       capture_output=True, text=True)
    return r.returncode == 0


def fenced(pid):
    """(high, held, group path) in MB for the memory group `pid` is in, if that group has a `memory.high` line; else None.
    `held` is what the group cannot give back without disk-as-memory: its anonymous and shared memory, not the
    files it has mapped or read (those the kernel drops and reads again)."""
    try:
        rel = open(f"/proc/{pid}/cgroup").read().strip().split("::", 1)[1]
        d = CGROOT + rel
        high = open(d + "/memory.high").read().strip()
        if high == "max":
            return None
        return int(high) // (1 << 20), _group_held_mb(d), d
    except (OSError, IndexError, ValueError):
        return None


def _env_num(name, default):
    try:
        return float(os.environ.get(name) or default)
    except ValueError:
        return float(default)


class Guard:
    def __init__(self, pgid, work, grow=True, every=0.5, cap_mb=None):
        self.pgid, self.work, self.every, self.cap = pgid, work, every, cap_mb
        self.floor = _env_num("MEMGUARD_FLOOR_MB", 2048)
        self.grow = grow and os.environ.get("MEMGUARD_GROW", "1") != "0"
        self.step = _env_num("MEMGUARD_STEP_GB", 8)
        self.max_swap = _env_num("MEMGUARD_MAX_SWAP_GB", os.environ.get("RELAY_SWAP_GB") or 64)
        self.keep_disk = _env_num("MEMGUARD_KEEP_DISK_GB", 12)
        self.rec = {"min_headroom_mb": None, "grown_gb": 0, "grow_failed": None, "killed": False}
        self._lined = 0
        if cap_mb:
            self.rec.update(cap_mb=int(cap_mb), peak_held_mb=0)
        self._halt = threading.Event()
        self._thread = None

    def start(self):
        if meminfo() is None:
            return self
        self._thread = threading.Thread(target=self._loop, daemon=True)
        self._thread.start()
        return self

    def stop(self):
        self._halt.set()
        if self._thread:
            self._thread.join(timeout=5)
        return dict(self.rec)

    def _add_chunk(self, swap_total_mb):
        """Add one chunk of disk as memory; returns GB added (0 if the disk or the limit says no)."""
        where = swap_dir(self.work)
        gb = int(min(self.step, swap_room_gb(where, self.keep_disk), self.max_swap - swap_total_mb / 1024))
        if gb < 2:
            return 0
        n = 0
        while os.path.exists(os.path.join(where, f"swapfile-g{n}")):
            n += 1
        path = os.path.join(where, f"swapfile-g{n}")
        cmds = [["sudo", "fallocate", "-l", f"{gb}G", path], ["sudo", "chmod", "600", path], ["sudo", "mkswap", path], ["sudo", "swapon", path]]
        for c in cmds:
            r = subprocess.run(c, capture_output=True, text=True)
            if r.returncode != 0:
                self.rec["grow_failed"] = (" ".join(c[:2]) + ": " + (r.stderr or r.stdout).strip())[:200]
                subprocess.run(["sudo", "rm", "-f", path], capture_output=True)
                return 0
        return gb

    def held_mb(self):
        """Memory really held by the stage's process group, in MB: private RAM (anonymous and shared-anonymous)
        plus what of it was put on disk-as-memory. Processes that end or are unreadable count as nothing."""
        total = 0
        for pid in os.listdir("/proc"):
            if not pid.isdigit():
                continue
            try:
                if os.getpgid(int(pid)) != self.pgid:
                    continue
                with open(f"/proc/{pid}/status") as f:
                    for line in f:
                        if line.startswith(("RssAnon:", "RssShmem:", "VmSwap:")):
                            total += int(line.split()[1])
            except (OSError, ValueError):
                continue
        return total // 1024

    def _kill(self, why, **seen):
        try:
            os.killpg(self.pgid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        self.rec.update(killed=True, killed_why=why, **seen)

    def _loop(self):
        while not self._halt.wait(self.every):
            m = meminfo()
            if m is None:
                return
            if self.cap:
                held = self.held_mb()
                self.rec["peak_held_mb"] = max(self.rec["peak_held_mb"], held)
                if held > self.cap:
                    return self._kill("over the stage's own memory limit", killed_at_held_mb=held)
            avail, swap_free, swap_total = m
            f = fenced(self.pgid)
            if f:  # a fenced job can only use what is left under its line, whatever the machine has free
                if time.time() - self._lined > 5 and abs(line_mb(f[1]) - f[0]) > 256:
                    set_line(f[2])  # the rest of the machine grew or shrank: move the line with it
                    self._lined = time.time()
                avail = min(avail, max(0, f[0] - f[1]))
            head = avail + swap_free
            if self.rec["min_headroom_mb"] is None or head < self.rec["min_headroom_mb"]:
                self.rec["min_headroom_mb"] = head
            if head >= self.floor:
                continue
            if self.grow and self.rec["grow_failed"] is None:
                got = self._add_chunk(swap_total)
                if got:
                    self.rec["grown_gb"] += got
                    continue
                self.rec["grow_failed"] = self.rec["grow_failed"] or "no disk or limit left to grow into"
            return self._kill("the machine was about to run out of memory", killed_at_headroom_mb=head)


HOG = """import sys, time
x, limit = [], int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 40
while len(x) * 50 < limit:
    x.append(b"\\x01" * (50 << 20))  # written, so really held (a fresh zeroed buffer would not be)
    time.sleep(0.1)  # about 500 MB a second: faster than a compiler grows
print("hog done", len(x) * 50, "MB", flush=True)
"""


SELFTEST_SECONDS = 240  # each self-test, well under the job's 20 minutes (a passing one takes at most ~2 minutes)


def bounded_wait(p, mode, poll=None):
    """Wait for a self-test's hog with a time limit. Every 30 s print where the machine is (stderr, so the JSON line
    on stdout stays one line); past SELFTEST_SECONDS kill the hog's group and say so. 12-06: a self-test hung until
    the job's own 20-minute limit, and GitHub keeps no log of a job stopped that way, so which test and why was
    lost. Returns True if the hog ended by itself."""
    t0 = last = time.time()
    while p.poll() is None:
        if poll:
            poll()
        now = time.time()
        if now - last >= 30:
            last = now
            avail, swap_free, swap_total = meminfo()
            try:
                psi = open("/proc/pressure/memory").read().split("\n")[1]
            except OSError:
                psi = "?"
            print(f"[{mode} {now - t0:.0f}s] available {avail} MB, swap {swap_total - swap_free}/{swap_total} MB used, pressure {psi}", file=sys.stderr, flush=True)
        if now - t0 > SELFTEST_SECONDS:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except OSError:
                pass
            p.wait()
            return False
        time.sleep(0.2)
    return True


def selftest(mode, work):
    """Linux, with sudo. `grow`: a job needing RAM + 6 GB must finish, the guard adding disk as memory.
    `kill`: a job that never stops asking must be stopped while the machine still has the floor left.
    `fence`: a job needing RAM + 4 GB, held under a line set from what the machine can spare less 2 GB, must
    finish on disk-as-memory while the machine keeps at least 1 GB of RAM free throughout.
    `zram`: a compressed-memory device in RAM must not add to the swap the guard counts as room.
    `cap`: a job that asks for more than its own limit (1 GB here) must be stopped near that limit, long before the
    machine runs short.
    Prints one JSON line and exits non-zero on failure."""
    import json

    avail, _, _ = meminfo()
    if mode == "grow":
        os.environ.update(MEMGUARD_STEP_GB="4", MEMGUARD_MAX_SWAP_GB="16")
        p = subprocess.Popen([sys.executable, "-c", HOG, str(avail + 6 * 1024)], start_new_session=True)
        g = Guard(p.pid, work, grow=True).start()
        done = bounded_wait(p, mode)
        r = g.stop()
        r["timed_out"] = not done
        ok = done and p.returncode == 0 and r["grown_gb"] >= 4 and not r["killed"]
    elif mode == "fence":
        os.environ.update(MEMGUARD_STEP_GB="4", MEMGUARD_MAX_SWAP_GB="16")
        p = subprocess.Popen([sys.executable, "-c", HOG, str(avail + 4 * 1024)], start_new_session=True)
        where = fence([p.pid], name="memguard-selftest")
        g = Guard(p.pid, work, grow=True).start()
        low = [10 ** 9]
        done = bounded_wait(p, mode, poll=lambda: low.__setitem__(0, min(low[0], meminfo()[0])))
        r = g.stop()
        r.update(fence=where, min_machine_available_mb=low[0], timed_out=not done)
        ok = done and where is not None and p.returncode == 0 and not r["killed"] and r["grown_gb"] >= 4 and low[0] >= 1024
    elif mode == "zram":
        # compressed memory in RAM must not count as room: the guard's swap total stays the same with it on
        before = meminfo()
        def run(c):
            try:
                return subprocess.run(c, capture_output=True, text=True, timeout=60)
            except subprocess.TimeoutExpired:
                return subprocess.CompletedProcess(c, 124, "", "timed out after 60 s")
        run(["sudo", "modprobe", "zram"])
        dev = run(["sudo", "zramctl", "--find", "--size", "2G"]).stdout.strip()
        on = bool(dev) and run(["sudo", "mkswap", dev]).returncode == 0 and run(["sudo", "swapon", "-p", "100", dev]).returncode == 0
        during, seen = meminfo(), ram_swap_mb()
        if on:
            run(["sudo", "swapoff", dev]); run(["sudo", "zramctl", "--reset", dev])
        r = {"zram": dev, "on": on, "ram_swap_mb": seen[0], "swap_total_before": before[2], "swap_total_during": during[2]}
        ok = on and seen[0] >= 2000 and during[2] == before[2]
        print(json.dumps({"selftest": mode, "ok": ok, **r}), flush=True)
        return ok
    elif mode == "cap":
        p = subprocess.Popen([sys.executable, "-c", HOG], start_new_session=True)
        g = Guard(p.pid, work, grow=False, cap_mb=1024).start()
        done = bounded_wait(p, mode)
        r = g.stop()
        r["timed_out"] = not done
        # stopped for its own limit, near it (the hog grows ~250 MB between two looks), with the machine far from short
        ok = done and r["killed"] and p.returncode == -9 and "limit" in r.get("killed_why", "") and 1024 < r["killed_at_held_mb"] < 2048 and r["min_headroom_mb"] > 4 * g.floor
    else:
        p = subprocess.Popen([sys.executable, "-c", HOG], start_new_session=True)
        g = Guard(p.pid, work, grow=False).start()
        done = bounded_wait(p, mode)
        r = g.stop()
        r["timed_out"] = not done
        ok = done and r["killed"] and p.returncode == -9 and r["min_headroom_mb"] > g.floor / 4
    print(json.dumps({"selftest": mode, "ok": ok, "exit": p.returncode, "start_available_mb": avail, **r}), flush=True)
    return ok


if __name__ == "__main__":
    #   python3 memguard.py selftest grow|kill|cap|fence|zram [WORKDIR]
    if len(sys.argv) >= 3 and sys.argv[1] == "selftest":
        sys.exit(0 if selftest(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else os.getcwd()) else 1)
