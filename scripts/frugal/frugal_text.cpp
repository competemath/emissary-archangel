// UNTRUSTED (the front end only compiles; the unmodified checker decides). Two helpers for Frugal.lean so that the
// text of a file is never copied into the process's own memory:
//
//  * frugal_map_text: the file as a Lean `String` whose bytes are the file's pages, mapped read-only (MAP_PRIVATE):
//    the system reads them in as they are touched and may drop them again, so a theorem of any length costs
//    memory only for the stretch being worked on. The object is persistent (reference count 0: Lean never frees or
//    changes it; anything that would change it copies first). Rejected, like IO.FS.readFile, if it is not UTF-8.
//  * frugal_range_hash: Lean's hash of the `String` made of bytes [b, e) of a string, without making that string
//    (`lean_string_hash` is `hash_str(size, bytes, 11)`; checked against it by the self-test in Frugal.lean).
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

namespace lean { uint64_t hash_str(size_t len, unsigned char const * str, uint64_t init_value); }

// strict UTF-8 (no overlong forms, no surrogates, nothing past U+10FFFF), as String.fromUTF8? wants; counts characters
static bool utf8_count(const unsigned char * s, size_t n, size_t * chars) {
    size_t i = 0, c = 0;
    while (i < n) {
        unsigned char b = s[i];
        if (b < 0x80) { i += 1; }
        else if (b >= 0xC2 && b <= 0xDF) {
            if (i + 1 >= n || (s[i+1] & 0xC0) != 0x80) return false;
            i += 2;
        } else if (b >= 0xE0 && b <= 0xEF) {
            if (i + 2 >= n || (s[i+1] & 0xC0) != 0x80 || (s[i+2] & 0xC0) != 0x80) return false;
            if (b == 0xE0 && s[i+1] < 0xA0) return false;
            if (b == 0xED && s[i+1] >= 0xA0) return false;
            i += 3;
        } else if (b >= 0xF0 && b <= 0xF4) {
            if (i + 3 >= n || (s[i+1] & 0xC0) != 0x80 || (s[i+2] & 0xC0) != 0x80 || (s[i+3] & 0xC0) != 0x80) return false;
            if (b == 0xF0 && s[i+1] < 0x90) return false;
            if (b == 0xF4 && s[i+1] >= 0x90) return false;
            i += 4;
        } else return false;
        c += 1;
    }
    *chars = c;
    return true;
}

static lean_obj_res fail(const char * what, int err) {
    char msg[256];
    snprintf(msg, sizeof msg, "frugal_map_text: %s: %s", what, err ? strerror(err) : "not UTF-8");
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

extern "C" LEAN_EXPORT lean_obj_res frugal_map_text(b_lean_obj_arg path, lean_obj_arg /* world */) {
    int fd = open(lean_string_cstr(path), O_RDONLY);
    if (fd < 0) return fail("open", errno);
    struct stat st;
    if (fstat(fd, &st) != 0) { int e = errno; close(fd); return fail("stat", e); }
    if (st.st_size < 0) { close(fd); return fail("stat", EINVAL); }
    size_t len = (size_t)st.st_size;
    errno = 0;
    long raw_pg = sysconf(_SC_PAGESIZE);
    if (raw_pg <= 0) { int e = errno ? errno : EINVAL; close(fd); return fail("sysconf", e); }
    size_t pg = (size_t)raw_pg;
    // one page in front for the object's header, then the file, then at least one zero byte (the terminator):
    // past the file's end, its last page reads as zeros, and a whole extra page of zeros follows when it ends on
    // a page boundary
    size_t body = ((len + 1 + pg - 1) / pg) * pg;
    int reserve_flags = MAP_PRIVATE | MAP_ANON;
#ifdef MAP_NORESERVE
    reserve_flags |= MAP_NORESERVE;
#endif
    char * base = (char *)mmap(nullptr, pg + body, PROT_READ | PROT_WRITE, reserve_flags, -1, 0);
    if (base == MAP_FAILED) { int e = errno; close(fd); return fail("reserve", e); }
    if (len > 0 && mmap(base + pg, len, PROT_READ, MAP_PRIVATE | MAP_FIXED, fd, 0) == MAP_FAILED) {
        int e = errno; munmap(base, pg + body); close(fd); return fail("map", e);
    }
    close(fd);
    size_t chars = 0;
    if (!utf8_count((const unsigned char *)(base + pg), len, &chars)) { munmap(base, pg + body); return fail("read", 0); }
#ifdef MADV_DONTNEED
    if (len > 0) (void)madvise(base + pg, len, MADV_DONTNEED);
#endif
    lean_string_object * o = (lean_string_object *)(base + pg - sizeof(lean_string_object));
    memset(o, 0, sizeof(lean_string_object));
    o->m_header.m_rc = 0;              // persistent: never counted, never freed, never changed in place
    o->m_header.m_tag = LeanString;
    o->m_size = len + 1;
    o->m_capacity = len + 1;
    o->m_length = chars;
    return lean_io_result_mk_ok((lean_object *)o);
}

extern "C" LEAN_EXPORT uint64_t frugal_range_hash(b_lean_obj_arg s, size_t b, size_t e) {
    size_t n = lean_string_size(s) - 1;
    if (e > n) e = n;
    if (b > e) b = e;
    return lean::hash_str(e - b, (const unsigned char *)lean_string_cstr(s) + b, 11);
}

static lean_obj_res patch_fail(const char * what, int err) {
    char msg[256];
    snprintf(msg, sizeof msg, "frugal_patch_file: %s%s%s", what, err ? ": " : "", err ? strerror(err) : "");
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

// frugal_patch_file: writes the bytes of `s` into the file at byte `off`, in place (pwrite); the file keeps its length.
// Used to overwrite a finished piece of a giant command with its name and spaces ("A command split across
// processes" in Frugal.lean): same length, so every byte offset into the file stays valid.
extern "C" LEAN_EXPORT lean_obj_res frugal_patch_file(b_lean_obj_arg path, size_t off, b_lean_obj_arg s, lean_obj_arg /* world */) {
    int fd = open(lean_string_cstr(path), O_WRONLY);
    if (fd < 0) return patch_fail("open", errno);
    struct stat st;
    size_t n = lean_string_size(s) - 1;
    if (fstat(fd, &st) != 0) { int e = errno; close(fd); return patch_fail("stat", e); }
    if (st.st_size < 0 || off > (size_t)st.st_size || n > (size_t)st.st_size - off) { close(fd); return patch_fail("the bytes would pass the end of the file", 0); }
    const char * p = lean_string_cstr(s);
    size_t done = 0;
    while (done < n) {
        ssize_t w = pwrite(fd, p + done, n - done, (off_t)(off + done));
        if (w <= 0) { int e = errno; close(fd); return patch_fail("write", e); }
        done += (size_t)w;
    }
    if (close(fd) != 0) return patch_fail("close", errno);
    return lean_io_result_mk_ok(lean_box(0));
}
