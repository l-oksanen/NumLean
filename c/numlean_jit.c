/* The host JIT of NumLean's kernel language: `NumLean/Kernel/Host/Jit.lean` for the design, `NumLean/TRUSTED.md` and
   the docstring of `Host.Jit.Prepared.trustedRun` for what is trusted of this file. With
   `NumLean/Kernel/Host/Jit/System.lean`, the only code of the JIT that depends on the operating system (Linux:
   `dlopen`, `flock`, `pthread`).

   **What a JIT kernel is.** A shared library compiled at run time from one C text (`Host.Jit.text`, in Lean) that
   defines two functions and refers to no symbol outside itself:

     uint8_t numlean_jit_body(size_t ctx, size_t lo, size_t hi);   the groups lo .. hi-1 of a launch (`Host.bodyText`)
     void    numlean_jit_init(void* const* fns, size_t n);          the functions of the process it may call

   `fns` is `g_fns` below: the panic of the Lean runtime and the functions of the C library that the dialect of the
   host calls (`Dialect.hostBuiltins`), in the order of `Host.Jit.fnNames`. The text calls them through that table, so
   the library has no undefined symbol (a DLL on Windows may have none) and calls the very functions the
   precompiled kernels of this process call (the C library linked into it): the same bits.

   **What this file does.** `numlean_jit_load_checked` loads such a library, compares the text next to it with the
   text of the kernel, and returns the address of its body; `numlean_jit_find`, `numlean_jit_add` are the table of
   the process from keys (strings) to bodies and their texts (a body is found only for its own text); `numlean_jit_key_lock`, `numlean_jit_key_unlock` the lock of one key in
   the process, `numlean_jit_file_lock`, `numlean_jit_file_unlock` the lock of a file between processes (`flock`),
   under which a key is resolved (compiled or loaded) once; a cell (`numlean_jit_cell_*`) is what a call site keeps:
   the body of each precision, resolved at its first launch; `numlean_jit_memo` keeps what is computed once per
   kernel object; `numlean_jit_call` binds the arguments of a launch into the context array and runs the body, on the
   calling thread or on the pool (`numlean_par_for`, `c/numlean_par.c`). */
#define _GNU_SOURCE
/* The ABI of `IO` and `BaseIO` externs of this Lean: no world argument; `BaseIO α` returns the value itself (a
   `size_t` for `USize`, `lean_box(0)` for `Unit`), `IO α` an ok/error object (`lean_io_result_mk_ok`). */
#include <lean/lean.h>

#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <grp.h>
#include <pwd.h>
#include <unistd.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#include "numlean_par.h"

typedef uint8_t (*jit_body)(size_t, size_t, size_t);
typedef void (*jit_init)(void* const*, size_t);

/* ---------------------------------------------------------------------------------------------------------- */
/* The functions of the process that a JIT kernel calls                                                         */
/* ---------------------------------------------------------------------------------------------------------- */

static void jit_panic(const char* msg) { lean_internal_panic(msg); }

/* In the order of `Host.Jit.fnNames` (Lean): the panic, then `Dialect.hostBuiltins` but `fabs`, `sqrt`, `fma`
   (instructions), at `double` then `float`. */
static void* const g_fns[] = {
  (void*)&jit_panic,
  (void*)&exp, (void*)&expf, (void*)&log, (void*)&logf, (void*)&sin, (void*)&sinf,
  (void*)&cos, (void*)&cosf, (void*)&tanh, (void*)&tanhf,
};
#define JIT_NFNS (sizeof g_fns / sizeof g_fns[0])

/* `Host.Jit.fnCount`: the number of entries the texts expect. */
LEAN_EXPORT size_t numlean_jit_fn_count(lean_obj_arg unit) {
  (void)unit;
  return JIT_NFNS;
}

/* ---------------------------------------------------------------------------------------------------------- */
/* Loading a library                                                                                            */
/* ---------------------------------------------------------------------------------------------------------- */

/* The tests of the loaded libraries, by body (few: one per kernel and precision). */
typedef struct { size_t body, test; } jit_test_entry;
static pthread_mutex_t g_tests_mu = PTHREAD_MUTEX_INITIALIZER;
static jit_test_entry* g_tests = NULL;
static size_t g_ntests = 0, g_captests = 0;
static void tests_add(size_t body, size_t test) {
  pthread_mutex_lock(&g_tests_mu);
  if (g_ntests == g_captests) {
    size_t nc = g_captests ? 2 * g_captests : 16;
    jit_test_entry* t = realloc(g_tests, nc * sizeof(jit_test_entry));
    if (!t) lean_internal_panic_out_of_memory();
    g_tests = t;
    g_captests = nc;
  }
  g_tests[g_ntests++] = (jit_test_entry){body, test};
  pthread_mutex_unlock(&g_tests_mu);
}

/* `Host.Jit.loadChecked (so cpath text : @& String) : IO USize`: open the library `so`, then read the file `cpath`
   and compare it with `text` byte for byte; when they are equal, give the library the functions of the process and
   return the address of its body; otherwise close it and return an error. The library is opened before the text is
   read: a library replaced after the comparison is not the one that was opened. The library stays loaded for the
   life of the process. */
LEAN_EXPORT lean_obj_res numlean_jit_load_checked(b_lean_obj_arg so, b_lean_obj_arg cpath, b_lean_obj_arg text) {
  void* h = dlopen(lean_string_cstr(so), RTLD_NOW | RTLD_LOCAL);
  if (!h) {
    const char* e = dlerror();
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(e ? e : "dlopen failed")));
  }
  size_t tn = lean_string_size(text) - 1;
  int same = 0;
  int fd = open(lean_string_cstr(cpath), O_RDONLY | O_CLOEXEC);
  if (fd >= 0) {
    char* buf = malloc(tn + 1);
    if (!buf) lean_internal_panic_out_of_memory();
    size_t got = 0;
    for (;;) {
      ssize_t r = read(fd, buf + got, tn + 1 - got);
      if (r <= 0) break;
      got += (size_t)r;
      if (got == tn + 1) break;
    }
    close(fd);
    same = got == tn && memcmp(buf, lean_string_cstr(text), tn) == 0;
    free(buf);
  }
  if (!same) {
    dlclose(h);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("NumLean JIT: the text next to the library is not the text of the kernel")));
  }
  jit_init init = (jit_init)dlsym(h, "numlean_jit_init");
  jit_body body = (jit_body)dlsym(h, "numlean_jit_body");
  if (!init || !body) {
    dlclose(h);
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("NumLean JIT: the library has no numlean_jit_init or numlean_jit_body")));
  }
  init(g_fns, JIT_NFNS);
  void* test = dlsym(h, "numlean_jit_test");
  if (test) tests_add((size_t)body, (size_t)test);
  return lean_io_result_mk_ok(lean_box_usize((size_t)body));
}

/* `Host.Jit.cpuSupports (t : @& String) : Bool`: the CPU has every feature of the comma-separated list `t`
   (`__builtin_cpu_supports` takes a literal: the features it is asked for are listed here; another is "no"). */
static int jit_cpu_feature(const char* f, size_t n) {
#define JIT_FEATURE(s) if (n == sizeof(s) - 1 && memcmp(f, s, n) == 0) return __builtin_cpu_supports(s);
  JIT_FEATURE("avx512f") JIT_FEATURE("avx512bw") JIT_FEATURE("avx512dq") JIT_FEATURE("avx512vl")
  JIT_FEATURE("avx2") JIT_FEATURE("avx") JIT_FEATURE("fma") JIT_FEATURE("sse4.2") JIT_FEATURE("sse2")
#undef JIT_FEATURE
  return 0;
}
LEAN_EXPORT uint8_t numlean_jit_cpu_supports(b_lean_obj_arg t) {
  const char* s = lean_string_cstr(t);
  __builtin_cpu_init();
  int any = 0;
  while (*s) {
    while (*s == ',' || *s == ' ') s++;
    const char* e = s;
    while (*e && *e != ',' && *e != ' ') e++;
    if (e > s) {
      if (!jit_cpu_feature(s, (size_t)(e - s))) return 0;
      any = 1;
    }
    s = e;
  }
  return any;
}

/* `Host.Jit.testOf (body : USize) : BaseIO USize`: the test of the library whose body is `body`, `0` for a body
   that came from no library (a precompiled body added by `jit_register`). */
LEAN_EXPORT size_t numlean_jit_test_of(size_t body) {
  size_t t = 0;
  pthread_mutex_lock(&g_tests_mu);
  for (size_t i = 0; i < g_ntests; i++)
    if (g_tests[i].body == body) { t = g_tests[i].test; break; }
  pthread_mutex_unlock(&g_tests_mu);
  return t;
}

typedef uint8_t (*jit_test)(const uint64_t*, uint64_t, uint64_t);

/* `Host.Jit.runTestAt`: the C test on the 64-bit words `off, off + 1, …` of the context `vals` (the leaves and the
   flags of the conditions after the slots, `Host.Jit.Prepared.launchImpl`), `m` and `o` saturated by Lean.
   At most 64 words; more (or `vals` too short): 0, the semantics. */
LEAN_EXPORT uint8_t numlean_jit_run_test_at(size_t test, b_lean_obj_arg vals, size_t off, size_t cnt, uint64_t m,
                                            uint64_t o) {
  size_t nb = lean_sarray_size(vals);
  if (cnt > 64 || off > nb / 8 || cnt > nb / 8 - off) return 0;
  uint64_t buf[64];
  memcpy(buf, lean_sarray_cptr(vals) + 8 * off, 8 * cnt);
  return ((jit_test)test)(buf, m, o);
}

/* `Host.Jit.push64`: `x` as eight bytes, little-endian, after the bytes of `b` (in place when `b` is not shared and
   has the room). */
#if !defined(__BYTE_ORDER__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "numlean_jit_push64 writes the bytes of the host: a little-endian host only"
#endif
LEAN_EXPORT lean_obj_res numlean_jit_push64(lean_obj_arg b, uint64_t x) {
  size_t n = lean_sarray_size(b);
  if (!(lean_is_exclusive(b) && lean_sarray_capacity(b) >= n + 8)) {
    lean_object* r = lean_alloc_sarray(1, n, 2 * (n + 8));
    memcpy(lean_sarray_cptr(r), lean_sarray_cptr(b), n);
    lean_dec(b);
    b = r;
  }
  memcpy(lean_sarray_cptr(b) + n, &x, 8);
  lean_to_sarray(b)->m_size = n + 8;
  return b;
}

/* ---------------------------------------------------------------------------------------------------------- */
/* The table of the process: key -> body                                                                       */
/* ---------------------------------------------------------------------------------------------------------- */

typedef struct {
  char* key;
  size_t len;
  char* text; /* the text of the body: `find` returns the body only for this text */
  size_t tlen;
  size_t body;
} jit_entry;

static jit_entry* g_tab = NULL; /* open addressing, a power of two */
static size_t g_cap = 0, g_n = 0;
static pthread_mutex_t g_tab_mu = PTHREAD_MUTEX_INITIALIZER;

static uint64_t jit_hash(const char* s, size_t n) {
  uint64_t h = 1469598103934665603ull;
  for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ull; }
  return h;
}

static size_t tab_find_locked(const char* k, size_t n, const char* t, size_t tn) {
  if (g_cap == 0) return 0;
  size_t i = jit_hash(k, n) & (g_cap - 1);
  while (g_tab[i].key) {
    if (g_tab[i].len == n && memcmp(g_tab[i].key, k, n) == 0)
      return (g_tab[i].tlen == tn && memcmp(g_tab[i].text, t, tn) == 0) ? g_tab[i].body : 0;
    i = (i + 1) & (g_cap - 1);
  }
  return 0;
}

static void tab_put_locked(char* k, size_t n, char* t, size_t tn, size_t body) {
  size_t i = jit_hash(k, n) & (g_cap - 1);
  while (g_tab[i].key) {
    if (g_tab[i].len == n && memcmp(g_tab[i].key, k, n) == 0) { free(k); free(t); return; }  /* the first body stays */
    i = (i + 1) & (g_cap - 1);
  }
  g_tab[i] = (jit_entry){k, n, t, tn, body};
  g_n++;
}

/* `Host.Jit.find (key text : @& String) : BaseIO USize`: the body of the key when its text is `text` (compared byte for
   byte), `0` when the table has no body of the key or one of another text. */
LEAN_EXPORT size_t numlean_jit_find(b_lean_obj_arg key, b_lean_obj_arg text) {
  pthread_mutex_lock(&g_tab_mu);
  size_t b = tab_find_locked(lean_string_cstr(key), lean_string_size(key) - 1, lean_string_cstr(text),
                             lean_string_size(text) - 1);
  pthread_mutex_unlock(&g_tab_mu);
  return b;
}

static char* dup_string(b_lean_obj_arg s, size_t* n) {
  *n = lean_string_size(s) - 1;
  char* k = malloc(*n + 1);
  if (!k) lean_internal_panic_out_of_memory();
  memcpy(k, lean_string_cstr(s), *n + 1);
  return k;
}

/* `Host.Jit.add (key text : @& String) (body : USize) : BaseIO Unit` (unsafe in Lean): the body of the key, whose
   text is `text`, is `body` from now on; a key that has a body keeps it (and its text). */
LEAN_EXPORT lean_obj_res numlean_jit_add(b_lean_obj_arg key, b_lean_obj_arg text, size_t body) {
  size_t n, tn;
  char* k = dup_string(key, &n);
  char* t = dup_string(text, &tn);
  pthread_mutex_lock(&g_tab_mu);
  if (2 * (g_n + 1) > g_cap) {
    size_t nc = g_cap ? 2 * g_cap : 64;
    jit_entry* old = g_tab;
    size_t oc = g_cap;
    g_tab = calloc(nc, sizeof(jit_entry));
    if (!g_tab) lean_internal_panic_out_of_memory();
    g_cap = nc;
    g_n = 0;
    for (size_t i = 0; i < oc; i++)
      if (old[i].key) tab_put_locked(old[i].key, old[i].len, old[i].text, old[i].tlen, old[i].body);
    free(old);
  }
  tab_put_locked(k, n, t, tn, body);
  pthread_mutex_unlock(&g_tab_mu);
  return lean_box(0);
}

/* `Host.Jit.keyLock (key : @& String) : BaseIO USize`, `Host.Jit.keyUnlock (h : USize) : BaseIO Unit`: the lock of one
   key in the process, so that concurrent first launches of one kernel compile it once and two kernels compile at
   the same time. A mutex per key, made at the first lock of the key and kept for the life of the process (few:
   one per kernel, precision and target resolved). */
typedef struct jit_key_lock {
  char* key;
  size_t len;
  pthread_mutex_t mu;
  struct jit_key_lock* next;
} jit_key_lock;
static jit_key_lock* g_key_locks = NULL;
static pthread_mutex_t g_key_locks_mu = PTHREAD_MUTEX_INITIALIZER;

LEAN_EXPORT size_t numlean_jit_key_lock(b_lean_obj_arg key) {
  const char* k = lean_string_cstr(key);
  size_t n = lean_string_size(key) - 1;
  pthread_mutex_lock(&g_key_locks_mu);
  jit_key_lock* l = g_key_locks;
  while (l && !(l->len == n && memcmp(l->key, k, n) == 0)) l = l->next;
  if (!l) {
    l = calloc(1, sizeof(jit_key_lock));
    char* c = malloc(n + 1);
    if (!l || !c) lean_internal_panic_out_of_memory();
    memcpy(c, k, n + 1);
    l->key = c;
    l->len = n;
    pthread_mutex_init(&l->mu, NULL);
    l->next = g_key_locks;
    g_key_locks = l;
  }
  pthread_mutex_unlock(&g_key_locks_mu);
  pthread_mutex_lock(&l->mu);
  return (size_t)l;
}

LEAN_EXPORT lean_obj_res numlean_jit_key_unlock(size_t h) {
  if (h) pthread_mutex_unlock(&((jit_key_lock*)h)->mu);
  return lean_box(0);
}

/* `Host.Jit.fileLock (path : @& String) : IO USize`, `Host.Jit.fileUnlock (fd : USize) : BaseIO Unit`: an exclusive
   `flock` of the file (created), between processes: two processes that resolve one key on one disk compile it
   once. */
LEAN_EXPORT lean_obj_res numlean_jit_file_lock(b_lean_obj_arg path) {
  int fd = open(lean_string_cstr(path), O_RDWR | O_CREAT | O_CLOEXEC, 0644);
  if (fd < 0)
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("NumLean JIT: cannot open the lock file")));
  while (flock(fd, LOCK_EX) != 0) {
    if (errno != EINTR) {
      close(fd);
      return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("NumLean JIT: flock failed")));
    }
  }
  return lean_io_result_mk_ok(lean_box_usize((size_t)fd));
}

LEAN_EXPORT lean_obj_res numlean_jit_file_unlock(size_t fd) {
  flock((int)fd, LOCK_UN);
  close((int)fd);
  return lean_box(0);
}

/* `Host.Jit.count (i : USize) : BaseIO USize`: the kernels this process compiled (0), loaded from the disk (1),
   refused at the load (2). */
static _Atomic size_t g_count[4];
LEAN_EXPORT size_t numlean_jit_count(size_t i) {
  return atomic_load(&g_count[i & 3]);
}
LEAN_EXPORT lean_obj_res numlean_jit_count_add(size_t i) {
  atomic_fetch_add(&g_count[i & 3], 1);
  return lean_box(0);
}

/* `Host.Jit.ccGet : BaseIO String`, `Host.Jit.ccSet (cc : @& String) : BaseIO Unit`: the compiler of the process,
   found once; the first one kept stays. */
static lean_object* g_cc = NULL;
static pthread_mutex_t g_cc_mu = PTHREAD_MUTEX_INITIALIZER;
LEAN_EXPORT lean_obj_res numlean_jit_cc_get(void) {
  pthread_mutex_lock(&g_cc_mu);
  lean_object* c = g_cc;
  pthread_mutex_unlock(&g_cc_mu);
  if (!c) return lean_mk_string("");
  lean_inc(c);
  return c;
}
LEAN_EXPORT lean_obj_res numlean_jit_cc_set(b_lean_obj_arg cc) {
  pthread_mutex_lock(&g_cc_mu);
  if (!g_cc) {
    lean_inc(cc);
    lean_mark_mt(cc);
    lean_mark_persistent(cc);
    g_cc = cc;
  }
  pthread_mutex_unlock(&g_cc_mu);
  return lean_box(0);
}

/* `Host.Jit.dirPrivate (path : @& String) : BaseIO Bool`: `path` (a directory, not a symbolic link) and every
   directory above it are owned by the user of the process or by root and are not writable by the others, nor by the
   group unless it is the user's private group (`user_private_group`), except a sticky directory (`/tmp`) above a
   directory that the user owns. A library of the cache is opened before
   its text is compared, so the cache is used only in such a directory (`Host.Jit.cacheDir`). */
/* Whether `gid` is the private group of the user `me` (the default of Debian and Ubuntu, whose umask `0002` makes
   every directory group-writable): the user's primary group, named as the user, with no listed member. A write by
   that group is a write by the user. */
static int user_private_group(gid_t gid, uid_t me) {
  if (gid != getegid()) return 0;
  struct group gr, *g = NULL;
  struct passwd pw, *u = NULL;
  char gbuf[16384], pbuf[16384];
  if (getgrgid_r(gid, &gr, gbuf, sizeof gbuf, &g) != 0 || g == NULL) return 0;
  if (getpwuid_r(me, &pw, pbuf, sizeof pbuf, &u) != 0 || u == NULL) return 0;
  if (u->pw_gid != gid) return 0;
  if (g->gr_mem != NULL && g->gr_mem[0] != NULL) return 0;
  return strcmp(g->gr_name, u->pw_name) == 0;
}

LEAN_EXPORT uint8_t numlean_jit_dir_private(b_lean_obj_arg path) {
  const char* p0 = lean_string_cstr(path);
  size_t n = strlen(p0);
  if (n == 0 || n >= 4096) return 0;
  char buf[4096];
  memcpy(buf, p0, n + 1);
  uid_t me = geteuid();
  struct stat st;
  if (lstat(buf, &st) != 0 || !S_ISDIR(st.st_mode)) return 0;
  int childMine = 0;
  for (;;) {
    if (stat(buf, &st) != 0 || !S_ISDIR(st.st_mode)) return 0;
    int ownerOK = st.st_uid == me || st.st_uid == 0;
    int othersWrite = (st.st_mode & S_IWOTH) != 0 ||
                      ((st.st_mode & S_IWGRP) != 0 && !user_private_group(st.st_gid, me));
    if (!ownerOK) return 0;
    if (othersWrite && !((st.st_mode & S_ISVTX) && childMine)) return 0;
    childMine = st.st_uid == me;
    if (strcmp(buf, "/") == 0) return 1;
    char* slash = strrchr(buf, '/');
    if (!slash) return 1; /* a relative path: its first component checked */
    if (slash == buf) slash[1] = 0; else *slash = 0;
  }
}

/* ---------------------------------------------------------------------------------------------------------- */
/* Cells: the bodies of a call site, by precision                                                               */
/* ---------------------------------------------------------------------------------------------------------- */

#define JIT_CELL_SLOTS 6

typedef struct {
  /* the bodies (0, 1), the C tests (2, 3), the mark of a resolution that found no body (4, 5), by precision */
  _Atomic size_t body[JIT_CELL_SLOTS];
} jit_cell;

static void cell_finalize(void* p) { free(p); }
static void cell_foreach(void* p, b_lean_obj_arg f) { (void)p; (void)f; }
static lean_external_class* g_cell_class = NULL;
static pthread_once_t g_cell_once = PTHREAD_ONCE_INIT;
static void cell_class_init(void) { g_cell_class = lean_register_external_class(cell_finalize, cell_foreach); }

/* `Host.Jit.Cell.new (tag : @& String) (k : @& Kernel) : Cell`: a cell with no body (the kernel is not read). */
LEAN_EXPORT lean_obj_res numlean_jit_cell_new(b_lean_obj_arg tag, b_lean_obj_arg k) {
  (void)tag;
  (void)k;
  pthread_once(&g_cell_once, cell_class_init);
  jit_cell* c = calloc(1, sizeof(jit_cell));
  if (!c) lean_internal_panic_out_of_memory();
  return lean_alloc_external(g_cell_class, c);
}

/* `Host.Jit.Cell.set (c : @& Cell) (i body : USize) : BaseIO Unit` (unsafe in Lean). */
LEAN_EXPORT lean_obj_res numlean_jit_cell_set(b_lean_obj_arg c, size_t i, size_t body) {
  jit_cell* p = (jit_cell*)lean_get_external_data(c);
  if (i < JIT_CELL_SLOTS) atomic_store_explicit(&p->body[i], body, memory_order_release);
  return lean_box(0);
}

/* `Host.Jit.Cell.peek (c : @& Cell) (i : USize) : USize`: the body of the precision `i` when it was resolved, `0`
   otherwise (the fast path of a launch: one load). */
LEAN_EXPORT size_t numlean_jit_cell_peek(b_lean_obj_arg c, size_t i) {
  jit_cell* p = (jit_cell*)lean_get_external_data(c);
  return i < JIT_CELL_SLOTS ? atomic_load_explicit(&p->body[i], memory_order_acquire) : 0;
}

/* ---------------------------------------------------------------------------------------------------------- */
/* The call                                                                                                    */
/* ---------------------------------------------------------------------------------------------------------- */

/* The kinds of the slots of the context array (`Host.Jit.Slot` in Lean). */
enum { SLOT_VALUE = 0, SLOT_INPUT = 1, SLOT_OUTPUT = 2, SLOT_OUTSIZE = 3, SLOT_FLAG = 4 };

/* `Host.Jit.callBody (body : USize) (out : Rs) (osize which alias : USize) (flag : UInt8) (bufs : @& Array Rs')
   (vals : @& ByteArray) (kinds : @& ByteArray) (ng team : USize) : Rs`.

   The context array has one `uint64_t` per argument of the launch (`Kernel.launchSig`), in its order, as the
   driver of a parallel kernel fills it (`Host.parLaunchText`): `kinds[i]` says what the slot `i` is, `vals[i]` (eight
   bytes, little-endian) its value or the number it refers to:
   a value (its bits); the input buffer `vals[i]` (the data of the storage `bufs[vals[i]]`, or of the output when
   `vals[i] == alias`: an update in place); the output `vals[i]` (the data of `out` when it is the output `which`,
   else null); the size of the output `vals[i]` (`osize` or 0); the flag `all_in`. The output is made exclusive
   first (the storage itself when nothing else holds it, a copy otherwise) and is the result. */
LEAN_EXPORT lean_obj_res numlean_jit_call(size_t body, lean_obj_arg out, size_t osize, size_t which, size_t alias,
                                          uint8_t flag, b_lean_obj_arg bufs, b_lean_obj_arg vals,
                                          b_lean_obj_arg kinds, size_t ng, size_t team) {
  lean_object* o = lean_sarray_ensure_exclusive(out);
  size_t na = lean_sarray_size(kinds);
  const uint8_t* kd = lean_sarray_cptr(kinds);
  const uint8_t* vb = lean_sarray_cptr(vals);
  uint64_t small[64];
  uint64_t* ctx = na <= 64 ? small : malloc(na * sizeof(uint64_t));
  if (!ctx) lean_internal_panic_out_of_memory();
  for (size_t i = 0; i < na; i++) {
    uint64_t v;
    memcpy(&v, vb + 8 * i, 8);
    switch (kd[i]) {
      case SLOT_INPUT: {
        void* p = (v == alias) ? (void*)lean_sarray_cptr(o)
                : (v < lean_array_size(bufs)) ? (void*)lean_sarray_cptr(lean_array_get_core(bufs, v)) : NULL;
        memcpy(&ctx[i], &p, sizeof p);
        break;
      }
      case SLOT_OUTPUT: {
        void* p = (v == which) ? (void*)lean_sarray_cptr(o) : NULL;
        memcpy(&ctx[i], &p, sizeof p);
        break;
      }
      case SLOT_OUTSIZE: ctx[i] = (v == which) ? (uint64_t)osize : 0; break;
      case SLOT_FLAG: ctx[i] = flag; break;
      default: ctx[i] = v; break;
    }
  }
  /* the number of groups is a slot of the context; `ng` is passed separately so that this file does not read it */
  if (team <= 1 || ng <= 1) ((jit_body)body)((size_t)ctx, 0, ng);
  else numlean_par_for(ng, (numlean_par_body)body, (size_t)ctx, team);
  if (ctx != small) free(ctx);
  return o;
}

/* ---------------------------------------------------------------------------------------------------------- */
/* A memo of pure functions of an object (`Host.Jit.memoFor`): what the JIT computes once per kernel object       */
/* (the port of `numleanopencl_memo` of NumLeanOpenCL)                                                          */
/* ---------------------------------------------------------------------------------------------------------- */

// Two tables. An entry of the first is found by the address of the key object and a tag; the table holds a
// reference to the key, so that its address is never another object's while the entry is there. An entry of the
// second is found by the *structure* of the key (a hash of the whole object graph, then a comparison of the whole
// graphs): a key that is built again for every call (a kernel made from another kernel object by a function) is
// found there. A slot is overwritten on a collision. A key whose graph is too large to walk, or that contains an
// object that cannot be compared by its contents (a thunk, a task, a reference, an external object), is in the
// first table only.
#define MEMO_SLOTS 4096
#define SMEMO_SLOTS 1024
#define MEMO_BUDGET 200000  // objects visited by one hash or one comparison
#define MEMO_DEPTH 20000    // nesting of one hash or one comparison
typedef struct {
    lean_object* key;  // owned; NULL: empty
    uint64_t tag;
    uint64_t hash;     // the structural table only
    lean_object* val;  // owned
} memo_entry;
static memo_entry g_jmemo[MEMO_SLOTS];
static memo_entry g_jsmemo[SMEMO_SLOTS];
static pthread_mutex_t g_jmemo_mutex = PTHREAD_MUTEX_INITIALIZER;

static inline uint64_t mix64(uint64_t h, uint64_t x) {
    h ^= x + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2);
    return h * 0xD6E8FEB86659FD93ull;
}

static uint64_t hash_bytes(uint64_t h, const uint8_t* p, size_t n) {
    for (size_t i = 0; i < n; i++) h = (h ^ p[i]) * 0x100000001B3ull;
    return h;
}

// The structural hash of an object graph: 0 on failure (too large, too deep, or an object without contents to
// compare), else 1 with the hash in `*out`. Objects that are equal by `deep_eq` have the same hash.
static int deep_hash(lean_object* o, uint64_t* out, long* budget, int depth) {
    if (lean_is_scalar(o)) {
        *out = mix64(0x51, (uint64_t)(size_t)o);
        return 1;
    }
    if (--*budget < 0 || depth > MEMO_DEPTH) return 0;
    unsigned tag = lean_ptr_tag(o);
    uint64_t h = mix64(0x7A, tag), c;
    if (tag <= LeanMaxCtorTag) {
        unsigned n = lean_ctor_num_objs(o);
        size_t sz = lean_object_byte_size(o), head = sizeof(lean_ctor_object) + n * sizeof(void*);
        if (sz < head) return 0;
        h = mix64(h, n);
        h = hash_bytes(h, (const uint8_t*)o + head, sz - head);
        for (unsigned i = 0; i < n; i++) {
            if (!deep_hash(lean_ctor_get(o, i), &c, budget, depth + 1)) return 0;
            h = mix64(h, c);
        }
    } else if (tag == LeanClosure) {
        unsigned n = lean_closure_num_fixed(o);
        h = mix64(mix64(mix64(h, (uint64_t)(size_t)lean_closure_fun(o)), lean_closure_arity(o)), n);
        for (unsigned i = 0; i < n; i++) {
            if (!deep_hash(lean_closure_get(o, i), &c, budget, depth + 1)) return 0;
            h = mix64(h, c);
        }
    } else if (tag == LeanArray) {
        size_t n = lean_array_size(o);
        h = mix64(h, n);
        for (size_t i = 0; i < n; i++) {
            if (!deep_hash(lean_array_get_core(o, i), &c, budget, depth + 1)) return 0;
            h = mix64(h, c);
        }
    } else if (tag == LeanScalarArray) {
        size_t n = lean_sarray_size(o) * lean_sarray_elem_size(o);
        h = hash_bytes(mix64(h, n), lean_sarray_cptr(o), n);
    } else if (tag == LeanString) {
        h = hash_bytes(mix64(h, lean_string_size(o)), (const uint8_t*)lean_string_cstr(o), lean_string_size(o));
    } else if (tag == LeanMPZ) {
        // equal big numbers have the same hash: none of their digits is read
    } else {
        return 0;
    }
    *out = h;
    return 1;
}

// The two object graphs are the same: the same constructors with the same scalars, the same closures (the same
// code and the same captured values), the same arrays, strings and numbers. 0 also when that cannot be decided
// (too large, too deep, an object without contents to compare).
static int deep_eq(lean_object* a, lean_object* b, long* budget, int depth) {
    if (a == b) return 1;
    if (lean_is_scalar(a) || lean_is_scalar(b)) return 0;
    if (--*budget < 0 || depth > MEMO_DEPTH) return 0;
    unsigned tag = lean_ptr_tag(a);
    if (tag != lean_ptr_tag(b)) return 0;
    if (tag <= LeanMaxCtorTag) {
        unsigned n = lean_ctor_num_objs(a);
        size_t sz = lean_object_byte_size(a), head = sizeof(lean_ctor_object) + n * sizeof(void*);
        if (n != lean_ctor_num_objs(b) || sz != lean_object_byte_size(b) || sz < head) return 0;
        if (memcmp((const uint8_t*)a + head, (const uint8_t*)b + head, sz - head) != 0) return 0;
        for (unsigned i = 0; i < n; i++)
            if (!deep_eq(lean_ctor_get(a, i), lean_ctor_get(b, i), budget, depth + 1)) return 0;
        return 1;
    }
    if (tag == LeanClosure) {
        unsigned n = lean_closure_num_fixed(a);
        if (lean_closure_fun(a) != lean_closure_fun(b) || lean_closure_arity(a) != lean_closure_arity(b) ||
            n != lean_closure_num_fixed(b))
            return 0;
        for (unsigned i = 0; i < n; i++)
            if (!deep_eq(lean_closure_get(a, i), lean_closure_get(b, i), budget, depth + 1)) return 0;
        return 1;
    }
    if (tag == LeanArray) {
        size_t n = lean_array_size(a);
        if (n != lean_array_size(b)) return 0;
        for (size_t i = 0; i < n; i++)
            if (!deep_eq(lean_array_get_core(a, i), lean_array_get_core(b, i), budget, depth + 1)) return 0;
        return 1;
    }
    if (tag == LeanScalarArray) {
        size_t n = lean_sarray_size(a);
        return lean_sarray_elem_size(a) == lean_sarray_elem_size(b) && n == lean_sarray_size(b) &&
               memcmp(lean_sarray_cptr(a), lean_sarray_cptr(b), n * lean_sarray_elem_size(a)) == 0;
    }
    if (tag == LeanString)
        return lean_string_size(a) == lean_string_size(b) &&
               memcmp(lean_string_cstr(a), lean_string_cstr(b), lean_string_size(a)) == 0;
    if (tag == LeanMPZ) return lean_int_big_eq(a, b);
    return 0;
}

// Puts (key, tag, hash, val) into a slot (references are taken here) and releases what was there.
static void memo_put(memo_entry* slot, lean_object* key, uint64_t tag, uint64_t hash, lean_object* val) {
    lean_mark_mt(key);
    lean_inc(key);
    if (!lean_is_scalar(val)) {
        lean_mark_mt(val);
        lean_inc(val);
    }
    pthread_mutex_lock(&g_jmemo_mutex);
    memo_entry old = *slot;
    *slot = (memo_entry){key, tag, hash, val};
    pthread_mutex_unlock(&g_jmemo_mutex);
    if (old.key) {
        lean_dec(old.key);
        if (!lean_is_scalar(old.val)) lean_dec(old.val);
    }
}

// `memoFor (key : @& α) (tag : UInt64) (make : Unit → β) : β`: `make ()`, computed once per (key, tag) while the
// entry stays in a table: the key is found by its address, or else by its structure.
LEAN_EXPORT lean_obj_res numlean_jit_memo(b_lean_obj_arg key, uint64_t tag, lean_obj_arg make) {
    if (lean_is_scalar(key)) return lean_apply_1(make, lean_box(0));
    size_t hp = ((((size_t)key >> 4) ^ (size_t)(tag * 0xD6E8FEB86659FD93ull)) * 0x9E3779B97F4A7C15ull >> 20) % MEMO_SLOTS;
    memo_entry* ps = &g_jmemo[hp];
    pthread_mutex_lock(&g_jmemo_mutex);
    if (ps->key == key && ps->tag == tag) {
        lean_object* v = ps->val;
        lean_inc(v);
        pthread_mutex_unlock(&g_jmemo_mutex);
        lean_dec(make);
        return v;
    }
    pthread_mutex_unlock(&g_jmemo_mutex);
    // an object that outlives the call (a constant, or one that is shared between threads) is worth an entry by
    // its address; an object made for this call is not
    int lasting = lean_is_persistent(key) || lean_is_mt(key);
    uint64_t h = 0;
    long budget = MEMO_BUDGET;
    int structural = deep_hash(key, &h, &budget, 0);
    memo_entry* ss = NULL;
    if (structural) {
        ss = &g_jsmemo[mix64(h, tag) % SMEMO_SLOTS];
        lean_object* cand = NULL;
        lean_object* v = NULL;
        pthread_mutex_lock(&g_jmemo_mutex);
        if (ss->key && ss->tag == tag && ss->hash == h) {
            cand = ss->key;
            v = ss->val;
            lean_inc(cand);
            lean_inc(v);
        }
        pthread_mutex_unlock(&g_jmemo_mutex);
        if (cand) {
            budget = MEMO_BUDGET;
            int eq = deep_eq(cand, key, &budget, 0);
            lean_dec(cand);
            if (eq) {
                if (lasting) memo_put(ps, key, tag, 0, v);
                lean_dec(make);
                return v;
            }
            lean_dec(v);
        }
    }
    lean_object* v = lean_apply_1(make, lean_box(0));
    if (structural) memo_put(ss, key, tag, h, v);
    if (lasting || !structural) memo_put(ps, key, tag, 0, v);
    return v;
}

