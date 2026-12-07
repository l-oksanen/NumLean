/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* NumLean's fork-join pool for the compiled host kernels: see `c/numlean_par.h` for the interface and
   `NumLean/Kernel/Host/Extern/Par.lean` for what is trusted of it.

   **The pool.** `numlean_par_for(n, body, ctx, team)` splits the groups [0, n) into one contiguous range per
   participant (the caller and up to `team - 1` helper threads), each claimed in chunks of `grain` consecutive groups
   by fetch-and-add on its cursor: a participant runs its own range, then steals chunks from the others' ranges until
   none is left; the caller then waits for the chunks the helpers took (one counter of the chunks, decremented once
   per participant with release, read with acquire) and returns. Every group runs exactly once, by one thread, with
   its steps in order (the body runs the groups of its range one after the other). **Cache affinity**: the ranges
   are a function of `n` and the number of participants only, and worker `i` takes participant index `i + 1` when it
   is free (the workers without an index in the launch join 2 us later), so a launch of the same shape gives the same
   groups to the same threads, whose L2 keeps their data (an update of 16 MB of `double`: 315-390 GB/s with a shared
   counter, 950-1100 GB/s with the ranges, team 16; `docs/performance/host.md`, stage 2). With a team of one
   thread (NUMLEAN_THREADS=1, a small launch, a launch from inside a launch, no free thread) the caller runs
   body(ctx, 0, n) itself: the same function over the same groups.

   **Launch slots.** A launch that recruits helpers takes one of 256 slots (more concurrent launches run serially)
   and publishes it under a new generation number: the word `state` is gen << 17 | open << 16 | helpers inside. A
   helper enters only by one compare-and-swap that finds the generation it was recruited for and the slot open, so
   it never reads the fields of a launch that has ended or of a later launch in the slot. The caller, once every
   chunk is done, closes the slot (a CAS that needs no helper inside) and only then releases it.

   **The budget.** `busy` counts the threads working in launches (each caller and the helpers it reserved). A launch
   reserves at most `cap - busy` helpers, so concurrent launches from several Lean tasks share the `cap` threads
   instead of multiplying them; a launch that gets none runs serially. A launch started by a thread that is already
   running a launch's groups runs serially (nesting never waits on the pool, so it cannot deadlock).

   **Workers.** `cap - 1` threads, created at the first launch that recruits (never with NUMLEAN_THREADS=1), in the
   order of `numlean_par_topo.order_*` (performance cores first, grouped by L3 domain); not pinned. A worker starts
   in the default floating-point environment (fesetenv(FE_DFL_ENV)) and never touches a Lean object. It looks for a
   slot that wants helpers, spinning after its last work for about twice the average of its idle times when that is
   below 200 us and for 2 us otherwise, then parks on a futex until a launch wakes it (`Benchmarks/Par/spin.c`;
   `docs/performance/host.md`, "The spin time"). After fork() the child has no workers: the handler of
   pthread_atfork resets the pool, and the next launch of the child creates its own.

   **Determinism.** Nothing here decides what a group computes: the chunks, the team and the order of the chunks
   change which thread runs a group and when, never the code it runs or its inputs (the kernels that use the pool
   are independent across groups, `Kernel.Independent`). NUMLEAN_THREADS changes the speed only. */
#define _GNU_SOURCE
#include "numlean_par.h"

#include <fenv.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

#define MAXCPU NUMLEAN_PAR_MAXCPU

/* ---------------------------------------------------------------------------------------------------------- */
/* Topology                                                                                                    */
/* ---------------------------------------------------------------------------------------------------------- */

typedef struct { uint64_t w[MAXCPU / 64]; } cpus_t;

static int cpus_has(const cpus_t* s, int c) { return c >= 0 && c < MAXCPU && ((s->w[c / 64] >> (c % 64)) & 1); }
static void cpus_add(cpus_t* s, int c) { if (c >= 0 && c < MAXCPU) s->w[c / 64] |= (uint64_t)1 << (c % 64); }
static int cpus_count(const cpus_t* s) {
  int n = 0;
  for (int i = 0; i < MAXCPU / 64; i++)
    for (uint64_t x = s->w[i]; x; x &= x - 1) n++; /* no __builtin_popcountll: a libgcc call without -mpopcnt */
  return n;
}

/* The content of a file (at most len - 1 bytes, NUL-terminated); -1 when it cannot be read. */
static int read_text(const char* path, char* buf, size_t len) {
  FILE* f = fopen(path, "r");
  if (!f) return -1;
  size_t n = fread(buf, 1, len - 1, f);
  fclose(f);
  buf[n] = 0;
  return (int)n;
}

/* A decimal number at `s` (spaces skipped); `*end` after it. Not strtol: glibc 2.38 headers turn strtol into
   __isoc23_strtol under _GNU_SOURCE, which the older glibc that Lean links programs against does not have. */
static long num(const char* s, const char** end) {
  while (*s == ' ' || *s == '\t') s++;
  long v = 0;
  int neg = *s == '-';
  if (neg) s++;
  while (*s >= '0' && *s <= '9' && v < (1L << 55)) v = v * 10 + (*s++ - '0');
  if (end) *end = s;
  return neg ? -v : v;
}

/* A CPU list such as "0-3,8,10-11" into a set; returns the number of CPUs read (-1: not a list). */
static int parse_list(const char* s, cpus_t* out) {
  memset(out, 0, sizeof *out);
  int n = 0;
  while (*s) {
    while (*s == ' ' || *s == ',' || *s == '\n' || *s == '\t') s++;
    if (!*s) break;
    if (*s < '0' || *s > '9') return -1;
    long a = num(s, &s), b = a;
    if (*s == '-') { s++; b = num(s, &s); }
    for (long c = a; c <= b && c < MAXCPU; c++) { cpus_add(out, (int)c); n++; }
  }
  return n;
}

static int first_of_list(const char* s) {
  while (*s == ' ') s++;
  return (*s >= '0' && *s <= '9') ? (int)num(s, NULL) : -1;
}

/* "32768K", "1M", "512" into bytes. */
static long parse_size(const char* s) {
  const char* e;
  long v = num(s, &e);
  if (*e == 'K' || *e == 'k') v *= 1024;
  else if (*e == 'M' || *e == 'm') v *= 1024 * 1024;
  else if (*e == 'G' || *e == 'g') v *= 1024L * 1024 * 1024;
  return v;
}

/* The CPU quota of the cgroup `path` (relative to the cgroup2 mount) and its parents, in CPUs rounded up; 0: none.
   cgroup v1: the quota at the root of the cpu controller's mount (what a container sees). */
static int cgroup_quota(const char* sys, const char* path) {
  char p[1024], f[1200], buf[128];
  int best = 0;
  snprintf(p, sizeof p, "%s", path ? path : "");
  for (;;) {
    snprintf(f, sizeof f, "%s/fs/cgroup%s/cpu.max", sys, p);
    if (read_text(f, buf, sizeof buf) > 0 && strncmp(buf, "max", 3) != 0) {
      const char* e;
      long q = num(buf, &e), per = num(e, NULL);
      if (q > 0 && per > 0) {
        int c = (int)((q + per - 1) / per);
        if (best == 0 || c < best) best = c;
      }
    }
    char* slash = strrchr(p, '/');
    if (!slash || p[0] == 0) break;
    *slash = 0;
    if (p[0] == 0) {
      /* the root itself */
      snprintf(f, sizeof f, "%s/fs/cgroup/cpu.max", sys);
      if (read_text(f, buf, sizeof buf) > 0 && strncmp(buf, "max", 3) != 0) {
        const char* e;
        long q = num(buf, &e), per = num(e, NULL);
        if (q > 0 && per > 0) {
          int c = (int)((q + per - 1) / per);
          if (best == 0 || c < best) best = c;
        }
      }
      break;
    }
  }
  if (best == 0) {
    const char* v1[] = { "cpu,cpuacct", "cpu" };
    for (int i = 0; i < 2 && best == 0; i++) {
      char b2[64];
      snprintf(f, sizeof f, "%s/fs/cgroup/%s/cpu.cfs_quota_us", sys, v1[i]);
      if (read_text(f, buf, sizeof buf) <= 0) continue;
      snprintf(f, sizeof f, "%s/fs/cgroup/%s/cpu.cfs_period_us", sys, v1[i]);
      if (read_text(f, b2, sizeof b2) <= 0) continue;
      long q = num(buf, NULL), per = num(b2, NULL);
      if (q > 0 && per > 0) best = (int)((q + per - 1) / per);
    }
  }
  return best;
}

/* per allowed CPU, while detecting. The order of the workers: performance cores first, the first logical CPU of
   every core before the SMT siblings, and within each, grouped by L3 domain */
typedef struct { int cpu, core, l3, perf, sib, l3idx; } cpuinfo;

static int cmp_order(const void* a, const void* b) {
  const cpuinfo* x = a;
  const cpuinfo* y = b;
  if (x->perf != y->perf) return y->perf - x->perf;
  if (x->sib != y->sib) return x->sib - y->sib;
  if (x->l3idx != y->l3idx) return x->l3idx - y->l3idx;
  if (x->core != y->core) return x->core - y->core;
  return x->cpu - y->cpu;
}

static void detect(const char* sys, const cpus_t* affinity, const char* cgroup, numlean_par_topo* t) {
  static cpuinfo info[MAXCPU];
  static int l3keys[MAXCPU];
  char path[512], buf[4096];
  memset(t, 0, sizeof *t);
  cpus_t online, allowed;
  snprintf(path, sizeof path, "%s/devices/system/cpu/online", sys);
  if (read_text(path, buf, sizeof buf) > 0 && parse_list(buf, &online) > 0) {
    t->sysfs = 1;
  } else {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n < 1) n = 1;
    memset(&online, 0, sizeof online);
    for (long c = 0; c < n && c < MAXCPU; c++) cpus_add(&online, (int)c);
  }
  allowed = online;
  if (affinity) {
    cpus_t a;
    for (int i = 0; i < MAXCPU / 64; i++) a.w[i] = online.w[i] & affinity->w[i];
    if (cpus_count(&a) > 0) allowed = a;
  }
  /* the core classes: Intel's hybrid PMUs list their CPUs; otherwise the capacities (ARM) when they differ */
  cpus_t pset;
  int have_pset = 0;
  snprintf(path, sizeof path, "%s/devices/cpu_core/cpus", sys);
  if (t->sysfs && read_text(path, buf, sizeof buf) > 0 && parse_list(buf, &pset) > 0) {
    cpus_t eset;
    snprintf(path, sizeof path, "%s/devices/cpu_atom/cpus", sys);
    if (read_text(path, buf, sizeof buf) > 0 && parse_list(buf, &eset) > 0) {
      have_pset = 1;
    }
  }
  int n = 0;
  long maxcap = 0, mincap = 0;
  for (int c = 0; c < MAXCPU; c++) {
    if (!cpus_has(&allowed, c)) continue;
    cpuinfo* ci = &info[n++];
    ci->cpu = c; ci->core = c; ci->l3 = -1; ci->perf = 1;
    if (!t->sysfs) continue;
    snprintf(path, sizeof path, "%s/devices/system/cpu/cpu%d/topology/thread_siblings_list", sys, c);
    if (read_text(path, buf, sizeof buf) <= 0) {
      snprintf(path, sizeof path, "%s/devices/system/cpu/cpu%d/topology/core_cpus_list", sys, c);
      if (read_text(path, buf, sizeof buf) <= 0) buf[0] = 0;
    }
    int f = first_of_list(buf);
    if (f >= 0) ci->core = f;
    for (int idx = 0; idx < 16; idx++) {
      snprintf(path, sizeof path, "%s/devices/system/cpu/cpu%d/cache/index%d/level", sys, c, idx);
      if (read_text(path, buf, sizeof buf) <= 0) break;
      int level = (int)num(buf, NULL);
      if (level != 2 && level != 3) continue;
      snprintf(path, sizeof path, "%s/devices/system/cpu/cpu%d/cache/index%d/size", sys, c, idx);
      long size = read_text(path, buf, sizeof buf) > 0 ? parse_size(buf) : 0;
      if (level == 2) { if (size > t->l2_bytes) t->l2_bytes = size; continue; }
      if (size > t->l3_bytes) t->l3_bytes = size;
      if (size > 0 && (t->l3_min_bytes == 0 || size < t->l3_min_bytes)) t->l3_min_bytes = size;
      snprintf(path, sizeof path, "%s/devices/system/cpu/cpu%d/cache/index%d/shared_cpu_list", sys, c, idx);
      if (read_text(path, buf, sizeof buf) > 0) ci->l3 = first_of_list(buf);
    }
    if (have_pset) ci->perf = cpus_has(&pset, c);
    else {
      snprintf(path, sizeof path, "%s/devices/system/cpu/cpu%d/cpu_capacity", sys, c);
      long cap = read_text(path, buf, sizeof buf) > 0 ? num(buf, NULL) : 0;
      ci->perf = (int)cap; /* the capacity for now; classes below */
      if (cap > maxcap) maxcap = cap;
      if (mincap == 0 || (cap > 0 && cap < mincap)) mincap = cap;
    }
  }
  t->ncpu = n;
  if (!have_pset) {
    int capdiff = maxcap > 0 && mincap > 0 && mincap < maxcap;
    for (int i = 0; i < n; i++) info[i].perf = capdiff ? (info[i].perf == maxcap) : 1;
    t->hybrid = capdiff;
  } else {
    int np = 0;
    for (int i = 0; i < n; i++) np += info[i].perf;
    t->hybrid = np > 0 && np < n;
    if (np == 0) for (int i = 0; i < n; i++) info[i].perf = 1; /* the allowed CPUs are all efficiency cores */
  }
  /* cores, SMT siblings, L3 domains */
  int nl3 = 0;
  for (int i = 0; i < n; i++) {
    int sib = 0;
    for (int j = 0; j < i; j++) if (info[j].core == info[i].core) sib++;
    info[i].sib = sib;
    if (sib + 1 > t->smt) t->smt = sib + 1;
    if (sib == 0) { t->cores++; if (info[i].perf) t->perf_cores++; }
    int k = 0;
    while (k < nl3 && l3keys[k] != info[i].l3) k++;
    if (k == nl3) l3keys[nl3++] = info[i].l3;
    info[i].l3idx = k;
  }
  if (n == 0) { t->ncpu = 1; t->cores = t->perf_cores = 1; t->smt = 1; nl3 = 1; }
  t->l3_domains = nl3 > 0 ? nl3 : 1;
  for (int d = 0; d < nl3; d++) {
    int c = 0;
    for (int i = 0; i < n; i++) if (info[i].l3idx == d && info[i].sib == 0) c++;
    if (c > t->l3_cores) t->l3_cores = c;
  }
  if (t->l3_cores == 0) t->l3_cores = t->cores;
  /* NUMA nodes */
  t->numa_nodes = 0;
  cpus_t nodes;
  snprintf(path, sizeof path, "%s/devices/system/node/online", sys);
  if (t->sysfs && read_text(path, buf, sizeof buf) > 0 && parse_list(buf, &nodes) > 0) {
    for (int nd = 0; nd < MAXCPU; nd++) {
      if (!cpus_has(&nodes, nd)) continue;
      cpus_t nc;
      snprintf(path, sizeof path, "%s/devices/system/node/node%d/cpulist", sys, nd);
      if (read_text(path, buf, sizeof buf) <= 0 || parse_list(buf, &nc) <= 0) continue;
      int any = 0;
      for (int i = 0; i < MAXCPU / 64 && !any; i++) any = (nc.w[i] & allowed.w[i]) != 0;
      t->numa_nodes += any;
    }
  }
  if (t->numa_nodes == 0) t->numa_nodes = 1;
  /* the quota */
  char cgbuf[1024];
  const char* cg = cgroup;
  if (!cg) {
    cg = "";
    if (read_text("/proc/self/cgroup", buf, sizeof buf) > 0) {
      char* line = strstr(buf, "0::");
      if (line == buf || (line && line[-1] == '\n')) {
        line += 3;
        size_t k = 0;
        while (line[k] && line[k] != '\n' && k + 1 < sizeof cgbuf) { cgbuf[k] = line[k]; k++; }
        cgbuf[k] = 0;
        cg = cgbuf;
      }
    }
  }
  t->quota = cgroup_quota(sys, strcmp(cg, "/") == 0 ? "" : cg);
  int eff = t->ncpu;
  if (t->quota > 0 && t->quota < eff) eff = t->quota;
  t->team_default = t->perf_cores < eff ? t->perf_cores : eff;
  if (t->team_default < 1) t->team_default = 1;
  /* the order of the workers */
  qsort(info, (size_t)n, sizeof info[0], cmp_order);
  t->order_n = n;
  for (int i = 0; i < n; i++) {
    t->order_cpu[i] = (short)info[i].cpu;
    t->order_l3[i] = (short)info[i].l3idx;
    t->order_perf[i] = (unsigned char)info[i].perf;
    t->order_sibling[i] = (unsigned char)(info[i].sib > 255 ? 255 : info[i].sib);
  }
}

void numlean_par_detect_at(const char* sys, const char* allowed, const char* cgroup, numlean_par_topo* out) {
  cpus_t a;
  if (allowed) {
    parse_list(allowed, &a);
    detect(sys, &a, cgroup ? cgroup : "", out);
  } else {
    cpu_set_t* s = CPU_ALLOC(MAXCPU);
    size_t sz = CPU_ALLOC_SIZE(MAXCPU);
    memset(&a, 0, sizeof a);
    int ok = s && sched_getaffinity(0, sz, s) == 0;
    if (ok) for (int c = 0; c < MAXCPU; c++) if (CPU_ISSET_S(c, sz, s)) cpus_add(&a, c);
    if (s) CPU_FREE(s);
    detect(sys, ok ? &a : NULL, cgroup, out);
  }
}

static numlean_par_topo topo;
static pthread_once_t topo_once = PTHREAD_ONCE_INIT;
static void topo_init(void) { numlean_par_detect_at("/sys", NULL, NULL, &topo); }

const numlean_par_topo* numlean_par_topology(void) {
  pthread_once(&topo_once, topo_init);
  return &topo;
}

size_t numlean_par_describe(const numlean_par_topo* t, char* buf, size_t len) {
  int r = snprintf(buf, len,
    "cpus=%d cores=%d perf_cores=%d hybrid=%d smt=%d l3_domains=%d l3_cores=%d numa=%d quota=%d l2=%ld l3=%ld "
    "l3_min=%ld team=%d sysfs=%d",
    t->ncpu, t->cores, t->perf_cores, t->hybrid, t->smt, t->l3_domains, t->l3_cores, t->numa_nodes, t->quota,
    t->l2_bytes, t->l3_bytes, t->l3_min_bytes, t->team_default, t->sysfs);
  return r < 0 ? 0 : (size_t)r;
}

long numlean_par_l3_min(void) { return numlean_par_topology()->l3_min_bytes; }

int numlean_par_pin_caller(int cpu) {
  if (cpu < 0 || cpu >= MAXCPU) return 0;
  cpu_set_t* s = CPU_ALLOC(MAXCPU);
  size_t sz = CPU_ALLOC_SIZE(MAXCPU);
  if (!s) return 0;
  CPU_ZERO_S(sz, s);
  CPU_SET_S(cpu, sz, s);
  int ok = sched_setaffinity(0, sz, s) == 0; /* 0: the calling thread */
  CPU_FREE(s);
  return ok;
}

/* ---------------------------------------------------------------------------------------------------------- */
/* NUMLEAN_THREADS                                                                                             */
/* ---------------------------------------------------------------------------------------------------------- */

static _Atomic int threads_cached = 0;

int numlean_par_threads(void) {
  int t = atomic_load_explicit(&threads_cached, memory_order_relaxed);
  if (__builtin_expect(t != 0, 1)) return t;
  const numlean_par_topo* tp = numlean_par_topology();
  const char* s = getenv("NUMLEAN_THREADS");
  if (s == NULL || *s == 0) {
    t = tp->team_default;
  } else {
    long v = 0;
    const char* e = s;
    while (*e >= '0' && *e <= '9' && v < 100000) v = v * 10 + (*e++ - '0');
    if (*e != 0 || e == s || v < 1 || v > 4096) {
      fprintf(stderr,
        "NumLean: NUMLEAN_THREADS=\"%s\" is not a number of threads from 1 to 4096. It is the most threads that "
        "work on one launch of a compiled kernel (1: no thread is created); it changes the speed only, never a "
        "result. Unset it for the default (the performance cores this process may use, here %d).\n",
        s, tp->team_default);
      fflush(stderr);
      abort();
    }
    int eff = tp->ncpu;
    if (tp->quota > 0 && tp->quota < eff) eff = tp->quota;
    t = (int)v < eff ? (int)v : eff;
    if (t < 1) t = 1;
  }
  atomic_store_explicit(&threads_cached, t, memory_order_relaxed);
  return t;
}

/* The team a launch asks for: the word of `numlean_par.h`, resolved on this machine, at most `cap`. */
static int resolve_team(size_t word, int cap) {
  if (word <= 1) return 1;
  const numlean_par_topo* t = numlean_par_topology();
  long k;
  if (word < NUMLEAN_PAR_CORES) k = (long)word;
  else if (word == NUMLEAN_PAR_CORES) k = t->perf_cores;
  else if (word == NUMLEAN_PAR_L3) k = t->l3_cores;
  else if (word == NUMLEAN_PAR_ALL) k = t->ncpu;
  else if (word >= NUMLEAN_PAR_PER_L3 && word < NUMLEAN_PAR_PER_L3 + 0x10000)
    k = (long)(word - NUMLEAN_PAR_PER_L3) * t->l3_domains;
  else k = 1;
  if (k < 1) k = 1;
  return k < cap ? (int)k : cap;
}

/* ---------------------------------------------------------------------------------------------------------- */
/* The pool                                                                                                    */
/* ---------------------------------------------------------------------------------------------------------- */

#define NSLOTS 256
#define OPEN ((uint64_t)1 << 16)
#define ACTIVE_MASK ((uint64_t)0xffff)

/* The range of the groups of one participant of a launch: [next, end), claimed `grain` groups at a time by its
   owner and then by the others (stealing); `taken`: a helper holds this participant index. */
typedef struct {
  _Atomic int64_t next;
  int64_t end;
  _Atomic uint32_t taken;
} __attribute__((aligned(64))) range_t;

typedef struct {
  _Atomic uint64_t state;   /* gen << 17 | open << 16 | helpers inside */
  _Atomic uint64_t recruit; /* (gen & 0xffffffffffff) << 16 | helpers still wanted */
  numlean_par_body fn;
  size_t ctx;
  int64_t n, grain;
  range_t* ranges;          /* one per participant (`parts`), grown by the caller, never shrunk */
  int cap_ranges;
  _Atomic int parts;        /* the caller and the helpers: 1 + helpers wanted */
  _Atomic long open_ns;     /* when the launch was published */
  _Atomic uint32_t left;    /* chunks not finished: the futex word the caller waits on */
  _Atomic uint32_t waiting; /* the caller sleeps on `left` */
} __attribute__((aligned(128))) slot_t;

static slot_t slots[NSLOTS];
static _Atomic uint64_t slot_used[NSLOTS / 64];
static _Atomic int busy = 0;
static __thread int in_region = 0;
static __thread int worker_id = -1; /* the index of a worker of the pool; -1 for the program's threads */

static _Atomic uint32_t wake_seq = 0;
static _Atomic int sleeping = 0;
static _Atomic int nworkers = 0;
static _Atomic int pool_started = 0;
static pthread_mutex_t pool_lock = PTHREAD_MUTEX_INITIALIZER;
static short worker_l3[MAXCPU];
static unsigned char worker_perf[MAXCPU];
/* The spin of an idle worker before it parks: about twice the average of its own idle times (from the end of its
   work to its next claim, parked or not; a local of the worker) when that is below `spin_ns`, and 2 us otherwise.
   Speed only. Compile-time settings for `Benchmarks/Par/spin.c`: the cap `NUMLEAN_PAR_SPIN_NS`, and
   `NUMLEAN_PAR_SPIN_FIXED` for a fixed spin of `spin_ns` (the rule before, with 50 us). */
#ifndef NUMLEAN_PAR_SPIN_NS
#define NUMLEAN_PAR_SPIN_NS 200000
#endif
static const long spin_ns = NUMLEAN_PAR_SPIN_NS;

int numlean_par_workers(void) { return atomic_load(&nworkers); }
int numlean_par_worker_l3(int i) { return i >= 0 && i < atomic_load(&nworkers) ? worker_l3[i] : -1; }
int numlean_par_worker_perf(int i) { return i >= 0 && i < atomic_load(&nworkers) ? worker_perf[i] : -1; }

static long futex(_Atomic uint32_t* a, int op, uint32_t v) {
  return syscall(SYS_futex, (uint32_t*)a, op, v, NULL, NULL, 0);
}

static inline void cpu_relax(void) {
#if defined(__x86_64__) || defined(__i386__)
  __builtin_ia32_pause();
#elif defined(__aarch64__)
  __asm__ __volatile__("yield");
#endif
}

static long now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1000000000L + ts.tv_nsec;
}

static int slot_acquire(void) {
  for (int w = 0; w < NSLOTS / 64; w++) {
    uint64_t u = atomic_load_explicit(&slot_used[w], memory_order_relaxed);
    while (~u) {
      int b = __builtin_ctzll(~u);
      if (atomic_compare_exchange_weak(&slot_used[w], &u, u | ((uint64_t)1 << b))) return w * 64 + b;
    }
  }
  return -1;
}

static void slot_release(int s) { atomic_fetch_and(&slot_used[s / 64], ~((uint64_t)1 << (s % 64))); }

/* Claim the chunks of the range `q` until it is exhausted. Each claim is one fetch-and-add on the range's cursor,
   so every chunk is claimed by exactly one thread. */
static uint32_t drain(slot_t* s, int q) {
  range_t* r = &s->ranges[q];
  uint32_t done = 0;
  /* a plain load first: an exhausted range costs no write to its line */
  while (atomic_load_explicit(&r->next, memory_order_relaxed) < r->end) {
    int64_t lo = atomic_fetch_add_explicit(&r->next, s->grain, memory_order_relaxed);
    if (lo >= r->end) break;
    int64_t hi = lo + s->grain;
    if (hi > r->end) hi = r->end;
    s->fn(s->ctx, (size_t)lo, (size_t)hi);
    done++;
  }
  return done;
}

/* The participant `p` runs its own range, then steals from the others' until none is left. The ranges of a launch
   are a function of its number of groups and of participants only, and a worker takes the same participant index
   in every launch where it can (`help`): the same groups land on the same thread, whose caches keep their data
   from one launch to the next. */
static void work(slot_t* s, int p) {
  int parts = atomic_load_explicit(&s->parts, memory_order_relaxed);
  uint32_t done = 0;
  for (int k = 0; k < parts; k++) done += drain(s, (p + k) % parts);
  /* one decrement for all the chunks this thread ran (release: they happen-before the caller's return) */
  if (done && atomic_fetch_sub(&s->left, done) == done && atomic_load(&s->waiting))
    futex(&s->left, FUTEX_WAKE_PRIVATE, 1);
}

/* A worker joins the launch of the slot `si` of the generation `gen`, if it is still that launch and open. */
static void help(int si, uint64_t gen) {
  slot_t* s = &slots[si];
  uint64_t st = atomic_load_explicit(&s->state, memory_order_acquire);
  for (;;) {
    if ((st >> 17) != gen || !(st & OPEN)) return;
    if (atomic_compare_exchange_weak_explicit(&s->state, &st, st + 1, memory_order_acquire, memory_order_acquire))
      break;
  }
  /* the participant index: the worker's own (worker i is participant i + 1) when it is free, else the first free */
  int parts = atomic_load_explicit(&s->parts, memory_order_relaxed), p = -1;
  int pref = worker_id + 1;
  uint32_t z = 0;
  if (pref >= 1 && pref < parts && atomic_compare_exchange_strong(&s->ranges[pref].taken, &z, 1)) p = pref;
  for (int q = 1; p < 0 && q < parts; q++) {
    z = 0;
    if (atomic_compare_exchange_strong(&s->ranges[q].taken, &z, 1)) p = q;
  }
  if (p < 0) p = 0; /* not reached: at most parts - 1 helpers enter; then it only steals */
  in_region = 1;
  work(s, p);
  in_region = 0;
  atomic_fetch_sub_explicit(&s->state, 1, memory_order_release);
}

#define GEN_MASK (((uint64_t)1 << 47) - 1)

/* A worker looks for a launch that wants helpers; 1 if it helped one, and then `*claimed` is the time it claimed
   it. */
static int try_claim(long* claimed) {
  for (int w = 0; w < NSLOTS / 64; w++) {
    uint64_t u = atomic_load_explicit(&slot_used[w], memory_order_relaxed);
    while (u) {
      int b = __builtin_ctzll(u);
      u &= u - 1;
      slot_t* s = &slots[w * 64 + b];
      uint64_t r = atomic_load_explicit(&s->recruit, memory_order_relaxed);
      if ((r & 0xffff) == 0) continue;
      /* the workers whose own participant index the launch has go first; the others wait 2 us, so that the same
         workers join the same launches (speed only: any worker may run any group) */
      if (worker_id + 1 >= atomic_load_explicit(&s->parts, memory_order_relaxed) &&
          now_ns() - atomic_load_explicit(&s->open_ns, memory_order_relaxed) < 2000)
        continue;
      while ((r & 0xffff) != 0) {
        if (atomic_compare_exchange_weak(&s->recruit, &r, r - 1)) {
          *claimed = now_ns();
          help(w * 64 + b, r >> 16);
          return 1;
        }
      }
    }
  }
  return 0;
}

static void* worker_main(void* arg) {
  worker_id = (int)(intptr_t)arg;
  fesetenv(FE_DFL_ENV);
  in_region = 0;
  long avg = spin_ns / 4; /* the average idle time (ns) */
  long idle0 = now_ns();  /* the end of the last work */
  for (;;) {
#ifdef NUMLEAN_PAR_SPIN_FIXED
    long lim = spin_ns;
#else
    long lim = avg < spin_ns ? 2 * avg + 2000 : 2000;
    if (lim > spin_ns) lim = spin_ns;
#endif
    long t0 = now_ns(), claimed = 0;
    int it = 0, got = 0;
    for (;;) {
      if (try_claim(&claimed)) { got = 1; break; }
      cpu_relax();
      if ((++it & 63) == 0 && now_ns() - t0 > lim) break;
    }
    if (!got) {
      uint32_t seq = atomic_load(&wake_seq);
      atomic_fetch_add(&sleeping, 1);
      if (try_claim(&claimed)) got = 1;
      else futex(&wake_seq, FUTEX_WAIT_PRIVATE, seq);
      atomic_fetch_sub(&sleeping, 1);
    }
    if (got) {
      avg = (3 * avg + (claimed - idle0)) / 4;
      idle0 = now_ns();
    }
  }
  return NULL;
}

/* fork(): the child has the forking thread only. Its pool is empty: no worker, no launch, no budget in use (a
   launch of another thread of the parent never returns in the child). */
static void atfork_prepare(void) { pthread_mutex_lock(&pool_lock); }
static void atfork_parent(void) { pthread_mutex_unlock(&pool_lock); }
static void atfork_child(void) {
  atomic_store(&nworkers, 0);
  atomic_store(&pool_started, 0);
  atomic_store(&busy, 0);
  atomic_store(&sleeping, 0);
  for (int w = 0; w < NSLOTS / 64; w++) atomic_store(&slot_used[w], 0);
  for (int i = 0; i < NSLOTS; i++) {
    /* keep the generation, so that nothing of the parent's launches can match a later one */
    uint64_t st = atomic_load(&slots[i].state);
    atomic_store(&slots[i].state, (((st >> 17) + 1) & GEN_MASK) << 17);
    atomic_store(&slots[i].recruit, 0);
  }
  in_region = 0;
  pthread_mutex_unlock(&pool_lock);
}

static void start_pool(void) {
  pthread_mutex_lock(&pool_lock);
  if (!atomic_load(&pool_started)) {
    static int atfork_done = 0;
    if (!atfork_done) { pthread_atfork(atfork_prepare, atfork_parent, atfork_child); atfork_done = 1; }
    const numlean_par_topo* t = numlean_par_topology();
    int n = numlean_par_threads() - 1;
    pthread_attr_t a;
    pthread_attr_init(&a);
    pthread_attr_setstacksize(&a, 8 << 20);
    /* signals go to the program's threads, not to the workers */
    sigset_t all, old;
    sigfillset(&all);
    pthread_sigmask(SIG_SETMASK, &all, &old);
    for (int i = 0; i < n && i < MAXCPU; i++) {
      /* worker i is meant for the CPU after the caller's in the order of the topology */
      int k = t->order_n > 0 ? (i + 1) % t->order_n : 0;
      worker_l3[i] = t->order_n > 0 ? t->order_l3[k] : 0;
      worker_perf[i] = t->order_n > 0 ? t->order_perf[k] : 1;
      pthread_t th;
      /* a worker that cannot be created is a smaller pool (the same bits, less speed) */
      if (pthread_create(&th, &a, worker_main, (void*)(intptr_t)i) != 0) break;
      pthread_detach(th);
      atomic_fetch_add(&nworkers, 1);
    }
    pthread_sigmask(SIG_SETMASK, &old, NULL);
    pthread_attr_destroy(&a);
    atomic_store(&pool_started, 1);
  }
  pthread_mutex_unlock(&pool_lock);
}

void numlean_par_for(size_t n_, numlean_par_body fn, size_t ctx, size_t team_word) {
  if (n_ == 0) return;
  int64_t n = (int64_t)n_;
  int team = 1;
  if (team_word > 1 && n > 1 && !in_region) {
    int cap = numlean_par_threads();
    if (cap > 1) team = resolve_team(team_word, cap);
  }
  if (team <= 1) { fn(ctx, 0, (size_t)n); return; }
  /* reserve helpers from the budget */
  int want = team - 1;
  if (want > n - 1) want = (int)(n - 1);
  int cap = numlean_par_threads();
  int b = atomic_fetch_add(&busy, 1) + 1, r;
  for (;;) {
    r = cap - b;
    if (r > want) r = want;
    if (r <= 0) { r = 0; break; }
    if (atomic_compare_exchange_weak(&busy, &b, b + r)) break;
  }
  int si = r > 0 ? slot_acquire() : -1;
  if (si < 0) {
    atomic_fetch_sub(&busy, 1 + r);
    in_region = 1;
    fn(ctx, 0, (size_t)n);
    in_region = 0;
    return;
  }
  if (!atomic_load_explicit(&pool_started, memory_order_acquire)) start_pool();
  slot_t* s = &slots[si];
  int parts = r + 1;
  if (s->cap_ranges < parts) {
    /* the slot is the caller's until it releases it: no helper reads `ranges` now */
    range_t* nr = aligned_alloc(64, sizeof(range_t) * (size_t)parts);
    if (!nr) {
      slot_release(si);
      atomic_fetch_sub(&busy, 1 + r);
      in_region = 1;
      fn(ctx, 0, (size_t)n);
      in_region = 0;
      return;
    }
    free(s->ranges);
    s->ranges = nr;
    s->cap_ranges = parts;
  }
  /* chunks of about an eighth of a thread's share: enough to even out, few enough to be cheap */
  int64_t grain = n / ((int64_t)parts * 8);
  if (grain < 1) grain = 1;
  s->fn = fn;
  s->ctx = ctx;
  s->n = n;
  s->grain = grain;
  /* participant p owns the groups [p n / parts, (p + 1) n / parts) */
  int64_t q = n / parts, rem = n % parts, lo = 0, chunks = 0;
  for (int p = 0; p < parts; p++) {
    int64_t len = q + (p < rem ? 1 : 0);
    atomic_store_explicit(&s->ranges[p].next, lo, memory_order_relaxed);
    s->ranges[p].end = lo + len;
    atomic_store_explicit(&s->ranges[p].taken, 0, memory_order_relaxed);
    chunks += (len + grain - 1) / grain;
    lo += len;
  }
  atomic_store_explicit(&s->parts, parts, memory_order_relaxed);
  atomic_store_explicit(&s->open_ns, now_ns(), memory_order_relaxed);
  atomic_store_explicit(&s->left, (uint32_t)chunks, memory_order_relaxed);
  atomic_store_explicit(&s->waiting, 0, memory_order_relaxed);
  uint64_t gen = ((atomic_load_explicit(&s->state, memory_order_relaxed) >> 17) + 1) & GEN_MASK;
  atomic_store_explicit(&s->state, (gen << 17) | OPEN, memory_order_release);
  atomic_store(&s->recruit, (gen << 16) | (uint64_t)r);
  atomic_fetch_add(&wake_seq, 1);
  if (atomic_load(&sleeping) > 0) futex(&wake_seq, FUTEX_WAKE_PRIVATE, (uint32_t)r);
  in_region = 1;
  work(s, 0);
  in_region = 0;
  /* wait for the chunks the helpers took */
  for (int it = 0; atomic_load(&s->left) != 0; it++) {
    if (it < 4000) { cpu_relax(); continue; }
    atomic_store(&s->waiting, 1);
    uint32_t v = atomic_load(&s->left);
    if (v != 0) futex(&s->left, FUTEX_WAIT_PRIVATE, v);
  }
  /* close the slot: no helper may enter afterwards; wait for the helpers that are leaving */
  atomic_store(&s->recruit, 0);
  uint64_t st = atomic_load(&s->state);
  for (int it = 0;; it++) {
    if ((st & ACTIVE_MASK) == 0) {
      if (atomic_compare_exchange_weak(&s->state, &st, gen << 17)) break;
      continue;
    }
    if (it > 1000) sched_yield(); else cpu_relax();
    st = atomic_load(&s->state);
  }
  slot_release(si);
  atomic_fetch_sub(&busy, 1 + r);
}

/* ---------------------------------------------------------------------------------------------------------- */
/* The functions Lean calls (`NumLean/Kernel/Host/Extern/Par.lean`)                                                   */
/* ---------------------------------------------------------------------------------------------------------- */

#ifndef NUMLEAN_PAR_STANDALONE
#include <lean/lean.h>

/* The `BaseIO` externs of Lean 4.36 take no world argument and return their value itself (not an IO result): the
   code Lean emits for `Host.Par.threads` calls `uint32_t numlean_par_lean_threads()`. */

/* `Host.Par.threads : BaseIO UInt32`: NUMLEAN_THREADS or its default. */
uint32_t numlean_par_lean_threads(void) { return (uint32_t)numlean_par_threads(); }

/* `Host.Par.workers : BaseIO UInt32`: the worker threads created so far. */
uint32_t numlean_par_lean_workers(void) { return (uint32_t)numlean_par_workers(); }

/* `Host.Par.cap : Unit → UInt32`: the same number, as a constant of the logic (read once, cached). */
uint32_t numlean_par_lean_cap(lean_object* u) { (void)u; return (uint32_t)numlean_par_threads(); }

/* `Host.Par.l3Bytes : Unit → UInt64`: the L3 cache of the smallest domain of the allowed CPUs (0: unknown). */
uint64_t numlean_par_lean_l3_bytes(lean_object* u) { (void)u; return (uint64_t)numlean_par_l3_min(); }

/* `Host.Par.pinCaller : UInt32 → BaseIO Bool`: for the tuner only. */
uint8_t numlean_par_lean_pin_caller(uint32_t cpu) { return (uint8_t)numlean_par_pin_caller((int)cpu); }

/* `Host.Par.describeMachine : BaseIO String`: the descriptor of the machine itself: every online CPU, whatever
   the affinity mask and the cgroup quota of this process (what a tuning file records). */
lean_obj_res numlean_par_lean_describe_machine(void) {
  static numlean_par_topo m; /* large: not on the stack */
  static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
  char buf[512];
  pthread_mutex_lock(&lock);
  detect("/sys", NULL, "/", &m);
  numlean_par_describe(&m, buf, sizeof buf);
  pthread_mutex_unlock(&lock);
  return lean_mk_string(buf);
}

/* `Host.Par.describe : BaseIO String`: the machine descriptor of this process (`numlean_par_describe`). */
lean_obj_res numlean_par_lean_describe(void) {
  char buf[512];
  numlean_par_describe(numlean_par_topology(), buf, sizeof buf);
  return lean_mk_string(buf);
}
#endif
