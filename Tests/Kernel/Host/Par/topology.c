/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* The topology detection of `c/numlean_par.c` against fake sysfs trees (`numlean_par_detect_at`, the entry point for
   tests only): this machine (AMD Ryzen 9 9950X3D: 16 cores, 32 threads, two L3 domains), an Intel i7-1280P-like
   hybrid (6 P-cores with SMT, 8 E-cores, one L3), an i7-9750H-like (6 cores, 12 threads, one L3), a container with a
   4-CPU cpuset and a CPU quota, and a machine without a readable sysfs. Also the worker order (performance cores
   first, grouped by L3 domain, first threads of the cores before their SMT siblings). Run by
   `Tests/Kernel/Host/par-check.sh`; exit status 0 when every check holds. */
#define _GNU_SOURCE
#include "numlean_par.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static int failures = 0;
#define CHECK(name, cond)                                                                    \
  do {                                                                                       \
    if (!(cond)) { fprintf(stderr, "FAIL %s: %s\n", name, #cond); failures++; }              \
  } while (0)

static char root[512];

static void mkdirs(const char* path) {
  char p[1024];
  snprintf(p, sizeof p, "%s", path);
  for (char* s = p + 1; *s; s++)
    if (*s == '/') { *s = 0; mkdir(p, 0755); *s = '/'; }
  mkdir(p, 0755);
}

/* write `text` to root/rel (rel is printf-formatted) */
static void put(const char* text, const char* fmt, ...) {
  char rel[512], path[1024], dir[1024];
  va_list ap;
  va_start(ap, fmt);
  vsnprintf(rel, sizeof rel, fmt, ap);
  va_end(ap);
  snprintf(path, sizeof path, "%s/%s", root, rel);
  snprintf(dir, sizeof dir, "%s", path);
  *strrchr(dir, '/') = 0;
  mkdirs(dir);
  FILE* f = fopen(path, "w");
  if (!f) { perror(path); exit(2); }
  fputs(text, f);
  fclose(f);
}

static void fresh(const char* name) {
  char cmd[1200];
  snprintf(root, sizeof root, "%s/%s", getenv("PAR_TMP") ? getenv("PAR_TMP") : "/tmp", name);
  snprintf(cmd, sizeof cmd, "rm -rf '%s'", root);
  if (system(cmd) != 0) exit(2);
  mkdirs(root);
}

/* One CPU: its siblings, its L2 and L3 (level 3 at index3), optionally its capacity. */
static void cpu(int c, const char* siblings, const char* l2, const char* l2share, const char* l3,
                const char* l3share) {
  put(siblings, "devices/system/cpu/cpu%d/topology/thread_siblings_list", c);
  put("1\n", "devices/system/cpu/cpu%d/cache/index0/level", c);
  put("48K\n", "devices/system/cpu/cpu%d/cache/index0/size", c);
  put(siblings, "devices/system/cpu/cpu%d/cache/index0/shared_cpu_list", c);
  put("1\n", "devices/system/cpu/cpu%d/cache/index1/level", c);
  put("32K\n", "devices/system/cpu/cpu%d/cache/index1/size", c);
  put(siblings, "devices/system/cpu/cpu%d/cache/index1/shared_cpu_list", c);
  put("2\n", "devices/system/cpu/cpu%d/cache/index2/level", c);
  put(l2, "devices/system/cpu/cpu%d/cache/index2/size", c);
  put(l2share, "devices/system/cpu/cpu%d/cache/index2/shared_cpu_list", c);
  put("3\n", "devices/system/cpu/cpu%d/cache/index3/level", c);
  put(l3, "devices/system/cpu/cpu%d/cache/index3/size", c);
  put(l3share, "devices/system/cpu/cpu%d/cache/index3/shared_cpu_list", c);
}

static numlean_par_topo t;

static void show(const char* name) {
  char buf[512];
  numlean_par_describe(&t, buf, sizeof buf);
  printf("%-10s %s\n", name, buf);
}

/* the 9950X3D: cpu i and i+16 are one core; cores 0-7 (cpus 0-7,16-23) one L3 of 96 MB, cores 8-15 another of 32 MB */
static void tree_9950x3d(void) {
  put("0-31\n", "devices/system/cpu/online");
  put("0\n", "devices/system/node/online");
  put("0-31\n", "devices/system/node/node0/cpulist");
  for (int c = 0; c < 32; c++) {
    int core = c % 16;
    char sib[32];
    snprintf(sib, sizeof sib, "%d,%d\n", core, core + 16);
    int ccd0 = core < 8;
    cpu(c, sib, "1024K\n", sib, ccd0 ? "98304K\n" : "32768K\n", ccd0 ? "0-7,16-23\n" : "8-15,24-31\n");
    put("1024\n", "devices/system/cpu/cpu%d/cpu_capacity", c);
  }
}

int main(void) {
  /* 1. this machine */
  fresh("par-topo-9950x3d");
  tree_9950x3d();
  numlean_par_detect_at(root, "0-31", "/", &t);
  show("9950x3d");
  CHECK("9950 sysfs", t.sysfs == 1);
  CHECK("9950 cpus", t.ncpu == 32);
  CHECK("9950 cores", t.cores == 16);
  CHECK("9950 perf", t.perf_cores == 16 && t.hybrid == 0);
  CHECK("9950 smt", t.smt == 2);
  CHECK("9950 l3", t.l3_domains == 2 && t.l3_cores == 8);
  CHECK("9950 numa", t.numa_nodes == 1);
  CHECK("9950 quota", t.quota == 0);
  CHECK("9950 caches", t.l2_bytes == 1024 * 1024 && t.l3_bytes == 96L * 1024 * 1024);
  CHECK("9950 team", t.team_default == 16);
  /* order: the 16 first threads of the cores (one L3 domain, then the other), then the 16 siblings */
  CHECK("9950 order n", t.order_n == 32);
  int ok = 1;
  for (int i = 0; i < 8; i++) ok &= t.order_l3[i] == t.order_l3[0] && t.order_sibling[i] == 0;
  for (int i = 8; i < 16; i++) ok &= t.order_l3[i] != t.order_l3[0] && t.order_sibling[i] == 0;
  for (int i = 16; i < 32; i++) ok &= t.order_sibling[i] == 1;
  CHECK("9950 order", ok);
  /* the same machine through `taskset -c 8-11`: one L3 domain, 4 cores */
  numlean_par_detect_at(root, "8-11", "/", &t);
  show("taskset");
  CHECK("taskset", t.ncpu == 4 && t.cores == 4 && t.smt == 1 && t.l3_domains == 1 && t.team_default == 4);

  /* 2. i7-1280P-like: P-cores 0-5 with SMT (cpus 0-11, siblings 2k,2k+1), E-cores cpus 12-19 (L2 shared by 4) */
  fresh("par-topo-1280p");
  put("0-19\n", "devices/system/cpu/online");
  put("0\n", "devices/system/node/online");
  put("0-19\n", "devices/system/node/node0/cpulist");
  put("0-11\n", "devices/cpu_core/cpus");
  put("12-19\n", "devices/cpu_atom/cpus");
  for (int c = 0; c < 20; c++) {
    char sib[32], l2s[32];
    if (c < 12) {
      snprintf(sib, sizeof sib, "%d-%d\n", c & ~1, (c & ~1) + 1);
      cpu(c, sib, "1280K\n", sib, "24576K\n", "0-19\n");
    } else {
      snprintf(sib, sizeof sib, "%d\n", c);
      snprintf(l2s, sizeof l2s, "%d-%d\n", 12 + (c - 12) / 4 * 4, 12 + (c - 12) / 4 * 4 + 3);
      cpu(c, sib, "2048K\n", l2s, "24576K\n", "0-19\n");
    }
  }
  numlean_par_detect_at(root, "0-19", "/", &t);
  show("1280p");
  CHECK("1280p cpus", t.ncpu == 20);
  CHECK("1280p cores", t.cores == 14);
  CHECK("1280p hybrid", t.hybrid == 1 && t.perf_cores == 6);
  CHECK("1280p smt", t.smt == 2);
  CHECK("1280p l3", t.l3_domains == 1 && t.l3_cores == 14);
  CHECK("1280p team", t.team_default == 6);
  ok = 1;
  for (int i = 0; i < 12; i++) ok &= t.order_perf[i] == 1;
  for (int i = 12; i < 20; i++) ok &= t.order_perf[i] == 0;
  for (int i = 0; i < 6; i++) ok &= t.order_sibling[i] == 0;
  CHECK("1280p order (P-cores first, their first threads first)", ok);
  /* only E-cores allowed: they are the performance class there */
  numlean_par_detect_at(root, "12-19", "/", &t);
  show("1280p-E");
  CHECK("1280p E only", t.ncpu == 8 && t.perf_cores == 8 && t.hybrid == 0 && t.team_default == 8);

  /* 3. i7-9750H-like: 6 cores, cpu i and i+6 one core, one L3 of 12 MB */
  fresh("par-topo-9750h");
  put("0-11\n", "devices/system/cpu/online");
  for (int c = 0; c < 12; c++) {
    char sib[32];
    snprintf(sib, sizeof sib, "%d,%d\n", c % 6, c % 6 + 6);
    cpu(c, sib, "256K\n", sib, "12288K\n", "0-11\n");
  }
  numlean_par_detect_at(root, "0-11", "/", &t);
  show("9750h");
  CHECK("9750h", t.ncpu == 12 && t.cores == 6 && t.smt == 2 && t.l3_domains == 1 && t.l3_cores == 6 &&
                 t.hybrid == 0 && t.team_default == 6 && t.l3_bytes == 12L * 1024 * 1024 && t.numa_nodes == 1);

  /* 4. a container: the 9950X3D with a cpuset of 4 CPUs and a quota of 2.5 CPUs in its cgroup (cgroup v2) */
  fresh("par-topo-container");
  tree_9950x3d();
  put("250000 100000\n", "fs/cgroup/docker/abc/cpu.max");
  put("max 100000\n", "fs/cgroup/docker/cpu.max");
  numlean_par_detect_at(root, "2-3,18-19", "/docker/abc", &t);
  show("container");
  CHECK("container cpus", t.ncpu == 4 && t.cores == 2 && t.smt == 2);
  CHECK("container quota", t.quota == 3);
  CHECK("container team", t.team_default == 2);
  numlean_par_detect_at(root, "0-15", "/docker/abc", &t);
  CHECK("container quota caps the team", t.quota == 3 && t.team_default == 3);
  /* cgroup v1 */
  put("150000\n", "fs/cgroup/cpu,cpuacct/cpu.cfs_quota_us");
  put("100000\n", "fs/cgroup/cpu,cpuacct/cpu.cfs_period_us");
  numlean_par_detect_at(root, "0-15", "/other", &t);
  show("cgroup-v1");
  CHECK("cgroup v1 quota", t.quota == 2 && t.team_default == 2);

  /* 5. no readable sysfs: sysconf, no SMT, one L3 domain, one node */
  fresh("par-topo-none");
  numlean_par_detect_at(root, "0-3", "/", &t);
  show("no-sysfs");
  long online = sysconf(_SC_NPROCESSORS_ONLN);
  int want = online < 4 ? (int)online : 4;
  CHECK("no sysfs", t.sysfs == 0 && t.ncpu == want && t.cores == want && t.smt == 1 && t.l3_domains == 1 &&
                    t.numa_nodes == 1 && t.team_default == want && t.l2_bytes == 0);

  /* the real machine, for the record */
  const numlean_par_topo* real = numlean_par_topology();
  char buf[512];
  numlean_par_describe(real, buf, sizeof buf);
  printf("%-10s %s\n", "this", buf);

  if (failures) { fprintf(stderr, "topology: %d failures\n", failures); return 1; }
  printf("topology: all checks passed\n");
  return 0;
}
