/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* NumLean's fork-join pool for the compiled host kernels (`c/numlean_par.c`).

   numlean_par_for(n, body, ctx, team) runs body(ctx, lo, hi) over the groups [0, n) of a launch, each group exactly
   once, by at most `team` threads (the caller included), and returns when every group has run. Which thread runs
   which groups depends on the scheduling only; the kernels that call it (`@[kernel_extern (parallel := true)]`)
   compute every group by the same code whatever thread runs it, so the result is the same bits for every team.

   The C of a kernel does not include this header: it declares `numlean_par_for` in its own block (an inline
   `extern` of Lean cannot contain `#include`). The declaration there and the one here must agree; the C compiler
   checks it when both are in one translation unit (Tests/Kernel/Host/Par/). Linux only. */
#ifndef NUMLEAN_PAR_H
#define NUMLEAN_PAR_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* The body of a launch: the groups lo .. hi-1. `ctx` is the address of the driver's context array. The result is
   ignored (it is the `UInt8` result of the Lean function that the body is). */
typedef uint8_t (*numlean_par_body)(size_t ctx, size_t lo, size_t hi);

/* The team word of a launch (`Host.Tuning.ParMax.word` in Lean): at most 1: serial on the caller; 2 .. 0xffff: at
   most that many threads; NUMLEAN_PAR_CORES: the performance cores; NUMLEAN_PAR_L3: the cores of the largest L3
   domain; NUMLEAN_PAR_ALL: every allowed logical CPU; NUMLEAN_PAR_PER_L3 + k: k threads per L3 domain. Always
   capped by NUMLEAN_THREADS (or its default), the allowed CPUs and the threads that are free. */
#define NUMLEAN_PAR_CORES ((size_t)0x10000)
#define NUMLEAN_PAR_L3 ((size_t)0x10001)
#define NUMLEAN_PAR_ALL ((size_t)0x10002)
#define NUMLEAN_PAR_PER_L3 ((size_t)0x20000)

void numlean_par_for(size_t n, numlean_par_body body, size_t ctx, size_t team);

/* The machine as the pool sees it: the CPUs this process may run on (online, in its affinity mask, within the
   CPU quota of its cgroup), their cores, caches, NUMA nodes and core classes. Read once per process. */
#define NUMLEAN_PAR_MAXCPU 4096
typedef struct numlean_par_topo {
  int sysfs;         /* 1: read from sysfs; 0: sysfs unreadable, the fallbacks below */
  int ncpu;          /* allowed logical CPUs (online and in the affinity mask) */
  int quota;         /* the CPU quota of the cgroup, in CPUs rounded up; 0: none */
  int cores;         /* physical cores among the allowed CPUs */
  int perf_cores;    /* performance-class cores among them (all of them on a machine that is not hybrid) */
  int hybrid;        /* 1: cores of two classes (Intel P/E, ARM big.LITTLE) */
  int smt;           /* the most allowed logical CPUs of one core (1: no SMT) */
  int l3_domains;    /* distinct L3 caches among the allowed CPUs (1 when unknown) */
  int l3_cores;      /* allowed physical cores of the largest L3 domain */
  int numa_nodes;    /* NUMA nodes with allowed CPUs (1 when unknown) */
  long l2_bytes;     /* the L2 cache of a core (0: unknown) */
  long l3_bytes;     /* the L3 cache of a domain: the largest among the allowed CPUs (0: unknown) */
  long l3_min_bytes; /* the L3 cache of the smallest domain among the allowed CPUs (0: unknown) */
  int team_default;  /* the team when NUMLEAN_THREADS is unset: the performance cores, within the quota, >= 1 */
  /* the allowed CPUs in the order the workers are created: performance cores first, grouped by L3 domain, the
     first logical CPU of every core before the SMT siblings */
  int order_n;
  short order_cpu[NUMLEAN_PAR_MAXCPU];
  short order_l3[NUMLEAN_PAR_MAXCPU];      /* the L3 domain (0 .. l3_domains - 1) */
  unsigned char order_perf[NUMLEAN_PAR_MAXCPU];
  unsigned char order_sibling[NUMLEAN_PAR_MAXCPU]; /* 0: the first logical CPU of its core */
} numlean_par_topo;

/* The topology of this process (detected at the first call). */
const numlean_par_topo* numlean_par_topology(void);
/* The topology as one line of `key=value` words (the machine descriptor of a tuning file); `buf` gets at most
   `len` bytes. Returns the length the line has. */
size_t numlean_par_describe(const numlean_par_topo* t, char* buf, size_t len);
/* The most threads that work on one launch: NUMLEAN_THREADS (at most the allowed CPUs within the quota), or the
   default team. Read once per process; an invalid NUMLEAN_THREADS stops the program with a message. */
int numlean_par_threads(void);
/* The L3 cache in bytes of the smallest L3 domain of the CPUs this process may use (0: unknown): what a product on
   several threads compares the footprint of an operand with (`Host.Par.l3Bytes`). */
long numlean_par_l3_min(void);
/* FOR TOOLS ONLY (the tuner): pins the calling thread to the logical CPU `cpu`; 1 on success. Nothing of the pool
   calls it, and the pool never pins its own threads. */
int numlean_par_pin_caller(int cpu);
/* The worker threads created so far (0 until the first launch with a team of more than one thread). */
int numlean_par_workers(void);
/* The L3 domain and the core class (1: performance) of worker i (0 .. numlean_par_workers() - 1): the place the
   worker is meant for. Workers are not pinned. */
int numlean_par_worker_l3(int i);
int numlean_par_worker_perf(int i);

/* FOR TESTS ONLY: the topology of a machine described by a directory tree laid out as /sys (`sys`), the allowed
   CPUs as a list such as "0-3,8" (NULL: the affinity of this process) and the cgroup path of the process (NULL:
   from /proc/self/cgroup). Nothing of the pool reads it. */
void numlean_par_detect_at(const char* sys, const char* allowed, const char* cgroup, numlean_par_topo* out);

#ifdef __cplusplus
}
#endif

#endif
