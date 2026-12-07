/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* The pool of `c/numlean_par.c` under load, for ThreadSanitizer and for the bits: 8 caller threads (as Lean tasks
   call) launch, concurrently and repeatedly, with teams 2, 7, 32, 4 and the symbolic words (`cores`, `l3`, `all`,
   `2 x l3`):

   * a product-like kernel whose groups each compute a left fold (the result must be the bits of the serial run);
   * a kernel whose every group launches a kernel of its own (nested: runs serially on that thread, no deadlock);
   * more launches at once than there are threads (the budget: some run serially);
   * after fork(), the child launches again (the pool of the child is empty and starts anew).

   `nofork` skips the last part (ThreadSanitizer does not support it). `control` as an argument adds a kernel whose groups overlap (a real data race), to check that TSan sees
   through the pool. Run by `Tests/Kernel/Host/par-check.sh`; exit status 0 when every result has the serial bits. */
#define _GNU_SOURCE
#include "numlean_par.h"

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#define N 96
#define K 77
static double A[N * K], B[K];
static double ref[N];

typedef struct { const double* a; const double* b; double* out; } prod_ctx;

/* group g: out[g] = left fold of a[g, k] * b[k] */
static uint8_t prod_body(size_t ctx, size_t lo, size_t hi) {
  const prod_ctx* c = (const prod_ctx*)ctx;
  for (size_t g = lo; g < hi; g++) {
    double s = 0;
    for (int k = 0; k < K; k++) s = s + c->a[g * K + k] * c->b[k];
    c->out[g] = s;
  }
  return 0;
}

static void prod(double* out, size_t team) {
  prod_ctx c = { A, B, out };
  numlean_par_for(N, prod_body, (size_t)&c, team);
}

typedef struct { double* out; size_t team; } nest_ctx;

/* group g: a whole launch of `prod` of its own, then one entry of it */
static uint8_t nest_body(size_t ctx, size_t lo, size_t hi) {
  const nest_ctx* c = (const nest_ctx*)ctx;
  for (size_t g = lo; g < hi; g++) {
    double tmp[N];
    prod(tmp, c->team);
    c->out[g] = tmp[g % N];
  }
  return 0;
}

typedef struct { double* y; } racy_ctx;

/* control: group g adds to the entries 10 g .. 10 g + 11: neighbouring groups overlap */
static uint8_t racy_body(size_t ctx, size_t lo, size_t hi) {
  const racy_ctx* c = (const racy_ctx*)ctx;
  for (size_t i = lo * 10; i < hi * 10 + 2; i++) c->y[i] += 1;
  return 0;
}

static int control = 0;
static const size_t teams[] = { 2, 7, 32, 4, NUMLEAN_PAR_CORES, NUMLEAN_PAR_L3, NUMLEAN_PAR_ALL,
                                 NUMLEAN_PAR_PER_L3 + 2, 1, 0 };
#define NTEAMS (sizeof teams / sizeof teams[0])

static void* caller(void* arg) {
  long id = (long)arg, bad = 0;
  for (int rep = 0; rep < 40; rep++) {
    size_t team = teams[(rep + id) % NTEAMS];
    double out[N];
    memset(out, 0, sizeof out);
    prod(out, team);
    if (memcmp(out, ref, sizeof out) != 0) bad++;
    double nout[16];
    nest_ctx nc = { nout, team };
    numlean_par_for(16, nest_body, (size_t)&nc, team);
    for (int g = 0; g < 16; g++) if (memcmp(&nout[g], &ref[g % N], sizeof(double)) != 0) { bad++; break; }
    if (control) {
      double* y = calloc(1000, sizeof(double));
      racy_ctx rc = { y };
      numlean_par_for(90, racy_body, (size_t)&rc, team);
      free(y);
    }
  }
  return (void*)bad;
}

int main(int argc, char** argv) {
  int nofork = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "control") == 0) control = 1;
    if (strcmp(argv[i], "nofork") == 0) nofork = 1; /* ThreadSanitizer does not run a child that starts threads */
  }
  for (int i = 0; i < N * K; i++) A[i] = ((i * 7919 % 601) - 300) * 0.01 + 1e-17 * i;
  for (int k = 0; k < K; k++) B[k] = ((k * 104729 % 409) - 200) * 0.013;
  prod(ref, 1);
  long bad = 0;
  pthread_t th[8];
  for (long i = 0; i < 8; i++) pthread_create(&th[i], NULL, caller, (void*)i);
  for (int i = 0; i < 8; i++) { void* r; pthread_join(th[i], &r); bad += (long)r; }
  int workers = numlean_par_workers(), cap = numlean_par_threads();
  printf("stress%s: 8 callers x 40 launches, %ld mismatches, threads %d, workers %d\n", control ? " (control)" : "",
         bad, cap, workers);
  if (workers > cap - 1) { fprintf(stderr, "more workers than NUMLEAN_THREADS - 1\n"); bad++; }
  fflush(stdout);
  /* fork: the child has no workers until it launches; its launches have the serial bits */
  if (nofork) return bad == 0 ? 0 : 1;
  pid_t pid = fork();
  if (pid == 0) {
    int before = numlean_par_workers();
    double out[N];
    prod(out, NUMLEAN_PAR_CORES);
    int ok = memcmp(out, ref, sizeof out) == 0 && before == 0;
    printf("fork child: workers before %d after %d, bits %s\n", before, numlean_par_workers(), ok ? "equal" : "DIFFER");
    fflush(stdout);
    _exit(ok ? 0 : 1);
  }
  int st = 0;
  waitpid(pid, &st, 0);
  if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) { fprintf(stderr, "the fork child failed\n"); bad++; }
  return bad == 0 ? 0 : 1;
}
