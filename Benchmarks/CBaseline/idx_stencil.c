/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `idxStencilBenchmark --lines` (Benchmarks/IdxStencilBenchmark.lean).

   usage: idx_stencil [--lines] [trials [seed]]   (defaults 7, 1, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/idx_stencil.c` with `leanc -O3 -DNDEBUG
   -mfma -ffp-contract=off`; `c_baseline.h` declares what is used. `-ffp-contract=off` keeps every
   `a * b + c` as two roundings, as in Lean.

   The inputs are those of the Lean side, written out again: `lcg`, `unit`, `mkBuf` (the flat row-major
   buffer of `len` numbers in [0, 1)) and `checksum` (`sum out[k] * (1 + k mod 7)`). The kernels are the ones of
   the docstring of the Lean module, in the same order of evaluation:
     1D, x of size n + 2, y of size n:   y[i] = (x[i] - 2 * x[i + 1]) + x[i + 2]
     reverse copy, x and y of size n:    y[i] = x[n - 1 - i]
     2D, A of size (m + 2) x (n + 2), B of size m x n, with sA = n + 2:
         B[i, j] = (((A[i, j+1] + A[i+2, j+1]) + A[i+1, j]) + A[i+1, j+2]) - 4 * A[i+1, j+1]
   Sizes: 1D n = 2^10, 2^14, 2^18, 2^24; 2D m = n = 32, 128, 512, 2048. As on the Lean side every
   repetition rewrites the whole output, `reps = max 1 (2^21 / points)` repetitions are timed together,
   the time is the minimum over the trials, in ns per output point, and one untimed repetition comes first.

   Output on stdout: one line `kernel n ns_per_op` for every Lean kernel name (`stencil1d_best`, `_int64`,
   `_idx64`, `_idx`, and the same for `stencil2d_`; `reverse1d_fin`, `_int64`, `_idx64`), all of a kernel with the time of the one C loop, so that
   `scripts/c_baseline.sh` sees the same (kernel, n) set on both sides. On stderr: `guard <kernel> <bits>`,
   the bits of the checksum of the output, equal to the Lean ones. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

static uint64_t lcg(uint64_t s) { return s * 6364136223846793005ull + 1442695040888963407ull; }

static double unit(uint64_t s) { return (double)(s >> 11) / 9007199254740992.0; }

/* Lean `mkBuf`. */
static void mk_buf(double *a, unsigned long len, uint64_t seed) {
  uint64_t s = seed;
  for (unsigned long k = 0; k < len; k++) {
    s = lcg(s);
    a[k] = unit(s);
  }
}

/* Lean `checksum`. */
static double checksum(const double *out, unsigned long size) {
  double acc = 0.0;
  for (unsigned long k = 0; k < size; k++) acc = acc + out[k] * (double)(1 + k % 7);
  return acc;
}

NOINLINE static void stencil1d(const double *x, double *y, unsigned long n) {
  for (unsigned long i = 0; i < n; i++) y[i] = (x[i] - 2 * x[i + 1]) + x[i + 2];
}

NOINLINE static void reverse1d(const double *x, double *y, unsigned long n) {
  for (unsigned long i = 0; i < n; i++) y[i] = x[n - 1 - i];
}

NOINLINE static void stencil2d(const double *a, double *b, unsigned long m, unsigned long n) {
  unsigned long sa = n + 2;
  for (unsigned long i = 0; i < m; i++)
    for (unsigned long j = 0; j < n; j++)
      b[i * n + j] = (((a[i * sa + j + 1] + a[(i + 2) * sa + j + 1]) + a[(i + 1) * sa + j]) +
                      a[(i + 1) * sa + j + 2]) -
                     4 * a[(i + 1) * sa + j + 1];
}

static unsigned long arg(int argc, char **argv, int k, unsigned long dflt) {
  return k < argc ? strtoul(argv[k], 0, 10) : dflt;
}

static int is_lines(const char *s) {
  const char *want = "--lines";
  while (*want && *s == *want) { s++; want++; }
  return *want == 0 && *s == 0;
}

static const char *const STYLES[4] = {"best", "int64", "idx64", "idx"};

static void report(const char *dim, unsigned long n, double ns, const double *out, unsigned long size) {
  double c = checksum(out, size);
  uint64_t bits;
  memcpy(&bits, &c, sizeof bits);
  for (int k = 0; k < 4; k++) {
    printf("stencil%s_%s %llu %.6f\n", dim, STYLES[k], (unsigned long long)n, ns);
    dprintf(2, "guard stencil%s_%s %llu\n", dim, STYLES[k], (unsigned long long)bits);
  }
}

static const char *const REV_STYLES[3] = {"fin", "int64", "idx64"};

/* The reverse copy: one C loop under the three Lean kernel names `reverse1d_<fin|int64|idx64>`. */
static void report_rev(unsigned long n, double ns, const double *out, unsigned long size) {
  double c = checksum(out, size);
  uint64_t bits;
  memcpy(&bits, &c, sizeof bits);
  for (int k = 0; k < 3; k++) {
    printf("reverse1d_%s %llu %.6f\n", REV_STYLES[k], (unsigned long long)n, ns);
    dprintf(2, "guard reverse1d_%s %llu\n", REV_STYLES[k], (unsigned long long)bits);
  }
}

static unsigned long reps_of(unsigned long points) {
  unsigned long r = 2097152ul / points;
  return r < 1 ? 1 : r;
}

int main(int argc, char **argv) {
  int k = 1;
  if (k < argc && is_lines(argv[k])) k++;
  unsigned long trials = arg(argc, argv, k, 7);
  uint64_t seed = arg(argc, argv, k + 1, 1);
  if (trials == 0) { dprintf(2, "idx_stencil: arguments must be positive\n"); return 2; }
  static const unsigned long sizes1d[4] = {1ul << 10, 1ul << 14, 1ul << 18, 1ul << 24};
  static const unsigned long sizes2d[4] = {32, 128, 512, 2048};
  for (int s = 0; s < 4; s++) {
    unsigned long n = sizes1d[s], reps = reps_of(n);
    double *x = malloc((n + 2) * sizeof(double));
    double *y = malloc(n * sizeof(double));
    if (!x || !y) { dprintf(2, "idx_stencil: out of memory\n"); return 2; }
    mk_buf(x, n + 2, seed);
    for (unsigned long i = 0; i < n; i++) y[i] = 0.0;
    stencil1d(x, y, n); /* untimed */
    uint64_t best = 0;
    for (unsigned long trial = 0; trial < trials; trial++) {
      uint64_t t0 = now_ns();
      for (unsigned long r = 0; r < reps; r++) stencil1d(x, y, n);
      uint64_t dt = now_ns() - t0;
      if (trial == 0 || dt < best) best = dt;
    }
    report("1d", n, (double)best / (double)reps / (double)n, y, n);
    free(x); free(y);
  }
  for (int s = 0; s < 4; s++) {
    unsigned long n = sizes1d[s], reps = reps_of(n);
    double *x = malloc(n * sizeof(double));
    double *y = malloc(n * sizeof(double));
    if (!x || !y) { dprintf(2, "idx_stencil: out of memory\n"); return 2; }
    mk_buf(x, n, seed);
    for (unsigned long i = 0; i < n; i++) y[i] = 0.0;
    reverse1d(x, y, n); /* untimed */
    uint64_t best = 0;
    for (unsigned long trial = 0; trial < trials; trial++) {
      uint64_t t0 = now_ns();
      for (unsigned long r = 0; r < reps; r++) reverse1d(x, y, n);
      uint64_t dt = now_ns() - t0;
      if (trial == 0 || dt < best) best = dt;
    }
    report_rev(n, (double)best / (double)reps / (double)n, y, n);
    free(x); free(y);
  }
  for (int s = 0; s < 4; s++) {
    unsigned long m = sizes2d[s], n = m, points = m * n, reps = reps_of(points);
    double *a = malloc((m + 2) * (n + 2) * sizeof(double));
    double *b = malloc(points * sizeof(double));
    if (!a || !b) { dprintf(2, "idx_stencil: out of memory\n"); return 2; }
    mk_buf(a, (m + 2) * (n + 2), seed);
    for (unsigned long i = 0; i < points; i++) b[i] = 0.0;
    stencil2d(a, b, m, n); /* untimed */
    uint64_t best = 0;
    for (unsigned long trial = 0; trial < trials; trial++) {
      uint64_t t0 = now_ns();
      for (unsigned long r = 0; r < reps; r++) stencil2d(a, b, m, n);
      uint64_t dt = now_ns() - t0;
      if (trial == 0 || dt < best) best = dt;
    }
    report("2d", m, (double)best / (double)reps / (double)points, b, points);
    free(a); free(b);
  }
  return 0;
}
