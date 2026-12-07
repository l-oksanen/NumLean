/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `sparseBenchmark --lines` (Benchmarks/SparseBenchmark.lean): the products of a CSR matrix
   with a dense vector, plain loops.

   usage: spmv [--lines] [--quick] [runs]        (runs defaults to 10, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/sparse/spmv.c` with `leanc -O3 -DNDEBUG -mfma
   -ffp-contract=off` (the flags Lean uses for C, plus fused multiply-add, which the flags never fuse into
   `a * b + c`), which has no libc headers: `c_baseline.h` declares what is used.

   It builds the same matrices as the Lean side from the same generators and prints the same kernel names
   and the same `kernel n ns_per_op` lines on stdout (the minimum over `runs` of the time of one product),
   and the same `guard <kernel> <bits>` lines on stderr, where the bits are those of the checksum of the
   last pass: equal to the Lean ones, kernel by kernel. `--quick` is the `30 x 30` grid and n = 900.

     laplace5: the 5-point Laplacian of a g x g grid, 4 on the diagonal, -1 off it, the columns of a row
               increasing (i-g, i-1, i, i+1, i+g);
     random10: n rows with 10 distinct columns each: draws `(s >> 11) % n` of xorshift64 from 88172645463325252,
               a repeated column of the row is dropped, the 10 columns are sorted; the k-th stored value is
               2u-1 of the k-th draw of the stream from 0x9E3779B97F4A7C15, `u = (s >> 11) / 2^53`;
     x:        2u-1 of the stream from 0xD1B54A32D192ED03.

   The matrix-vector product sums `v[k] * x[idx[k]]` over the entries of a row from 0.0, in stored order;
   the vector-matrix product starts from a zeroed output and adds `v[k] * x[i]` to `y[idx[k]]` for the rows
   `i` in order (the stored value on the left, the accumulator on the left of the sum). The Lean side
   allocates and zeroes its output at every product; here the output is zeroed at the start of the
   vector-matrix pass and written in place by the matrix-vector pass. Each pass is a separate non-inlined
   function, so nothing is hoisted out of the timed loop. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

static unsigned long N;
static int64_t *PTR64, *IDX64;
static int32_t *PTR32, *IDX32;
static double *VAL, *X, *Y;

static uint64_t next_rand(uint64_t s) {
  s = s ^ (s << 13);
  s = s ^ (s >> 7);
  return s ^ (s << 17);
}

/* The draw `s` as a number in [0, 1), exactly. */
static double unit(uint64_t s) { return (double)(s >> 11) / 9007199254740992.0; }

/* The checksum of a pass: three entries of the product and the token (Lean `checksum`). */
static double checksum(const double *y, uint64_t t) {
  return y[0] + y[N / 2] + y[N - 1] + (double)t * 1e-9;
}

/* The same product with the pointers and indices of the width T. */
#define DEFINE_KERNELS(SUF, T)                                                               \
  NOINLINE static double matvec_##SUF(const T *p, const T *ix, uint64_t t) {                 \
    for (unsigned long i = 0; i < N; i++) {                                                  \
      double acc = 0.0;                                                                      \
      for (T k = p[i]; k < p[i + 1]; k++) acc = acc + VAL[k] * X[ix[k]];                     \
      Y[i] = acc;                                                                            \
    }                                                                                        \
    return checksum(Y, t);                                                                   \
  }                                                                                          \
  NOINLINE static double vecmat_##SUF(const T *p, const T *ix, uint64_t t) {                 \
    for (unsigned long i = 0; i < N; i++) Y[i] = 0.0;                                        \
    for (unsigned long i = 0; i < N; i++) {                                                  \
      double xi = X[i];                                                                      \
      for (T k = p[i]; k < p[i + 1]; k++) Y[ix[k]] = Y[ix[k]] + VAL[k] * xi;                 \
    }                                                                                        \
    return checksum(Y, t);                                                                   \
  }

DEFINE_KERNELS(i32, int32_t)
DEFINE_KERNELS(i64, int64_t)

static double pass_matvec_i32(uint64_t t) { return matvec_i32(PTR32, IDX32, t); }
static double pass_matvec_i64(uint64_t t) { return matvec_i64(PTR64, IDX64, t); }
static double pass_vecmat_i32(uint64_t t) { return vecmat_i32(PTR32, IDX32, t); }
static double pass_vecmat_i64(uint64_t t) { return vecmat_i64(PTR64, IDX64, t); }

/* Lean `timeLine`: one untimed pass with token 0, then `runs` timed passes with tokens 1..runs. */
static void time_line(const char *name, unsigned long runs, double (*pass)(uint64_t)) {
  double guard = pass(0);
  uint64_t best = 0;
  for (unsigned long run = 0; run < runs; run++) {
    uint64_t t0 = now_ns();
    guard = pass(run + 1);
    uint64_t dt = now_ns() - t0;
    if (run == 0 || dt < best) best = dt;
  }
  print_line(name, N, (double)best);
  uint64_t bits;
  memcpy(&bits, &guard, sizeof bits);
  dprintf(2, "guard %s %llu\n", name, (unsigned long long)bits);
}

static int is_arg(const char *s, const char *want) {
  while (*want && *s == *want) { s++; want++; }
  return *want == 0 && *s == 0;
}

/* Allocation; the matrix has at most `cap` entries. */
static int alloc_matrix(unsigned long cap) {
  PTR64 = malloc((N + 1) * sizeof(int64_t));
  IDX64 = malloc(cap * sizeof(int64_t));
  PTR32 = malloc((N + 1) * sizeof(int32_t));
  IDX32 = malloc(cap * sizeof(int32_t));
  VAL = malloc(cap * sizeof(double));
  X = malloc(N * sizeof(double));
  Y = malloc(N * sizeof(double));
  return PTR64 && IDX64 && PTR32 && IDX32 && VAL && X && Y;
}

static void free_matrix(void) {
  free(PTR64); free(IDX64); free(PTR32); free(IDX32); free(VAL); free(X); free(Y);
}

static void make_vector(void) {
  uint64_t s = 0xD1B54A32D192ED03ull;
  for (unsigned long i = 0; i < N; i++) {
    s = next_rand(s);
    X[i] = 2.0 * unit(s) - 1.0;
  }
}

static unsigned long nnz;

static void add_entry(int64_t c, double v) {
  IDX64[nnz] = c;
  IDX32[nnz] = (int32_t)c;
  VAL[nnz] = v;
  nnz++;
}

static void end_row(unsigned long i) {
  PTR64[i + 1] = (int64_t)nnz;
  PTR32[i + 1] = (int32_t)nnz;
}

static void make_laplace5(unsigned long g) {
  nnz = 0;
  PTR64[0] = 0;
  PTR32[0] = 0;
  for (unsigned long row = 0; row < g; row++)
    for (unsigned long col = 0; col < g; col++) {
      unsigned long i = row * g + col;
      if (row > 0) add_entry((int64_t)(i - g), -1.0);
      if (col > 0) add_entry((int64_t)(i - 1), -1.0);
      add_entry((int64_t)i, 4.0);
      if (col + 1 < g) add_entry((int64_t)(i + 1), -1.0);
      if (row + 1 < g) add_entry((int64_t)(i + g), -1.0);
      end_row(i);
    }
}

static void make_random10(void) {
  nnz = 0;
  PTR64[0] = 0;
  PTR32[0] = 0;
  uint64_t s = 88172645463325252ull, sv = 0x9E3779B97F4A7C15ull;
  for (unsigned long i = 0; i < N; i++) {
    int64_t cols[10];
    int cnt = 0;
    while (cnt < 10) {
      s = next_rand(s);
      int64_t c = (int64_t)((s >> 11) % (uint64_t)N);
      int seen = 0;
      for (int j = 0; j < cnt; j++) if (cols[j] == c) seen = 1;
      if (!seen) cols[cnt++] = c;
    }
    for (int a = 1; a < 10; a++) {   /* insertion sort */
      int64_t c = cols[a];
      int b = a - 1;
      while (b >= 0 && cols[b] > c) { cols[b + 1] = cols[b]; b--; }
      cols[b + 1] = c;
    }
    for (int j = 0; j < 10; j++) {
      sv = next_rand(sv);
      add_entry(cols[j], 2.0 * unit(sv) - 1.0);
    }
    end_row(i);
  }
}

static void measure(const char *name, unsigned long runs) {
  dprintf(2, "%s: n = %lu, nnz = %lu\n", name, N, nnz);
  char buf[64];
  const char *kinds[4] = {"csr_matvec_", "csr_matvec_", "csr_vecmat_", "csr_vecmat_"};
  const char *widths[4] = {"_i32", "_i64", "_i32", "_i64"};
  double (*passes[4])(uint64_t) = {pass_matvec_i32, pass_matvec_i64, pass_vecmat_i32, pass_vecmat_i64};
  for (int q = 0; q < 4; q++) {
    int len = 0;
    for (const char *p = kinds[q]; *p; p++) buf[len++] = *p;
    for (const char *p = name; *p; p++) buf[len++] = *p;
    for (const char *p = widths[q]; *p; p++) buf[len++] = *p;
    buf[len] = 0;
    time_line(buf, runs, passes[q]);
  }
}

int main(int argc, char **argv) {
  int quick = 0;
  unsigned long runs = 10;
  for (int k = 1; k < argc; k++) {
    if (is_arg(argv[k], "--lines")) continue;
    if (is_arg(argv[k], "--quick")) { quick = 1; continue; }
    runs = strtoul(argv[k], 0, 10);
  }
  unsigned long g = quick ? 30 : 1000;
  N = g * g;
  if (!alloc_matrix(10 * N)) { dprintf(2, "spmv: out of memory\n"); return 2; }
  make_vector();
  make_laplace5(g);
  measure("laplace5", runs);
  make_random10();
  measure("random10", runs);
  free_matrix();
  return 0;
}
