/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `sparseBenchmark --lines --blocks` (Benchmarks/SparseBenchmark.lean): the products of a block
   sparse row (BSR) matrix with 3 x 3 blocks with a dense vector, plain loops.

   usage: bsrmv [--lines] [--blocks] [--quick] [runs]      (runs defaults to 10, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/sparse/bsrmv.c` with `leanc -O3 -DNDEBUG -mfma
   -ffp-contract=off` (the flags Lean uses for C, plus fused multiply-add, which the flags never fuse into
   `a * b + c`), which has no libc headers: `c_baseline.h` declares what is used.

   It builds the same matrix as the Lean side from the same generators and prints the same kernel names and
   the same `kernel n ns_per_op` lines on stdout (`n` the number of block rows; the minimum over `runs` of the
   time of one product), and the same `guard <kernel> <bits>` lines on stderr, where the bits are those of the
   checksum of the last pass: equal to the Lean ones, kernel by kernel. `--quick` is the `30 x 30` grid, n = 900.

     laplace5: the pattern of the 5-point Laplacian of a g x g grid (g = 1000: n = 10^6 block rows,
               4 996 000 blocks), the columns of a row increasing (i-g, i-1, i, i+1, i+g), with a 3 x 3
               block at every stored position; the nine values of a block are 2u-1 of the next nine draws
               of the xorshift64 stream from 0x9E3779B97F4A7C15, `u = (s >> 11) / 2^53`, row-major in the
               block, the blocks in stored order;
     x:        3 n values 2u-1 of the stream from 0xD1B54A32D192ED03.

   The product A *ᵥ x of block row i is, for each component a, y_a = 0.0, then for each stored block v (in
   stored order, x the 3 values of the block at the column of v)
       y_a = y_a + ((v[a,0]*x0 + v[a,1]*x1) + v[a,2]*x2),
   the stored value on the left of every product and the accumulator on the left of the sum. The product
   x *ᵥ A starts from a zeroed output and, for the rows i in order (x0, x1, x2 the values of x at the row)
   and the stored blocks v of the row, adds to the component b of the block at the column
       y[3j+b] = y[3j+b] + ((v[0,b]*x0 + v[1,b]*x1) + v[2,b]*x2).
   The Lean side allocates and zeroes its output at every product; here the output is zeroed at the start of
   the vector-matrix pass and written in place by the matrix-vector pass. Each pass is a separate non-inlined
   function, so nothing is hoisted out of the timed loop. The checksum is of the 3 n scalars of the product:
   entries 0, 3n/2 and 3n-1, and the token. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

static unsigned long N;     /* block rows */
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

/* The checksum of a pass: three entries of the 3 n scalars of the product and the token (Lean `checksum`). */
static double checksum(const double *y, uint64_t t) {
  unsigned long m = 3 * N;
  return y[0] + y[m / 2] + y[m - 1] + (double)t * 1e-9;
}

/* The same product with the pointers and indices of the width T. */
#define DEFINE_KERNELS(SUF, T)                                                                   \
  NOINLINE static double matvec_##SUF(const T *p, const T *ix, uint64_t t) {                     \
    for (unsigned long i = 0; i < N; i++) {                                                      \
      double y0 = 0.0, y1 = 0.0, y2 = 0.0;                                                       \
      for (T k = p[i]; k < p[i + 1]; k++) {                                                      \
        const double *v = VAL + 9 * (unsigned long)k;                                            \
        const double *x = X + 3 * (unsigned long)ix[k];                                          \
        double x0 = x[0], x1 = x[1], x2 = x[2];                                                  \
        y0 = y0 + ((v[0] * x0 + v[1] * x1) + v[2] * x2);                                         \
        y1 = y1 + ((v[3] * x0 + v[4] * x1) + v[5] * x2);                                         \
        y2 = y2 + ((v[6] * x0 + v[7] * x1) + v[8] * x2);                                         \
      }                                                                                          \
      Y[3 * i] = y0;                                                                             \
      Y[3 * i + 1] = y1;                                                                         \
      Y[3 * i + 2] = y2;                                                                         \
    }                                                                                            \
    return checksum(Y, t);                                                                       \
  }                                                                                              \
  NOINLINE static double vecmat_##SUF(const T *p, const T *ix, uint64_t t) {                     \
    for (unsigned long i = 0; i < 3 * N; i++) Y[i] = 0.0;                                        \
    for (unsigned long i = 0; i < N; i++) {                                                      \
      double x0 = X[3 * i], x1 = X[3 * i + 1], x2 = X[3 * i + 2];                                \
      for (T k = p[i]; k < p[i + 1]; k++) {                                                      \
        const double *v = VAL + 9 * (unsigned long)k;                                            \
        double *y = Y + 3 * (unsigned long)ix[k];                                                \
        y[0] = y[0] + ((v[0] * x0 + v[3] * x1) + v[6] * x2);                                     \
        y[1] = y[1] + ((v[1] * x0 + v[4] * x1) + v[7] * x2);                                     \
        y[2] = y[2] + ((v[2] * x0 + v[5] * x1) + v[8] * x2);                                     \
      }                                                                                          \
    }                                                                                            \
    return checksum(Y, t);                                                                       \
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

/* Allocation; the matrix has at most `cap` blocks. */
static int alloc_matrix(unsigned long cap) {
  PTR64 = malloc((N + 1) * sizeof(int64_t));
  IDX64 = malloc(cap * sizeof(int64_t));
  PTR32 = malloc((N + 1) * sizeof(int32_t));
  IDX32 = malloc(cap * sizeof(int32_t));
  VAL = malloc(9 * cap * sizeof(double));
  X = malloc(3 * N * sizeof(double));
  Y = malloc(3 * N * sizeof(double));
  return PTR64 && IDX64 && PTR32 && IDX32 && VAL && X && Y;
}

static void free_matrix(void) {
  free(PTR64); free(IDX64); free(PTR32); free(IDX32); free(VAL); free(X); free(Y);
}

static void make_vector(void) {
  uint64_t s = 0xD1B54A32D192ED03ull;
  for (unsigned long i = 0; i < 3 * N; i++) {
    s = next_rand(s);
    X[i] = 2.0 * unit(s) - 1.0;
  }
}

static unsigned long nnz;
static uint64_t sv;

/* The block at the column `c`: the next nine draws of the stream of the values, row-major. */
static void add_block(int64_t c) {
  IDX64[nnz] = c;
  IDX32[nnz] = (int32_t)c;
  for (int q = 0; q < 9; q++) {
    sv = next_rand(sv);
    VAL[9 * nnz + q] = 2.0 * unit(sv) - 1.0;
  }
  nnz++;
}

static void end_row(unsigned long i) {
  PTR64[i + 1] = (int64_t)nnz;
  PTR32[i + 1] = (int32_t)nnz;
}

static void make_laplace5(unsigned long g) {
  nnz = 0;
  sv = 0x9E3779B97F4A7C15ull;
  PTR64[0] = 0;
  PTR32[0] = 0;
  for (unsigned long row = 0; row < g; row++)
    for (unsigned long col = 0; col < g; col++) {
      unsigned long i = row * g + col;
      if (row > 0) add_block((int64_t)(i - g));
      if (col > 0) add_block((int64_t)(i - 1));
      add_block((int64_t)i);
      if (col + 1 < g) add_block((int64_t)(i + 1));
      if (row + 1 < g) add_block((int64_t)(i + g));
      end_row(i);
    }
}

static void measure(const char *name, unsigned long runs) {
  dprintf(2, "%s: n = %lu, nnz = %lu blocks of 3 x 3\n", name, N, nnz);
  char buf[64];
  const char *kinds[4] = {"bsr3_matvec_", "bsr3_matvec_", "bsr3_vecmat_", "bsr3_vecmat_"};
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
    if (is_arg(argv[k], "--lines") || is_arg(argv[k], "--blocks")) continue;
    if (is_arg(argv[k], "--quick")) { quick = 1; continue; }
    runs = strtoul(argv[k], 0, 10);
  }
  unsigned long g = quick ? 30 : 1000;
  N = g * g;
  if (!alloc_matrix(5 * N)) { dprintf(2, "bsrmv: out of memory\n"); return 2; }
  make_vector();
  make_laplace5(g);
  measure("laplace5", runs);
  free_matrix();
  return 0;
}
