/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `sparseBenchmark --lines --select` (Benchmarks/SparseBenchmark.lean): the diagonal and the
   submatrices of a CSR matrix, plain loops.

   usage: select [--lines] [--select] [--quick] [runs]      (runs defaults to 10, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/sparse/select.c` with `leanc -O3 -DNDEBUG -mfma
   -ffp-contract=off`, which has no libc headers: `c_baseline.h` declares what is used.

   It builds the same matrix as the Lean side from the same generator as `spmv.c` and prints the same kernel
   names and the same `kernel n ns_per_op` lines on stdout (`n` the number of rows of the result; the minimum
   over `runs` of the time of one pass), and the same `guard <kernel> <bits>` lines on stderr, where the bits
   are those of the checksum of the last pass: equal to the Lean ones, kernel by kernel. `--quick` is the
   `30 x 30` grid.

     laplace5: the 5-point Laplacian of a g x g grid, 4 on the diagonal, -1 off it, the columns of a row
               increasing (i-g, i-1, i, i+1, i+g), n = g * g rows;
     free:     the interior nodes (0 < row < g - 1 and 0 < col < g - 1), increasing;
     fixed:    the boundary nodes, increasing.

   csr_diagonal_laplace5_<w>: entry i is the stored value of the row i at the column i (one bisection in the row,
     0.0 if there is none); the output of n doubles is allocated at every pass. The checksum is
     y[0] + y[n/2] + y[n-1] + t * 1e-9.
   csr_submatrix_ff_laplace5_<w>: the rows `free` and the columns `free`; csr_submatrix_fc_laplace5_<w>: the rows
     `free` and the columns `fixed`. A pass is
       1. the inverse table of the columns: rank[j] is the number of selected columns below j (a count per
          column, then a prefix sum; column j is selected iff rank[j + 1] > rank[j]);
       2. for every selected row, the number of its entries in selected columns, as the prefix sum of the output
          pointers;
       3. a fill of the new column indices (rank[column]) and of the values of those entries, in stored order.
     The tables and the output (32-bit pointers and indices, 64-bit values) are allocated at every pass, as on
     the Lean side, whatever the width of the input. The checksum is nnz + (y[0] + y[nnz/2] + y[nnz-1] + t * 1e-9)
     with y the values of the result. The widths `i32` and `i64` are those of the pointers and indices of the
     input. Each pass is a separate non-inlined function, so nothing is hoisted out of the timed loop. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

static unsigned long N;     /* rows = columns = g * g */
static int64_t *PTR64, *IDX64;
static int32_t *PTR32, *IDX32;
static double *VAL;
static int32_t *FREE, *FIXED;
static unsigned long NFREE, NFIXED;

/* The checksum of three values of `y` (`m` of them) and the token (Lean `checksum`). */
static double checksum(const double *y, unsigned long m, uint64_t t) {
  return y[0] + y[m / 2] + y[m - 1] + (double)t * 1e-9;
}

#define DEFINE_KERNELS(SUF, T)                                                                   \
  NOINLINE static double diagonal_##SUF(const T *p, const T *ix, uint64_t t) {                   \
    double *y = malloc(N * sizeof(double));                                                      \
    for (unsigned long i = 0; i < N; i++) {                                                      \
      unsigned long lo = (unsigned long)p[i], hi = (unsigned long)p[i + 1];                      \
      while (lo < hi) {                                                                          \
        unsigned long mid = lo + (hi - lo) / 2;                                                  \
        if ((unsigned long)ix[mid] < i) lo = mid + 1; else hi = mid;                             \
      }                                                                                          \
      y[i] = (lo < (unsigned long)p[i + 1] && (unsigned long)ix[lo] == i) ? VAL[lo] : 0.0;       \
    }                                                                                            \
    double r = checksum(y, N, t);                                                                \
    free(y);                                                                                     \
    return r;                                                                                    \
  }                                                                                              \
  NOINLINE static double submatrix_##SUF(const T *p, const T *ix, const int32_t *rows,           \
                                         unsigned long nr, const int32_t *cols, unsigned long nc,\
                                         uint64_t t) {                                           \
    uint32_t *rank = malloc((N + 1) * sizeof(uint32_t));                                         \
    for (unsigned long j = 0; j <= N; j++) rank[j] = 0;                                          \
    for (unsigned long k = 0; k < nc; k++) rank[(unsigned long)cols[k] + 1]++;                   \
    for (unsigned long j = 0; j < N; j++) rank[j + 1] += rank[j];                                \
    uint32_t *optr = malloc((nr + 1) * sizeof(uint32_t));                                        \
    optr[0] = 0;                                                                                 \
    for (unsigned long a = 0; a < nr; a++) {                                                     \
      unsigned long o = (unsigned long)rows[a];                                                  \
      uint32_t c = 0;                                                                            \
      for (T k = p[o]; k < p[o + 1]; k++) {                                                      \
        unsigned long j = (unsigned long)ix[k];                                                  \
        c += rank[j + 1] > rank[j];                                                              \
      }                                                                                          \
      optr[a + 1] = optr[a] + c;                                                                 \
    }                                                                                            \
    unsigned long nnz = optr[nr];                                                                \
    int32_t *oidx = malloc((nnz + 1) * sizeof(int32_t));                                         \
    double *oval = malloc((nnz + 1) * sizeof(double));                                           \
    unsigned long pos = 0;                                                                       \
    for (unsigned long a = 0; a < nr; a++) {                                                     \
      unsigned long o = (unsigned long)rows[a];                                                  \
      for (T k = p[o]; k < p[o + 1]; k++) {                                                      \
        unsigned long j = (unsigned long)ix[k];                                                  \
        if (rank[j + 1] > rank[j]) {                                                             \
          oidx[pos] = (int32_t)rank[j];                                                          \
          oval[pos] = VAL[k];                                                                    \
          pos++;                                                                                 \
        }                                                                                        \
      }                                                                                          \
    }                                                                                            \
    double r = (double)nnz + checksum(oval, nnz, t);                                             \
    free(rank); free(optr); free(oidx); free(oval);                                              \
    return r;                                                                                    \
  }

DEFINE_KERNELS(i32, int32_t)
DEFINE_KERNELS(i64, int64_t)

static double pass_diagonal_i32(uint64_t t) { return diagonal_i32(PTR32, IDX32, t); }
static double pass_diagonal_i64(uint64_t t) { return diagonal_i64(PTR64, IDX64, t); }
static double pass_ff_i32(uint64_t t) { return submatrix_i32(PTR32, IDX32, FREE, NFREE, FREE, NFREE, t); }
static double pass_ff_i64(uint64_t t) { return submatrix_i64(PTR64, IDX64, FREE, NFREE, FREE, NFREE, t); }
static double pass_fc_i32(uint64_t t) { return submatrix_i32(PTR32, IDX32, FREE, NFREE, FIXED, NFIXED, t); }
static double pass_fc_i64(uint64_t t) { return submatrix_i64(PTR64, IDX64, FREE, NFREE, FIXED, NFIXED, t); }

/* Lean `timeLine`: one untimed pass with token 0, then `runs` timed passes with tokens 1..runs. */
static void time_line(const char *name, unsigned long n, unsigned long runs, double (*pass)(uint64_t)) {
  double guard = pass(0);
  uint64_t best = 0;
  for (unsigned long run = 0; run < runs; run++) {
    uint64_t t0 = now_ns();
    guard = pass(run + 1);
    uint64_t dt = now_ns() - t0;
    if (run == 0 || dt < best) best = dt;
  }
  print_line(name, n, (double)best);
  uint64_t bits;
  memcpy(&bits, &guard, sizeof bits);
  dprintf(2, "guard %s %llu\n", name, (unsigned long long)bits);
}

static int is_arg(const char *s, const char *want) {
  while (*want && *s == *want) { s++; want++; }
  return *want == 0 && *s == 0;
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

/* The interior and the boundary nodes of the grid, increasing. */
static void make_selections(unsigned long g) {
  NFREE = 0;
  NFIXED = 0;
  for (unsigned long row = 0; row < g; row++)
    for (unsigned long col = 0; col < g; col++) {
      unsigned long i = row * g + col;
      if (row > 0 && row + 1 < g && col > 0 && col + 1 < g) FREE[NFREE++] = (int32_t)i;
      else FIXED[NFIXED++] = (int32_t)i;
    }
}

static void measure(unsigned long runs) {
  dprintf(2, "laplace5: n = %lu, nnz = %lu, free = %lu, fixed = %lu\n", N, nnz, NFREE, NFIXED);
  time_line("csr_diagonal_laplace5_i32", N, runs, pass_diagonal_i32);
  time_line("csr_diagonal_laplace5_i64", N, runs, pass_diagonal_i64);
  time_line("csr_submatrix_ff_laplace5_i32", NFREE, runs, pass_ff_i32);
  time_line("csr_submatrix_ff_laplace5_i64", NFREE, runs, pass_ff_i64);
  time_line("csr_submatrix_fc_laplace5_i32", NFREE, runs, pass_fc_i32);
  time_line("csr_submatrix_fc_laplace5_i64", NFREE, runs, pass_fc_i64);
}

int main(int argc, char **argv) {
  int quick = 0;
  unsigned long runs = 10;
  for (int k = 1; k < argc; k++) {
    if (is_arg(argv[k], "--lines") || is_arg(argv[k], "--select")) continue;
    if (is_arg(argv[k], "--quick")) { quick = 1; continue; }
    runs = strtoul(argv[k], 0, 10);
  }
  unsigned long g = quick ? 30 : 1000;
  N = g * g;
  PTR64 = malloc((N + 1) * sizeof(int64_t));
  IDX64 = malloc(5 * N * sizeof(int64_t));
  PTR32 = malloc((N + 1) * sizeof(int32_t));
  IDX32 = malloc(5 * N * sizeof(int32_t));
  VAL = malloc(5 * N * sizeof(double));
  FREE = malloc(N * sizeof(int32_t));
  FIXED = malloc(N * sizeof(int32_t));
  if (!(PTR64 && IDX64 && PTR32 && IDX32 && VAL && FREE && FIXED)) { dprintf(2, "select: out of memory\n"); return 2; }
  make_laplace5(g);
  make_selections(g);
  measure(runs);
  free(PTR64); free(IDX64); free(PTR32); free(IDX32); free(VAL); free(FREE); free(FIXED);
  return 0;
}
