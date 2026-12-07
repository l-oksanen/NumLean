/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `sparseIndexBench --lines` (Benchmarks/SparseIndexBench.lean): the element access of a CSR matrix and
   of a sparse vector, plain loops.

   usage: access [--lines] [--quick] [runs]        (runs defaults to 10, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/sparse/access.c` with `leanc -O3 -DNDEBUG -mfma
   -ffp-contract=off`, which has no libc headers: `c_baseline.h` declares what is used.

   It builds the same matrices, vector and queries as the Lean side from the same generators and prints the same
   kernel names and the same `kernel n ns_per_op` lines on stdout (`ns_per_op` the minimum over `runs` of the time
   of a run, divided by `inner * n`), and the same `guard <kernel> <bits>` lines on stderr, where the bits are those
   of the sum of the checksums of the passes of the last run: equal to the Lean ones, kernel by kernel.

     laplace5: the 5-point Laplacian of a g x g grid, 4 on the diagonal, -1 off it, the columns of a row increasing
               (i-g, i-1, i, i+1, i+g); x is 2u-1 of the stream from 0xD1B54A32D192ED03, `u = (s >> 11) / 2^53`;
     queries:  xorshift64 from 0xA24BAED4963EE407. A matrix query draws the row i = (s >> 11) % n, then the offset d
               from {-g, -1, 0, 1, g, 2, -2, 3} by (s >> 11) % 8; the column is i + d, or i if that is outside [0, n);
     vector:   of length N, the position p is stored iff (s >> 11) % 10 == 0 for the draw s of xorshift64 from
               88172645463325252 at p; the k-th stored value is 2u-1 of the k-th draw of the stream from
               0x9E3779B97F4A7C15. A vector query is the position (s >> 11) % N.

   csr_get_random_<w>: n queries; the sum of A[i, j], each a binary search in the row i (0.0 if the column is not
     stored), plus t * 1e-9.
   spvec_get_random_<w>: n queries; the sum of v[i], each a binary search in the positions (0.0 if not stored), plus
     t * 1e-9.
   csr_elem_matvec_<w>: the sum over all i, j of A[i, j] * x[j], each A[i, j] a binary search in the row, plus
     t * 1e-9; the matrix is the Laplacian of a 64 x 64 grid (m = 4096 rows), n = m.
   csr_matvec_<w>: the product A x by the CSR loop on the same matrix, `inner` products per run, n = m; the checksum is
     y[0] + y[m/2] + y[m-1] + t * 1e-9.
   Each pass is a separate non-inlined function, so nothing is hoisted out of the timed loop. --quick is the
   30 x 30 grid, 10^4 queries, a vector of length 10^5 and an 8 x 8 grid for the element loop. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

typedef struct {
  unsigned long n, nnz, cap;
  int64_t *p64, *ix64;
  int32_t *p32, *ix32;
  double *val, *x;
} Mat;

static uint64_t next_rand(uint64_t s) {
  s = s ^ (s << 13);
  s = s ^ (s >> 7);
  return s ^ (s << 17);
}

/* The draw `s` as a number in [0, 1), exactly. */
static double unit(uint64_t s) { return (double)(s >> 11) / 9007199254740992.0; }

static int alloc_matrix(Mat *m, unsigned long n, unsigned long cap) {
  m->n = n;
  m->nnz = 0;
  m->cap = cap;
  m->p64 = malloc((n + 1) * sizeof(int64_t));
  m->ix64 = malloc(cap * sizeof(int64_t));
  m->p32 = malloc((n + 1) * sizeof(int32_t));
  m->ix32 = malloc(cap * sizeof(int32_t));
  m->val = malloc(cap * sizeof(double));
  m->x = malloc(n * sizeof(double));
  return m->p64 && m->ix64 && m->p32 && m->ix32 && m->val && m->x;
}

static void free_matrix(Mat *m) {
  free(m->p64); free(m->ix64); free(m->p32); free(m->ix32); free(m->val); free(m->x);
}

static void add_entry(Mat *m, int64_t c, double v) {
  m->ix64[m->nnz] = c;
  m->ix32[m->nnz] = (int32_t)c;
  m->val[m->nnz] = v;
  m->nnz++;
}

static void end_row(Mat *m, unsigned long i) {
  m->p64[i + 1] = (int64_t)m->nnz;
  m->p32[i + 1] = (int32_t)m->nnz;
}

static void make_laplace5(Mat *m, unsigned long g) {
  uint64_t s = 0xD1B54A32D192ED03ull;
  for (unsigned long i = 0; i < m->n; i++) {
    s = next_rand(s);
    m->x[i] = 2.0 * unit(s) - 1.0;
  }
  m->nnz = 0;
  m->p64[0] = 0;
  m->p32[0] = 0;
  for (unsigned long row = 0; row < g; row++)
    for (unsigned long col = 0; col < g; col++) {
      unsigned long i = row * g + col;
      if (row > 0) add_entry(m, (int64_t)(i - g), -1.0);
      if (col > 0) add_entry(m, (int64_t)(i - 1), -1.0);
      add_entry(m, (int64_t)i, 4.0);
      if (col + 1 < g) add_entry(m, (int64_t)(i + 1), -1.0);
      if (row + 1 < g) add_entry(m, (int64_t)(i + g), -1.0);
      end_row(m, i);
    }
}

/* The state of a pass: the matrices, the vector, the queries. */
static Mat GET, ELEM;
static unsigned long G_GET, Q, INNER;
static uint32_t *QI, *QJ, *VQI;

static unsigned long VN, VNNZ;
static int32_t *VIX32;
static int64_t *VIX64;
static double *VVAL;

static int make_matrix_queries(unsigned long g) {
  unsigned long n = g * g;
  QI = malloc(Q * sizeof(uint32_t));
  QJ = malloc(Q * sizeof(uint32_t));
  if (!QI || !QJ) return 0;
  int64_t offs[8] = {-(int64_t)g, -1, 0, 1, (int64_t)g, 2, -2, 3};
  uint64_t s = 0xA24BAED4963EE407ull;
  for (unsigned long q = 0; q < Q; q++) {
    s = next_rand(s);
    unsigned long i = (unsigned long)((s >> 11) % (uint64_t)n);
    s = next_rand(s);
    int64_t d = offs[(s >> 11) % 8];
    int64_t j = (int64_t)i + d;
    if (!(0 <= j && j < (int64_t)n)) j = (int64_t)i;
    QI[q] = (uint32_t)i;
    QJ[q] = (uint32_t)j;
  }
  return 1;
}

static int make_vector(unsigned long n) {
  VN = n;
  VIX32 = malloc((n / 8) * sizeof(int32_t));
  VIX64 = malloc((n / 8) * sizeof(int64_t));
  VVAL = malloc((n / 8) * sizeof(double));
  VQI = malloc(Q * sizeof(uint32_t));
  if (!VIX32 || !VIX64 || !VVAL || !VQI) return 0;
  uint64_t s = 88172645463325252ull, sv = 0x9E3779B97F4A7C15ull;
  VNNZ = 0;
  for (unsigned long p = 0; p < n; p++) {
    s = next_rand(s);
    if ((s >> 11) % 10 == 0) {
      sv = next_rand(sv);
      VIX32[VNNZ] = (int32_t)p;
      VIX64[VNNZ] = (int64_t)p;
      VVAL[VNNZ] = 2.0 * unit(sv) - 1.0;
      VNNZ++;
    }
  }
  s = 0xA24BAED4963EE407ull;
  for (unsigned long q = 0; q < Q; q++) {
    s = next_rand(s);
    VQI[q] = (uint32_t)((s >> 11) % (uint64_t)n);
  }
  return 1;
}

/* The entry `j` of the row `i`: a bisection in the sorted column indices of the row, 0.0 if there is none. */
#define DEFINE_KERNELS(SUF, T)                                                               \
  static inline double get_##SUF(const T *p, const T *ix, const double *val,                \
                                 unsigned long i, T j) {                                     \
    T lo = p[i], hi = p[i + 1], end = hi;                                                    \
    while (lo < hi) {                                                                        \
      T mid = lo + (hi - lo) / 2;                                                            \
      if (ix[mid] < j) lo = mid + 1; else hi = mid;                                          \
    }                                                                                        \
    return (lo < end && ix[lo] == j) ? val[lo] : 0.0;                                        \
  }                                                                                          \
  static inline double vget_##SUF(const T *ix, unsigned long nnz, const double *val, T i) {  \
    unsigned long lo = 0, hi = nnz;                                                          \
    while (lo < hi) {                                                                        \
      unsigned long mid = lo + (hi - lo) / 2;                                                \
      if (ix[mid] < i) lo = mid + 1; else hi = mid;                                          \
    }                                                                                        \
    return (lo < nnz && ix[lo] == i) ? val[lo] : 0.0;                                        \
  }                                                                                          \
  NOINLINE static double csr_get_##SUF(const T *p, const T *ix, uint64_t t) {                \
    double s = 0.0;                                                                          \
    for (unsigned long k = 0; k < Q; k++)                                                    \
      s = s + get_##SUF(p, ix, GET.val, QI[k], (T)QJ[k]);                                    \
    return s + (double)t * 1e-9;                                                             \
  }                                                                                          \
  NOINLINE static double spvec_get_##SUF(const T *ix, uint64_t t) {                          \
    double s = 0.0;                                                                          \
    for (unsigned long k = 0; k < Q; k++) s = s + vget_##SUF(ix, VNNZ, VVAL, (T)VQI[k]);    \
    return s + (double)t * 1e-9;                                                             \
  }                                                                                          \
  NOINLINE static double elem_##SUF(const T *p, const T *ix, uint64_t t) {                   \
    double s = 0.0;                                                                          \
    unsigned long m = ELEM.n;                                                                \
    for (unsigned long i = 0; i < m; i++)                                                    \
      for (unsigned long j = 0; j < m; j++)                                                  \
        s = s + get_##SUF(p, ix, ELEM.val, i, (T)j) * ELEM.x[j];                             \
    return s + (double)t * 1e-9;                                                             \
  }                                                                                          \
  NOINLINE static double matvec_##SUF(const T *p, const T *ix, uint64_t t) {                 \
    unsigned long m = ELEM.n;                                                                \
    static double *Y;                                                                        \
    if (!Y) Y = malloc(m * sizeof(double));                                                  \
    for (unsigned long i = 0; i < m; i++) {                                                  \
      double acc = 0.0;                                                                      \
      for (T k = p[i]; k < p[i + 1]; k++) acc = acc + ELEM.val[k] * ELEM.x[ix[k]];           \
      Y[i] = acc;                                                                            \
    }                                                                                        \
    return Y[0] + Y[m / 2] + Y[m - 1] + (double)t * 1e-9;                                    \
  }

DEFINE_KERNELS(i32, int32_t)
DEFINE_KERNELS(i64, int64_t)

static double pass_csr_get_i32(uint64_t t) { return csr_get_i32(GET.p32, GET.ix32, t); }
static double pass_csr_get_i64(uint64_t t) { return csr_get_i64(GET.p64, GET.ix64, t); }
static double pass_spvec_get_i32(uint64_t t) { return spvec_get_i32(VIX32, t); }
static double pass_spvec_get_i64(uint64_t t) { return spvec_get_i64(VIX64, t); }
static double pass_elem_i32(uint64_t t) { return elem_i32(ELEM.p32, ELEM.ix32, t); }
static double pass_elem_i64(uint64_t t) { return elem_i64(ELEM.p64, ELEM.ix64, t); }
static double pass_matvec_i32(uint64_t t) { return matvec_i32(ELEM.p32, ELEM.ix32, t); }
static double pass_matvec_i64(uint64_t t) { return matvec_i64(ELEM.p64, ELEM.ix64, t); }

/* Lean `timeLine`: one untimed pass with token 0, then `runs` timed runs of `inner` passes with consecutive tokens;
   the guard is the sum of the checksums of the last run. */
static void time_line(const char *name, unsigned long n, unsigned long inner, unsigned long runs,
                      double (*pass)(uint64_t)) {
  double guard = pass(0);
  uint64_t best = 0;
  for (unsigned long run = 0; run < runs; run++) {
    uint64_t t0 = now_ns();
    double g = 0.0;
    for (unsigned long k = 0; k < inner; k++) g = g + pass(run * inner + k + 1);
    uint64_t dt = now_ns() - t0;
    guard = g;
    if (run == 0 || dt < best) best = dt;
  }
  print_line(name, n, (double)best / (double)(inner * n));
  uint64_t bits;
  memcpy(&bits, &guard, sizeof bits);
  dprintf(2, "guard %s %llu\n", name, (unsigned long long)bits);
}

static int is_arg(const char *s, const char *want) {
  while (*want && *s == *want) { s++; want++; }
  return *want == 0 && *s == 0;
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
  unsigned long vn = quick ? 100000 : 10000000;
  unsigned long ge = quick ? 8 : 64;
  Q = quick ? 10000 : 1000000;
  INNER = quick ? 20 : 500;
  G_GET = g;
  if (!alloc_matrix(&GET, g * g, 5 * g * g) || !alloc_matrix(&ELEM, ge * ge, 5 * ge * ge) ||
      !make_matrix_queries(g) || !make_vector(vn)) {
    dprintf(2, "access: out of memory\n");
    return 2;
  }
  make_laplace5(&GET, g);
  make_laplace5(&ELEM, ge);
  dprintf(2, "csr_get_random: n = %lu, nnz = %lu, queries = %lu\n", GET.n, GET.nnz, Q);
  time_line("csr_get_random_i32", Q, 1, runs, pass_csr_get_i32);
  time_line("csr_get_random_i64", Q, 1, runs, pass_csr_get_i64);
  dprintf(2, "spvec_get_random: n = %lu, nnz = %lu, queries = %lu\n", VN, VNNZ, Q);
  time_line("spvec_get_random_i32", Q, 1, runs, pass_spvec_get_i32);
  time_line("spvec_get_random_i64", Q, 1, runs, pass_spvec_get_i64);
  dprintf(2, "csr_elem_matvec: n = %lu, nnz = %lu\n", ELEM.n, ELEM.nnz);
  time_line("csr_elem_matvec_i32", ELEM.n, 1, runs, pass_elem_i32);
  time_line("csr_elem_matvec_i64", ELEM.n, 1, runs, pass_elem_i64);
  time_line("csr_matvec_i32", ELEM.n, INNER, runs, pass_matvec_i32);
  time_line("csr_matvec_i64", ELEM.n, INNER, runs, pass_matvec_i64);
  free_matrix(&GET);
  free_matrix(&ELEM);
  return 0;
}
