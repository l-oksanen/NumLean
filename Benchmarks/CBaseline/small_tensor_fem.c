/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `smallTensorFemBenchmark --lines` (Benchmarks/SmallTensor/FemQuad.lean).

   usage: small_tensor_fem [--lines] [trials [n [reps [seed]]]]
          (defaults 11, 4096, 20, 1, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/small_tensor_fem.c` with `leanc -O3
   -DNDEBUG -mfma -ffp-contract=off`. `leanc` has no libc headers: `c_baseline.h` declares what is
   used. There is no `fma` call here and `-ffp-contract=off` keeps every `a * b + c` as two roundings,
   as in Lean.

   The inputs are those of the Lean side, written out again: `lcg`, `unit`, `mkNodes`, `mkTable`
   and `checksum`. The kernel is version 3 of the Lean file in its arithmetic order (the docstring of
   FemQuad.lean states that versions 3 and 4 agree bit for bit): per element `e` and quadrature point
   `q`
     J i j   = ((x0 i d0 j + x1 i d1 j) + x2 i d2 j) + x3 i d3 j
     det     = (a00 (a11 a22 - a12 a21) - a01 (a10 a22 - a12 a20)) + a02 (a10 a21 - a11 a20)
     r       = 1 / det,   (J^-1) entries = cofactor * r,   J^-T = transpose of J^-1
     g_a     = J^-T d_a   (each row ((m0 v0 + m1 v1) + m2 v2))
     acc_a  += (w_q * det) * g_a   starting from 0,
   and after the last point the four `acc_a` are written to the packed output (12 scalars per element).

   Output on stdout: one line `small_tensor_fem n ns_per_op`, ns per (element, quadrature point) pair, the
   minimum over the trials of the time of `reps` repetitions divided by `reps * n * 4`. On stderr:
   `guard small_tensor_fem <bits>`, the bits of the checksum of the output: equal to the Lean ones. As on
   the Lean side the inputs are built outside the timed region, one untimed repetition comes first,
   and every repetition rewrites the whole output. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))
#define Q 4

static uint64_t lcg(uint64_t s) { return s * 6364136223846793005ull + 1442695040888963407ull; }

static double unit(uint64_t s) { return (double)(s >> 11) / 9007199254740992.0; }

/* Lean `mkNodes`: n tetrahedra, 12 scalars each. */
static void mk_nodes(double *b, unsigned long n, uint64_t seed) {
  static const double ref[12] = {0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1};
  uint64_t s = seed;
  unsigned long i = 0;
  for (unsigned long e = 0; e < n; e++) {
    double off = (double)(e % 97);
    for (int k = 0; k < 12; k++) {
      s = lcg(s);
      b[i++] = ref[k] + 0.1 * unit(s) + off;
    }
  }
}

/* Lean `mkTable`: the reference gradients at 12 q + 3 a + c, the weights at 48 + q. */
static void mk_table(double *b) {
  static const double p1[12] = {-1, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 1};
  int i = 0;
  for (int q = 0; q < Q; q++)
    for (int a = 0; a < 4; a++)
      for (int c = 0; c < 3; c++) b[i++] = p1[3 * a + c] + 0.01 * (double)((q + 1) * (a + c + 1));
  for (int q = 0; q < Q; q++) b[i++] = 1.0 / 24.0;
}

/* Lean `checksum`: sum of out[k] * (1 + k mod 7). */
static double checksum(const double *out, unsigned long size) {
  double acc = 0.0;
  for (unsigned long k = 0; k < size; k++) acc = acc + out[k] * (double)(1 + k % 7);
  return acc;
}

/* One repetition: every element, every point; the output is rewritten. The nodes are read at every
   point, as in Lean's version 3. */
NOINLINE static void fem_quad(const double *xs, const double *tab, unsigned long n, double *out) {
  for (unsigned long e = 0; e < n; e++) {
    const double *x = xs + 12 * e;
    double acc[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    for (int q = 0; q < Q; q++) {
      const double *d = tab + 12 * q;
      double w = tab[48 + q];
      /* J i j = ((x0 i d0 j + x1 i d1 j) + x2 i d2 j) + x3 i d3 j; x a i = x[3 a + i] */
      double a00 = x[0] * d[0] + x[3] * d[3] + x[6] * d[6] + x[9] * d[9];
      double a01 = x[0] * d[1] + x[3] * d[4] + x[6] * d[7] + x[9] * d[10];
      double a02 = x[0] * d[2] + x[3] * d[5] + x[6] * d[8] + x[9] * d[11];
      double a10 = x[1] * d[0] + x[4] * d[3] + x[7] * d[6] + x[10] * d[9];
      double a11 = x[1] * d[1] + x[4] * d[4] + x[7] * d[7] + x[10] * d[10];
      double a12 = x[1] * d[2] + x[4] * d[5] + x[7] * d[8] + x[10] * d[11];
      double a20 = x[2] * d[0] + x[5] * d[3] + x[8] * d[6] + x[11] * d[9];
      double a21 = x[2] * d[1] + x[5] * d[4] + x[8] * d[7] + x[11] * d[10];
      double a22 = x[2] * d[2] + x[5] * d[5] + x[8] * d[8] + x[11] * d[11];
      double det = a00 * (a11 * a22 - a12 * a21) - a01 * (a10 * a22 - a12 * a20) +
                   a02 * (a10 * a21 - a11 * a20);
      double r = 1 / det;
      /* J^-1 = adj J * r */
      double i00 = (a11 * a22 - a12 * a21) * r, i01 = (a02 * a21 - a01 * a22) * r,
             i02 = (a01 * a12 - a02 * a11) * r;
      double i10 = (a12 * a20 - a10 * a22) * r, i11 = (a00 * a22 - a02 * a20) * r,
             i12 = (a02 * a10 - a00 * a12) * r;
      double i20 = (a10 * a21 - a11 * a20) * r, i21 = (a01 * a20 - a00 * a21) * r,
             i22 = (a00 * a11 - a01 * a10) * r;
      /* J^-T = transpose of J^-1, rows (i00 i10 i20) (i01 i11 i21) (i02 i12 i22) */
      double s = w * det;
      for (int a = 0; a < 4; a++) {
        double vx = d[3 * a], vy = d[3 * a + 1], vz = d[3 * a + 2];
        double gx = i00 * vx + i10 * vy + i20 * vz;
        double gy = i01 * vx + i11 * vy + i21 * vz;
        double gz = i02 * vx + i12 * vy + i22 * vz;
        acc[3 * a] = acc[3 * a] + s * gx;
        acc[3 * a + 1] = acc[3 * a + 1] + s * gy;
        acc[3 * a + 2] = acc[3 * a + 2] + s * gz;
      }
    }
    for (int k = 0; k < 12; k++) out[12 * e + k] = acc[k];
  }
}

static unsigned long arg(int argc, char **argv, int k, unsigned long dflt) {
  return k < argc ? strtoul(argv[k], 0, 10) : dflt;
}

static int is_lines(const char *s) {
  const char *want = "--lines";
  while (*want && *s == *want) { s++; want++; }
  return *want == 0 && *s == 0;
}

int main(int argc, char **argv) {
  int k = 1;
  if (k < argc && is_lines(argv[k])) k++;
  unsigned long trials = arg(argc, argv, k, 11);
  unsigned long n = arg(argc, argv, k + 1, 4096);
  unsigned long reps = arg(argc, argv, k + 2, 20);
  uint64_t seed = arg(argc, argv, k + 3, 1);
  if (trials == 0 || n == 0 || reps == 0) { dprintf(2, "small_tensor_fem: arguments must be positive\n"); return 2; }
  double *xs = malloc(12 * n * sizeof(double));
  double *tab = malloc(52 * sizeof(double));
  double *out = malloc(12 * n * sizeof(double));
  if (!xs || !tab || !out) { dprintf(2, "small_tensor_fem: out of memory\n"); return 2; }
  mk_nodes(xs, n, seed);
  mk_table(tab);
  for (unsigned long i = 0; i < 12 * n; i++) out[i] = 0.0;
  fem_quad(xs, tab, n, out); /* untimed */
  uint64_t best = 0;
  for (unsigned long trial = 0; trial < trials; trial++) {
    uint64_t t0 = now_ns();
    for (unsigned long r = 0; r < reps; r++) fem_quad(xs, tab, n, out);
    uint64_t dt = now_ns() - t0;
    if (trial == 0 || dt < best) best = dt;
  }
  print_line("small_tensor_fem", n, (double)best / (double)reps / (double)(n * Q));
  double c = checksum(out, 12 * n);
  uint64_t bits;
  memcpy(&bits, &c, sizeof bits);
  dprintf(2, "guard small_tensor_fem %llu\n", (unsigned long long)bits);
  free(xs); free(tab); free(out);
  return 0;
}
