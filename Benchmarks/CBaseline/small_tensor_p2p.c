/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `smallTensorP2PBenchmark --lines` (Benchmarks/SmallTensor/P2P.lean).

   usage: small_tensor_p2p [--lines] [trials [n [reps [seed]]]]
          (defaults 11, 4096, 3, 1, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/small_tensor_p2p.c` with `leanc -O3
   -DNDEBUG -mfma -ffp-contract=off`. `leanc` has no libc headers: `c_baseline.h` declares what is
   used (`sqrt` among them). There is no `fma` call here and `-ffp-contract=off` keeps every
   `a * b + c` as two roundings, as in Lean.

   The inputs are those of the Lean side, written out again: `lcg`, `unit`, `mkInputs`, `checksum`,
   `nearLeaf` and `leafEnd`. The kernel is the arithmetic of the docstring of P2P.lean (versions 1-4
   agree bit for bit). Targets = sources, in leaves of `leaf = 32` consecutive points; the near list
   of leaf L is the `NNear = 6` leaves `(L + o) mod nLeaf`. For every target z and every source x of
   its near leaves, with charge qk:
     d = z - x,  r2 = (dx dx + dy dy) + dz dz,  if r2 != 0:
     r = sqrt r2,  tt = qk * (1 / r),  t3 = tt / r2,
     pot += tt,  gx = gx - t3 dx  (and gy, gz)
   (a coincident point, r2 == 0, is skipped). `pot gx gy gz` are written at `4 t`.

   Output on stdout: one line `small_tensor_p2p n ns_per_op`, ns per (target, source) pair, `n * leaf *
   NNear` pairs per repetition (the skipped coincident point counts): the minimum over the trials of
   the time of `reps` repetitions divided by `reps * pairs`. On stderr: `guard small_tensor_p2p <bits>`, the
   bits of the checksum of the output, equal to the Lean ones. As on the Lean side the inputs are built
   outside the timed region, one untimed repetition comes first, and every repetition rewrites the
   whole output. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))
#define LEAF 32ul
#define NNEAR 6ul

static uint64_t lcg(uint64_t s) { return s * 6364136223846793005ull + 1442695040888963407ull; }

static double unit(uint64_t s) { return (double)(s >> 11) / 9007199254740992.0; }

/* Lean `mkInputs`: 3 n coordinates in [0, 10)^3 (point k at 3 k) and n charges in [0.5, 1.5). */
static void mk_inputs(double *pts, double *qs, unsigned long n, uint64_t seed) {
  uint64_t s = seed;
  for (unsigned long i = 0; i < n; i++) {
    for (int c = 0; c < 3; c++) {
      s = lcg(s);
      pts[3 * i + c] = 10 * unit(s);
    }
    s = lcg(s);
    qs[i] = 0.5 + unit(s);
  }
}

/* Lean `checksum`: sum of out[k] * (1 + k mod 7). */
static double checksum(const double *out, unsigned long size) {
  double acc = 0.0;
  for (unsigned long k = 0; k < size; k++) acc = acc + out[k] * (double)(1 + k % 7);
  return acc;
}

/* Lean `nearLeaf`, `leafEnd`. */
static unsigned long near_leaf(unsigned long n_leaf, unsigned long t, unsigned long o) {
  return (t / LEAF + o) % n_leaf;
}
static unsigned long leaf_end(unsigned long n, unsigned long j) {
  unsigned long e = (j + 1) * LEAF;
  return e < n ? e : n;
}

/* One repetition: every target; the output is rewritten. */
NOINLINE static void p2p(const double *pts, const double *qs, unsigned long n, double *out) {
  unsigned long n_leaf = (n + LEAF - 1) / LEAF;
  for (unsigned long t = 0; t < n; t++) {
    double z0 = pts[3 * t], z1 = pts[3 * t + 1], z2 = pts[3 * t + 2];
    double pot = 0.0, gx = 0.0, gy = 0.0, gz = 0.0;
    for (unsigned long o = 0; o < NNEAR; o++) {
      unsigned long j = near_leaf(n_leaf, t, o);
      unsigned long e = leaf_end(n, j);
      for (unsigned long k = j * LEAF; k < e; k++) {
        double dx = z0 - pts[3 * k];
        double dy = z1 - pts[3 * k + 1];
        double dz = z2 - pts[3 * k + 2];
        double r2 = dx * dx + dy * dy + dz * dz;
        if (!(r2 == 0)) {
          double r = sqrt(r2);
          double inv = 1 / r;
          double tt = qs[k] * inv;
          double t3 = tt / r2;
          pot = pot + tt;
          gx = gx - t3 * dx;
          gy = gy - t3 * dy;
          gz = gz - t3 * dz;
        }
      }
    }
    out[4 * t] = pot;
    out[4 * t + 1] = gx;
    out[4 * t + 2] = gy;
    out[4 * t + 3] = gz;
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
  unsigned long reps = arg(argc, argv, k + 2, 3);
  uint64_t seed = arg(argc, argv, k + 3, 1);
  if (trials == 0 || n == 0 || reps == 0) { dprintf(2, "small_tensor_p2p: arguments must be positive\n"); return 2; }
  double *pts = malloc(3 * n * sizeof(double));
  double *qs = malloc(n * sizeof(double));
  double *out = malloc(4 * n * sizeof(double));
  if (!pts || !qs || !out) { dprintf(2, "small_tensor_p2p: out of memory\n"); return 2; }
  mk_inputs(pts, qs, n, seed);
  for (unsigned long i = 0; i < 4 * n; i++) out[i] = 0.0;
  p2p(pts, qs, n, out); /* untimed */
  uint64_t best = 0;
  for (unsigned long trial = 0; trial < trials; trial++) {
    uint64_t t0 = now_ns();
    for (unsigned long r = 0; r < reps; r++) p2p(pts, qs, n, out);
    uint64_t dt = now_ns() - t0;
    if (trial == 0 || dt < best) best = dt;
  }
  print_line("small_tensor_p2p", n, (double)best / (double)reps / (double)(n * LEAF * NNEAR));
  double c = checksum(out, 4 * n);
  uint64_t bits;
  memcpy(&bits, &c, sizeof bits);
  dprintf(2, "guard small_tensor_p2p %llu\n", (unsigned long long)bits);
  free(pts); free(qs); free(out);
  return 0;
}
