/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* C baseline of `fmaBenchmark --lines` (Benchmarks/FmaBenchmark.lean).

   usage: fma [--lines] [n [runs]]        (defaults 1000000 and 16, as on the Lean side)

   Compiled by `scripts/c_baseline.sh --c-src Benchmarks/CBaseline/fma.c` with `leanc -O3 -DNDEBUG
   -mfma -ffp-contract=off` (the flags Lean uses for C, plus fused multiply-add), which has no libc
   headers: `c_baseline.h` declares what is used. With `-mfma`, `fma`/`fmaf` are inline `vfmadd`
   instructions; `-ffp-contract=off` keeps `a * b + c` as two roundings, as in Lean.

   It generates the same data as the Lean side (the same xorshift `nextRand`, `makeData`, and the
   `Float32` packing `(float)`), runs the same ten kernels over packed arrays (`double[]`, `float[]`),
   prints the same `kernel n ns_per_op` lines on stdout (the minimum over `runs` of one pass, per
   element) and the same `guard <kernel> <bits>` lines on stderr, where the bits are those of the
   checksum of the last pass: equal to the Lean ones, kernel by kernel.

   As on the Lean side, every pass starts from the shared all-zero output array(s), which the first
   write copies (Lean arrays are persistent); here that is a `memcpy` at the start of the pass.
   Each pass is a separate non-inlined function, so nothing is hoisted out of the timed loop. */
#include "c_baseline.h"

#define NOINLINE __attribute__((noinline))

static unsigned long N;
static double *A, *B, *C, *Z64, *O1, *O2;
static float *A32, *B32, *C32, *Z32, *P1, *P2;

static uint64_t next_rand(uint64_t s) {
  s = s ^ (s << 13);
  s = s ^ (s >> 7);
  return s ^ (s << 17);
}

/* Lean `makeData`: a, b in [1/2, 3/2), c in [-1, 1). */
static void make_data(void) {
  uint64_t s = 88172645463325252ull;
  for (unsigned long i = 0; i < N; i++) {
    s = next_rand(s);
    double u = (double)s / 18446744073709551616.0;
    s = next_rand(s);
    double v = (double)s / 18446744073709551616.0;
    s = next_rand(s);
    double w = (double)s / 18446744073709551616.0;
    A[i] = u + 0.5;
    B[i] = v + 0.5;
    C[i] = 2.0 * w - 1.0;
  }
}

/* Lean `csF64`, `csF32`: three entries of the output plus the pass token. */
static double cs64(const double *x, uint64_t t) {
  return x[0] + x[N / 2] + x[N - 1] + (double)t * 1e-9;
}
static double cs32(const float *x, uint64_t t) {
  return (double)x[0] + (double)x[N / 2] + (double)x[N - 1] + (double)t * 1e-9;
}

static void zero_out64(double *o) { memcpy(o, Z64, N * sizeof(double)); }
static void zero_out32(float *o) { memcpy(o, Z32, N * sizeof(float)); }

NOINLINE static double fma_map_f64(uint64_t t) {
  zero_out64(O1);
  for (unsigned long i = 0; i < N; i++) O1[i] = fma(A[i], B[i], C[i]);
  return cs64(O1, t);
}
NOINLINE static double fma_map_f32(uint64_t t) {
  zero_out32(P1);
  for (unsigned long i = 0; i < N; i++) P1[i] = fmaf(A32[i], B32[i], C32[i]);
  return cs32(P1, t);
}
NOINLINE static double fma_chain_f64(uint64_t t) {
  double acc = 0.0;
  for (unsigned long i = 0; i < N; i++) acc = fma(A[i], B[i], acc);
  return acc + (double)t * 1e-9;
}
NOINLINE static double fma_chain_f32(uint64_t t) {
  float acc = 0.0f;
  for (unsigned long i = 0; i < N; i++) acc = fmaf(A32[i], B32[i], acc);
  return (double)acc + (double)t * 1e-9;
}

/* Lean `IEEEBinary.twoSum`: s = a + b; a' = s - b; b' = s - a'; (s, (a - a') + (b - b')). */
NOINLINE static double two_sum_f64(uint64_t t) {
  zero_out64(O1);
  zero_out64(O2);
  for (unsigned long i = 0; i < N; i++) {
    double a = A[i], b = B[i];
    double s = a + b;
    double a1 = s - b;
    double b1 = s - a1;
    O1[i] = s;
    O2[i] = (a - a1) + (b - b1);
  }
  return cs64(O2, t);
}
NOINLINE static double two_sum_f32(uint64_t t) {
  zero_out32(P1);
  zero_out32(P2);
  for (unsigned long i = 0; i < N; i++) {
    float a = A32[i], b = B32[i];
    float s = a + b;
    float a1 = s - b;
    float b1 = s - a1;
    P1[i] = s;
    P2[i] = (a - a1) + (b - b1);
  }
  return cs32(P2, t);
}

/* Lean `IEEEBinary.fastTwoSum`: s = a + b; z = s - a; (s, b - z). */
NOINLINE static double fast_two_sum_f64(uint64_t t) {
  zero_out64(O1);
  zero_out64(O2);
  for (unsigned long i = 0; i < N; i++) {
    double a = A[i], b = B[i];
    double s = a + b;
    double z = s - a;
    O1[i] = s;
    O2[i] = b - z;
  }
  return cs64(O2, t);
}
NOINLINE static double fast_two_sum_f32(uint64_t t) {
  zero_out32(P1);
  zero_out32(P2);
  for (unsigned long i = 0; i < N; i++) {
    float a = A32[i], b = B32[i];
    float s = a + b;
    float z = s - a;
    P1[i] = s;
    P2[i] = b - z;
  }
  return cs32(P2, t);
}

/* Lean `IEEEBinary.twoProd`: p = a * b; (p, fma a b (-p)). */
NOINLINE static double two_prod_f64(uint64_t t) {
  zero_out64(O1);
  zero_out64(O2);
  for (unsigned long i = 0; i < N; i++) {
    double p = A[i] * B[i];
    O1[i] = p;
    O2[i] = fma(A[i], B[i], -p);
  }
  return cs64(O2, t);
}
NOINLINE static double two_prod_f32(uint64_t t) {
  zero_out32(P1);
  zero_out32(P2);
  for (unsigned long i = 0; i < N; i++) {
    float p = A32[i] * B32[i];
    P1[i] = p;
    P2[i] = fmaf(A32[i], B32[i], -p);
  }
  return cs32(P2, t);
}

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
  print_line(name, N, (double)best / (double)N);
  uint64_t bits;
  memcpy(&bits, &guard, sizeof bits);
  dprintf(2, "guard %s %llu\n", name, (unsigned long long)bits);
}

static int is_lines(const char *s) {
  const char *want = "--lines";
  while (*want && *s == *want) { s++; want++; }
  return *want == 0 && *s == 0;
}

static double *alloc64(void) {
  double *p = malloc(N * sizeof(double));
  if (!p) { dprintf(2, "fma: out of memory\n"); return 0; }
  return p;
}
static float *alloc32(void) {
  float *p = malloc(N * sizeof(float));
  if (!p) { dprintf(2, "fma: out of memory\n"); return 0; }
  return p;
}

int main(int argc, char **argv) {
  int k = 1;
  if (k < argc && is_lines(argv[k])) k++;
  N = k < argc ? strtoul(argv[k], 0, 10) : 1000000;
  unsigned long runs = k + 1 < argc ? strtoul(argv[k + 1], 0, 10) : 16;
  if (N == 0) { dprintf(2, "fma: n must be positive\n"); return 2; }
  A = alloc64(); B = alloc64(); C = alloc64(); Z64 = alloc64(); O1 = alloc64(); O2 = alloc64();
  A32 = alloc32(); B32 = alloc32(); C32 = alloc32(); Z32 = alloc32(); P1 = alloc32(); P2 = alloc32();
  if (!A || !B || !C || !Z64 || !O1 || !O2 || !A32 || !B32 || !C32 || !Z32 || !P1 || !P2) return 2;
  make_data();
  for (unsigned long i = 0; i < N; i++) {
    A32[i] = (float)A[i];
    B32[i] = (float)B[i];
    C32[i] = (float)C[i];
    Z64[i] = 0.0;
    Z32[i] = 0.0f;
  }
  time_line("fma_map_f64", runs, fma_map_f64);
  time_line("fma_map_f32", runs, fma_map_f32);
  time_line("fma_chain_f64", runs, fma_chain_f64);
  time_line("fma_chain_f32", runs, fma_chain_f32);
  time_line("two_sum_f64", runs, two_sum_f64);
  time_line("two_sum_f32", runs, two_sum_f32);
  time_line("fast_two_sum_f64", runs, fast_two_sum_f64);
  time_line("fast_two_sum_f32", runs, fast_two_sum_f32);
  time_line("two_prod_f64", runs, two_prod_f64);
  time_line("two_prod_f32", runs, two_prod_f32);
  return 0;
}
