/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* The spin time of the pool's idle workers (`NUMLEAN_PAR_SPIN_NS`, `NUMLEAN_PAR_SPIN_FIXED` of
   `c/numlean_par.c`): what a launch costs after a gap of serial work of the caller, and the CPU time the workers
   burn meanwhile.

   A launch runs `n` groups of `w` ns of busy work each with a team of `t` threads; between launches the caller
   works serially for `g` ns (a fixed amount of computation calibrated before the pool starts, like Lean code
   between two products). Per (gap, team, work) it prints
   the wall time of a launch above its ideal `n * w / t` (the overhead) and the CPU time of the process above the
   useful work `n * w + g` (the waste: spinning and waking), and the wall time of a whole round above `g` and the
   ideal (the total: the overhead plus any slowdown of the caller's serial work by spinning workers), all per
   launch, medians of `REPS` rounds. Gap `-1`
   is bursts: nine launches 10 us apart, then 3 ms (the waste is against the mean gap). The first argument is a
   label of the build (`50000` for a fixed spin, `adaptive200000` for the pool's rule with that cap).

   Built once per spin time by `Benchmarks/Par/spin.sh`:
     cc -O2 -DNUMLEAN_PAR_STANDALONE -DNUMLEAN_PAR_SPIN_NS=<ns> [-DNUMLEAN_PAR_SPIN_FIXED] -Ic \
        Benchmarks/Par/spin.c c/numlean_par.c -lpthread -lm */
#define _GNU_SOURCE
#include "numlean_par.h"

#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static long now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1000000000L + ts.tv_nsec;
}
static long cpu_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts);
  return ts.tv_sec * 1000000000L + ts.tv_nsec;
}
static void busy(long ns) {
  long t0 = now_ns();
  while (now_ns() - t0 < ns) {}
}

static long work_ns;
/* the caller's serial work: a fixed amount of computation (sums over 32 KB and a dependent chain), calibrated to
   ns before the pool starts, so that a slowdown of the caller by spinning workers shows in the wall time */
static double serial_buf[4096];
static volatile double serial_sink;
static double units_per_ns;
static void serial_units(long u) {
  double a = 0, b = 1;
  for (long k = 0; k < u; k++) {
    for (int j = 0; j < 4096; j += 8) a += serial_buf[j] * b;
    b = b * 1.0000001 + 1e-9;
  }
  serial_sink = a + b;
}
static void serial(long ns) { serial_units((long)(ns * units_per_ns + 0.5)); }
static void calibrate(void) {
  for (int j = 0; j < 4096; j++) serial_buf[j] = j * 1e-3;
  serial_units(20000);
  long best = -1;
  for (int r = 0; r < 5; r++) {
    long t0 = now_ns();
    serial_units(20000);
    long d = now_ns() - t0;
    if (best < 0 || d < best) best = d;
  }
  units_per_ns = 20000.0 / best;
}

static uint8_t body(size_t ctx, size_t lo, size_t hi) {
  (void)ctx;
  busy((long)(hi - lo) * work_ns);
  return 0;
}

static int cmp(const void* a, const void* b) {
  double x = *(const double*)a, y = *(const double*)b;
  return (x > y) - (x < y);
}

#define REPS 7

int main(int argc, char** argv) {
  const char* spin = argc > 1 ? argv[1] : "?";
  static const long gaps[] = {-1, 0, 10000, 30000, 100000, 300000, 1000000, 3000000};
  static const int teams[] = {8, 16};
  static const long works[] = {1000, 10000}; /* per group; 64 groups */
  const int n = 64;
  calibrate();
  /* warm the pool up */
  work_ns = 1000;
  for (int i = 0; i < 100; i++) numlean_par_for(n, body, 0, 16);
  printf("# spin_ns gap_us team work_us overhead_us waste_us total_us\n");
  for (size_t gi = 0; gi < sizeof gaps / sizeof *gaps; gi++)
    for (size_t ti = 0; ti < sizeof teams / sizeof *teams; ti++)
      for (size_t wi = 0; wi < sizeof works / sizeof *works; wi++) {
        long g = gaps[gi];
        int t = teams[ti];
        work_ns = works[wi];
        /* about 30 ms per round */
        long ge = g >= 0 ? g : 309000; /* the mean gap of the bursts */
        long per = ge + n * work_ns / t + 5000;
        int iters = (int)(30000000L / per);
        if (iters < 10) iters = 10;
        double ov[REPS], ws[REPS], tot[REPS];
        for (int r = 0; r < REPS; r++) {
          long launch = 0, c0 = cpu_ns(), w0 = now_ns();
          for (int i = 0; i < iters; i++) {
            /* gap -1: bursts, nine launches 10 us apart and then 3 ms */
            serial(g >= 0 ? g : (i % 10 == 9 ? 3000000 : 10000));
            long t0 = now_ns();
            numlean_par_for(n, body, 0, (size_t)t);
            launch += now_ns() - t0;
          }
          long c = cpu_ns() - c0, w = now_ns() - w0;
          double ideal = (double)n * work_ns / t;
          ov[r] = (double)launch / iters - ideal;
          ws[r] = ((double)c / iters - (double)n * work_ns - ge);
          tot[r] = (double)w / iters - ideal - ge;
        }
        qsort(ov, REPS, sizeof(double), cmp);
        qsort(ws, REPS, sizeof(double), cmp);
        qsort(tot, REPS, sizeof(double), cmp);
        printf("%s %.0f %d %.0f %.2f %.1f %.2f\n", spin, g >= 0 ? g / 1e3 : -1.0, t, n * work_ns / 1e3,
               ov[REPS / 2] / 1e3, ws[REPS / 2] / 1e3, tot[REPS / 2] / 1e3);
        fflush(stdout);
      }
  return 0;
}
