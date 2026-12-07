/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* OpenBLAS on the complex operations and sizes of `Benchmarks/Kernel/Host/ComplexBench.lean`: vectors of
   `n = 4, 64, 1000, 10^5, 10^7` entries (`caxpy`/`zaxpy`, `cdotc`/`zdotc`, `cscal`/`zscal`; BLAS has no complex
   sum and no entry-wise product), `n x n` row-major matrices for `n = 16, 64, 288, 1000` (`cgemv`/`zgemv`,
   `cgeru`/`zgeru`, `cgemm`/`zgemm`, with `beta = 0`). The best of `reps` measurements; a measurement of a small
   size is the time of a loop of calls divided by their number.

     cc -O2 Benchmarks/Kernel/Host/ComplexOpenBLAS.c -lopenblas -o .lake/build/host-tests/complexOpenBLAS
     OPENBLAS_NUM_THREADS=1 .lake/build/host-tests/complexOpenBLAS [reps [maxvec [maxmat]]]     (one thread)

   The data is the data of the Lean program. OpenBLAS adds the terms of a sum in its own order and fuses, so its
   results are not the bits of NumLean's complex operations. */
#include <cblas.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern char* openblas_get_config(void);
extern int openblas_get_num_threads(void);

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double val(long i, long seed) { return ((double)(((i + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001; }
static long iters_for(long work) { long it = 20000000 / (work < 1 ? 1 : work); if (it < 1) it = 1; if (it > 200000) it = 200000; return it; }

static void show(const char* what, long n, double ts, double td) {
    const char* u[] = {"ns", "us", "ms", "s"};
    int a = 0, b = 0;
    while (ts >= 1e3 && a < 3) { ts /= 1e3; a++; }
    while (td >= 1e3 && b < 3) { td /= 1e3; b++; }
    printf("%s n = %ld: OpenBLAS Complex32 %.2f %s, Complex64 %.2f %s\n", what, n, ts, u[a], td, u[b]);
}

/* the data of `mk S n seed`: the entry `i` has the parts `val(2 i, seed)`, `val(2 i + 1, seed)` */
static float* mkf(long n, long seed) { float* p = malloc(8 * n); for (long i = 0; i < 2 * n; i++) p[i] = (float)val(i, seed); return p; }
static double* mkd(long n, long seed) { double* p = malloc(16 * n); for (long i = 0; i < 2 * n; i++) p[i] = val(i, seed); return p; }

#define TIME(best, reps, iters, setup, body) \
    do { best = 1e300; for (int r_ = 0; r_ < reps; r_++) { setup; double t0_ = now(); \
         for (long it_ = 0; it_ < iters; it_++) { body; } double t1_ = now(); \
         if ((t1_ - t0_) / iters < best) best = (t1_ - t0_) / iters; } } while (0)

static double sink = 0;

static void vecs(int reps, long n) {
    float *x = mkf(n, 1), *y = mkf(n, 2), bf[2] = {0.001f, -0.002f}, af[2] = {0.6f, 0.8f}, rf[2];
    double *xd = mkd(n, 1), *yd = mkd(n, 2), bd[2] = {0.001, -0.002}, ad[2] = {0.6, 0.8}, rd[2];
    long iters = iters_for(n);
    if (n > 100000000 / 1 && reps > 2) reps = 2;
    double ts, td;
    TIME(ts, reps, iters, , cblas_cdotc_sub(n, x, 1, y, 1, rf); sink += rf[0]);
    TIME(td, reps, iters, , cblas_zdotc_sub(n, xd, 1, yd, 1, rd); sink += rd[0]);
    show("dot", n, ts, td);
    TIME(ts, reps, iters, , cblas_caxpy(n, bf, x, 1, y, 1)); sink += y[0];
    TIME(td, reps, iters, , cblas_zaxpy(n, bd, xd, 1, yd, 1)); sink += yd[0];
    show("axpy", n, ts, td);
    TIME(ts, reps, iters, , cblas_cscal(n, af, y, 1)); sink += y[0];
    TIME(td, reps, iters, , cblas_zscal(n, ad, yd, 1)); sink += yd[0];
    show("scal", n, ts, td);
    free(x); free(y); free(xd); free(yd);
}

static void mats(int reps, long n) {
    float *A = mkf(n * n, 3), *B = mkf(n * n, 4), *C = mkf(n * n, 5), *x = mkf(n, 1), *y = mkf(n, 2);
    double *Ad = mkd(n * n, 3), *Bd = mkd(n * n, 4), *Cd = mkd(n * n, 5), *xd = mkd(n, 1), *yd = mkd(n, 2);
    float al[2] = {0.001f, -0.002f}, zf[2] = {0, 0};
    double ald[2] = {0.001, -0.002}, zd[2] = {0, 0};
    long i2 = iters_for(n * n), i3 = iters_for(n * n * n);
    int r3 = (n * n * n > 100000000 && reps > 2) ? 2 : reps;
    double ts, td;
    TIME(ts, reps, i2, , cblas_cgemv(CblasRowMajor, CblasNoTrans, n, n, al, A, n, x, 1, zf, y, 1); sink += y[0]);
    TIME(td, reps, i2, , cblas_zgemv(CblasRowMajor, CblasNoTrans, n, n, ald, Ad, n, xd, 1, zd, yd, 1); sink += yd[0]);
    show("gemv", n, ts, td);
    TIME(ts, reps, i2, , cblas_cgeru(CblasRowMajor, n, n, al, x, 1, y, 1, C, n)); sink += C[0];
    TIME(td, reps, i2, , cblas_zgeru(CblasRowMajor, n, n, ald, xd, 1, yd, 1, Cd, n)); sink += Cd[0];
    show("ger", n, ts, td);
    TIME(ts, r3, i3, , cblas_cgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, n, n, n, al, A, n, B, n, zf, C, n); sink += C[0]);
    TIME(td, r3, i3, , cblas_zgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, n, n, n, ald, Ad, n, Bd, n, zd, Cd, n); sink += Cd[0]);
    show("gemm", n, ts, td);
    free(A); free(B); free(C); free(x); free(y); free(Ad); free(Bd); free(Cd); free(xd); free(yd);
}

int main(int argc, char** argv) {
    int reps = argc > 1 ? atoi(argv[1]) : 5;
    long maxvec = argc > 2 ? atol(argv[2]) : 10000000, maxmat = argc > 3 ? atol(argv[3]) : 1000;
    printf("%s, %d thread(s)\n", openblas_get_config(), openblas_get_num_threads());
    long ns[] = {4, 64, 1000, 100000, 10000000};
    for (int i = 0; i < 5; i++) if (ns[i] <= maxvec) vecs(reps, ns[i]);
    long ms[] = {16, 64, 288, 1000};
    for (int i = 0; i < 4; i++) if (ms[i] <= maxmat) mats(reps, ms[i]);
    printf("(checksum %g)\n", sink);
    return 0;
}
