/* OpenBLAS `sgemm` and `dgemm` on the sizes of `Tests/Kernel/Host/GemmTileBench.lean`: `n x n` row-major matrices,
   a fresh product (`beta = 0`), the best of `reps` measurements; a measurement of a small size is the time of a
   loop of calls divided by their number.

     cc -O2 Tests/Kernel/Host/GemmTileOpenBLAS.c -lopenblas -o .lake/build/host-tests/gemmOpenBLAS
     OPENBLAS_NUM_THREADS=1 .lake/build/host-tests/gemmOpenBLAS [reps]     (one thread)
     .lake/build/host-tests/gemmOpenBLAS [reps]                           (all threads)

   The data is the data of the Lean program. OpenBLAS adds the terms of an entry in its own order, so its result is
   not the bits of the fold in the order of `k`. */
#include <cblas.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern char* openblas_get_config(void);
extern int openblas_get_num_threads(void);

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double val(long i, long seed) { return ((double)(((i + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001; }

static void gemm(int reps, long n) {
    float *A = malloc(4 * n * n), *B = malloc(4 * n * n), *C = malloc(4 * n * n);
    double *Ad = malloc(8 * n * n), *Bd = malloc(8 * n * n), *Cd = malloc(8 * n * n);
    for (long i = 0; i < n * n; i++) { A[i] = (float)val(i, 3); B[i] = (float)val(i, 4); Ad[i] = val(i, 3); Bd[i] = val(i, 4); }
    long iters = 20000000 / (n * n * n); if (iters < 1) iters = 1; if (iters > 200000) iters = 200000;
    double ts = 1e300, td = 1e300, sink = 0;
    for (int r = 0; r < reps; r++) {
        double t0 = now();
        for (long it = 0; it < iters; it++) { cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, n, n, n, 1.0f, A, n, B, n, 0.0f, C, n); sink += C[0]; }
        double t1 = now();
        if ((t1 - t0) / iters < ts) ts = (t1 - t0) / iters;
        t0 = now();
        for (long it = 0; it < iters; it++) { cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, n, n, n, 1.0, Ad, n, Bd, n, 0.0, Cd, n); sink += Cd[0]; }
        t1 = now();
        if ((t1 - t0) / iters < td) td = (t1 - t0) / iters;
    }
    printf("gemm n = %ld: OpenBLAS sgemm %.3f us (%.2f GFLOP/s), dgemm %.3f us (%.2f GFLOP/s)   (checksum %g)\n",
           n, ts / 1e3, 2.0 * n * n * n / ts, td / 1e3, 2.0 * n * n * n / td, sink);
    free(A); free(B); free(C); free(Ad); free(Bd); free(Cd);
}

int main(int argc, char** argv) {
    int reps = argc > 1 ? atoi(argv[1]) : 5;
    printf("%s, %d thread(s)\n", openblas_get_config(), openblas_get_num_threads());
    long ns[] = {4, 16, 64, 288, 1000, 2000};
    for (int i = 0; i < 6; i++) gemm(reps, ns[i]);
    return 0;
}
