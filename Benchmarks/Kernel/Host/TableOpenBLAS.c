/*
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
/* OpenBLAS on the sizes and layouts of `Benchmarks/Kernel/Host/TableBench.lean`, one thread: the column `openblas` of
   the performance table of the host tensor algebra (`docs/performance/host.md`).

     cc -O2 Benchmarks/Kernel/Host/TableOpenBLAS.c -lopenblas -o .lake/build/host-tests/tableOpenBLAS
     OPENBLAS_NUM_THREADS=1 .lake/build/host-tests/tableOpenBLAS [REPS] [op=...] [prec=...] [layout=...] [maxn=N] [minn=N] [sizes=N,...]

   (`Benchmarks/Kernel/Host/table.sh` does both.) The output has the format of the Lean program: on stdout one line per
   measurement, `op layout prec n openblas ns` (`ns`: nanoseconds per call, or `-` where BLAS has no such
   routine); on stderr the configuration of OpenBLAS and a checksum per measurement. The method of a measurement
   is that of the Lean program: the number of calls of a loop is doubled until the loop takes 2 ms, then set so
   that a loop takes about 25 ms; a row is the best of REPS such loops (default 5).

   The routine of every operation (`s` for `f32`, `d` for `f64`):

     sum       none (`asum` adds absolute values): `-`
     dot       dot(n, x, inc, y, inc)
     axpy      axpy(n, a, x, inc, y, inc)
     axpySelf  axpy(n, a, d, inc, d + half, inc): a slice of an array added to a disjoint slice of it
     scal      scal(n, a, x, inc), with a = 2 and a = 0.5 in turn (OpenBLAS returns at once for a = 1)
     mul       none (the entry-wise product): `-`
     gemv      gemv(order, NoTrans, n, n, alpha, A, lda, x, inc, beta = 0.5, y, inc)
     gemvNew   gemv(..., beta = 0, y, 1): the output is a contiguous vector (BLAS does not allocate it; Lean does)
     ger       ger(order, n, n, alpha, x, inc, y, inc, A, lda)
     gemm      gemm(order, NoTrans, NoTrans, n, n, n, alpha, A, lda, B, lda, beta = 0.5, C, lda)
     gemmNew   gemm(..., beta = 0, C, n): the output is a contiguous row-major matrix

   The layouts:

     contig    inc = 1, lda = n, CblasRowMajor
     strided   inc = 2 (every second entry of an array of 2n; `axpySelf`: of the two halves of an array of 4n),
               lda = 2n (an n x n sub-matrix of an n x 2n row-major matrix), CblasRowMajor
     colmajor  matrices: CblasColMajor with lda = n (the storage of the transpose); `gemmNew` reads A and B
               column-major and writes C row-major: CblasRowMajor with Trans for both operands; the vectors of the
               matrix operations are contiguous.
               Vector operations: Lean reads a 2-axis shape (n/4, 4) column-major, which covers the n entries of
               the array in another order; to BLAS this is the contiguous vector, so the measurement is the one
               of `contig` (inc = 1).
     batch     `gemm`, `gemmNew` only: 8 matrices n x n one after the other, row-major; a call is 8 calls of gemm
     batchcol  the same with every matrix stored column-major: `gemm` is CblasColMajor, `gemmNew` reads A and B
               with Trans and writes C row-major, as in `colmajor`

   The data is the data of the Lean program. OpenBLAS adds in its own order, so nothing is compared. */
#ifndef T

#include <cblas.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern char* openblas_get_config(void);
extern int openblas_get_num_threads(void);
extern void openblas_set_num_threads(int);

static int reps = 5;
static long minn = 0, maxn = 1000000000;
static const char* sizes = "";
#define BATCH 8
static const char *ops = "", *precs = "", *layouts = "";

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double val(long i, long seed) { return ((double)(((i + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001; }

/* is `x` in the comma-separated list `xs` (the empty list selects everything)? */
static int sel(const char* xs, const char* x) {
    size_t k = strlen(x);
    if (!*xs) return 1;
    for (const char* p = xs; *p; ) {
        const char* e = strchr(p, ',');
        size_t len = e ? (size_t)(e - p) : strlen(p);
        if (len == k && !strncmp(p, x, k)) return 1;
        p += len + (e ? 1 : 0);
    }
    return 0;
}

/* the arguments of a call and where its result goes */
typedef struct {
    long n, inc, lda, half;
    int order, flip;
    void *x, *y, *A, *B, *C;
    double sink;
} Call;

/* the best time of a call of `f`, in nanoseconds; prints the line */
static double measure(const char* op, const char* lay, const char* prec, long n, void (*f)(Call*), Call* c) {
    long iters = 1;
    double per = 0;
    for (int k = 0; k < 40; k++) {
        double t0 = now();
        for (long i = 0; i < iters; i++) f(c);
        double dt = now() - t0;
        per = dt / iters;
        if (dt >= 2e6) break;
        iters *= 2;
    }
    double best = 1e30;
    int r = reps;
    if (per > 1e9) { best = per; r = per > 5e9 ? 0 : 1; }
    iters = (long)(25e6 / per);
    if (iters < 1) iters = 1;
    if (iters > 4000000) iters = 4000000;
    for (int k = 0; k < r; k++) {
        double t0 = now();
        for (long i = 0; i < iters; i++) f(c);
        double dt = (now() - t0) / iters;
        if (dt < best) best = dt;
    }
    printf("%s %s %s %ld openblas %f\n", op, lay, prec, n, best);
    fflush(stdout);
    fprintf(stderr, "# %s %s %s %ld openblas: %ld calls per measurement, checksum %g\n", op, lay, prec, n, iters, c->sink);
    return best;
}

static void none(const char* op, const char* lay, const char* prec, long n) {
    if (sel(ops, op)) { printf("%s %s %s %ld openblas -\n", op, lay, prec, n); fflush(stdout); }
}

#define T float
#define P "f32"
#define BL(f) cblas_s##f
#define FN(f) s_##f
#include "TableOpenBLAS.c"
#undef T
#undef P
#undef BL
#undef FN

#define T double
#define P "f64"
#define BL(f) cblas_d##f
#define FN(f) d_##f
#include "TableOpenBLAS.c"

int main(int argc, char** argv) {
    for (int i = 1; i < argc; i++) {
        char* a = argv[i];
        if (!strncmp(a, "op=", 3)) ops = a + 3;
        else if (!strncmp(a, "prec=", 5)) precs = a + 5;
        else if (!strncmp(a, "layout=", 7)) layouts = a + 7;
        else if (!strncmp(a, "impl=", 5)) { if (!sel(a + 5, "openblas")) return 0; }
        else if (!strncmp(a, "maxn=", 5)) maxn = atol(a + 5);
        else if (!strncmp(a, "minn=", 5)) minn = atol(a + 5);
        else if (!strncmp(a, "sizes=", 6)) sizes = a + 6;
        else if (a[0] >= '0' && a[0] <= '9') reps = atoi(a);
        else { fprintf(stderr, "TableOpenBLAS: unknown argument %s\n", a); return 1; }
    }
    openblas_set_num_threads(1);
    fprintf(stderr, "# %s, %d thread(s)\n", openblas_get_config(), openblas_get_num_threads());
    static const char* lays[] = {"contig", "strided", "colmajor"};
    static const long vs[] = {1, 4, 16, 64, 256, 1000, 10000, 100000, 1000000, 10000000};
    static long ms[64] = {4, 16, 64, 288, 1000, 2000};
    static long bs[64] = {4, 16, 32, 64, 128, 256, 512};
    int nms = 6, nbs = 7;
    if (*sizes) {
        /* the sizes of the matrices from the command line, for the matrices and for the batches */
        nms = 0;
        for (const char* p = sizes; *p && nms < 64; ) {
            ms[nms] = bs[nms] = atol(p); nms++;
            const char* e = strchr(p, ',');
            if (!e) break;
            p = e + 1;
        }
        nbs = nms;
    }
    int anyVec = sel(ops, "sum") || sel(ops, "dot") || sel(ops, "axpy") || sel(ops, "axpySelf") || sel(ops, "scal") || sel(ops, "mul");
    int anyMat = sel(ops, "gemv") || sel(ops, "gemvNew") || sel(ops, "ger") || sel(ops, "gemm") || sel(ops, "gemmNew");
    for (int l = 0; l < 3; l++) {
        if (!sel(layouts, lays[l])) continue;
        if (anyVec) for (int i = 0; i < 10; i++) {
            if (vs[i] < minn || vs[i] > maxn) continue;
            if (sel(precs, "f32")) s_vec(lays[l], l, vs[i]);
            if (sel(precs, "f64")) d_vec(lays[l], l, vs[i]);
        }
        if (anyMat) for (int i = 0; i < nms; i++) {
            if (ms[i] < minn || ms[i] > maxn) continue;
            if (sel(precs, "f32")) s_mat(lays[l], l, ms[i]);
            if (sel(precs, "f64")) d_mat(lays[l], l, ms[i]);
        }
    }
    static const char* blays[] = {"batch", "batchcol"};
    for (int l = 0; l < 2; l++) {
        if (!sel(layouts, blays[l])) continue;
        if (sel(ops, "gemm") || sel(ops, "gemmNew")) for (int i = 0; i < nbs; i++) {
            if (bs[i] < minn || bs[i] > maxn) continue;
            if (sel(precs, "f32")) s_batch(blays[l], l, bs[i]);
            if (sel(precs, "f64")) d_batch(blays[l], l, bs[i]);
        }
    }
    return 0;
}

#else
/* ---- the body for one scalar type `T` (included twice) ---- */

static T* FN(mk)(long n, long seed) {
    T* p = malloc(sizeof(T) * (n > 0 ? n : 1));
    for (long i = 0; i < n; i++) p[i] = (T)val(i, seed);
    return p;
}

static void FN(dot)(Call* c) { c->sink += BL(dot)(c->n, c->x, c->inc, c->y, c->inc); }
static void FN(axpy)(Call* c) { BL(axpy)(c->n, (T)0.001, c->x, c->inc, c->y, c->inc); c->sink = ((T*)c->y)[0]; }
static void FN(axpySelf)(Call* c) { BL(axpy)(c->n, (T)0.001, c->x, c->inc, (T*)c->x + c->half, c->inc); c->sink = ((T*)c->x)[0]; }
static void FN(scal)(Call* c) { c->flip ^= 1; BL(scal)(c->n, c->flip ? (T)2.0 : (T)0.5, c->y, c->inc); c->sink = ((T*)c->y)[0]; }
static void FN(gemv)(Call* c) {
    BL(gemv)(c->order, CblasNoTrans, c->n, c->n, (T)0.001, c->A, c->lda, c->x, c->inc, (T)0.5, c->y, c->inc);
    c->sink = ((T*)c->y)[0];
}
static void FN(gemvNew)(Call* c) {
    BL(gemv)(c->order, CblasNoTrans, c->n, c->n, (T)0.001, c->A, c->lda, c->x, c->inc, (T)0.0, c->C, 1);
    c->sink += ((T*)c->C)[0];
}
static void FN(ger)(Call* c) {
    BL(ger)(c->order, c->n, c->n, (T)0.001, c->x, c->inc, c->y, c->inc, c->A, c->lda);
    c->sink = ((T*)c->A)[0];
}
static void FN(gemm)(Call* c) {
    BL(gemm)(c->order, CblasNoTrans, CblasNoTrans, c->n, c->n, c->n, (T)0.001, c->A, c->lda, c->B, c->lda, (T)0.5, c->C, c->lda);
    c->sink = ((T*)c->C)[0];
}
static void FN(gemmNew)(Call* c) {
    /* A and B through the layout, C a contiguous row-major matrix */
    enum CBLAS_TRANSPOSE t = c->order == CblasColMajor ? CblasTrans : CblasNoTrans;
    BL(gemm)(CblasRowMajor, t, t, c->n, c->n, c->n, (T)0.001, c->A, c->lda, c->B, c->lda, (T)0.0, c->C, c->n);
    c->sink += ((T*)c->C)[0];
}

/* the operations on vectors of `n` entries through the layout number `l` */
static void FN(vec)(const char* lay, int l, long n) {
    long inc = l == 1 ? 2 : 1;
    long N = n * inc;
    Call c = {.n = n, .inc = inc, .sink = 0};
    none("sum", lay, P, n);
    if (sel(ops, "dot")) { c.x = FN(mk)(N, 1); c.y = FN(mk)(N, 2); c.sink = 0; measure("dot", lay, P, n, FN(dot), &c); free(c.x); free(c.y); }
    if (sel(ops, "axpy")) { c.x = FN(mk)(N, 1); c.y = FN(mk)(N, 2); measure("axpy", lay, P, n, FN(axpy), &c); free(c.x); free(c.y); }
    if (sel(ops, "axpySelf")) { c.x = FN(mk)(2 * N, 5); c.half = N; measure("axpySelf", lay, P, n, FN(axpySelf), &c); free(c.x); }
    if (sel(ops, "scal")) { c.y = FN(mk)(N, 2); measure("scal", lay, P, n, FN(scal), &c); free(c.y); }
    none("mul", lay, P, n);
}

/* the operations on matrices `n x n` through the layout number `l` */
static void FN(mat)(const char* lay, int l, long n) {
    long inc = l == 1 ? 2 : 1;
    long lda = l == 1 ? 2 * n : n;
    long AN = n * lda, XN = n * inc;
    Call c = {.n = n, .inc = inc, .lda = lda, .order = l == 2 ? CblasColMajor : CblasRowMajor, .sink = 0};
    if (sel(ops, "gemv")) {
        c.A = FN(mk)(AN, 3); c.x = FN(mk)(XN, 1); c.y = FN(mk)(XN, 2);
        measure("gemv", lay, P, n, FN(gemv), &c); free(c.A); free(c.x); free(c.y);
    }
    if (sel(ops, "gemvNew")) {
        c.A = FN(mk)(AN, 3); c.x = FN(mk)(XN, 1); c.C = FN(mk)(n, 0); c.sink = 0;
        measure("gemvNew", lay, P, n, FN(gemvNew), &c); free(c.A); free(c.x); free(c.C);
    }
    if (sel(ops, "ger")) {
        c.A = FN(mk)(AN, 3); c.x = FN(mk)(XN, 1); c.y = FN(mk)(XN, 2);
        measure("ger", lay, P, n, FN(ger), &c); free(c.A); free(c.x); free(c.y);
    }
    if (sel(ops, "gemm")) {
        c.A = FN(mk)(AN, 3); c.B = FN(mk)(AN, 4); c.C = FN(mk)(AN, 6);
        measure("gemm", lay, P, n, FN(gemm), &c); free(c.A); free(c.B); free(c.C);
    }
    if (sel(ops, "gemmNew")) {
        c.A = FN(mk)(AN, 3); c.B = FN(mk)(AN, 4); c.C = FN(mk)(n * n, 0); c.sink = 0;
        measure("gemmNew", lay, P, n, FN(gemmNew), &c); free(c.A); free(c.B); free(c.C);
    }
}

/* the matrix products of a batch of BATCH matrices `n x n`: `l = 0` row-major, `l = 1` each column-major */
static void FN(gemmB)(Call* c) {
    long nn = c->n * c->n;
    for (long b = 0; b < BATCH; b++)
        BL(gemm)(c->order, CblasNoTrans, CblasNoTrans, c->n, c->n, c->n, (T)0.001, (T*)c->A + b * nn, c->n,
                 (T*)c->B + b * nn, c->n, (T)0.5, (T*)c->C + b * nn, c->n);
    c->sink = ((T*)c->C)[0];
}
static void FN(gemmNewB)(Call* c) {
    long nn = c->n * c->n;
    enum CBLAS_TRANSPOSE t = c->order == CblasColMajor ? CblasTrans : CblasNoTrans;
    for (long b = 0; b < BATCH; b++)
        BL(gemm)(CblasRowMajor, t, t, c->n, c->n, c->n, (T)0.001, (T*)c->A + b * nn, c->n, (T*)c->B + b * nn, c->n,
                 (T)0.0, (T*)c->C + b * nn, c->n);
    c->sink += ((T*)c->C)[0];
}
static void FN(batch)(const char* lay, int l, long n) {
    long AN = BATCH * n * n;
    Call c = {.n = n, .inc = 1, .lda = n, .order = l == 1 ? CblasColMajor : CblasRowMajor, .sink = 0};
    if (sel(ops, "gemm")) {
        c.A = FN(mk)(AN, 3); c.B = FN(mk)(AN, 4); c.C = FN(mk)(AN, 6);
        measure("gemm", lay, P, n, FN(gemmB), &c); free(c.A); free(c.B); free(c.C);
    }
    if (sel(ops, "gemmNew")) {
        c.A = FN(mk)(AN, 3); c.B = FN(mk)(AN, 4); c.C = FN(mk)(AN, 0); c.sink = 0;
        measure("gemmNew", lay, P, n, FN(gemmNewB), &c); free(c.A); free(c.B); free(c.C);
    }
}

#endif
