/* Native `Complex64` tensor kernels: dot, GEMV, GEMM over rank-polymorphic strided layouts.

Storage: a `Complex64Vector n` is a `FloatArray` of `2 * n` doubles, element `e` at `2e` (re)
and `2e + 1` (im).  Layouts are passed as element offsets plus one stride array per logical
index group (`Array USize`, one entry per axis); offsets and strides are in elements.

Every kernel reproduces the evaluation order of the Lean reference model exactly: logical
indices are traversed in row-major (`for_all`) order, the accumulator starts at `0 + 0i`, every
term is `acc + a * b` with `(a, b) * (c, d) = (a*c - b*d, a*d + b*c)` and the update is
`alpha * acc + beta * y`.  Compile without FP contraction (`-ffp-contract=off`) to keep it so. */

#include <lean/lean.h>
#include <stdlib.h>

#define NUMLEAN_C64_MAX_STACK_RANK 16

typedef struct {
    size_t rank;
    size_t *v;
    size_t buf[NUMLEAN_C64_MAX_STACK_RANK];
} usize_vec;

static void usize_vec_init(usize_vec *out, b_lean_obj_arg arr) {
    size_t rank = lean_array_size(arr);
    out->rank = rank;
    out->v = rank <= NUMLEAN_C64_MAX_STACK_RANK ? out->buf : (size_t *)malloc(rank * sizeof(size_t));
    for (size_t k = 0; k < rank; ++k) {
        out->v[k] = lean_unbox_usize(lean_array_get_core(arr, k));
    }
}

static void usize_vec_free(usize_vec *v) {
    if (v->v != v->buf) free(v->v);
}

static size_t numel_of(const usize_vec *shape) {
    size_t n = 1;
    for (size_t k = 0; k < shape->rank; ++k) n *= shape->v[k];
    return n;
}

/* Offset of the `linear`-th row-major multi-index of `shape` under `strides`. */
static size_t offset_of_linear(const usize_vec *shape, const size_t *strides, size_t linear) {
    size_t off = 0;
    for (size_t rev = 0; rev < shape->rank; ++rev) {
        size_t k = shape->rank - 1 - rev;
        size_t count = shape->v[k];
        off += (linear % count) * strides[k];
        linear /= count;
    }
    return off;
}

static lean_obj_res mk_complex64(double re, double im) {
    lean_object *o = lean_alloc_ctor(0, 0, 2 * sizeof(double));
    lean_ctor_set_float(o, 0, re);
    lean_ctor_set_float(o, sizeof(double), im);
    return o;
}

static lean_obj_res ensure_exclusive(lean_obj_arg a) {
    return lean_is_exclusive(a) ? a : lean_copy_float_array(a);
}

/* acc += sum over the row-major multi-index of `shape` (axes `dim..`) of x[i] * y[i]. */
static void dot_rec(size_t dim, const usize_vec *shape,
                    const double *x, size_t xOff, const size_t *xStr,
                    const double *y, size_t yOff, const size_t *yStr,
                    double *accRe, double *accIm) {
    size_t rank = shape->rank;
    if (rank == 0) {
        const double *a = x + 2 * xOff, *b = y + 2 * yOff;
        double pRe = a[0] * b[0] - a[1] * b[1];
        double pIm = a[0] * b[1] + a[1] * b[0];
        *accRe = *accRe + pRe;
        *accIm = *accIm + pIm;
        return;
    }
    size_t n = shape->v[dim];
    size_t xs = xStr[dim], ys = yStr[dim];
    if (dim + 1 < rank) {
        for (size_t i = 0; i < n; ++i) {
            dot_rec(dim + 1, shape, x, xOff + i * xs, xStr, y, yOff + i * ys, yStr, accRe, accIm);
        }
        return;
    }
    double re = *accRe, im = *accIm;
    const double *a = x + 2 * xOff, *b = y + 2 * yOff;
    size_t xs2 = 2 * xs, ys2 = 2 * ys;
    for (size_t i = 0; i < n; ++i) {
        double aRe = a[0], aIm = a[1], bRe = b[0], bIm = b[1];
        double pRe = aRe * bRe - aIm * bIm;
        double pIm = aRe * bIm + aIm * bRe;
        re = re + pRe;
        im = im + pIm;
        a += xs2;
        b += ys2;
    }
    *accRe = re;
    *accIm = im;
}

/* y = alpha * acc + beta * y at the pair `yp`. */
static inline void axpby_store(double alphaRe, double alphaIm, double betaRe, double betaIm,
                               double accRe, double accIm, double *yp) {
    double yRe = yp[0], yIm = yp[1];
    double aRe = alphaRe * accRe - alphaIm * accIm;
    double aIm = alphaRe * accIm + alphaIm * accRe;
    double bRe = betaRe * yRe - betaIm * yIm;
    double bIm = betaRe * yIm + betaIm * yRe;
    yp[0] = aRe + bRe;
    yp[1] = aIm + bIm;
}

LEAN_EXPORT lean_obj_res numlean_complex64_tensor_dot(
        b_lean_obj_arg shape_arr,
        b_lean_obj_arg xs, size_t xOff, b_lean_obj_arg xStr_arr,
        b_lean_obj_arg ys, size_t yOff, b_lean_obj_arg yStr_arr) {
    usize_vec shape, xStr, yStr;
    usize_vec_init(&shape, shape_arr);
    usize_vec_init(&xStr, xStr_arr);
    usize_vec_init(&yStr, yStr_arr);
    double re = 0.0, im = 0.0;
    dot_rec(0, &shape, lean_float_array_cptr(xs), xOff, xStr.v,
            lean_float_array_cptr(ys), yOff, yStr.v, &re, &im);
    usize_vec_free(&shape);
    usize_vec_free(&xStr);
    usize_vec_free(&yStr);
    return mk_complex64(re, im);
}

/* y[rows] = alpha * (A[rows, cols] . x[cols]) + beta * y[rows] */
LEAN_EXPORT lean_obj_res numlean_complex64_tensor_gemv(
        double alphaRe, double alphaIm, double betaRe, double betaIm,
        b_lean_obj_arg rows_arr, b_lean_obj_arg cols_arr,
        b_lean_obj_arg A, size_t aOff, b_lean_obj_arg aRowStr_arr, b_lean_obj_arg aColStr_arr,
        b_lean_obj_arg x, size_t xOff, b_lean_obj_arg xStr_arr,
        lean_obj_arg y, size_t yOff, b_lean_obj_arg yStr_arr) {
    usize_vec rows, cols, aRowStr, aColStr, xStr, yStr;
    usize_vec_init(&rows, rows_arr);
    usize_vec_init(&cols, cols_arr);
    usize_vec_init(&aRowStr, aRowStr_arr);
    usize_vec_init(&aColStr, aColStr_arr);
    usize_vec_init(&xStr, xStr_arr);
    usize_vec_init(&yStr, yStr_arr);
    y = ensure_exclusive(y);
    double *yp = lean_float_array_cptr(y);
    const double *ap = lean_float_array_cptr(A);
    const double *xp = lean_float_array_cptr(x);
    size_t nRows = numel_of(&rows);
    for (size_t i = 0; i < nRows; ++i) {
        size_t aBase = aOff + offset_of_linear(&rows, aRowStr.v, i);
        size_t yIdx = yOff + offset_of_linear(&rows, yStr.v, i);
        double re = 0.0, im = 0.0;
        dot_rec(0, &cols, ap, aBase, aColStr.v, xp, xOff, xStr.v, &re, &im);
        axpby_store(alphaRe, alphaIm, betaRe, betaIm, re, im, yp + 2 * yIdx);
    }
    usize_vec_free(&rows);
    usize_vec_free(&cols);
    usize_vec_free(&aRowStr);
    usize_vec_free(&aColStr);
    usize_vec_free(&xStr);
    usize_vec_free(&yStr);
    return y;
}

/* C[is, js] = alpha * (A[is, ks] . B[ks, js]) + beta * C[is, js] */
LEAN_EXPORT lean_obj_res numlean_complex64_tensor_gemm(
        double alphaRe, double alphaIm, double betaRe, double betaIm,
        b_lean_obj_arg is_arr, b_lean_obj_arg js_arr, b_lean_obj_arg ks_arr,
        b_lean_obj_arg A, size_t aOff, b_lean_obj_arg aIStr_arr, b_lean_obj_arg aKStr_arr,
        b_lean_obj_arg B, size_t bOff, b_lean_obj_arg bKStr_arr, b_lean_obj_arg bJStr_arr,
        lean_obj_arg C, size_t cOff, b_lean_obj_arg cIStr_arr, b_lean_obj_arg cJStr_arr) {
    usize_vec is, js, ks, aIStr, aKStr, bKStr, bJStr, cIStr, cJStr;
    usize_vec_init(&is, is_arr);
    usize_vec_init(&js, js_arr);
    usize_vec_init(&ks, ks_arr);
    usize_vec_init(&aIStr, aIStr_arr);
    usize_vec_init(&aKStr, aKStr_arr);
    usize_vec_init(&bKStr, bKStr_arr);
    usize_vec_init(&bJStr, bJStr_arr);
    usize_vec_init(&cIStr, cIStr_arr);
    usize_vec_init(&cJStr, cJStr_arr);
    C = ensure_exclusive(C);
    double *cp = lean_float_array_cptr(C);
    const double *ap = lean_float_array_cptr(A);
    const double *bp = lean_float_array_cptr(B);
    size_t nI = numel_of(&is), nJ = numel_of(&js);
    for (size_t i = 0; i < nI; ++i) {
        size_t aBase = aOff + offset_of_linear(&is, aIStr.v, i);
        size_t cRow = cOff + offset_of_linear(&is, cIStr.v, i);
        for (size_t j = 0; j < nJ; ++j) {
            size_t bBase = bOff + offset_of_linear(&js, bJStr.v, j);
            size_t cIdx = cRow + offset_of_linear(&js, cJStr.v, j);
            double re = 0.0, im = 0.0;
            dot_rec(0, &ks, ap, aBase, aKStr.v, bp, bBase, bKStr.v, &re, &im);
            axpby_store(alphaRe, alphaIm, betaRe, betaIm, re, im, cp + 2 * cIdx);
        }
    }
    usize_vec_free(&is);
    usize_vec_free(&js);
    usize_vec_free(&ks);
    usize_vec_free(&aIStr);
    usize_vec_free(&aKStr);
    usize_vec_free(&bKStr);
    usize_vec_free(&bJStr);
    usize_vec_free(&cIStr);
    usize_vec_free(&cJStr);
    return C;
}
