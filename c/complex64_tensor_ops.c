/* Native `Complex64` tensor kernels: dot, GEMV, GEMM over rank-polymorphic strided layouts.

Storage: the `ByteArray` of a `Buffer Complex64`, 16 bytes per element: the interleaved doubles
`re, im` (little endian, the `ByteRepr` layout of `Complex64`), element `e` at doubles `2e` (re)
and `2e + 1` (im).  The array is read through `(double *) lean_sarray_cptr(..)`: a Lean object's
payload is 8-byte aligned, which is all that is assumed.  The byte size of an array is never used
to derive an element count (a `Buffer` may carry trailing bytes): the kernels with no descriptor
take the count as an argument.  Shapes and layouts are passed in one descriptor `Array Nat` (one allocation
per call; the per-kernel layout of the descriptor is documented at each entry point).  Offsets
and strides are in complex elements.

Every kernel reproduces the evaluation order of the Lean reference model exactly: every sum runs
over its logical indices in row-major (`for_all`) order (independent output elements may be
computed in another order: GEMM goes batch entry by batch entry and, within one, panel by panel),
the accumulator starts at `0 + 0i`, every term is `acc + a * b` with
`(a, b) * (c, d) = (a*c - b*d, a*d + b*c)` and the update is `alpha * acc + beta * y`, or
`alpha * acc` without reading `y` when the call has no `beta` (`hasBeta == 0`, the reference
`beta = none`).  A conjugated operand (`conj(a, b) = (a, -b)`, the reference `star`) is negated
before the product: the standalone dot always conjugates its first argument (sesquilinear), GEMV
and GEMM conjugate A and B when their flags `conjA`, `conjB` are set.  The negation is exact, so
the products are those of the reference `starIf conjA a * starIf conjB b`.  The flags are
resolved outside the element loops: each innermost loop exists in one variant per flag value
(macros instantiated once per variant), selected before the loop starts.  Compile without FP
contraction (`-ffp-contract=off`) to keep the order.

The rounding theorems (`LawfulRoundingTensorRingOps`, `LawfulRoundingComplexTensorRingOps`), which
the native kernels inherit through their Lean logical bodies, depend on compiling without FP
contraction (`-ffp-contract=off`, no FMA): the flag must stay. */

#include <lean/lean.h>
#include <stdlib.h>

#define NUMLEAN_C64_STACK_DESC 64
/* GEMM: the longest `ks` (in elements) whose packed panel of B (64 bytes per element) is kept on
the stack; longer ones are allocated. */
#define NUMLEAN_C64_STACK_PANEL 64

/* The descriptor, unboxed into `size_t`s (on the stack unless it is long). */
typedef struct {
    size_t *v;
    size_t buf[NUMLEAN_C64_STACK_DESC];
    size_t pos;
} desc_reader;

static void desc_init(desc_reader *d, b_lean_obj_arg arr) {
    size_t n = lean_array_size(arr);
    d->v = n <= NUMLEAN_C64_STACK_DESC ? d->buf : (size_t *)malloc(n * sizeof(size_t));
    for (size_t k = 0; k < n; ++k) {
        d->v[k] = lean_usize_of_nat(lean_array_get_core(arr, k));
    }
    d->pos = 0;
}

static void desc_free(desc_reader *d) {
    if (d->v != d->buf) free(d->v);
}

static size_t desc_next(desc_reader *d) { return d->v[d->pos++]; }

/* The next `n` entries. */
static const size_t *desc_take(desc_reader *d, size_t n) {
    const size_t *p = d->v + d->pos;
    d->pos += n;
    return p;
}

/* A shape of a logical index group: `rank` extents. */
typedef struct {
    size_t rank;
    const size_t *v;
} dims;

static dims desc_dims(desc_reader *d, size_t rank) {
    dims r = {rank, desc_take(d, rank)};
    return r;
}

static size_t numel_of(const dims *shape) {
    size_t n = 1;
    for (size_t k = 0; k < shape->rank; ++k) n *= shape->v[k];
    return n;
}

/* Offset of the `linear`-th row-major multi-index of `shape` under `strides`. */
static size_t offset_of_linear(const dims *shape, const size_t *strides, size_t linear) {
    if (shape->rank == 1) return linear * strides[0];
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

static inline double *doubles(lean_obj_arg a) { return (double *)lean_sarray_cptr(a); }

/* acc += sum over the row-major multi-index of `shape` (axes `dim..`) of x'[i] * y'[i], where
x' is x, or conj(x) when `conjX` is set, and y' likewise with `conjY` (the imaginary part is
negated before the product, as in the reference `star x * y`). */
static void dot_rec(size_t dim, const dims *shape,
                    const double *x, size_t xOff, const size_t *xStr,
                    const double *y, size_t yOff, const size_t *yStr,
                    int conjX, int conjY, double *accRe, double *accIm) {
    size_t rank = shape->rank;
    if (rank == 0) {
        const double *a = x + 2 * xOff, *b = y + 2 * yOff;
        double aRe = a[0], aIm = conjX ? -a[1] : a[1];
        double bRe = b[0], bIm = conjY ? -b[1] : b[1];
        double pRe = aRe * bRe - aIm * bIm;
        double pIm = aRe * bIm + aIm * bRe;
        *accRe = *accRe + pRe;
        *accIm = *accIm + pIm;
        return;
    }
    size_t n = shape->v[dim];
    size_t xs = xStr[dim], ys = yStr[dim];
    if (dim + 1 < rank) {
        for (size_t i = 0; i < n; ++i) {
            dot_rec(dim + 1, shape, x, xOff + i * xs, xStr, y, yOff + i * ys, yStr, conjX, conjY,
                    accRe, accIm);
        }
        return;
    }
    double re = *accRe, im = *accIm;
    const double *a = x + 2 * xOff, *b = y + 2 * yOff;
    size_t xs2 = 2 * xs, ys2 = 2 * ys;
#define NUMLEAN_C64_DOT_LOOP(LOAD_AIM, LOAD_BIM) do { \
        for (size_t i = 0; i < n; ++i) { \
            double aRe = a[0], aIm = LOAD_AIM, bRe = b[0], bIm = LOAD_BIM; \
            double pRe = aRe * bRe - aIm * bIm; \
            double pIm = aRe * bIm + aIm * bRe; \
            re = re + pRe; \
            im = im + pIm; \
            a += xs2; \
            b += ys2; \
        } \
    } while (0)
    if (conjX) {
        if (conjY) NUMLEAN_C64_DOT_LOOP(-a[1], -b[1]);
        else NUMLEAN_C64_DOT_LOOP(-a[1], b[1]);
    } else {
        if (conjY) NUMLEAN_C64_DOT_LOOP(a[1], -b[1]);
        else NUMLEAN_C64_DOT_LOOP(a[1], b[1]);
    }
#undef NUMLEAN_C64_DOT_LOOP
    *accRe = re;
    *accIm = im;
}

/* Four dots sharing one operand: acc_k += sum_i v'[vOff_k + i.vStr] * s[sOff + i.sStr], k < 4,
where v' is v, or conj(v) when `conjV` is set.  Each accumulator sees exactly the sequence of
`dot_rec`; the four independent dependency chains only add instruction-level parallelism.
`v * s` equals `s * v` bitwise (IEEE `*` and `+` are commutative), so the shared operand may be
either factor of the reference product. */
static void dot4_rec(size_t dim, const dims *shape,
                     const double *v, const size_t vOff[4], const size_t *vStr,
                     const double *s, size_t sOff, const size_t *sStr,
                     int conjV, double re[4], double im[4]) {
    size_t rank = shape->rank;
    if (rank == 0) {
        const double *b = s + 2 * sOff;
        for (int k = 0; k < 4; ++k) {
            const double *a = v + 2 * vOff[k];
            double aRe = a[0], aIm = conjV ? -a[1] : a[1];
            double pRe = aRe * b[0] - aIm * b[1];
            double pIm = aRe * b[1] + aIm * b[0];
            re[k] = re[k] + pRe;
            im[k] = im[k] + pIm;
        }
        return;
    }
    size_t n = shape->v[dim];
    size_t vs = vStr[dim], ss = sStr[dim];
    if (dim + 1 < rank) {
        for (size_t i = 0; i < n; ++i) {
            size_t off[4] = {vOff[0] + i * vs, vOff[1] + i * vs, vOff[2] + i * vs, vOff[3] + i * vs};
            dot4_rec(dim + 1, shape, v, off, vStr, s, sOff + i * ss, sStr, conjV, re, im);
        }
        return;
    }
    double re0 = re[0], re1 = re[1], re2 = re[2], re3 = re[3];
    double im0 = im[0], im1 = im[1], im2 = im[2], im3 = im[3];
    const double *a0 = v + 2 * vOff[0], *a1 = v + 2 * vOff[1];
    const double *a2 = v + 2 * vOff[2], *a3 = v + 2 * vOff[3];
    const double *b = s + 2 * sOff;
    size_t vs2 = 2 * vs, ss2 = 2 * ss;
/* SIGN is `-` (conjugated v) or `+` (a no-op on a double). */
#define NUMLEAN_C64_STEP(A, RE, IM, SIGN) do { \
            double aRe = (A)[0], aIm = SIGN (A)[1]; \
            double pRe = aRe * bRe - aIm * bIm; \
            double pIm = aRe * bIm + aIm * bRe; \
            RE = RE + pRe; \
            IM = IM + pIm; \
        } while (0)
#define NUMLEAN_C64_DOT4_LOOP(SIGN) do { \
        for (size_t i = 0; i < n; ++i) { \
            double bRe = b[0], bIm = b[1]; \
            NUMLEAN_C64_STEP(a0, re0, im0, SIGN); \
            NUMLEAN_C64_STEP(a1, re1, im1, SIGN); \
            NUMLEAN_C64_STEP(a2, re2, im2, SIGN); \
            NUMLEAN_C64_STEP(a3, re3, im3, SIGN); \
            a0 += vs2; a1 += vs2; a2 += vs2; a3 += vs2; \
            b += ss2; \
        } \
    } while (0)
    if (conjV) NUMLEAN_C64_DOT4_LOOP(-);
    else NUMLEAN_C64_DOT4_LOOP(+);
#undef NUMLEAN_C64_DOT4_LOOP
#undef NUMLEAN_C64_STEP
    re[0] = re0; re[1] = re1; re[2] = re2; re[3] = re3;
    im[0] = im0; im[1] = im1; im[2] = im2; im[3] = im3;
}

/* Copies the four vectors `v[vOff_k + i.vStr]`, k < 4, to `*dst` in the row-major order of the
multi-index `i` of `shape` (axes `dim..`): per index the four complex entries, 8 doubles, one after
the other, each conjugated (imaginary part negated) when `conj` is set.  Advances `*dst` past what
was written. */
static void pack4_rec(size_t dim, const dims *shape,
                      const double *v, const size_t vOff[4], const size_t *vStr, int conj,
                      double **dst) {
    size_t rank = shape->rank;
    double *p = *dst;
    if (rank == 0) {
        for (int k = 0; k < 4; ++k) {
            const double *a = v + 2 * vOff[k];
            p[2 * k] = a[0];
            p[2 * k + 1] = conj ? -a[1] : a[1];
        }
        *dst = p + 8;
        return;
    }
    size_t n = shape->v[dim];
    size_t vs = vStr[dim];
    if (dim + 1 < rank) {
        for (size_t i = 0; i < n; ++i) {
            size_t off[4] = {vOff[0] + i * vs, vOff[1] + i * vs, vOff[2] + i * vs, vOff[3] + i * vs};
            pack4_rec(dim + 1, shape, v, off, vStr, conj, dst);
        }
        return;
    }
    const double *a0 = v + 2 * vOff[0], *a1 = v + 2 * vOff[1];
    const double *a2 = v + 2 * vOff[2], *a3 = v + 2 * vOff[3];
    size_t vs2 = 2 * vs;
/* SIGN is `-` (conjugated) or `+` (a no-op on a double). */
#define NUMLEAN_C64_PACK_LOOP(SIGN) do { \
        for (size_t i = 0; i < n; ++i) { \
            p[0] = a0[0]; p[1] = SIGN a0[1]; p[2] = a1[0]; p[3] = SIGN a1[1]; \
            p[4] = a2[0]; p[5] = SIGN a2[1]; p[6] = a3[0]; p[7] = SIGN a3[1]; \
            p += 8; \
            a0 += vs2; a1 += vs2; a2 += vs2; a3 += vs2; \
        } \
    } while (0)
    if (conj) NUMLEAN_C64_PACK_LOOP(-);
    else NUMLEAN_C64_PACK_LOOP(+);
#undef NUMLEAN_C64_PACK_LOOP
    *dst = p;
}

/* `dot4_rec` with the four vectors packed by `pack4_rec` over the same `shape` (already
conjugated there if needed): the entries are read from `*src` in the order they were packed
(row-major), and `*src` is advanced past them.  The shared operand `s` is conjugated when `conjS`
is set.  The terms, their order and the accumulators are those of `dot4_rec`, so the results are
bitwise the same. */
static void dot4p_rec(size_t dim, const dims *shape, const double **src,
                      const double *s, size_t sOff, const size_t *sStr, int conjS,
                      double re[4], double im[4]) {
    size_t rank = shape->rank;
    if (rank == 0) {
        const double *b = s + 2 * sOff;
        double bRe = b[0], bIm = conjS ? -b[1] : b[1];
        const double *p = *src;
        for (int k = 0; k < 4; ++k) {
            const double *a = p + 2 * k;
            double pRe = a[0] * bRe - a[1] * bIm;
            double pIm = a[0] * bIm + a[1] * bRe;
            re[k] = re[k] + pRe;
            im[k] = im[k] + pIm;
        }
        *src = p + 8;
        return;
    }
    size_t n = shape->v[dim];
    size_t ss = sStr[dim];
    if (dim + 1 < rank) {
        for (size_t i = 0; i < n; ++i) {
            dot4p_rec(dim + 1, shape, src, s, sOff + i * ss, sStr, conjS, re, im);
        }
        return;
    }
    double re0 = re[0], re1 = re[1], re2 = re[2], re3 = re[3];
    double im0 = im[0], im1 = im[1], im2 = im[2], im3 = im[3];
    const double *p = *src;
    const double *b = s + 2 * sOff;
    size_t ss2 = 2 * ss;
#define NUMLEAN_C64_STEP(A, RE, IM) do { \
            double aRe = (A)[0], aIm = (A)[1]; \
            double pRe = aRe * bRe - aIm * bIm; \
            double pIm = aRe * bIm + aIm * bRe; \
            RE = RE + pRe; \
            IM = IM + pIm; \
        } while (0)
#define NUMLEAN_C64_DOT4P_LOOP(LOAD_BIM) do { \
        for (size_t i = 0; i < n; ++i) { \
            double bRe = b[0], bIm = LOAD_BIM; \
            NUMLEAN_C64_STEP(p, re0, im0); \
            NUMLEAN_C64_STEP(p + 2, re1, im1); \
            NUMLEAN_C64_STEP(p + 4, re2, im2); \
            NUMLEAN_C64_STEP(p + 6, re3, im3); \
            p += 8; \
            b += ss2; \
        } \
    } while (0)
    if (conjS) NUMLEAN_C64_DOT4P_LOOP(-b[1]);
    else NUMLEAN_C64_DOT4P_LOOP(b[1]);
#undef NUMLEAN_C64_DOT4P_LOOP
#undef NUMLEAN_C64_STEP
    *src = p;
    re[0] = re0; re[1] = re1; re[2] = re2; re[3] = re3;
    im[0] = im0; im[1] = im1; im[2] = im2; im[3] = im3;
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

/* y = alpha * acc at the pair `yp`, without reading it (the reference `beta = none`). */
static inline void ax_store(double alphaRe, double alphaIm, double accRe, double accIm,
                            double *yp) {
    yp[0] = alphaRe * accRe - alphaIm * accIm;
    yp[1] = alphaRe * accIm + alphaIm * accRe;
}

/* The update of one output entry: `axpby_store` when the call has a `beta`, `ax_store` (no read
of `yp`) otherwise.  The branch is per output entry, outside the loops over the summed index. */
static inline void update_store(int hasBeta, double alphaRe, double alphaIm,
                                double betaRe, double betaIm,
                                double accRe, double accIm, double *yp) {
    if (hasBeta) axpby_store(alphaRe, alphaIm, betaRe, betaIm, accRe, accIm, yp);
    else ax_store(alphaRe, alphaIm, accRe, accIm, yp);
}

/* Descriptor: `[r, shape (r), xOff, xStrides (r), yOff, yStrides (r)]`. */
LEAN_EXPORT lean_obj_res numlean_complex64_tensor_dot(
        b_lean_obj_arg desc_arr, b_lean_obj_arg xs, b_lean_obj_arg ys) {
    desc_reader d;
    desc_init(&d, desc_arr);
    size_t r = desc_next(&d);
    dims shape = desc_dims(&d, r);
    size_t xOff = desc_next(&d);
    const size_t *xStr = desc_take(&d, r);
    size_t yOff = desc_next(&d);
    const size_t *yStr = desc_take(&d, r);
    double re = 0.0, im = 0.0;
    dot_rec(0, &shape, doubles(xs), xOff, xStr,
            doubles(ys), yOff, yStr, 1, 0, &re, &im);
    desc_free(&d);
    return mk_complex64(re, im);
}

/* y[rows] = alpha * (op(A)[rows, cols] . x[cols]) + beta * y[rows], where op(A) is A or, when
`conjA` is set, conj(A) entrywise.  With `hasBeta == 0` the update is `alpha * (..)` and y is not
read (`betaRe`, `betaIm` are ignored).

Descriptor: `[ra, rc, rows (ra), cols (rc), aOff, aRowStrides (ra), aColStrides (rc),
xOff, xStrides (rc), yOff, yStrides (ra)]`. */
LEAN_EXPORT lean_obj_res numlean_complex64_tensor_gemv(
        uint8_t conjA, uint8_t hasBeta,
        double alphaRe, double alphaIm, double betaRe, double betaIm,
        b_lean_obj_arg desc_arr, b_lean_obj_arg A, b_lean_obj_arg x, lean_obj_arg y) {
    desc_reader d;
    desc_init(&d, desc_arr);
    size_t ra = desc_next(&d), rc = desc_next(&d);
    dims rows = desc_dims(&d, ra);
    dims cols = desc_dims(&d, rc);
    size_t aOff = desc_next(&d);
    const size_t *aRowStr = desc_take(&d, ra);
    const size_t *aColStr = desc_take(&d, rc);
    size_t xOff = desc_next(&d);
    const size_t *xStr = desc_take(&d, rc);
    size_t yOff = desc_next(&d);
    const size_t *yStr = desc_take(&d, ra);
    y = lean_sarray_ensure_exclusive(y);
    double *yp = doubles(y);
    const double *ap = doubles(A);
    const double *xp = doubles(x);
    size_t nRows = numel_of(&rows);
    size_t i = 0;
    for (; i + 4 <= nRows; i += 4) {
        size_t aBase[4];
        double re[4] = {0.0, 0.0, 0.0, 0.0}, im[4] = {0.0, 0.0, 0.0, 0.0};
        for (int k = 0; k < 4; ++k) aBase[k] = aOff + offset_of_linear(&rows, aRowStr, i + k);
        dot4_rec(0, &cols, ap, aBase, aColStr, xp, xOff, xStr, conjA, re, im);
        for (int k = 0; k < 4; ++k) {
            size_t yIdx = yOff + offset_of_linear(&rows, yStr, i + k);
            update_store(hasBeta, alphaRe, alphaIm, betaRe, betaIm, re[k], im[k], yp + 2 * yIdx);
        }
    }
    for (; i < nRows; ++i) {
        size_t aBase = aOff + offset_of_linear(&rows, aRowStr, i);
        size_t yIdx = yOff + offset_of_linear(&rows, yStr, i);
        double re = 0.0, im = 0.0;
        dot_rec(0, &cols, ap, aBase, aColStr, xp, xOff, xStr, conjA, 0, &re, &im);
        update_store(hasBeta, alphaRe, alphaIm, betaRe, betaIm, re, im, yp + 2 * yIdx);
    }
    desc_free(&d);
    return y;
}

/* For every batch index b of bs:
C[b, is, js] = alpha * (op(A)[b, is, ks] . op(B)[b, ks, js]) + beta * C[b, is, js], where op(X) is
X or, when its flag (`conjA`, `conjB`) is set, conj(X) entrywise.  With `hasBeta == 0` the update
is `alpha * (..)` and C is not read (`betaRe`, `betaIm` are ignored).

Descriptor: `[rb, ri, rj, rk, bs (rb), is (ri), js (rj), ks (rk),
aOff, aBStrides (rb), aIStrides (ri), aKStrides (rk),
bOff, bBStrides (rb), bKStrides (rk), bJStrides (rj),
cOff, cBStrides (rb), cIStrides (ri), cJStrides (rj)]`: the ranks, the four shapes, and then the
offset and the strides of each layout in the order of its source `bs × (is × ks)`,
`bs × (ks × js)`, `bs × (is × js)`, as `Layout.pushTo` writes them.  A rank-0 batch (`rb = 0`) is
one entry; an operand shared by the batch has batch strides 0.

The batch is the outermost loop: each entry `b` (row-major over `bs`, via `offset_of_linear` with
each operand's batch strides) runs the panel algorithm below with the offsets of its entry.  The
columns of B are taken four at a time (a panel).  Each panel is first copied into a contiguous
scratch buffer (`pack4_rec`, 64 bytes per `k`; on the stack for short `ks`, otherwise allocated
once per call), conjugated there when `conjB` is set, and the loop over the rows `is` then reads it
sequentially, as BLAS packs its operands; A is conjugated where it is read (`dot4p_rec`).
Unpacked, the inner loop walks B down its columns: for a row-major B every step is one row further
(4 KB for 256 columns), so it touches a new page per step and its speed depended on the TLB, i.e.
on whether B's memory happened to be backed by huge pages.  Every output element is still the sum
over `ks` in row-major order from `0 + 0i` with the same terms (`dot4p_rec` is `dot4_rec`), so the
results are bitwise those of the unpacked kernel; only the order in which output elements are
computed changes (batch entries, then panels outermost).  The last `nJ mod 4` columns are not
packed (`dot_rec`, with both flags). */
LEAN_EXPORT lean_obj_res numlean_complex64_tensor_gemm(
        uint8_t conjA, uint8_t conjB, uint8_t hasBeta,
        double alphaRe, double alphaIm, double betaRe, double betaIm,
        b_lean_obj_arg desc_arr, b_lean_obj_arg A, b_lean_obj_arg B, lean_obj_arg C) {
    desc_reader d;
    desc_init(&d, desc_arr);
    size_t rb = desc_next(&d), ri = desc_next(&d), rj = desc_next(&d), rk = desc_next(&d);
    dims bs = desc_dims(&d, rb);
    dims is = desc_dims(&d, ri);
    dims js = desc_dims(&d, rj);
    dims ks = desc_dims(&d, rk);
    size_t aOff = desc_next(&d);
    const size_t *aBStr = desc_take(&d, rb);
    const size_t *aIStr = desc_take(&d, ri);
    const size_t *aKStr = desc_take(&d, rk);
    size_t bOff = desc_next(&d);
    const size_t *bBStr = desc_take(&d, rb);
    const size_t *bKStr = desc_take(&d, rk);
    const size_t *bJStr = desc_take(&d, rj);
    size_t cOff = desc_next(&d);
    const size_t *cBStr = desc_take(&d, rb);
    const size_t *cIStr = desc_take(&d, ri);
    const size_t *cJStr = desc_take(&d, rj);
    C = lean_sarray_ensure_exclusive(C);
    double *cp = doubles(C);
    const double *ap = doubles(A);
    const double *bp = doubles(B);
    size_t nB = numel_of(&bs);
    size_t nI = numel_of(&is), nJ = numel_of(&js), nK = numel_of(&ks);
    _Alignas(64) double panelBuf[8 * NUMLEAN_C64_STACK_PANEL];
    double *panel = panelBuf;
    if (nB > 0 && nJ >= 4 && nK > NUMLEAN_C64_STACK_PANEL) {
        panel = (double *)aligned_alloc(64, nK * 8 * sizeof(double));
        if (panel == NULL) lean_internal_panic_out_of_memory();
    }
    for (size_t b = 0; b < nB; ++b) {
        size_t aEnt = aOff + offset_of_linear(&bs, aBStr, b);
        size_t bEnt = bOff + offset_of_linear(&bs, bBStr, b);
        size_t cEnt = cOff + offset_of_linear(&bs, cBStr, b);
        size_t j = 0;
        for (; j + 4 <= nJ; j += 4) {
            size_t bBase[4], cCol[4];
            for (int k = 0; k < 4; ++k) {
                bBase[k] = bEnt + offset_of_linear(&js, bJStr, j + k);
                cCol[k] = offset_of_linear(&js, cJStr, j + k);
            }
            double *dst = panel;
            pack4_rec(0, &ks, bp, bBase, bKStr, conjB, &dst);
            for (size_t i = 0; i < nI; ++i) {
                size_t aBase = aEnt + offset_of_linear(&is, aIStr, i);
                size_t cRow = cEnt + offset_of_linear(&is, cIStr, i);
                double re[4] = {0.0, 0.0, 0.0, 0.0}, im[4] = {0.0, 0.0, 0.0, 0.0};
                const double *src = panel;
                dot4p_rec(0, &ks, &src, ap, aBase, aKStr, conjA, re, im);
                for (int k = 0; k < 4; ++k) {
                    update_store(hasBeta, alphaRe, alphaIm, betaRe, betaIm, re[k], im[k],
                                 cp + 2 * (cRow + cCol[k]));
                }
            }
        }
        for (; j < nJ; ++j) {
            size_t bBase = bEnt + offset_of_linear(&js, bJStr, j);
            size_t cCol = offset_of_linear(&js, cJStr, j);
            for (size_t i = 0; i < nI; ++i) {
                size_t aBase = aEnt + offset_of_linear(&is, aIStr, i);
                size_t cRow = cEnt + offset_of_linear(&is, cIStr, i);
                double re = 0.0, im = 0.0;
                dot_rec(0, &ks, ap, aBase, aKStr, bp, bBase, bKStr, conjA, conjB, &re, &im);
                update_store(hasBeta, alphaRe, alphaIm, betaRe, betaIm, re, im,
                             cp + 2 * (cRow + cCol));
            }
        }
    }
    if (panel != panelBuf) free(panel);
    desc_free(&d);
    return C;
}

/* Real scaling, real axpy and real dot over the first `n` complex elements, i.e. `2n` doubles of
the interleaved storage.  The real action of `a : Float` on a `Buffer Complex64` acts on `re` and
`im` alike, so the layout of the complex elements is irrelevant: the loops run contiguously.
The count `n` (in complex elements) is an argument, never derived from the byte size.  Each entry
is a single IEEE operation (no FMA: compile with `-ffp-contract=off`; the rounding theorems
`LawfulRoundingTensorRingOps` and `LawfulRoundingComplexTensorRingOps` depend on it, so the flag must
stay).  The owned output array is
updated in place when it is exclusive and copied otherwise.  Only the first `2n` doubles are
touched.

The three loops are a few instructions long.  On cores with a decoded-uop cache (Intel Golden
Cove, the P-cores of the benchmark machine) such a loop costs extra cycles per iteration when it
straddles a 64-byte boundary, so without alignment its speed depends on where the linker places it
(the real axpy of 16 elements was 1.4 times slower straddling than not, in one process on the same
data).  With GCC each of these three functions starts its loops at a 64-byte boundary; the
attribute is per function, so the code of the other kernels is unchanged (a file-wide
`#pragma GCC optimize` slowed the GEMM).  Other compilers ignore it (no attribute). */

#if defined(__GNUC__) && !defined(__clang__)
#define NUMLEAN_ALIGN_LOOPS __attribute__((optimize("align-loops=64")))
#else
#define NUMLEAN_ALIGN_LOOPS
#endif

/* xs[k] := a * xs[k], k < 2n */
NUMLEAN_ALIGN_LOOPS LEAN_EXPORT lean_obj_res numlean_complex64_real_scal(
        double a, size_t n, lean_obj_arg xs) {
    xs = lean_sarray_ensure_exclusive(xs);
    double *p = doubles(xs);
    for (size_t k = 0; k < 2 * n; ++k) p[k] = a * p[k];
    return xs;
}

/* ys[k] := ys[k] + a * xs[k], k < 2n */
NUMLEAN_ALIGN_LOOPS LEAN_EXPORT lean_obj_res numlean_complex64_real_axpy(
        double a, size_t n, b_lean_obj_arg xs, lean_obj_arg ys) {
    ys = lean_sarray_ensure_exclusive(ys);
    const double *x = doubles(xs);
    double *y = doubles(ys);
    for (size_t k = 0; k < 2 * n; ++k) y[k] = y[k] + a * x[k];
    return ys;
}

/* sum_{k<2n} xs[k] * ys[k] with four independent accumulators: lane j sums the products with
k = j (mod 4) in index order, starting from 0, and the result is ((l0 + l1) + (l2 + l3)).  One
accumulator would be a single dependency chain of `2n` additions (latency bound); the four lanes
make the kernel throughput bound and need no reassociation by the compiler. */
NUMLEAN_ALIGN_LOOPS LEAN_EXPORT double numlean_complex64_real_dot(
        size_t n, b_lean_obj_arg xs, b_lean_obj_arg ys) {
    size_t m = 2 * n;
    const double *x = doubles(xs);
    const double *y = doubles(ys);
    double l0 = 0.0, l1 = 0.0, l2 = 0.0, l3 = 0.0;
    size_t k = 0;
    for (; k + 4 <= m; k += 4) {
        l0 = l0 + x[k] * y[k];
        l1 = l1 + x[k + 1] * y[k + 1];
        l2 = l2 + x[k + 2] * y[k + 2];
        l3 = l3 + x[k + 3] * y[k + 3];
    }
    if (k < m) { l0 = l0 + x[k] * y[k]; ++k; }
    if (k < m) { l1 = l1 + x[k] * y[k]; ++k; }
    if (k < m) { l2 = l2 + x[k] * y[k]; ++k; }
    return (l0 + l1) + (l2 + l3);
}
