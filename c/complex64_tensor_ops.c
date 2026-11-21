/* The native real action on `Complex64` storage: real scaling, real axpy and real dot.

Storage: the `ByteArray` of a `Buffer Complex64`, 16 bytes per element: the interleaved doubles
`re, im` (little endian, the `ByteRepr` layout of `Complex64`), element `e` at doubles `2e` (re)
and `2e + 1` (im).  The array is read through `(double *) lean_sarray_cptr(..)`: a Lean object's
payload is 8-byte aligned, which is all that is assumed.  The byte size of an array is never used
to derive an element count (a `Buffer` may carry trailing bytes): the kernels take the count as an
argument.

The kernels of the complex tensor algebra (dot, GEMV, GEMM) that this file held are retired: the tensor
algebra of `Complex64` runs the kernels compiled from the kernel language (`NumLean/Kernel/Host/ComplexAuto.lean`). */

#include <lean/lean.h>

static inline double *doubles(lean_obj_arg a) { return (double *)lean_sarray_cptr(a); }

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
data).  With GCC each of these three functions starts its loops at a 64-byte boundary (the
attribute is per function).  Other compilers ignore it (no attribute). */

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
