/* Fused multiply-add on `Float` and `Float32`: the C library's `fma`/`fmaf`.

The C standard (7.12.13.1) requires `fma(x, y, z)` to compute `x * y + z` as if to infinite
precision and round it once, with the current rounding mode (to nearest even in a Lean process).
That is the logical body of `NumLean.Float.exactFma` / `NumLean.Float32.exactFma`: core's model has
no fused multiply-add, so the library defines it (`Float.Model.UnpackedFloat.fma` in
`NumLean/Data/Scalars/IEEE/Fma.lean`) and proves that it is one rounding of the exact value. The
agreement of the C library with that body is the one trusted assumption (`Tests/Fma.lean` checks
it on hard cases at run time), as for `floor`/`ceil`/`round`.

The C library's `fma` is exact also on targets without a hardware instruction (glibc emulates
it), so these functions are correct everywhere, only slower there.

Compiled with `-ffp-contract=off` like the other files: the flag does not change a call to `fma`. */

#include <lean/lean.h>
#include <math.h>

double numlean_float_fma(double a, double b, double c) {
    return fma(a, b, c);
}

float numlean_float32_fma(float a, float b, float c) {
    return fmaf(a, b, c);
}
