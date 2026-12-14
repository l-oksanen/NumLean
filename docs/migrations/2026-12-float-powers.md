# Powers at the float scalars: `x ^ 2` is `x * x` (for downstream packages)

At `Float64`, `Float32`, `Complex64` and `Complex32`, `x ^ n` with a literal `n ≤ 3` compiles to products alone. Write
`x ^ 2`, not `x * x`: the compiled code is the same single multiplication, and automatic differentiation sees one use
of `x` (the rule `n * x ^ (n - 1) * dx`) instead of the product rule over two.

## What changed

| | Before | After |
|---|---|---|
| `NatPow Float64` (`Float32`) | `x ^ n.toFloat`: libm `pow` for every `n` | `Float64.powNat`: `1`, `x`, `x * x`, `x * x * x` for `n ≤ 3`, libm `pow` above |
| `Pow Float64 Int` (`Float32`) | `x ^ k.toFloat` | `Float64.powInt`: `powNat` for `k ≥ 0`, libm `pow` for `k < 0` |
| `NatPow Complex64` (`Complex32`) | `npowBinRec n z` | `Complex64.powNat`: `1`, `z`, `z * z`, `z * z * z` for `n ≤ 3`, `npowBinRec` above |
| `Pow Complex64 Int` (`Complex32`) | `zpowRec npowBinRec` | `zpowRec` over `Complex64.powNat` |
| kernel language | `x ^ n` unsupported by `compile_ofFn` | `RUn.npow n`; the C and OpenCL print the same products / `pow` (`powf` at `Float32`) |
| `compile_map` | `x ^ n` unsupported | `MapExpr.npow n`, `RealMapExpr.npow n` (real parts of a complex map), lowered to `RUn.npow` |
| `LawfulRCOps.rnormSq_eq_def` (was `rnorm_sq_eq_def`) | `… = re * re + im * im` (through `toReal`) | `… = re ^ 2 + im ^ 2` |
| `LawfulRoundingROps R`, `LawfulRoundingRCOps K` | no law of `npow` | new fields `npow_two : x ^ 2 = x * x`, `npow_three : x ^ 3 = x * x * x` |
| `npow` of `AdaptiveFloat` | `npowRec`: `1 * x * x` | `npowRec'`: `x * x`. The same value where the products are exact (`ProductExact`, no overflow), with possibly other components; where a partial product underflows the value can differ |
| `rnorm` of a pair (`instRNormProd`) | `sqrt (a * a + b * b)` | `sqrt (a ^ 2 + b ^ 2)`; `rnorm_prod_def` the same |

The functions are `@[inline]`: at a literal exponent the match folds away and no branch is left
(`Tests/IR/PowIR.lean` pins it). At a run-time exponent there are four comparisons before `pow`.

New: `Float64.Lemmas.pow_two : x ^ 2 = x * x` (and `pow_zero`, `pow_one`, `pow_three`; `Float32` the same), all `rfl`;
`LawfulROps.toReal_pow : toReal (x ^ n) = toReal x ^ n`.

## Bits that change

- `x ^ 3` at `Float64`/`Float32`: two roundings, `(x * x) * x`, where libm's `pow` rounded once. The last bit differs
  for some `x`, more bits for results in the subnormal range.
- `x ^ 2`: the last bit changes on about 1 in 1000 inputs, and the new value is the correctly rounded square. Measured
  with glibc 2.39: `x * x` ≠ `pow(x, 2.0)` on 17306 of 20M random doubles (0.09 %), `x * x` ≠ `powf(x, 2)` on 7417
  of 20M random floats (0.04 %); in every case `x * x` equals the correctly rounded `__float128` square, so the
  difference is the error of libm's `pow` (within 0.52 ulp). Example: `x = 0x1.096e4a972b7b5p+26`, `pow` gives
  `…aa6p+52`, `x * x` gives `…aa7p+52`. Signed zeros, infinities and NaN agree.
- `x ^ 0 = 1` (NaN included) and `x ^ 1 = x`: as before. `n ≥ 4` and negative `Int` exponents: unchanged.
- Complex `z ^ 1`, `z ^ 2`, `z ^ 3` (and `z ^ k` for `-3 ≤ k < 0`): `npowBinRec` multiplied by `1 = (1, 0)` first.
  On finite components that is exact, so the bits are the same except at signed zeros and where a component is
  infinite or NaN (`0 * inf`).

## Downstream

- SciLean's `sq x := x * x` and `powNat` (`FiniteDifferences/Internal/Impl/Reconstruction.lean`), written to avoid
  `pow`, can become `x ^ 2` / `x ^ n`.
- A proof that bounds the rounding of `x ^ 2` at a generic `R` uses `LawfulRoundingROps.npow_two_error_le`, or rewrites
  with `LawfulRoundingROps.npow_two` and uses the law of the multiplication (`npow_three` for the cube).
- A hand-written instance of `LawfulRoundingROps` or `LawfulRoundingRCOps` needs the two fields `npow_two`,
  `npow_three` (`fun _ => rfl` where `npow` is the products); `LawfulRoundingROps.ofIEEEBinary` takes them as its last
  two arguments.
- **NumLeanOpenCL** (at its next bump; now pinned to NumLean 07e8dc8e) has four such instances,
  `NumLeanOpenCL/Data/Scalar/Rounding.lean`: `CLFloat32`, `CLFloat64`, `CLComplex32`, `CLComplex64`. The fields alone
  are not enough, `npow` has to change:
  - `CLFloat32.npow` and `CLFloat64.npow` (`Float32Algebra.lean`, `Float64Algebra.lean`) are `pow x (toDevice n.toFloat32)`
    (`n.toFloat`). `Float32.pow` is opaque, so `npow_two` cannot be proved, and `toHost_npow` fails too, since the
    host's `x ^ n` is no longer `pow`. Define `npow` with the cases of `Float32.powNat`: `1`, `x`, `x * x`, `x * x * x`
    for `n ≤ 3`, `pow` above.
  - `CLComplex32.npow` and `CLComplex64.npow` (`Complex32.lean`, `Complex64.lean`) are logically
    `toDevice (toHost z ^ n)`, so the laws are provable, but the code that runs on the device (`devNpow`, kernel
    `scalar_cpow`) is `npowBinRec`, which multiplies by `1` first and differs from `z * z` at signed zeros, infinities
    and NaN. Change the kernel to the products for `n ≤ 3` with the fields, or the law is false of the code that runs.
  - `zpow` has the same problem (from pow-fast: the host's integer power is now `Float32.powInt` / `Float.powInt`,
    the products for `0 ≤ k ≤ 3`). `CLFloat32.zpow` and `CLFloat64.zpow` are `pow x (toDevice n.toFloat32)`
    (`n.toFloat`), so `toHost_zpow` (`Float32Algebra.lean:111`, `Float64Algebra.lean:111`) is no longer `rfl`: define
    `zpow` with the cases of `powInt` (`npow` for `k ≥ 0`, `pow` below). The complex `devZpow` is
    `zpowRec npowBinRec` while the host is `zpowRec` over `powNat`; change it together with `devNpow`.
- A proof that used `rnormSq_eq_def` with products: `rw [LawfulRCOps.rnormSq_eq_def, sq, sq]` gives the old form.

## New constructors: exhaustive matches downstream

`RUn.npow (n : Nat)` (kernel IR), `MapExpr.npow (n : Nat) (a)` and `RealMapExpr.npow (n : Nat) (a)` are new
constructors. A downstream match on these types without a wildcard needs a case:

- NumLeanAD `NumLeanADKernel/Fwd/Transform.lean`, `RUn.tan`:
  `| .npow n => .rbin .mul (.rbin .mul (.litNat n) (.runa (.npow (n - 1)) a)) da`;
  `NumLeanADKernel/Fwd/ExprCorrect.lean`, `RUn.tanVal`: `| .npow n => litNatVal n * a ^ (n - 1) * da`, and in
  `RUn.hasTan` the case `npow n` from the derivative of `x ^ n` (`hasDerivAt_pow` through the bridge, as the
  `sin`/`cos` cases); `RUn.SmoothAt` (if it matches) is `True` for `npow`.
- NumLeanOpenCL `NumLeanOpenCL/HandWritten/Map.lean`, `exprC`, and `HandWritten/ComplexMap.lean`, `rexprC`: print
  `npow n a` as NumLean's `Lower.npowC` does: `1`, `a`, `(a * a)`, `((a * a) * a)` for `n ≤ 3`, `pow(a, (T)n)` above.

