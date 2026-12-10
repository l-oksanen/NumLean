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
| kernel language | `x ^ n` unsupported by `compile_ofFn` | `RUn.npow n`; the C and OpenCL print the same products / `pow` |
| `LawfulRCOps.rnorm_sq_eq_def` | `… = re * re + im * im` (through `toReal`) | `… = re ^ 2 + im ^ 2` |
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
- `rnorm` of a pair at a scalar whose `npow` is not a product (`AdaptiveFloat`: `npowRec`, `1 * a * a`).

## Downstream

- SciLean's `sq x := x * x` and `powNat` (`FiniteDifferences/Internal/Impl/Reconstruction.lean`), written to avoid
  `pow`, can become `x ^ 2` / `x ^ n`.
- A proof that bounds the rounding of `x ^ 2` at a generic `R` has no law for `MonoidOps.npow`; at `Float64` rewrite
  with `Float64.Lemmas.pow_two` and use the law of the multiplication.
- A proof that used `rnorm_sq_eq_def` with products: `rw [LawfulRCOps.rnorm_sq_eq_def, sq, sq]` gives the old form.
