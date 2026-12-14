<!-- The finite-precision chapter of the manual. -->

## Finite-precision guarantees

The native `Float64`, `Float32`, `Complex64`, `Complex32` and their tensors carry a-priori
error bounds against the exact real result, with no run-time cost (nothing is computed or checked
unless the user chooses to). This is the summary; the statements are in `NumLean/Rounding/`.

### What is stated

  - A bound has the form `|toReal computed - exact| ≤ C(data, n) u + C'(data, n) η`.
  - `toReal` comes from `ToReal R` (`NumLean/Scalar/ToReal.lean`): the exact real number a value
    represents, `0` for `NaN` and `±∞`.
  - `u := unitRoundoff R = toReal machinePrec / 2` and
    `η := underflowBound R = toReal minSubnormal / 2` (`NumLean/Rounding/Scalar.lean`).
    They are `2⁻⁵³` and `2⁻¹⁰⁷⁵` at `Float64` (`Float64.unitRoundoff_eq_two_zpow`,
    `Float64.underflowBound_eq_two_zpow`) and `2⁻²⁴` and `2⁻¹⁵⁰` at `Float32`
    (`Float32.unitRoundoff_eq_two_zpow`, `Float32.underflowBound_eq_two_zpow`), in
    `NumLean/Rounding/ScalarInstances.lean` (in the namespaces `Float64.Lemmas`, `Float32.Lemmas`).
  - Where the scalar instances come from. `Float64` and `Float32` are IEEE binary floats through
    core's model, stated once as the class `IEEEBinary F` (`NumLean/Rounding/Internal/IEEE/Binary.lean`):
    the format, the unpacking and the definitional facts that hold by `rfl`. Every law (the standard
    model, the exact operations, the constants, the rounding family, `cellIndex`, the generic part
    of the decimal-literal laws) is proved once, in the namespace `NumLean.IEEEBinary`.
    `ToReal Float64` and `ToReal Float32` are the generic `IEEEBinary.instToReal`, and
    `LawfulRoundingROps Float64`/`Float32` are `LawfulRoundingROps.ofIEEEBinary`. Users state their
    results with `LawfulRoundingROps` (the intended API); the `IEEEBinary.*` lemmas are for code
    that works with the model. The instances `IEEEBinary Float64`/`Float32` are in
    `Rounding/Internal/Float64.lean`/`Float32.lean`, which also hold what differs per type: the
    numeric `u`/`η` equations, the shape of core's `ofScientific` (`ofScientific_error_le` is one
    application of `IEEEBinary.ofScientific_error_le_of_table`; each row of the table of powers of
    ten is `IEEEBinary.toReal_of_unpack_eq_pow_ten`) and the bits of `π`. The per-type
    `exactFloor`, `exactCeil`, `exactRound` and `floorInt` are one line each,
    `IEEEBinary.ofUnpacked₁` with `Float64.unpack`/`pack`
    (`Float32.unpack`/`pack`), and `ROps.cellIndex` is `IEEEBinary.cellIndex` applied to the
    format's primitives.
  - `γ k = k u / (1 - k u)` is `NumLean.Rounding.gamma u k`
    (`NumLean/Mathlib/Rounding/Gamma.lean`), valid when `Rounding.GammaValid u k` (`k u < 1`); its
    lemmas are `gamma_succ`, `one_add_pow_sub_one_le_gamma`, `le_gamma` and `gamma_zero_left`.
  - Finiteness is the `Prop` `ROps.IsFinite x` (`RCOps.IsFinite z` for both parts of a complex
    scalar; `UnpackedFloat.IsFinite` in the model proofs), decidable by the `Bool` test `isFinite`.
  - Statements name their constants with `let` and state the exact side through Mathlib images
    (`‖toRn x‖`, `toRealMatrix A *ᵥ toRealVec x`, `|toRealMatrix A| *ᵥ |toRealVec x|`). The
    error constants that recur have names: `Rounding.loopUnderflow u η N = (1 + γ(N-1)) N η` (a
    bound reads `let D := 2 * loopUnderflow u η N`, never `2 * (1 + γ (N-1)) * N * η`),
    `Rounding.gemvUnderflow` (gemv and gemm), `Rounding.dotLoop` (the loop of products, with
    `Rounding.dotLoop_error_le` stating `let S` and `let T`, the exact and the absolute sum), and
    for complex scalars `cmulRelErr R = √2 γ 2`, `cmulAbsErr R = √2 (2 (1 + u) η)` and
    `cdotAbsErr R N` (`NumLean/Rounding/Scalar.lean`). `Format.unitRoundoff` and
    `Format.underflowBound` (`NumLean/Rounding/Internal/IEEE/Model/Basic.lean`) are the same constants for the
    model proofs.

### Which facts are allowed

A fact about a float type is allowed iff it holds for every IEEE-conforming evaluation, in any
order, with or without FMA. So the library states:

  - bounds against `toReal`;
  - exactness of `neg`, `abs`, `max`, `min`, the comparisons, `floor`, `ceil`, `round` and `0 + a`;
  - finiteness facts.

It never states an algebraic identity that would pin the evaluation (associativity,
`axpy a x y = a * x + y`, `rfl` spec lemmas). There are no exact `Lawful*` arithmetic instances at
float storage; exact algebra stays at `ℝ` and `ℂ` (`Array` storage). The exceptions are the laws that state
the order of evaluation itself, which an implementation chooses to keep: `npow_two` and `npow_three` of the scalar
rounding classes ([Small powers](#small-powers)), and the classes `LawfulTensorKernelOps` and
`LawfulComplexTensorKernelOps` (the maps and the sequential reductions, on every storage), and
`LawfulTensorScatterAddOps` (every destination adds its contributions in the order of the indices; the instances
at `Buffer Float32`, …, `Buffer Complex64`).

The laws of the data are literal fields of the `XOps` classes with default proofs `by intros; rfl`,
and are never hypotheses of a theorem:

  - `RCOps` (`NumLean/Scalar/RCOps.lean`): `‖z‖₂ = cabs z`,
    `re (make a b) = a`, `make (re z) (im z) = z`. `RCOps (R : outParam _) K [FieldOps R]` takes the
    arithmetic of `R` as an instance parameter.
  - `ROps` (`ROps R extends FieldOps R, RCOps R R`): `im x = 0`, `make x y = x`, `I = 0`.
    `ROps.re_eq : re x = x` is a theorem.
  - `ComplexPairOps R K`, a Prop mixin: `im (make a b) = b`. It is true for complex pairs and false
    on real scalars, where `im` is the constant `+0`.
  - `ComplexOf R C`, a fieldless Prop marker making `C` an output of `R` (`RCOps R C` determines
    `R` from `C`, not `C` from `R`). Binder pattern: `{C : Type} [ComplexOf R C] [RCOps R C]`.

`LawfulRCOps` and `LawfulROps` keep the `toReal` laws; `LawfulRoundingROps` has the single field
`isRoundingModel` (below) and `toReal_one`, and every exact `LawfulROps` is a `LawfulRoundingROps`
with `u = η = 0` by the generic instance `LawfulROps.toLawfulRoundingROps`.

### The three tiers

  - **Tier 1, the standard model** for `+ - * /`: relative error `u` for `+ -`, relative `u` plus
    absolute `η` for `* /`. Proved for `Float64` and `Float32`.
  - **Tier 2**: `sqrt`; the exact operations above (together with `floorInt`, `cellIndex` and
    `x - floor x`); correctly rounded literals (`OfScientific`) and `pi`. Also proved. The exact
    operations are the fields `toReal_neg`, `toReal_abs`, `toReal_max`, `toReal_min`,
    `toReal_floor`, `toReal_ceil`, `toReal_round`, `toReal_sub_floor`, `toReal_zero_add`,
    `floorInt_eq` and `cellIndex_eq` of `LawfulRoundingROps` (each says what `toReal` of the result
    is).
  - Tiers 1 and 2 are the class `LawfulRoundingROps` (`NumLean/Rounding/Scalar.lean`). Its
    field `isRoundingModel : Rounding.IsRoundingModel toReal ROps.IsFinite ...`
    (`NumLean/Mathlib/Rounding/Model.lean`) holds the standard-model laws, `toReal 0 = 0` and the
    exactness of `0 + a`; the old names (`add_error_le`, `isFinite_add`, `toReal_zero_add`, ...) are
    theorems derived from it. Complex scalars use `LawfulRoundingRCOps`
    (`NumLean/Rounding/Scalar.lean`); tensors use `LawfulRoundingTensorRingOps` and
    `LawfulRoundingComplexTensorRingOps` (`NumLean/Rounding/Interface.lean`,
    `NumLean/Rounding/ComplexInterface.lean`).
  - **Tier 3, the elementary functions** (`exp`, `log`, `sin`, `pow`, ...): `ElementaryFnAccuracy R`
    (`NumLean/Rounding/ElementaryFn.lean`), with one `ulpBudget` per function. It is an
    assumption and has no `Float64` or `Float32` instance, because core calls opaque libm. Theorems
    that use these functions take `[ElementaryFnAccuracy Float64]` as a hypothesis. `ℝ` is an
    instance with budget `0`.

### What is covered

**Classes and instances.**

  - `LawfulRoundingROps`: `ℝ`, `Float64`, `Float32` (`NumLean/Rounding/ScalarInstances.lean`). `Float64` and `Float32` are
    `LawfulRoundingROps.ofIEEEBinary` over the layer `IEEEBinary`
    (`NumLean/Rounding/Internal/IEEE/Binary.lean`), with their `IEEEBinary` instances in
    `Rounding/Internal/Float64.lean` and `Float32.lean`; their `ToReal` is the generic `IEEEBinary.instToReal`.
  - `LawfulRoundingRCOps`: `ℂ`, `Complex64`, `Complex32` (`Rounding/ScalarInstances.lean`,
    the proofs in `Rounding/Internal/Instances.lean`). Complex multiplication is
    given as bounds only (its real and imaginary parts are two roundings each, and the exact formula
    would fix an evaluation). The norm form is `LawfulRoundingRCOps.norm_mul_error_le`
    (`NumLean/Rounding/Internal/ComplexScalarBounds.lean`): `‖(z * w)~ - z̃ * w̃‖ ≤ cmulRelErr R
    ‖z̃‖ ‖w̃‖ + cmulAbsErr R`.
  - `ElementaryFnAccuracy ℝ` is the only tier-3 instance.
  - Kernels, `LawfulRoundingTensorRingOps` (componentwise; instances `Buffer Float64`,
    `Buffer Float32`, exact at `Array ℝ`) and `LawfulRoundingComplexTensorRingOps` (norm form;
    instances `Buffer Complex64`, `Buffer Complex32`, `Array ℂ`). The instances are in
    `NumLean/Rounding/Instances.lean`. At `Buffer Float64` and `Buffer Float32` the instance of `TensorRingOps`
    is the dispatch of the host between NumLean's loops and the compiled kernels (`Kernel/Host/Auto.lean`), and
    its rounding laws are `KernelLang.Host.Lemmas.lawfulRoundingTensorRingOpsAuto64`/`…32`: both branches are
    within the bounds (the kernels with `fma`, `Kernel/Ring/RoundingLemmas.lean`). The others are the generic
    proofs of `Rounding/Internal/Host.lean` and `Rounding/Internal/ComplexHost.lean`.
  - The real kernel fields (`NumLean/Rounding/Interface.lean`), `N` the number of
    summed terms, with the leading bound of each (the class docstrings have the full statements):
      - `tensorSum`: `γ(N-1) Σ |xᵢ|`;
      - `tensorDot`: `γ N Σ |xᵢ yᵢ| + loopUnderflow u η N` (at identity layouts over `Fin N`,
        `tensorDot_id_error_le` and the exact `tensorDot_id_eq_sum`);
      - `tensorScal` and `tensorMul`: `u |·| + η` per entry;
      - `tensorAxpy` (and `tensorAxpySelf`): `γ 2 (|a xᵢ| + |yᵢ|) + (1 + u) η`;
      - `tensorGer`: `γ 3 (|α xᵢ yⱼ| + |Aᵢⱼ|) + …η`;
      - `tensorGemv` and `tensorGemm`: `γ(N+2) (|α| Σⱼ |Aᵢⱼ xⱼ| + |β yᵢ|) +
        gemvUnderflow u η N |α|`. They take the conjugation flags and `beta : Option`, with
        `β := (beta.map toReal).getD 0`; the gemm is stated at the entry `b i j` of the batch, and
        the exact value has no `star` (the flags change nothing at a real scalar; the complex
        fields write `starIf` on the operands, with the same norms);
      - `tensorGemvNew` and `tensorGemmNew`: the same bound with `β = 0` and no destination
        (fields `tensorGemvNew_error_le`/`tensorGemmNew_error_le`, read at `toFin`, the
        row-major position of the entry), present in both `LawfulRoundingTensorRingOps` and
        `LawfulRoundingComplexTensorRingOps`.
    Each field names its constants with `let` and reads the entries with `Tensor.atLayout`. All of
    them are proved once for the generic instance on every storage, by `ArrayType.lawfulRoundingTensorRingOps`
    and `ArrayType.lawfulRoundingComplexTensorRingOps`, and for the kernels of the kernel language by
    `KernelLang.Lemmas.lawfulRoundingTensorRingOps` (`Kernel/Ring/`).
  - The complex bounds are in norm form with `√2 γ` constants (a complex product errs by at most
    `μ ‖·‖ ‖·‖ + κ` with `μ = cmulRelErr R`, `κ = cmulAbsErr R`; a dot product adds
    `cdotAbsErr R N`). The exact constants are in the
    docstrings of `NumLean/Rounding/ComplexInterface.lean`.

**The norm.** `Tensor.rnormSq_error_le` and `Tensor.rnormSq_error_le_complex`
(`NumLean/Rounding/Tensor.lean`) bound the squared norm `‖x‖₂² = re (x·x)` against the exact
squared Euclidean norm of the entries; it is the dot-product law at `x · x`: with `N = nI * nX` and
`γ = gamma u N`, `|toReal ‖x‖₂² - ‖toRn x‖²| ≤ γ ‖toRn x‖² + Rounding.loopUnderflow u η N`.
`Tensor.rnorm_error_le` and `Tensor.rnorm_error_le_complex` bound `‖x‖₂ = √‖x‖₂²` from it:
`|toReal ‖x‖₂ - ‖toRn x‖| ≤ ((1 + u)(1 + 2γ) - 1) ‖toRn x‖ + (1 + u) √D + η`,
`D = 2 * Rounding.loopUnderflow u η N`; the complex forms are against `‖toCn x‖`. Both end in
`LawfulRoundingROps.toReal_sqrt_sub_sqrt_le`. Here `‖x‖₂` is the computed norm `RNorm.rnorm x` and
`‖toRn x‖` Mathlib's norm of the exact entries.

**Derived results.**

  - Matrix forms against Mathlib's `*ᵥ`, `*` and `dotProduct`, on `toRealVec`/`toRealMatrix`
    (`NumLean/Rounding/Tensor.lean`, the norm and backward forms in `NumLean/Rounding/TensorLemmas.lean`):
    `Tensor.matVecMul_error_le` (entrywise
    `γ(N+2) (|A| |x|)ᵢ + …η`), `Tensor.matVecMul_sup_error_le`,
    `Tensor.matVecMul_euclidean_error_le`, `Tensor.matMul_error_le`, `Tensor.matMul_sup_error_le`,
    `Tensor.matMul_frobenius_error_le`, `Tensor.dot_error_le`; the hypotheses are `ROps.IsFinite`
    and `Rounding.GammaValid`; and the backward forms `Tensor.dot_backward`
    (`fl(x·y) = (x + Δx)·y + e`, `|Δxᵢ| ≤ γ N |xᵢ|`) and `Tensor.matVecMul_backward`
    (`fl(A x) = (A + ΔA) x + e`).
  - `logSumExp` and `softmax` are example algorithms, not operations
    (`NumLean/Tensor/Operations.lean`, namespace `NumLean.Tensor`: `x.logSumExp`, `x.softmax`,
    with `x : R^[n + 1]`). They are max-shifted, with `Tensor.maxEntry` (same file), and written on `Tensor.map`, `mapSum` and `mapMax`
    (they need `[TensorKernelOps Rs R]`, the bounds also `[LawfulTensorKernelOps Rs R]`; see
    [Element-wise code](#element-wise-code-tensormap)). The naive versions `logSumExpNaive` and `softmaxNaive`
    (`x : R^[n]`) are there too. The bounds `logSumExp_error_le`, `softmax_error_le`,
    `logSumExp_error_le_of_huge_spread`, `softmax_error_le_of_huge_spread`,
    `logSumExpNaive_error_le` and `softmaxNaive_error_le` (`NumLean/Rounding/Algorithms.lean`, the
    error constants and intermediate lemmas in `AlgorithmsLemmas.lean`) take `[ElementaryFnAccuracy R]`.
    They compare with the real reference functions `Real.logSumExp (toRealVec x)` and
    `Real.softmax (toRealVec x) i` (`NumLean/Mathlib/Analysis/SpecialFunctions/ExpLog.lean`, which
    has `Real.logSumExp_sub_const`, `Real.softmax_sub_const` and the other lemmas about them).
    At an exact `R` (`[LawfulROps R]`, `[LawfulTensorKernelOps Rs R]`, no accuracy assumption) the values
    are the reference ones: `logSumExp_eq : toReal x.logSumExp = Real.logSumExp (toRealVec x)` and
    `softmax_eq : toReal x.softmax[i] = Real.softmax (toRealVec x) i`, from
    `toReal_sumExpSub : toReal (x.sumExpSub m) = ∑ i, Real.exp (toRealVec x i - toReal m)`; the shift
    `m = x.maxEntry` cancels, so no property of `maxEntry` is used.
  - 1-D linear interpolation is `Tensor.linearInterp` (`NumLean/Tensor/Operations.lean`,
    `f : R^[n + 1]`): the clamped `ROps.cellIndex`, the exact fractional part `s - floor s`, and
    `linearInterp_error_le` (`γ 3 (M + L) + (1 + u) η`) and `linearInterp_error_le_of_perturb`
    (the same against the interpolant at a nearby real, plus `L |s - σ|`, the cell flip). The
    reference is `Real.linearInterp (toRealVec f)`.

**The toolkit.** `NumLean/Mathlib/Rounding/` is pure `ℝ` and contains the rounding:
`IsRoundingModel`, `gamma`, `SumTree` (the exact sum of the leaves is `t.eval` at `ℝ`, equal to
the list sum over `leaves` by `eval_eq_sum_leaves`; the orders `sequential` and `pairwise`, with
`leaves_sequential`, `all_sequential` and `eval_pairwise`), the approximation lemmas, `Loop`
(`dotLoop`, `loopUnderflow`, the list loop lemmas and their `Fin.foldl` forms
`finFoldl_zero_add_error_le_of_approx` and `isFinite_of_isFinite_finFoldl_add`, `∑ i` sums) and
`Kernels` (`dotLoop_error_le`, `gemvUnderflow`), and the binary grid: `BinaryFormat`
(`IsBinaryFloat`, `IsNearestFloat`, the lattice lemmas `abs_sub_le_of_lattice` and
`eq_zero_or_two_zpow_le_abs_of_lattice`), `ErrorFreeGrid` (error-free transformations, magic-number
rounding) and `DoubleWord` (double-word addition), see [the exactness
toolkit](#exactness-toolkit-error-free-transformations-and-double-double). The bridge
`LawfulRoundingROps.isRoundingModel` lets a user's algorithm apply it. The analysis that needs no
rounding is in `NumLean/Mathlib/Analysis/`: `Normed/AbsBounds.lean` (`EuclideanSpace`, `Matrix` and
`Complex` norm bounds from entrywise bounds), `SpecialFunctions/{Sqrt,ExpLog}.lean` (`ExpLog` has
`Real.exp_sub_one_le_mul_exp`, `Real.logSumExp` and `Real.softmax`), `Backward.lean` and
`LinearInterp.lean` (`Real.linearInterp`, with `Fin.clamp` cells,
`abs_linearInterp_sub_le_of_mem_cell` for one cell and `linearInterp_lipschitzOnWith`). The total
reference functions that Mathlib lacks (`realAtan2`, `realCbrt`, `realRound`, `complexSqrt`;
`realAtan2_eq_arg` says `realAtan2 y x = Complex.arg ⟨x, y⟩`) are in
`Analysis/SpecialFunctions/Reference.lean`, with lemma names in the Mathlib style
(`realAtan2_of_pos`, `realCbrt_pow_three`, `complexSqrt_mul_self`, …), and `scientificValue` is in
`NumLean/Mathlib/Data/Real/Scientific.lean`. The `Float.Model` proofs (correct rounding of the
operations, floor, `OfScientific`, `sqrt`) are in `NumLean/Rounding/Internal/IEEE/`, generic in the
format; `IEEE/Model/Basic.lean` has `UnpackedFloat.IsFinite`, the `Sign` and `Format` lemmas and the
constants `Format.unitRoundoff`/`Format.underflowBound`. `IEEE/Exact.lean` has the exactness lemmas
on the layer (`scaleB`: exact scaling by `2^k`, with the constant `twoPow F k` of `TwoPow.lean`, and
`sterbenz`); `IEEE/OfBits.lean` has `toReal (ofBits b)` as the rational read off the sign, exponent
and mantissa fields (`Float64.toReal_ofBits`: `toReal (Float.ofBits b) = bitsValue64 b`);
`NumLean/Rounding/ErrorFree.lean` has the error-free transformations `fastTwoSum`, `twoSum`,
`twoProd` and the magic-number rounding `roundToIntMagic` with their exactness theorems (proved over
`ℝ` in `Mathlib/Rounding/ErrorFreeGrid.lean`), its other lemmas are in `ErrorFreeLemmas.lean`;
`IEEE/Model/Fma.lean` has the specification `fma_spec` of core's
model function `UnpackedFloat.fma`; `IEEE/Binary.lean` is the layer `IEEEBinary` and
the laws of `Float64` and `Float32` proved from it once; `IEEE/Model/Floor.lean` has the model functions
`floorToIntegral`/`ceilToIntegral`/ `roundToIntegral` (and `floorInt`/`ceilInt`/`roundInt`) with
their exactness; `IEEE/Model/Pack.lean` has `toNat_one_append` and imports Batteries'
`pack_unpack_of_valid` (the generic core of `Float.ofBits_toBits`); `Scalar/Internal/FloatModel.lean` has
`UnpackedFloat.ofRat`, the correctly rounded conversion of a rational.

**Examples at `Float64`**, one constants-filled test per kernel with `u = 2⁻⁵³` and
`η = 2⁻¹⁰⁷⁵`, the others through the named constants: `Tests/Rounding/Instances.lean`,
`Tests/Rounding/TensorRounding.lean`, `Tests/Rounding/MatrixRounding.lean`, `Tests/Tensor/LogSumExp.lean`,
`Tests/Tensor/LinearInterp.lean`.

### Small powers

`x ^ 2 = x * x` and `x ^ 3 = x * x * x`, as computed values, are the fields `npow_two` and `npow_three` of
`LawfulRoundingROps` and of `LawfulRoundingRCOps`. They state the order of evaluation that the implementation of
`npow` chooses, and hold at `Float64`, `Float32`, `Complex64`, `Complex32`, `ℝ` and `ℂ`. `AdaptiveFloat F` has no
`ROps`, so no rounding class: there they are the theorems `AdaptiveFloat.Lemmas.npow_two` and `npow_three`. A generic
statement writes `x ^ 2`; its proof rewrites with `LawfulRoundingROps.npow_two`, or uses the bounds of
`NumLean/Rounding/ScalarLemmas.lean`:

  - `LawfulRoundingROps.npow_two_error_le`: `|fl(x ^ 2) - x ^ 2| ≤ u x ^ 2 + η`;
  - `LawfulRoundingROps.npow_three_error_le`: `|fl(x ^ 3) - x ^ 3| ≤ γ 2 |x| ^ 3 + ((1 + u) |x| + 1) η`;
  - `LawfulRoundingRCOps.re_npow_two_error_le`, `im_npow_two_error_le`: the parts of `z ^ 2` against `a ^ 2 - b ^ 2`
    and `2 a b`, with `γ 2` and `2 (1 + u) η`.

**Not covered.**

  - Complex division.
  - Powers other than those of [Small powers](#small-powers), which has the laws of `x ^ 2` and `x ^ 3` at real and
    complex scalars and the bounds of the real `x ^ 2`, `x ^ 3` and the complex `z ^ 2`:
      - the complex cube `z ^ 3` has the law `npow_three` but no stated bound;
      - `x ^ n` for `n ≥ 4` has no law at a generic scalar and no bound (libm's `pow` at the floats, repeated squaring,
        `npowBinRec`, at the complex scalars);
      - an integer exponent `x ^ (k : Int)` has no law at a generic scalar and no bound for any `k`, also not `k = 2`;
      - `x ^ 0` and `x ^ 1` have no law at a generic scalar (at the floats `Float64.Lemmas.pow_zero`, `pow_one`).
  - Division and square root have no nearest-float statements in the toolkit, and there is no
    double-double division.
  - FMA contraction by the C compiler: the bounds of the summation folds hold with or without it, but the
    fused kernels are proved for the `fma`s they write, so the C must not contract anything else
    (`-ffp-contract=off`, below). A *written* `ROps.fma` is modelled, see [Fused multiply-add](#fused-multiply-add).
  - Compensated (Kahan) summation.
  - libm accuracy: tier 3 is assumed, not proved.
  - `ROps.floorInt` is model code, about 2 µs per element, so it stays off hot paths;
    `ROps.cellIndex` is the fast clamped index; its body is written once, as
    `IEEEBinary.cellIndex` (`Scalar/Internal/FloatModel.lean`), and `LawfulRoundingROps.cellIndex_eq_clamp_floor`
    (`Rounding/ScalarLemmas.lean`) says it is `Fin.clamp ⌊toReal x⌋₊ n` on finite `x`.

### Trust

  - The proofs are about Lean core's logical model of the floats, `Float.Model` (and
    `Float32.Model`).
  - The compiled code calls the C operators. Lean already trusts them to agree with that model; this
    library adds no assumption there.
  - The tier-3 functions are assumptions, as above.
  - The other trusted code at the floats is the `implemented_by` C `floor`/`ceil`/`round`, core's extern
    `fma`/`fmaf`, and the compiled kernels of the host (the C that `@[kernel_extern]` generates computes the
    semantics of its kernel: `Host.Compiled.trustedCall`). The list is `docs/TRUSTED.md`.
  - There are no axioms beyond the standard three: `Tests/Audit.lean` checks it at build time.

### Fused multiply-add

`ROps.fma a b c` (a field of `ROps`, `NumLean/Scalar/ROps.lean`) is `a * b + c` rounded once on floats
(core's `Float.fma`, `Float32.fma`) and the exact `a * b + c` on exact models (`LawfulROps.toReal_fma`). Its
rounding laws are fields of `LawfulRoundingROps` (`NumLean/Rounding/Scalar.lean`): `isFinite_fma` (a finite
result has finite operands) and `fma_error_le` (`|fma a b c - (a * b + c)| ≤ u |a * b + c| + η`, the standard
model with the underflow term of `*`). The layer `IEEEBinary` ties it to the model (`unpack_fma`); the grid facts
are in `NumLean.IEEEBinary` (`NumLean/Rounding/Internal/IEEE/Fma.lean`): `isNearestFloat_fma` (a nearest float of
the exact value, which the error-free transformations are proved from) and `toReal_fma_of_isBinaryFloat` (exact
when the exact value is on the grid and within `maxFinite F`).

The folds in which every term is one `fma` are `Rounding.fmaSum` and `Rounding.fmaLoop`
(`NumLean/Rounding/Fused.lean`), with their bounds in `Rounding/FusedLemmas.lean`; they are the specifications of
the fused kernels of the kernel language (`Update.fmaSum`, `Gemm.entry`), whose bounds the compiled `axpy`, `ger`,
`gemv` and `gemm` of the host and of a device satisfy (`Kernel/Ring/RoundingLemmas.lean`).

At `Float64`/`Float32`, `ROps.fma` compiles to C `fma`/`fmaf`: an inline `vfmadd` with `-mfma`, otherwise a
call to libm (`Tests/Scalar/Fma.lean` pins it against the model).

### Exactness toolkit: error-free transformations and double-double

**Where things live.**

  - The pure-`ℝ` grid, namespace `NumLean.Rounding`, in `NumLean/Mathlib/Rounding/`:
    `BinaryFormat.lean` (`IsBinaryFloat`, `IsNearestFloat`, `isNearestFloat_of_lattice`),
    `ErrorFreeGrid.lean` (the error-free facts about sums and products on the grid,
    `IsNearestFloat.magic_round`), `DoubleWord.lean` (the analysis of double-word addition).
  - The bridge to the layer, `NumLean/Rounding/Internal/IEEE/Binary.lean`, namespace
    `NumLean.IEEEBinary`: `isBinaryFloat_toReal` (every value is on the grid); `isNearestFloat_add`,
    `isNearestFloat_sub`, `isNearestFloat_mul`, `isNearestFloat_fma` (a finite result is a nearest
    float of the exact one); `toReal_add_of_isBinaryFloat`, `toReal_sub_of_isBinaryFloat`,
    `toReal_mul_of_isBinaryFloat`, `toReal_fma_of_isBinaryFloat` (an exact result on the grid is
    returned exactly); `twoPow`, `toReal_twoPow`.
  - `IEEE/Exact.lean`: `scaleB` and `toReal_scaleB` (exact scaling by `2^k`), `sterbenz`, and
    `isFinite_add_of_abs_le`, `isFinite_sub_of_abs_le`, `isFinite_mul_of_abs_le` (no overflow when
    the exact value is at most `maxFinite F`).
  - `NumLean/Rounding/ErrorFree.lean`: `fastTwoSum`, `twoSum`, `twoProd` with `fastTwoSum_spec`,
    `twoSum_spec`, `twoProd_spec`, `toReal_fma_of_isBinaryFloat`; `roundToIntMagic` with
    `roundToIntMagic_spec`, which rounds ties to even, unlike `ROps.round`.
    `ErrorFreeLemmas.lean` next to it: `fastTwoSum_spec_of_exponent_le` and the grid facts.
  - `IEEE/OfBits.lean`: `IEEEBinary.toReal_ofBits`, `bitsValue64`, and `Float64.toReal_ofBits`
    (`toReal (Float.ofBits b) = bitsValue64 b`), the exact value of a constant given by its bits.
  - FMA: [above](#fused-multiply-add).
  - Exact scalars `ℚ` and `AdaptiveFloat F` (expansions built from `twoSum`/`twoProd`, with the exact
    `det`): [Exact scalars](#exact-scalars).
  - `DoubleDouble F` (`NumLean/Scalar/DoubleDouble.lean`, namespace `NumLean.DoubleDouble`): a
    pair `hi`, `lo`, with `ofFloat`, `IsNormalized`, `normalize`, `add`, `mulF` (by a float), `mul`,
    and `add_spec`, `mulF_spec`, `mul_spec`. Relative errors `5u²/(1-4u)`, `2u²/(1-u)²`,
    `6u²/(1-4u)` for `u = unitRoundoff F`. It has no `ROps` or notation instances and
    no `div`. Its constants are those of the literature up to the gap to Joldes–Muller–Popescu 2017.

**Hypotheses.** They are on exact values `toReal x` and on finiteness, never on unpacked records: no
overflow is `|exact| ≤ maxFinite F`; an underflow hypothesis appears only where the classical
proof needs one; format conditions such as `3 ≤ precision F` are explicit. Statements name their
results with `let`. The full list is in the layer docstring of
`NumLean/Rounding/Internal/IEEE/Grid.lean` ("Hypotheses of the exactness lemmas").

**How a kernel uses them.**

  - It is generic in `[ROps F] [IEEEBinary F]`, like the exactness lemmas.
  - The package that compiles the kernel needs `-mfma -ffp-contract=off` (see [Using NumLean from
    another Lake project](#using-numlean-from-another-lake-project--mfma--ffp-contractoff)).
  - Every function that returns a pair or a structure is `@[inline]`; otherwise a call at `Float64`
    is not specialised and is about 7 times slower.
  - Its correctness is the composition of the `_spec` theorems; the proof is a few lines.
  - At `Float64`, format side conditions such as `3 ≤ precision Float64` close by
    `decide +kernel`, `u` by `Float64.unitRoundoff_eq_two_zpow`, and constants given by their bits
    by `Float64.toReal_ofBits`.

**Worked example.** The first step of `exp x`: `x - k·L` with `L` the float nearest `ln 2` and `k`
an integer-valued float. The product `k L` is not a float, so `x - k * L` loses its low bits; with
`twoProd` the pair `(r, ρ)` is `x - k L` exactly. The definition and the theorem, from
`Tests/Rounding/CodyWaite.lean`:

```lean
/-- Cody–Waite reduction, high part. `L` is the float nearest `ln 2` and `k` an integer-valued
float near `x / ln 2` (in practice `roundToIntMagic (x * invLn2)`). The pair is the reduced
argument `x - k·L` exactly, as an unevaluated sum. The low part of `ln 2`, `k·L_lo`, is subtracted
afterwards, with an error, e.g. by an `fma`. -/
@[inline] def reduce (x k L : F) : F × F :=
  let pe := IEEEBinary.twoProd k L
  (x - pe.1, -pe.2)

/-- **`reduce` is exact.** For finite `x`, `k`, `L` with no overflow and no underflow of the product
`k L` and `x` close to it (`|x - k L| ≤ |k L| / 3`, which is the case when `|k| ≥ 2`, `k` is the
nearest integer to `x / L` and `L` is `ln 2` up to rounding), the pair `(r, ρ) = reduce x k L` is
finite and `r + ρ = x - k L` exactly. -/
theorem reduce_spec {x k L : F} (hx : ROps.IsFinite x) (hk : ROps.IsFinite k)
    (hL : ROps.IsFinite L) (hover : |toReal k * toReal L| ≤ maxFinite F)
    (hunder : toReal k * toReal L = 0 ∨ exactProductBound F ≤ |toReal k * toReal L|)
    (hclose : |toReal x - toReal k * toReal L| ≤ |toReal k * toReal L| / 3) :
    let r := (reduce x k L).1
    let ρ := (reduce x k L).2
    ROps.IsFinite r ∧ ROps.IsFinite ρ ∧
      toReal r + toReal ρ = toReal x - toReal k * toReal L := by
  ...
```

`Tests/Rounding/CodyWaite.lean` is the compiled and checked version: it proves `reduce_spec` from
`twoProd_spec` and `sterbenz` (or the grid lemma `IsBinaryFloat.sub_of_sterbenz` for a negative
product), instantiates it at `Float64` with `ln2Hi = Float.ofBits 0x3FE62E42FEFA39EF` and
`k = roundToIntMagic (x * invLn2)`, and `#guard`s in exact `ℚ`, on about 11000 rows, the
hypotheses (for `|k| ≥ 2`) and the identity `r + ρ = x - k L`, and that the naive `x - k * ln2Hi`
is inexact. A real `exp` then subtracts `k·L_lo` (the low part of `ln 2`) from `r` with an `fma`,
and evaluates the table and the polynomial.

### Order independence and `-ffp-contract=off`

Every summation bound holds for any summation tree: a tree with `n` leaves has depth at most `n - 1`, and the
bound is `γ` of the depth. So the bounds cover NumLean's loops and the compiled kernels, which sum in the order of
their chunks or lanes, alike. The compiled kernels also fuse explicitly: the C of a kernel contains the `fma`s that
its kernel writes, and the bounds of the fused folds cover them (above). Nothing else may be fused, so all C,
the code that Lean generates and the kernels that `@[kernel_extern]` generates inside it, is compiled with
`-ffp-contract=off` (package-level `moreLeancArgs` in `lakefile.lean`); downstream packages must set the same
flags (`docs/README.md`, "Using NumLean from another Lake project"). There is no hand-written C.

### How to use a bound

Each bound assumes that the computed result is finite (`ROps.IsFinite r`). Test it at run time
(`ROps.IsFinite` is decided by `isFinite`, compiled to C `isfinite`) and pass the proof along.
`safeAdd` is compiled in `Tests/Rounding/Instances.lean`, with the `#guard`s that check it:

```lean
def safeAdd (a b : Float64) :
    Option {r : Float64 // |toReal r - (toReal a + toReal b)| ≤
      unitRoundoff Float64 * |toReal a + toReal b|} :=
  if h : ROps.IsFinite (a + b) then
    some ⟨a + b, LawfulRoundingROps.add_error_le h⟩
  else none
```

Side conditions such as `(n + 2) u < 1` are closed by `norm_num` after rewriting `u` with
`Float64.unitRoundoff_eq_two_zpow` (or the `Float32` version).

### What the bounds mean

  - **Consistency in precision.** The constants depend only on the data and `n`. As `u, η → 0`
    the computed result converges to the exact `ℝ` result, and the `ℝ` and `Array ℝ` instances
    (`u = η = 0`) are that limit.
  - **Worst case.** For sums `γ (n - 1) ≈ n u`, while typical (random-like) rounding errors grow
    like `√n u`, so the bounds are about `√n` pessimistic.
  - **Nothing is claimed when the result is not finite.**
