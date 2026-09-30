# NumLean gaps for a verified fast multipole method

## Status

Active plan. The driver is a verified 2D fast multipole method (FMM) in
`~/Documents/FastMultipoleMethod`: its layer-2 theory (specification over `ℝ`/`ℂ`
with proved error bounds) is done, and its implementation will be written on
top of NumLean, generic over the scalar types `(R C)` through `RCOps R C`, and
proved equal to the specification when instantiated at `ℝ`/`ℂ`.

This plan lists only what NumLean itself is missing for that implementation.
Interval arithmetic and Float error analysis are out of scope.

## How the FMM will use NumLean

- Scalars: `RCOps R C` for the complex scalar (`make`, `re`, `im`, `I`, `star`,
  field operations) with instances at `Float`/`Complex64` (runtime) and
  `ℝ`/`ℂ` (specification).
- Coefficients of expansions are short complex vectors. The translation
  operators (M2M, M2L, L2L) are applied to all boxes of a level at once as
  matrix products, so complex GEMM on strided views is the hot path.
- Particles are sorted into boxes, stored as ragged per-box lists, gathered
  into leaves and scattered back (accumulated) into per-target results.
- Box indices of points come from `floor` of scaled real coordinates.

## Conventions

- Follow the existing design: operation classes (`FieldOps`, `RCOps`,
  `TensorRingOps`, …) carry no laws; separate `Lawful*` classes state the laws
  for lawful instances (`ℝ`, `ℂ`, and generic `Vector K` specifications).
- Runtime paths must be computable and fast: packed storage, no boxing per
  element, no conversions to `Array` of the whole payload. See
  `ai/skills/lean-performance`.
- No `sorry`, `admit`, `axiom` or `native_decide` in new code. The existing
  `sorry`s in `NumLean/Data/Tensor/Algebra/Lawful.lean` are known and not part of
  this plan.
- New features come with tests under `Tests/` (run by `lake build Tests`).

## Phase 1: Computable complex scalars and rounding

1. `RCOps Float Complex64` in `NumLean/Data/Scalars/Complex64/Algebra.lean` is
   marked `noncomputable`, while the analogous `RCOps Float32 Complex32` is
   computable. Find the cause (an unnecessary annotation, or instance search
   picking a noncomputable parent such as an instance derived from Mathlib's
   `RCLike`) and make the instance computable. If the cause is instance
   priorities, fix them so that no runtime instance depends on a noncomputable
   generic one.
2. Add rounding to the real scalar interface: `floor` and `round` (to `Int`),
   and `ceil` if natural, as operations of `ROps` (or a small class that `ROps`
   extends), with implementations for `Float`, `Float32` and `ℝ` (`Int.floor`,
   `round`), and laws in the lawful real interface that pin the `ℝ` model down
   (`floor x ≤ x < floor x + 1` through the real equivalence).
   Runtime `Float` and `Float32` use Lean native rounding; its negative-half
   tie behavior differs from Mathlib `round`, which is required only of lawful `ℝ`.
3. Tests that the runtime instances evaluate (`#eval`) and agree with the
   expected values on a few inputs, including negative numbers and halves.

Exit criterion: `RCOps Float Complex64` and the rounding operations on `Float`
evaluate at runtime; the `ℝ` instances satisfy the rounding laws; everything
builds with `lake build` and `lake build Tests`.

## Phase 2: Complex tensor algebra

1. `TensorRingOps Complex64Vector Complex64`: sum, AXPY, scaling, dot, GEMV,
   GER and GEMM on interleaved complex storage, honouring the `Layout` maps of
   the interface (strided and shifted views as operands). Native kernels where
   the Float64 instance has them, following its structure.
2. Laws: `LawfulTensorRingOps`-style statements relating the operations to the
   `Vector ℂ` specification where the Float64 instance has analogous
   statements (structural laws exact; arithmetic laws only where they are true
   for the lawful model).
3. Tests: small complex GEMM/GEMV/AXPY cases against hand-computed results,
   including a strided view operand and a transposed operand.

Exit criterion: complex GEMM/GEMV/AXPY/dot run on `Complex64` tensors through
the generic tensor API without converting to `Array`, with tests; everything
builds.

## Phase 3: Runtime-shaped arrays and ragged data

1. `NDArray X`: a tensor whose shape is runtime data, stored as
   `rank : Rank` paired with `shape : Shape rank` (an `HTuple`), with the same
   packed storage as `Tensor`, so that conversions are metadata-only.
2. Conversions: `Tensor.toNDArray` (total), `NDArray.toTensor?` at a given
   index type (checked), and `NDArray.withTensor`, which compares the runtime
   rank and shape with a caller-chosen one and continues with a
   `Tensor X (indexTypeOfShape shape)`. Laws: round trips, and that
   `withTensor` passes the same data.
3. A ragged (CSR) structure: values plus offsets with the invariant that the
   offsets are monotone and bounded by the number of values, and access to
   segment `i` as a view or slice with its bounds proof.
4. Specified behaviour for rank 0 and zero-size axes; tests.

Exit criterion: arrays whose sizes are only known at runtime can be created,
converted to and from `Tensor`, and passed to kernels written against
`Tensor`; ragged per-segment access has bounds proofs; tests; everything builds.

## Phase 4: Sorting, bucketing and scatter-add

1. Sort or bucket indices by an integer key (for example a box or Morton
   index), returning the permutation and its inverse, proved to be mutually
   inverse and to produce keys in order (stable). Suitable for building CSR
   segments of Phase 3 from particle keys.
2. Accumulation through a non-injective destination layout (scatter-add,
   segmented sum). The existing operations require injective destinations;
   add the accumulating variant with its specification (each destination gets
   the sum of the values mapped to it) and state the summation order used for
   Float.
3. Gather through a source layout if the existing layout API does not already
   cover it conveniently.
4. Tests, including repeated keys, empty buckets and an empty input.

Exit criterion: particles given by keys can be bucketed into CSR segments
with a proved permutation, and per-particle values can be gathered and
scatter-added with a stated specification; tests; everything builds.
