# NumLean gaps for a verified fast multipole method

Workflow-archived: 2026-11-16, finished (all phases done under the older workflow).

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

## Phase 1: Computable complex scalars and rounding [done]

1. [done] `RCOps Float Complex64` in
   `NumLean/Data/Scalars/Complex64/Algebra.lean` is computable: the direct
   instance uses no unnecessary `noncomputable` annotation and is selected for
   the runtime path.
2. [done] `ROps` provides `floor`, `ceil`, and `round : R → Int`. `Float` and
   `Float32` use native operations; the lawful `ℝ` instance (the priority-50
   `RCLike`-derived instance) uses `Int.floor`, `Int.ceil`, and Mathlib
   `round`. `LawfulROps` fixes all three operations to that `ℝ` model and
   exposes `floor_toReal_le` and `toReal_lt_floor_add_one`. Duplicate
   noncomputable `ℝ` scalar instances were removed.
3. [done] `Tests/ScalarRoundingEval.lean` guards `#eval` output for `Float`,
   `Float32`, and `Complex64`, including positive and negative values and
   halves; its boolean checks run from the `tests` executable, and `example`s
   check the `ℝ` laws.

At exact negative halves, native `Float`/`Float32` `round` differs from
Mathlib's `round` (for example, `-2.5` gives `-3` rather than `-2`). This is
intentional: Float error analysis is out of scope and FMM box indices use the
matching `floor` operation.

Exit criterion: `RCOps Float Complex64` and the rounding operations on `Float`
evaluate at runtime; the `ℝ` instances satisfy the rounding laws; everything
builds with `lake build` and `lake build Tests`.

## Phase 2: Complex tensor algebra [done]

1. [done] `Complex64Vector` uses one interleaved `FloatArray`, with
   `data.size = 2 * n`; its direct `VectorType` operations and exact
   `toVector`/`ofVector` structural laws cover get, set, swap, push, pop,
   append, and replicate. `FloatArray.replicate2` and its proof-facing storage
   lemmas provide the paired representation.
2. [done] `TensorRingOps Complex64Vector Complex64` implements sum, AXPY,
   self-AXPY, scaling, dot, pointwise multiply, GEMV, GER, and GEMM through
   paired-`FloatArray` native kernels. Layout offsets and strides are logical
   complex indices and are translated to slots `2*i`/`2*i+1` only at leaf
   accesses, so shifted, strided, and transposed views remain packed. Complex
   products are first rounded into component locals, matching `Complex64`'s
   specified Float64 rounding structure.
3. [done] The existing `LawfulTensorRingOps (Vector ℂ) ℂ` instance remains the
   exact specification model. `Complex64Vector` has structural and
   packed-storage refinement laws only: there is deliberately no
   `LawfulTensorRingOps Complex64Vector Complex64` instance or exact arithmetic
   refinement to `ℂ`, because Float64 rounding makes those claims false. Tests
   cover hand-computed dot, AXPY, GEMV, and GEMM results, including a shifted,
   strided destination and a transposed GEMM operand.

The C implementations of paired replication, pop, and append count FloatArray
elements rather than bytes. The generic tensor API therefore evaluates these
operations without whole-payload conversion to `Array`.

Exit criterion: complex GEMM/GEMV/AXPY/dot run on `Complex64` tensors through
the generic tensor API without converting to `Array`, with tests; everything
builds.

## Phase 3: Runtime-shaped arrays and ragged data [done]

1. [done] Rank zero has a true `HTuple` profile and uses `Unit` as its
   canonical `TensorIndexType`; its scalar tensor get/set, flattening, ranges,
   folds, refinement/coarsening, and ordering-exclusion laws are covered by
   the core API and tests.
2. [done] `Tensor.NDArray X` stores `rank : Rank`, `shape : Shape rank`, and
   the same packed `data` representation as `Tensor`. `mk?` checks the packed
   length; total `Tensor.toNDArray`, checked `NDArray.toTensor?`, and
   `NDArray.withTensor` interoperate with the recursively computed
   `indexTypeOfShape shape`, without whole-payload conversion. The round-trip,
   mismatch, successful-conversion, and `withTensor` laws establish that a
   successful continuation receives a tensor whose `toNDArray` is the original
   array.
3. [done] `Tensor.Ragged` is packed CSR data: a `Tensor X (Fin nValues)` and a
   native `USizeArray` of checked nonempty, zero-based, monotone, bounded
   offsets. `mk?` validates offsets; a segment is a zero-copy contiguous
   `Tensor.View` with proved interval bounds and access/layout lemmas.
4. [done] Tests cover runtime shapes and kernel interoperation (including
   checked-conversion data preservation), rank-zero scalars, zero-size axes,
   and CSR nonempty, empty, final, invalid, and zero-segment cases.

`NDArray` establishes structural/packed-data equality, not a new algebraic
lawful instance. CSR offsets deliberately remain `USizeArray` for native
kernel compatibility rather than being converted to boxed `Array Nat`.

Exit criterion: arrays whose sizes are only known at runtime can be created,
converted to and from `Tensor`, and passed to kernels written against
`Tensor`; ragged per-segment access has bounds proofs; tests; everything builds.

## Phase 4: Sorting, bucketing and scatter-add [done]

1. [done] Bounded stable counting bucketing (`Tensor.Bucketed`) accepts
   packed `USizeArray` keys and returns a packed stable permutation, its
   inverse, a `LookupMap` source map, and checked CSR offsets. Its certificate
   proves the tables mutually inverse, sortedness, stability, per-key spans,
   and offset correctness; out-of-range keys and malformed offset tables are
   rejected. Construction is a stack-safe O(n + nBuckets) counted checker,
   including million-key runtime inputs. `USizeArray.iota` and
   `LookupMap.identity` require proved byte-capacity bounds. `USizeArray.replicate`
   instead accepts unrestricted `Nat`; its native allocation checks
   representability and byte overflow, and panics on overflow.
2. [done] `Tensor.scatterAdd` permits non-injective destination layouts. Its
   independent specification is an ordered fold over source indices selected
   by each destination, fixing Float's rounding order; it agrees with the
   `Vector` model and, for commutative addition, with the initial value plus
   the finite sum of contributions. Packed Float64 and Complex64 kernels
   implement this operation, including rank-zero scalar layouts.
3. [done] `Tensor.gather` uses the generic packed `VectorType.copyGather`
   kernel and its representation law, so it works for Float64 and Complex64.
   `Tensor.Layout` remains affine: arbitrary bucket permutations are carried
   by `Tensor.LookupMap`, and `Bucketed.gather` uses its source map.
   `Bucketed.toRagged` exposes the certified CSR segments, with gathered
   access and segment/key correspondence laws.
4. [done] Tests cover repeated keys, empty buckets, malformed offsets, empty
   inputs, packed lookup/gather for Float64 and Complex64, rank-zero
   scatter-add, and the packed Float bucket-to-gather-to-CSR-to-scatter-add
   pipeline (including zero-stride destinations). The pipeline verifies
   gathered order and per-bucket sums `[6, 0, 9, 0]`.

`LookupMap` is the non-affine indirection boundary; layouts remain suitable
for affine tensor kernels. Runtime Float/Complex operations have packed-storage
refinement and executable coverage, while the lawful scatter specification is
provided by the `Vector` model rather than an exact Float arithmetic law.

Exit criterion: particles given by keys can be bucketed into CSR segments
with a proved permutation, and per-particle values can be gathered and
scatter-added with a stated specification; tests; everything builds.
