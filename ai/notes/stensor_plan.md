# Small static tensors `STensor` (2026-10-23)

Workflow-archived: 2026-11-03, PR #11 closed unmerged; replaced by `stensor_v2_plan.md`, merged. Reference only.

Owner decision of 2026-10-23 (Tomáš): an independent NumLean plan (no dependency on the cleanup
lane C2 → G1 → C3 → C4), its own PR. It generalizes and closes SciLeanFMM's gap A6
(`~/scilean/SciLeanFMM/NUMLEAN_GAPS.md`, row A6: `VecOf R dim V`, the local `Float3`); read that
row and `~/scilean/SciLeanFMM/PERFORMANCE.md` (rows on `Float3` and on scalar-state kernels) but
do not edit that repository.

This note is the brief for every step; read it fully before touching code, together with
`NumLean/Interfaces/README.md`, `NumLean/Interfaces/HasFlatRepr/Basic.lean`,
`NumLean/Data/Tensor/Shape.lean` and `NumLean/Data/HTuple/Basic.lean`. Never `lake update`, never
`lake clean`, never build Mathlib (it is cached).

## Why

Small dense tensors of a size known at compile time (3D points, gradients, 2×2/3×3 Jacobians,
element stiffness blocks) are everywhere in SciLeanFEM, SciLeanAMR, SciLeanFMM and particle code.
Today they are `R^[3]`/`R^[3,3]`: a `Tensor` over a heap buffer with a run-time size, offset
arithmetic and loops for three numbers. SciLeanFMM measured that a hand-written `Float3` stored
packed in a `Float` buffer and read as `.x .y .z` gives allocation-free loops, and that kernels
carrying their state as scalar arguments are 20 % to 2.7× faster than kernels returning a
structure. This plan makes that a library type for every shape and scalar, with operations
written once.

## Compiler facts (probed 2026-10-23 on v4.34.1, scratch files; re-check in Phase 1)

1. **No unboxed multi-field structures.** A `structure F2 where x y : Float` is always a heap
   constructor (`ctor_0.0.16`). `@[unbox]` does nothing (core docstring: "This attribute currently
   has no effect"); NumLean's `Complex64`/`Complex32` and FMM's `Float3` carry it to no effect. A
   single-field structure over `Float` *is* a `double`.
2. **Inlined code has no allocations.** Constructor/projection pairs are eliminated inside one
   function body: `let w := a * (u + v) + v; w.x * w.y` with `@[inline]` operations allocates
   nothing. Loops that load from a packed `FloatArray`, compute and store allocate nothing per
   iteration. A loop-carried structure (`let mut acc : Float2` in `for`, or a tail-recursive state
   argument) allocates every iteration; a loop combinator that passes the state as scalars
   (`go i x y`) does not.
3. **Shape dispatch at compile time** works when (a) the representation is a `@[reducible]` match
   with non-overlapping, complete patterns (`[n+3]`, never a catch-all, otherwise the fallback
   branch's type does not reduce), (b) the shape-dispatched operations are `@[inline]` matches
   (an `@[specialize]` instance taking only a `Nat` is not specialized: `add2` called the instance
   at run time and `lean_apply_2`'d a closure), (c) shape-generic code carries
   `@[specialize shape]` (by default the specializer ignores `Nat`/data arguments; with the
   explicit argument list, recursive generic code specializes too).
4. **Specialized copies keep the generic boxed signature** (`tobj`): at shape `[1]` the value is
   boxed at the boundary of a specialized function; `@[inline]` the small kernels.
5. **A local lambda used twice is lambda-lifted, not inlined**: the generic
   `matvec A v := ofFn fun i => sum fun j => A[i,j] * v[j]` at `[2,2]` has no dispatch and one
   allocation (the result) but calls lifted functions with literal indices (no allocations; left
   to the C compiler). `@[macro_inline]` on `ofFn`/`sum` did not change it.
6. **`(0 : Fin n)` costs a run-time `% n`** (also measured in FMM: `VecOf.comp` slower than
   `.x`); dispatch code writes `⟨0, by decide⟩`.

## Design rules (fixed)

1. **One representation family per scalar, chosen by the scalar.** A class names the family,
   `Rs : {r : Rank} → Shape r → Type` an `outParam` of the scalar (as `RealModelOps R Rs`), and
   `STensor R shape` is that family at `shape`. Instances: `Float`, `Float32` (structures with
   unboxed scalar fields), `ℝ` (the specification model; the planner picks its representation, e.g.
   `Fin (numel) → ℝ` or the existing `ℝ^[…]`, and records why). Not complex numbers in this plan.
2. **Only a few operations are dispatched per shape**: component read `x[i,j,…]`, construction
   from a function of the multi-index (`ofFn`), and a reduction over one dimension (`sum` over
   `Fin n`, unrolled for small `n`). Every other operation (`+ - •`, dot, norms through `ROps`,
   `matvec`, `matmul`, transpose, outer product, contractions, map/zipWith, small closed-form
   `det`/`inv` for 2×2 and 3×3) is written **once** on top of them, generic in the shape. No class
   per pair of shapes. A backend may override an operation by a class field whose default is the
   generic definition (for large shapes: BLAS).
3. **Ops classes carry the laws every instance satisfies** (`get_ofFn`, extensionality
   `ofFn_get`, `sum` against `Fin.sum` at the specification level); a `Lawful*` class only for
   laws floats violate. Float facts: order-independent only (no identity that pins an evaluation
   order); the generic definitions *are* the order, and their spec at `ℝ` is the Mathlib statement
   (`Matrix.mulVec`, `Matrix.det`, `inner`), proved once for the `ℝ` instance.
4. **Packed storage, zero copy.** Every representation has `HasFlatRepr (STensor R s) Ks (numel s)`
   for any `ArrayType Ks R` (as FMM's `Float3`), so `Tensor (STensor R s) I` is one packed buffer
   and `(R^[s])^[n] ↔ (STensor R s)^[n]` converts without a copy (same `.data`, check with
   `ptrAddrUnsafe` in a test).
5. **Multi-index access, never flat by hand**: `x[i, j]`, not `x[i * n + j]` (the flat offset is
   the dispatch code's business). Readable theorem statements; full types in APIs, no abbrevs for
   callback types.
6. **Hot-loop rule documented, not hidden**: values live in packed buffers and inlined kernels;
   loop state goes through the scalar-state combinators of Phase 3. Every main kernel has an IR
   regression test (no `lean_alloc_ctor`, `lean_box_float`, `lean_alloc_closure`, `lean_apply` in
   the specialized loop), in the style of `Tests/ScalarCompareCompiler.lean`.
7. **No external float dependencies**; Mathlib only.

## Phase 1: probes and benchmark (decision point)

No library API yet: files under `Benchmarks/STensor/` and `Tests/STensorProbe*.lean`.

- Re-check the compiler facts above inside NumLean on the real `Shape r = HTuple Nat r` (not
  `List Nat`): reducible match on HTuple literals reduces; `@[specialize shape]` on an `HTuple`
  argument specializes; recursive shape-generic code specializes.
- **Representation granularity**: one structure per element count (`F1 … F16`, row-major, the
  shape only computes offsets) versus one per shape. Probe whether dispatching on `numel shape`
  folds at compile time (it is a recursive function: the compiler may call it at run time, which
  would rule out the per-count design) and whether the per-count design keeps fact 3(a). Record
  the choice and the covered set (proposal: rank ≤ 2 and numel ≤ 16 as structures, everything
  else the packed fallback of fixed size).
- Fallback representation for large or unlisted shapes: a packed buffer of fixed size
  (`Buffer R` / `ArrayType Ks R` with a size proof); its `ofFn`/`get`.
- Lambda lifting (fact 5): try to get the generic `matvec`/`matmul` fully inlined at small shapes
  (e.g. `ofFn`/`sum` taking the component function through a structure, a macro that unrolls, or
  writing the unrolled forms by macro); report what works, with the C.
- **Benchmark** (ns per element, minimum of several runs, load recorded): an FEM-style kernel per
  quadrature point (3×3 Jacobian from 4 node coordinates, `det`, `inv`, `matvec` of a gradient,
  accumulate into a packed output) and an FMM-style P2P (`Float3` points, scalar-state
  accumulation), each in three versions: today's `R^[3]`/`R^[3,3]`, structures returned by value,
  structures in packed buffers with scalar-state loops.

**Exit criterion:** the probe results, the representation decision (granularity, covered shapes,
fallback, `ℝ` model), the lambda-lifting outcome and the benchmark table recorded here.
`lake build NumLeanAll Tests` passes with no new warnings. **Then the run stops for an owner
decision** (planned, not a failure): go/no-go and the representation, before any API is written.

## Phase 2: core type and dispatched operations

- The family class and `STensor R shape` (rule 1), instances `Float`, `Float32`, `ℝ`, the
  structures generated by a macro from the decided covered set (the patterns of fact 3(a) are
  generated, never hand-enumerated).
- `get`/`x[i, j]` notation, `ofFn` (with the existing tensor-builder notation if it fits; the
  planner proposes, the gate checks consistency with `R^[…]` notation), `sum`, with their laws
  (rule 3).
- `HasFlatRepr` for every representation and any `ArrayType Ks R` (rule 4); conversions
  `Tensor R s ↔ STensor R s` and the zero-copy `(R^[s])^[n] ↔ (STensor R s)^[n]`.
- Tests: laws by `#print axioms` guards (at most `propext`, `Classical.choice`, `Quot.sound`),
  round trips at every covered shape and one fallback shape, the zero-copy check.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`;
guards and tests pass; IR test: `x[i,j]` at a literal index on a `Float` 3×3 is one field read.

## Phase 3: operations written once, scalar-state loops

- Generic operations of rule 2, each `@[inline]` or `@[specialize shape]`; the `ℝ` spec theorems
  against Mathlib (`toMatrix (matmul A B) = toMatrix A * toMatrix B`, `det` of 2×2/3×3,
  `inner`/norm), stated readably.
- Scalar-state loop combinators: a fold over `Tensor (STensor R s) I` (and over index ranges)
  whose accumulator is an `STensor R s` at the API but is passed as `numel s` scalars in the
  compiled loop (fact 2), dispatched per covered shape like `get`/`ofFn`; plus the continuation
  form FMM measured (`kont` called with the scalars at the end of a kernel).
- IR regression tests (rule 6) for: `matvec` 3×3, `det`/`inv` 3×3, the fold with an `STensor`
  accumulator, FMM-style P2P; benchmark rerun of Phase 1's table on the library API.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; IR
tests pass; the library-API benchmark within 10 % of Phase 1's hand-written packed version
(otherwise record why); numbers recorded here.

## Phase 4: documentation and migration note

- `NumLean/Interfaces/README.md` (or the tensor docs): when to use `STensor` vs `R^[…]`, the
  hot-loop rule (rule 6) with a short example, the compiler facts that make it work (so nobody
  re-adds `@[unbox]` expecting value types).
- Remove the no-op `@[unbox]` from `Complex64`/`Complex32` or keep it with a comment; the planner
  decides and records why (it changes no behaviour).
- A "For SciLeanFMM A6" section here: how `VecOf`/`Float3`/`ofCoords`/`toCoords` map to the new
  API, so FMM can switch in its own plan (FMM is not edited here).

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; docs reviewed by
the gate.
