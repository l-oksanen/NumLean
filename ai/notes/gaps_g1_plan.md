# Gap batch G1: SciLean gaps (+ two of SciLeanAMR) (2026-10-23)

Owner decisions of 2026-10-22/23 (Tomáš): NumLean's lane is C1 → G2a/G2b → C2 → **G1 (this note)**
→ C3 → C4, one PR each. G1 closes the gaps that the SciLean generalization review (SciLean PR #16 on
the forge, then still named SciLeanReborn) collected, plus two SciLeanAMR gaps moved here by the G2
triage. Scope fixed on 2026-10-23: nothing else (the OpenCL hooks `tensorMax`/op-code `map` and the
`beta = 0` GEMV/GEMM flavour stay in `~/scilean/NumLeanOpenCL/NUMLEAN_GAPS.md` for a later batch).

Sources, read them for the context of each item, do not edit them (downstream repositories):
- `~/scilean/SciLean/ai/notes/design.md` §12 (SciLean's gap list; its numbers `N…` are SciLean's,
  not NumLean's own) and the `GAP(N…)` markers in `~/scilean/SciLean/SciLean/` (N20, N23, N24, N25,
  N27);
- `~/scilean/SciLean/SciLean/Basic.lean`: the local classes `CopyInto`, `LawfulCopyInto`,
  `LawfulRNorm`, `LawfulRNormInner` (the reference for the moves below) and their instances
  (`SciLean/LinearAlgebra/Internal/Spec/Norm.lean`);
- `~/scilean/SciLeanAMR/NUMLEAN_GAPS.md` §12 (item 2).

Not in this plan (owner, 2026-10-23): N14 / SciLeanAMR 16, the elaboration timeout of `x[i]` inside
arithmetic. It needs back-and-forth with the owner and is done interactively.

Launch after C2 (PR #9) is merged and the local master is up to date with the forge. Never
`lake update`, never `lake clean`, never build Mathlib (it is cached).

## Design rules (fixed)

1. **Laws with the operations.** Every new operation or class comes with its specification lemmas in
   the same phase; no `sorry`, no `axiom`, no `native_decide`. Operation classes carry the laws every
   instance satisfies; a `Lawful*` class only for laws floats violate (rounded norms violate the
   triangle inequality, so `LawfulRNorm` is right).
2. **Run time.** New code is `@[inline]`/`@[specialize]` like the surrounding code; no new boxing on
   the `Float` path. For every new operation, check the generated C of one use at `Float`
   (no `lean_alloc_ctor`, `lean_box_float`, closure or `lean_apply` in its loop).
3. **No shims, no aliases.** A renamed or moved declaration is renamed everywhere in NumLean; record
   it in `### Removed names` (old → new) for the downstream bumps.
4. **Readable statements**, named binders before the colon, shared binders in `variable`, full types
   in APIs (no `abbrev` for callback types), multi-index access `x[i, j]` (project rules).
5. **Downstream is read-only.** For every item, record which `GAP(N…)` markers of SciLean (file and
   declaration) and which SciLeanAMR workaround the new API replaces (§ Downstream cleanup), so the
   SciLean bump after G1 can remove them; do not edit those repositories.

## Phase 1: Classes moved from SciLean, the inner-product scalar

- **N24, norm laws.** Move `LawfulRNorm X` (triangle inequality, `rnorm (c • v) = |c| * rnorm v`,
  continuity) and `LawfulRNormInner 𝕜 X` (`rnorm v = √⟪v, v⟫`) into NumLean, next to `RNorm`, with
  the instances at tensors (`ℝ^[I]`, `ℝ^[I, J]`) and products (SciLean's are the reference; NumLean
  already has `requiv_rnorm_prod_eq_norm₂`). Statements as SciLean's unless the gate finds a reason.
- **N20 (SciLean's), in-place copy.** Move `CopyInto X` (`copyInto x dst = x`, reusing `dst`'s
  buffer, never reading it) and `LawfulCopyInto` into NumLean's operation classes, with the tensor
  instance through `TensorType.copySlice` on the identity layout (no new `Tensor.copy`) and products
  componentwise.
- **The real and the complex scalar of a space.** Which scalar a solver works over is a semantic
  choice, not something to infer: on `X = Complex64^[n]` an operator `A : X → X` may be only
  real-linear, and then the real GMRES is the right one, while a complex-linear `A` wants the
  complex one (owner, 2026-10-23: SciLean will have separate `gmres` and `gmresc`, not one `gmres`
  generic in `K`). What NumLean should provide is *the* real and *the* complex scalar of `X`, so
  that each solver infers its scalar once the user picked the solver. Add two marker classes with
  the scalar an `outParam`, like `ComplexOf` of G2a (no fields; the planner may improve the names):
  - `class RealScalarOf (X : Type) (R : outParam Type) : Prop`: the real scalar when `X` is seen as
    a real vector space. Instances: `Float^[I] ↦ Float`, `Complex64^[I] ↦ Float`, `Float32^[I]`,
    `Complex32^[I] ↦ Float32`, `ℝ^[I]`, `ℂ^[I] ↦ ℝ`, the scalars themselves, nested tensors and
    products componentwise (both components must agree).
  - `class ComplexScalarOf (X : Type) (C : outParam Type) : Prop`: the complex scalar when `X` is a
    complex vector space. Instances only where `X` is complex: `Complex64^[I] ↦ Complex64`,
    `Complex32^[I] ↦ Complex32`, `ℂ^[I] ↦ ℂ`, the complex scalars, nested tensors and products. A
    real space has no instance (a complex solver does not apply to it).
  - Consistency: `ComplexScalarOf X C` together with `RealScalarOf X R` must give `ComplexOf R C`
    (state it as a lemma or an instance, whichever does not loop in instance search).
  Generic code then writes `{R : Type} [RealScalarOf X R] [Inner R X]` (real solver) or
  `{C : Type} [ComplexScalarOf X C] [Inner C X]` (complex solver), and the scalar is inferred from
  `X`. Record the final names and instance set here; the gate checks it on a test with a
  `gmres`-like real solver and a `gmresc`-like complex one, called at `Float^[n]` (real only) and
  `Complex64^[n]` (both) with no `(K := …)`. Splitting SciLean's Krylov solvers into real and complex
  versions (`gmres`/`gmresc`, `cg`/`cgc`, Lanczos, Arnoldi, …) is SciLean's job (list it in
  § Downstream cleanup); one generic implementation over `K` can serve both as thin wrappers.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; the moved
classes have their instances and laws; the inner-product-scalar test infers `K`; decisions recorded
here.

### Phase 1 decisions

- Module `NumLean/Interfaces/Algebra/RNorm/Lawful.lean` (in `NumLean.lean`, not in the aggregator
  `NumLean/Interfaces/Algebra.lean`: it imports `AdjointSpace.Basic`, which would risk a cycle).
- Classes `NumLean.LawfulRNorm`, `NumLean.LawfulRNormInner` (SciLean's statements, unchanged).
- Lemmas `LawfulRNorm.rnorm_zero`, `LawfulRNorm.rnorm_neg`, `LawfulRNorm.rnorm_nonneg`.
- Name map: `SciLean.LawfulRNorm` → `NumLean.LawfulRNorm`; `SciLean.LawfulRNormInner` →
  `NumLean.LawfulRNormInner`; `SciLean.Spec.LinearAlgebra.rnorm_nonneg_of_lawful` →
  `NumLean.LawfulRNorm.rnorm_nonneg`.
- Module `NumLean/Data/Tensor/Algebra/LawfulRNorm.lean` (in `NumLean.lean`; test
  `Tests/LawfulRNorm.lean`), `namespace NumLean.Tensor`. Instances, all generic in the element type
  `X` and the index type `I` (binders `[HasDefaultFlatRepr X Ks] [ArrayType Ks S]
  [HasDefaultFlatRepr S Ks] [HasFlatRepr X Ks nX] [IndexType I nI] [TensorRingOps Ks S]
  [LawfulTensorRingOps Ks S]`, `S` the storage scalar):
  - `instLawfulRNormReal : LawfulRNorm (Tensor X I)` at `S = ℝ`: covers `ℝ^[I]`, `ℝ^[I, J]` and
    nested `Tensor (ℝ^[J]) I`; proof `rnorm x = ‖x‖` by `rfl` (`rnorm_eq_norm_real`).
  - `instLawfulRNormComplex : LawfulRNorm (Tensor X I)` at `S = ℂ`: covers `ℂ^[I]`, also generic in
    `X`; the `SMul ℝ` is the one instance search finds (no diamond: the test unifies it with the
    Mathlib-structure binders of `LawfulRNorm.rnorm_nonneg`).
  - `instLawfulRNormInner : LawfulRNormInner K (Tensor X I)`, generic over `[RCLike K]` storage
    (from `toReal_rnorm_eq_norm₂`). `inferInstance` finds it at `ℝ^[3]`, `ℝ^[2, 3]`,
    `Tensor (ℝ^[3]) (Fin 2)` with the default `RNorm` (so no real-only restriction was needed), and
    it also covers `ℂ^[3]` (`LawfulRNormInner ℂ (ℂ^[3])`).

- Module `NumLean/Data/Prod/Algebra/LawfulRNorm.lean` (in `NumLean.lean`), `namespace NumLean`:
  `instLawfulRNormProd` (products of lawful components, L2 `instRNormProd`) and
  `instLawfulRNormInnerProd` (products of `AdjointSpace` components with `LawfulRNormInner 𝕜`);
  SciLean's statements. Tested in `Tests/LawfulRNorm.lean` at nested products of tensors.

- Module `NumLean/Interfaces/CopyInto.lean` (in `NumLean.lean`; test `Tests/CopyInto.lean`):
  `CopyInto X` with the law `copyInto_eq : copyInto x dst = x` (`[simp]`) as a **field**, and no
  `LawfulCopyInto`: a copy does no arithmetic, so the law holds for every instance, floats
  included (design rule 1 and the naming rule: `XOps` carries the laws that hold everywhere).
  Opt-in `CopyInto.byValue`; instances `instCopyIntoOfRCOps` (scalars: `Float`, `Float32`,
  `Complex64`, `Complex32`, `ℝ`, `ℂ`, generic `RealModelOps` scalar) and `instCopyIntoProd`.
- Name map: `SciLean.CopyInto` → `NumLean.CopyInto`; `SciLean.LawfulCopyInto.copyInto_eq` →
  `NumLean.CopyInto.copyInto_eq`; `SciLean.Impl.ODE.copyByValue` → `NumLean.CopyInto.byValue`.
  SciLean's `[LawfulCopyInto X]` binders and `copyByValue_lawful`/`copyInto_ext` become
  unnecessary.
- Module `NumLean/Data/Tensor/CopyInto.lean` (in `NumLean.lean`): `Tensor.instCopyInto :
  CopyInto (Tensor X I)` for every element type `X`, index type `I` and storage with a
  `TensorType Ks` (one `TensorType.copySlice` on `Layout.id`, no `Tensor.copy`), `Tensor.copyInto_def`
  (`rfl`) and `Tensor.copySlice_id_eq` (the identity-layout `copySlice` is the source, by
  `getElem_copySlice`). The law `copyInto_eq` is proved for every storage through the flat view
  (`copySlice_id_eq`, `ofFlat_flat`), not only at `ℝ^[I]` as SciLean did. Tests: run-time `#guard`s in
  `Tests/CopyInto.lean` at `Float^[4]`, `Complex64^[3]`, `Float32^[2, 3]`, nested
  `Tensor (Float^[2]) (Fin 3)` and `Float^[4] × Float` with NaN in `dst` (compared by bits), and a
  shared `dst` unchanged after the call.
- C check of `CopyInto.copyInto` at `Float^[n]` and `Float^[n] × Float^[m]` (scratch file outside the
  repository, `lean -c`, no `lean_box_float`, no `lean_apply`, no closure in the generated C): the
  contiguous case is one `__builtin_memcpy` of `count * 8` bytes after `lean_copy_byte_array` when
  `dst` is shared (`ArrayType.copyRange`); the element loop `copySliceRec`/`copyStrided` is only the
  fallback branch (unboxed `double` loads and stores) and is not taken. The product runs the same
  code per component. Per call setup that is *not* free (N27, Phase 3): the identity layout
  `HTupleMap.id` (a `lean_obj_once` constant), then `HTuple.toVector` of the extent (one HTuple leaf
  allocation plus an `Array` and an `Array.mapMUnsafe`) and of the stride, `Tensor.loopShape` and
  `Tensor.loopStrides` (two more arrays), `loopCount` and `loopContiguous`; all of it before the
  `memcpy`, and it does not depend on `n`.
- Marker classes `NumLean.RealScalarOf (X : Type) (R : outParam Type) : Prop` and
  `NumLean.ComplexScalarOf (X : Type) (C : outParam Type) : Prop` (no fields, `@[hierarchy_graph
  algebra_ops]`, in `NumLean/Interfaces/Algebra/RCLike/Basic.lean` after `ComplexOf`; the names
  stay). Instances: `instRealScalarOfRCOps : RealScalarOf K R` for every `[FieldOps R] [RCOps R K]`
  (`Float`, `Float32`, `Complex64 ↦ Float`, `Complex32 ↦ Float32`, `ℝ`, `ℂ ↦ ℝ`, and the generic `R`
  of a `[RealModelOps R Rs]`); `instComplexScalarOfRCOps : ComplexScalarOf C C` for `[RCOps R C]
  [ComplexOf R C]` (complex scalars only); `instRealScalarOfProd`, `instComplexScalarOfProd` (both
  components must agree on the scalar); `Tensor.instRealScalarOf`, `Tensor.instComplexScalarOf`
  (`Data/Tensor/Algebra/ScalarOf.lean`, generic in `X`, `I`, `Ks`: they read the storage scalar `K`,
  so `ℝ^[I]`, `ℂ^[I]`, `Float^[I]`, `Complex64^[I]`, … and nested tensors come from the same
  instances). Binder patterns: `{R : Type} [RealScalarOf X R] [Inner R X]` and
  `{C : Type} [ComplexScalarOf X C] [Inner C X]`. Synthesis order worked without reordering.
  `Tests/ScalarOf.lean` checks the positive inferences (stated scalar), the negatives
  (`#guard_msgs (drop error) in #synth`: no `ComplexScalarOf` at `Float^[3]`, `Float`, `ℝ^[3]`, `ℝ`,
  `Float^[3] × Complex64^[2]`, `Complex64^[3] × Complex32^[3]`; no `RealScalarOf` at
  `Float^[3] × Float32^[3]`) and the consistency `scalarsAgree`.
- Consistency `ComplexScalarOf X C` + `RealScalarOf X R` ⟹ `ComplexOf R C` holds by construction of
  the instance set and is tested (`scalarsAgree` at `Complex64^[3]`, `Complex32^[2, 2]`, `ℂ^[3]`,
  the nested tensor and the complex product), not stated as a lemma or an instance: a lemma would
  be vacuous (the classes are fieldless `Prop`s and `ComplexOf R C` is always `⟨⟩`), and an instance
  `RealScalarOf X R → ComplexScalarOf X C → ComplexOf R C` would search `RealScalarOf ?X R` with `X`
  unknown.

- Gate test `Tests/ScalarOf.lean`: `gmresStep` (`{R} [RealScalarOf X R] [ROps R] [Inner R X]
  [SMul R X]`) and `gmrescStep` (`{C} [ComplexScalarOf X C] [Div C] [Inner C X] [SMul C X]`), both
  GMRES(1), are called with no explicit scalar. At `Float^[3]` the real one solves `2 • x = b`
  (`b / 2`); at `Complex64^[3]` with the complex-linear `A x = (2i) • x` the complex one gives
  `-(i/2) • b` exactly, while the real one (scalar `Float`, real inner product) returns `0`,
  the documented semantic difference. `gmrescStep` at `Float^[3]` fails to elaborate (checked with
  `#guard_msgs (drop error)`).

## Phase 2: Complex-scalar storage and the flat length

Workflow-step-build: changed

- **N23, storage of a complex scalar.** `RCOps R K` carries no storage for `K`, so `K^[m, n]` at a
  generic `K` needs `{Ks Kc nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]`.
  **Decided (owner, 2026-10-23):** `RCOps R K` stays storage-free (it stays the operations class,
  roughly Mathlib's `RCLike`). Add a model class `ComplexModelOps R K Ks`, the complex counterpart of
  `RealModelOps R Rs`:
  - `K`'s tensor storage `Ks` is an `outParam`; the real scalar's model is a parent or an instance
    argument, `{Rs : Type} [RealModelOps R Rs]`, with `Rs` **implicit** (determined by `R`);
  - it bundles, as `RealModelOps` does, `RCOps R K`, `ArrayType Ks K`, `HasDefaultFlatRepr K Ks`,
    `TensorType Ks`, `TensorRingOps Ks K` and `Axpy K K` (the planner checks which of these are
    parents and which already come from `RealModelOps`, avoiding diamonds);
  - **cheap conversions between `Rs` and `Ks`**: the real embedding `Rs → Ks` (imaginary parts
    zero) and the real and imaginary parts `Ks → Rs`, as storage-level operations (one pass, no
    per-element boxing; check the C at `Complex64`/`Float`), with their laws at `get` level;
  - instances `ComplexModelOps Float Complex64 _`, `ComplexModelOps Float32 Complex32 _` and the
    real case `ComplexModelOps R R Rs` from `RealModelOps R Rs` (so code generic in `K` runs at a
    real `K` too), and `ComplexModelOps ℝ ℂ _` if `ℂ`'s storage exists (otherwise record why not).
  A `LawfulComplexModelOps` mirrors `LawfulRealModelOps`. The goal: generic code writes
  `{K Ks : Type} [ComplexModelOps R K Ks]` and uses `K^[m, n]` with no further storage binders.
  Port every NumLean use of the long binder list. This is a hierarchy change: refactor directly,
  no shims (rule 3); the step builds are relaxed (the phase checks build everything). If the
  bundling hits a diamond that only a change of `RealModelOps` can fix, stop for an owner
  decision.
- **N25, flat length not normalized.** `HasFlatRepr` gives `n = nI * 1` at `R^[I]`, `nI * (nJ * 1)` at
  `R^[I, J]`, `nI * 1 + nJ * 1` at a product, so a SciLean Jacobian is typed `R^[nI * 1, nI * 1]`.
  Make the instances produce the normalized length (`nI`, `nI * nJ`, `nI + nJ`), or give an
  `IndexType` for the flat index, whichever keeps instance search and `rfl` proofs working; record
  which and why. SciLean's stiff plan Phase 2 (`StageSolver.dense`) waits on this item.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; a test
writes a generic `[RCOps R K]` function returning `K^[m, n]` with no storage binders and runs it at
`Complex64` and `Float`; `HasFlatRepr` at `Float^[3]`, `Float^[3, 4]` and a product gives the
normalized length by `rfl`; the choices and the `### Removed names` recorded.

## Phase 3: BLAS-1 fixed cost and fused kernels

- **N27, BLAS-1 fixed cost.** The loops themselves are fine: the run-time bodies are the `USize`
  stride kernels of the storage plan (`axpyRec`/`axpyStrided` etc. in
  `NumLean/Data/ArrayType/Impl/TensorAlgebra.lean`, `@[implemented_by]`). The cost is the per-call
  setup around them in `tensorAxpyImpl` and its siblings: `shape.toVector.map`, `loopShape`,
  `loopStrides` and the two stride `map`s build several small arrays on every call, then `axpyRec`
  reads them with checked `shape[dim]!`. At `n = 2` this dominates (SciLean's L-BFGS at `Float^[2]`:
  0.19 ms against 0.137 ms with flat loops, about four generic calls per stored pair and iteration;
  at `n = 200` the new code is 2.4× faster, so only the fixed cost is the problem). Fix, decided at compile
  time and without building any vector: the whole-tensor operations (`x + y`, `x - y`, `a • x`,
  `axpy`, `dot`, `inner`) already flatten to the rank-1 layout `Layout.id h(nI * nX)` (offset 0,
  stride 1, `Data/Tensor/Algebra/Ops.lean`), and the rank is a type-level index (`Rank`) known at
  every call site. Why the setup survives
  compilation: the loop vectors are heap `Array`s (`#[1]`, `shape.toArray`, `toVector.map`), which
  Lean's compiler never removes (no scalar replacement of arrays), and the recursion over the axes
  (`axpyRec (dim : Nat)`) is not unrolled because the specializer ignores `Nat` arguments unless
  they are named. **Owner, 2026-10-23: specialize first, duplicate last.** Step 1: make the existing
  kernels specialize on the rank: keep shape, offsets and strides as `HTuple`s matched structurally
  (or pass them so that the recursion is on the profile, which is a literal at every call site) and
  name the rank/profile arguments in `@[specialize …]`, so that at a literal rank the recursion
  unrolls and no `Array` is built. Check the C at `Float` for the whole-tensor case (rank 1) and a
  rank-2 view: no array allocation, no `loopShape`/`loopStrides`, one loop (plus a `stride == 1`
  test at most). Step 2, only if step 1 does not remove the cost completely (record why, with the
  C): a dedicated rank-1 path that reads the offset and the single stride from the layout record
  and calls the strided kernel directly, written once and shared by all the `TensorRingOps`
  operations (no per-operation copies). Today the only contiguity test is `loopContiguous` on the
  built vectors (used by `copySlice`). Measure first: ns per call of `dot`/`axpy`/`•`/`+` at
  `n = 2, 16, 4096, 10^6` before the change, split into setup and loop if possible (record the
  allocations per call from the C), then after. Reproduce the L-BFGS pattern as a NumLean bench (a
  loop of `dot`/`axpy` at `Float^[2]`). Laws unchanged (the fast path is the same function).
- **SciLeanAMR 12 item 2, fused BLAS-1 kernels.** Over index ranges, each with an output argument
  (in place when exclusive): `axpy`, `xpay` (`y := x + a*y`), `scal`, `dot`, `norm2`, weighted dot,
  and the fused forms `r := r - a*Ad` together with `Σ r²w` and `Σ r²`, and `x += a*d`. A solver must
  not have to hand-write loops (float tuples boxed in every step, checked access). Each with its
  specification lemma (`get`-level, and the reductions as the sequential sum in the stated order:
  no reordering laws for floats). IR check per rule 2 and a bench against a hand-written loop
  (ratio ≤ 1.1).

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; benches
recorded here (fast path: the small-`n` overhead removed or the remaining cost explained; fused
kernels within 10 % of hand-written loops); IR checks recorded.

## Phase 4: Documentation and downstream notes

- README / interface docs: the moved classes, the inner-product scalar class, the complex storage
  pattern (the binder line generic code should write now), the BLAS-1 fast path and the fused
  kernels.
- **§ Downstream cleanup** in this note: per item, the SciLean `GAP(N…)` markers (file,
  declaration) and the SciLeanAMR workaround (file, what to delete or replace) that the new API
  removes, and the `### Removed names` table. Mark N25 as the precondition of SciLean's stiff plan
  Phase 2.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; docs and the
downstream table reviewed by the gate.

## Downstream cleanup

(completed in Phase 4)

- **Krylov solvers, real and complex versions (Phase 1, gate `Tests/ScalarOf.lean`).** SciLean
  splits its Krylov solvers into real and complex versions (`gmres`/`gmresc`, `cg`/`cgc`, Lanczos,
  Arnoldi, …), as thin wrappers over one generic implementation in `K`. The real one is declared
  with `{R} [RealScalarOf X R] [Inner R X]`, the complex one with
  `{C} [ComplexScalarOf X C] [Inner C X]`; the scalar is inferred from `X`.

### Removed names

| old | new | phase |
|---|---|---|
