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

## Phase 1: Classes moved from SciLean, the inner-product scalar [done]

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
  - (Merged in review round 1, r4: `instLawfulRNormReal` and `instLawfulRNormComplex` became the one
    `RCLike`-generic `Tensor.instLawfulRNorm`, and `rnorm_eq_norm_real`/`rnorm_eq_norm_complex` the
    one `Tensor.rnorm_eq_norm`; the next two items describe the pair as it was in Phase 1.)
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
  the documented semantic difference. `gmrescStep` at `Float^[3]` fails to elaborate; the test uses
  `fail_if_success exact (let _ := gmrescStep …; trivial)`, so the build fails if `Float^[3]` ever
  gets a `ComplexScalarOf` instance (positive control done by hand: the same call at `Complex64^[3]`
  makes `fail_if_success` fail).
- Left for Phase 4 (docs pass): the docstrings of `LawfulRNorm`/`LawfulRNormInner` still say "added
  by the following steps of the plan", and the `LawfulRNorm` docstring omits `ℂ^[I]`.

## Phase 2: Complex-scalar storage and the flat length [done]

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
  - instances `ComplexModelOps Float Complex64 _`, `ComplexModelOps Float32 Complex32 _`, and
    `ComplexModelOps ℝ ℂ _` if `ℂ`'s storage exists (otherwise record why not). The real case
    `ComplexModelOps R R Rs` from `RealModelOps R Rs` (so code generic in `K` runs at a real `K`
    too) is **optional**, subject to diamond rule 2 below; if it is left out, record why, and code
    generic in `K` needs `RealModelOps` separately for a real `K`.
  **Diamond-freedom is part of the exit criterion (owner, 2026-10-23: worried about type-class
  diamonds and odd inference paths):**
  1. *Before porting anything*, list every path to each parent that `ComplexModelOps R K Ks` shares
     with `RealModelOps R Rs` (`RCOps`, `ArrayType`, `HasDefaultFlatRepr`, `TensorType`,
     `TensorRingOps`, `Axpy`, `FieldOps R`), record the list here, and choose the bundling (which are
     `extends` parents, which instance arguments, which fields) that minimizes shared parents. Prefer
     instance arguments over `extends` for anything `RealModelOps` already provides.
  2. The real-case instance `ComplexModelOps R R Rs` (from `RealModelOps R Rs`) is **optional**: add
     it only if every pair of paths it creates is defeq at `with_reducible_and_instances rfl` and
     instance search does not get measurably slower; otherwise leave it out and record why (code
     generic in `K` then needs `RealModelOps` separately for real `K`; acceptable).
  3. Test module `Tests/ComplexModelDiamonds.lean` (imported by `Tests.lean`), for `Float`/`Complex64`,
     `Float32`/`Complex32` and, if the real-case instance exists, `Float`/`Float`: `example`s that
     each shared parent reached by the two paths is equal by `with_reducible_and_instances rfl`;
     `#synth` checks of each parent at a concrete and at a generic `K`; representative generic
     signatures (`K^[m, n]`, `Axpy K (K^[n])`, `TensorRingOps Ks K`, `HasFlatRepr`) elaborated under a
     low `set_option synthInstance.maxHeartbeats` (record the value here) so that a slowdown fails the
     build.
  4. If a diamond can only be fixed by changing `RealModelOps` or `RCOps`, **stop for an owner
     decision** instead of working around it.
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
writes a generic `[ComplexModelOps R K Ks]` function returning `K^[m, n]` with no storage binders
and runs it at `Complex64` and `Complex32`, and at `Float` through the real-case instance if it
exists (otherwise the `Float` run uses a `[RealModelOps R Rs]` version, and the reason the real-case
instance was left out is recorded); `HasFlatRepr` at `Float^[3]`, `Float^[3, 4]` and a product gives the
normalized length by `rfl`; the choices and the `### Removed names` recorded; the shared-parent list
and `Tests/ComplexModelDiamonds.lean` as in item 1–3 of the N23 diamond rules (every shared parent
defeq at `with_reducible_and_instances rfl`, generic signatures elaborating under the recorded low
`synthInstance.maxHeartbeats`).

### Phase 2 decisions

**State after Phase 2 (gate passed).** Done: N23 (`ComplexModelOps`/`LawfulComplexModelOps`, instances
at `Complex64`, `Complex32`, `ℂ`, storage conversions with the C check, `Tests/ComplexModelDiamonds.lean`,
exit test `Tests/ComplexModel.lean`, the binder-list audit) and N25 (`Tensor.flatLength`,
`Tests/FlatLength.lean`). The real-case instance was left out. Prerequisites added in s1:
`RealModelOps Float32 (Buffer Float32)` (`Float32/RealModel.lean`) and `Axpy ℂ ℂ`/`LawfulAxpy ℂ ℂ`
(`Real/Algebra.lean`). `lake build NumLeanAll Tests` passes with no new warnings. Later phases: generic
complex code writes `{R Rs} [RealModelOps R Rs] {K Ks} [ComplexModelOps R K Ks]` and needs a separate
`RealModelOps` version for a real `K`; the flat length of `HasFlatRepr` at tensors is
`Tensor.flatLength nI nX`, never spelled `nI * 1`.

- **Bundling (s2).** `NumLean/Interfaces/ComplexModel.lean`:
  `class ComplexModelOps (R : outParam Type) {Rs : outParam Type} [RealModelOps R Rs] (K : Type) (Ks : outParam Type) extends RCOps R K, ArrayType Ks K, HasDefaultFlatRepr K Ks, TensorType Ks, TensorRingOps Ks K, Axpy K K`
  and `class LawfulComplexModelOps {R Rs} [RealModelOps R Rs] (K) {Ks} [ComplexModelOps R K Ks] [ToReal R] : Prop extends LawfulRCOps K, LawfulTensorRingOps Ks K`
  (no `LawfulComplexModel` twin, no `ComplexPairOps` parent).
  `RealModelOps R Rs` is an **instance argument, not a parent**: a second parent path to anything
  `RealModelOps` provides would be a diamond (rule 1), and every `RealModelOps` parent concerns
  `R`/`Rs` while the `ComplexModelOps` parents concern `K`/`Ks`. `R` is an `outParam` (as in
  `RCOps`), so a call site that only knows `K` infers `R`, and then `Rs` from `R`; `Rs` is implicit,
  an `outParam` as well. The parent projections keep their default priorities, like
  `RealModelOps`. A generic `{R Rs} [RealModelOps R Rs] {K Ks} [ComplexModelOps R K Ks]` function
  can be called at `Complex64` with no annotations. (Cosmetic: `ComplexModelOps.toHasDefaultFlatRepr`
  and the like take `R` explicitly, as Lean makes an `outParam` explicit in a projection whose
  result does not mention it; instance search is not affected.)
- **Shared-parent list (rule 1)**, checked with `#synth` on a context
  `{R Rs} [RealModelOps R Rs] {K Ks} [ComplexModelOps R K Ks]` (the module does not keep them):
  1. `FieldOps R` has **one** path, `RealModelOps.toROps → ROps.toFieldOps` (`#synth` gives
     `inst✝¹.toFieldOps`); it fills the `[FieldOps R]` argument of `RCOps R K`.
     `ComplexModelOps` has no `FieldOps R` parent.
  2. `RCOps`, `ArrayType`, `HasDefaultFlatRepr`, `TensorType`, `TensorRingOps`, `Axpy` concern
     `K`/`Ks` in `ComplexModelOps` and `R`/`Rs` in `RealModelOps`. They share a path only at
     `K = R`, `Ks = Rs`, i.e. only through a real-case instance `ComplexModelOps R R Rs`, whose
     decision (rule 2) is the next step's. `#synth` finds `inst✝.toRCOps`, `inst✝.toArrayType`,
     `inst✝.toHasDefaultFlatRepr R`, `inst✝.toTensorType`, `inst✝.toTensorRingOps`,
     `inst✝.toAxpy` from `ComplexModelOps`, and the `inst✝¹.…` ones from `RealModelOps` for
     `R`/`Rs`: no cross-over.
  3. At a concrete `K` each parent also has its standalone instance (`Complex64`'s `ArrayType`,
     `TensorRingOps`, …), defeq to the model instance's fields, because the model instance is built
     from those instances.
  4. At a generic `K`, `TensorType Ks` and `TensorRingOps Ks K` also have the global `ArrayType`
     instances as candidates. These are not defeq to the fields, but instance search takes the
     field (`inst✝.toTensorType`), as for `RealModelOps` today.
  No diamond needs a change of `RealModelOps` or `RCOps`.
- **Instances (s3).** `ComplexModelOps Float Complex64 (Buffer Complex64)`
  (`Data/Scalars/Complex64/ComplexModel.lean`; `toTensorRingOps` is the native
  `instTensorRingOpsBufferComplex64`), `ComplexModelOps Float32 Complex32 (Buffer Complex32)`
  (`Complex32/ComplexModel.lean`), and `ComplexModelOps ℝ ℂ (Array ℂ)` with
  `LawfulComplexModelOps ℂ` (end of `Real/RealModel.lean`; `ℂ`'s storage `Array ℂ` exists). All
  fields are inferred, except `toAxpy := inferInstance` at `ℂ`. Every parent read from the model is
  equal to the standalone instance by `with_reducible_and_instances rfl`
  (`Tests/ComplexModelDiamonds.lean`).
- **Real-case instance `ComplexModelOps R R Rs`: left out (rule 2).** Measured with
  `#count_heartbeats in example : … := inferInstance` in `[RealModelOps R Rs]`-only code, without
  / with a scratch `instance (priority := low) : ComplexModelOps R R Rs := {}`: `Axpy R R`
  24 → 23, `TensorType Rs` 33 → 35, `RCOps R R` 31 → 29, `TensorRingOps Rs R` **121 → 164**,
  `Axpy R (R^[n])` **308 → 340**. And `#synth` resolves `TensorRingOps Rs R` and `Axpy R R` through
  `instRealCase.toTensorRingOps` / `.toAxpy`, because the newer parent projections are tried before
  `RealModelOps.toX`: the instance would change which path all existing real-scalar code takes
  and make it slower, for a feature (generic `K` at a real `K`) that the model-per-scalar split
  does not need. Consequence: code generic in `K` needs `RealModelOps` separately for a real `K`
  (the `Float` run of a generic function uses a `[RealModelOps R Rs]` version).
- **Generic-signature bound.** `Tests/ComplexModelDiamonds.lean` elaborates `K^[m, n]`,
  `Axpy K (K^[n])`, `TensorRingOps Ks K`, `HasFlatRepr K Ks 1`, `HasFlatRepr (K^[n]) Ks n`
  under `set_option synthInstance.maxHeartbeats 250`. `#count_heartbeats` of the whole `example`s
  is 38 / 302 / 128 / 46 / 257 (elaboration included, `Axpy K (K^[n])` the largest), but the
  instance search itself fails below about 95, so `250` is about 2.6 times the search cost (the
  bound is checked: 90 fails, 95 passes). The `HasFlatRepr (K^[n])` line states the normalized
  length `n` since N25 (s5); it still elaborates under the bound.
- **Storage conversions (s4).** Fields of `ComplexModelOps` (the laws hold for floats too):
  `ofRealData : Rs → Ks`, `reData imData : Ks → Rs`, with `@[simp]` laws `size_ofRealData`,
  `get_ofRealData` (`get (ofRealData K xs) i h = make (get xs i _) 0`), `size_reData`,
  `get_reData` (`= re (get zs i _)`), `size_imData`, `get_imData`. `K` is an explicit argument of
  the three data fields (`ComplexModelOps.reData K zs`): it is not determined by `Rs`/`Ks`. Each
  default is `ArrayType.ofFn (ArrayType.size xs) fun i => …` (no fill, one pass), the law defaults
  `by intros; simp`; no instance overrides them. Tensor wrappers in
  `NumLean/Data/Tensor/Algebra/ComplexModel.lean`, generic in `{I nI} [IndexType I nI]`:
  `Tensor.ofReal : R^[I] → K^[I]`, `Tensor.re`, `Tensor.im : K^[I] → R^[I]` and the `@[simp]`
  lemmas `Tensor.getElem_ofReal` (`(ofReal x)[i] = make x[i] 0`), `Tensor.getElem_re`,
  `Tensor.getElem_im`.
  **C check** (`lake env lean -c` of a scratch file outside the repository, `Float^[n] ↔
  Complex64^[n]` and `Float32^[n] ↔ Complex32^[n]`): each of `ofReal`, `re`, `im` compiles to one
  specialized `Buffer.ofUFn.loop` (`…_spec__0___redArg`) over `size_t` byte offsets, called after
  one `lean_alloc_sarray` of the result. Per element: one `memcpy` load of a `double`
  (`float`), one or two `memcpy` stores (`ofReal` writes `re` at `i << 4` and `0` at `+8`). No
  `lean_alloc_ctor`, `lean_box_float`, closure or `lean_apply` in the whole file (grep count 0), so
  the defaults are kept at `Complex64` and `Complex32` and no `@[implemented_by]` override is
  needed. Two small per-element costs remain, neither of which allocates: the index goes
  `size_t → Nat → size_t` (`lean_usize_to_nat`/`lean_unbox`, a scalar box, because `ArrayType.ofFn`
  passes a `Fin`), and `ofReal` reads its `0 : Float` from a once-cell (`lean_float_once`, a
  load and a predicted branch).
- **N25: definitional normalization in the one instance (s5).** `NumLean/Data/Tensor/HasFlatRepr.lean`
  has `def Tensor.flatLength (nI : Nat) : Nat → Nat | 1 => nI | nX => nI * nX` (a plain `def`),
  `@[simp] Tensor.flatLength_one : flatLength n 1 = n := rfl` and
  `Tensor.flatLength_eq_mul : flatLength nI nX = nI * nX` (not `@[simp]`), and
  `instHasFlatReprTensor : HasFlatRepr (Tensor X I) Ks (flatLength nI nX)`. The run-time bodies are
  unchanged (`readBlock`, `writeBlock … (nI * nX)`, `ArrayType.append`,
  `ArrayType.ofFnBlocks n (nI * nX)`); only the types and the proofs moved, through
  `flatLength_eq_mul` (and `ArrayType.get_congr` in `array_get_replicate`/`array_get_ofFn`). The
  tensor's own `size_data : … = nI * nX` is unchanged. Result: `Float^[I] ↦ nI`,
  `Float^[I, J] ↦ nI * nJ` (the index `I × J` has `nI * nJ` from `IndexType.instProd`, and the
  element is a scalar), `Float^[I] × Float^[J] ↦ nI + nJ`, and numerals evaluate (`3`, `12`, `7`),
  all by `inferInstance`/`rfl` (`Tests/FlatLength.lean`, which also has a SciLean-style
  `jac [HasFlatRepr X (Buffer Float) n] (f : X → Float^[n, n])` accepting
  `f : Float^[I] → Float^[nI, nI]`). Why this and not the alternatives:
  - a second high-priority instance `HasFlatRepr (Tensor K I) Ks nI` for scalar elements gives
    lengths (`nJ * 1` versus `nJ`) that are not defeq, so generic code specialized at a scalar `X`,
    such as `Tensor.curry : Tensor X (I × J) → Tensor (Tensor X J) I`, would produce a type that
    does not unify with the user's `Tensor (Float^[J]) I`;
  - a flat `IndexType` would change SciLean's `R^[n, n]` API and leave `n` unnormalized.
  Breakage was small: `Tensor.curry`/`uncurry` (`Data/Tensor/Reshape.lean`, `rw [x.size_data,
  flatLength_eq_mul, Nat.mul_assoc]`) and the `HasFlatRepr (K^[n]) Ks (n * 1)` line of
  `Tests/ComplexModelDiamonds.lean`, now `n`. **Residue:** a nested `Tensor (Float^[J]) I` has
  length `flatLength nI nJ`, which is `nI * nJ` by `flatLength_eq_mul`, not by `rfl` (`nJ` is a
  variable, so the match does not reduce). And a length written as `n * 1` no longer matches in
  instance search (`HasFlatRepr (K^[n]) Ks (n * 1)` fails to synthesize: `flatLength` is not
  unfolded at instance transparency), so downstream code that spells the old length must spell the
  normalized one. (Cosmetic, not checked: an inferred length may display as `Tensor.flatLength nI 1`
  instead of `nI`; they are definitionally equal and `flatLength_one` is `@[simp]`.)
- **Downstream-visible change (s5).** The length of `instHasFlatReprTensor` changed from
  `nI * nX` to `Tensor.flatLength nI nX`. It is `nI` at a scalar element, `nI * nX` otherwise, and
  equal to `nI * nX` by `Tensor.flatLength_eq_mul`. Code that names the instance's length or
  states `n * 1` must be updated (see `§ Downstream cleanup`).
- **Exit test (s7).** `Tests/ComplexModel.lean` has `hessenbergLike {R Rs} [RealModelOps R Rs]
  {K Ks} [ComplexModelOps R K Ks] (m n) (a b : K) : K^[m, n]` run by `#guard` at `Complex64` and
  `Complex32` with no explicit scalar, and `hessenbergLikeReal {R Rs} [RealModelOps R Rs]` at
  `Float` (no real-case instance, see above). `Tests/ComplexModelDiamonds.lean` checks
  `HasFlatRepr (K^[n]) Ks n` and `HasFlatRepr (K^[m, n]) Ks (m * n)` at a generic `K` and at
  `Complex64` under `synthInstance.maxHeartbeats 250`.
- **Binder-list audit (s6).** The only NumLean use of the long list on a generic scalar,
  `argMax` in `Benchmarks/ScalarCompareBenchmark.lean`, is now `{R Rs : Type} [RealModelOps R Rs]`
  with `x : R^[Fin n]`; the measured loop is unchanged. Grep of `NumLean/`, `Tests/`, `Benchmarks/`
  for `HasDefaultFlatRepr`/`ArrayType`/`HasFlatRepr` next to `RCOps R K` or `ROps R` found no
  other `K`/`Ks`/`nK` list. Shorter real-scalar lists `[ROps R] [ArrayType Rs R]
  [HasDefaultFlatRepr R Rs]` remain in `Rounding/LinearInterp.lean`, `Rounding/LogSumExp.lean` and
  `Data/Tensor/MaxEntry.lean` (no `HasFlatRepr`, no `K`; they are not the N23 pattern and are left
  as they are). The storage-generic binder lists stay: the classes
  `TensorRingOps`/`TensorType`/`LawfulRoundingComplexTensorRingOps`, the generic proofs in
  `Data/ArrayType/*`, and the `Tensor X I` instances and theorems in `Data/Tensor/*` and
  `Data/Tensor/Algebra/*` (`Ops`, `Lawful`, `ToRn`, `Rounding`, `View`). They are generic in an
  arbitrary storage `Ks` with storage scalar `K` and an element type `X`; the model instances are
  built from them, and `ComplexModelOps`/`RealModelOps` binders would narrow them.

## Phase 3: BLAS-1 fixed cost and fused kernels [done]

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
  operations (no per-operation copies). (Done: step 1 sufficed and step 2 was not needed; the
  contiguity test used by `copySlice` is now `Tensor.layoutContiguous` on the profile, which replaced
  `loopContiguous`.) Measure first: ns per call of `dot`/`axpy`/`•`/`+` at
  `n = 2, 16, 4096, 10^6` before the change, split into setup and loop if possible (record the
  allocations per call from the C), then after. Reproduce the L-BFGS pattern as a NumLean bench (a
  loop of `dot`/`axpy` at `Float^[2]`). Laws unchanged (the fast path is the same function).
- **SciLeanAMR 12 item 2, fused BLAS-1 kernels.** Over index ranges, each with an output argument
  (in place when exclusive): `axpy`, `xpay` (`y := x + a*y`), `scal`, `dot`, `norm2`, weighted dot,
  and the fused forms `r := r - a*Ad` together with `Σ r²w` and `Σ r²`, and `x += a*d`. A solver must
  not have to hand-write loops (float tuples boxed in every step, checked access). Each with its
  specification lemma (`get`-level, and the reductions as the sequential sum in the stated order:
  no reordering laws for floats). IR check per rule 2 and a bench against a hand-written loop
  (ratio ≤ 1.1). (Done: `axpyRange` (= `x += a*d`), `xpayRange`, `scalRange`, `dotRange`,
  `normSqRange`/`norm2Range`, `weightedDotRange` and `residualUpdateRange`, in
  `Data/Tensor/RangeKernels.lean` and `Data/ArrayType/Impl/RangeKernels.lean`; the PCG direction
  `d := r*w + β*d` is not provided. Benches and IR checks are in `### Phase 3 decisions`. The range kernels were removed in review round 1 (see `### Review round 1 decisions`).)

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; benches
recorded here (fast path: the small-`n` overhead removed or the remaining cost explained; fused
kernels within 10 % of hand-written loops); IR checks recorded. (The fused range kernels were removed in
review round 1; slice views serve SciLeanAMR 12.2 instead; see `### Review round 1 decisions`.)

### Phase 3 decisions

*Review round 1 superseded parts of these records (kept as history): the range kernels of s6–s9 were
removed, and `loopShape`/`loopStrides` (`LoopShape.lean`) were deleted in r3; see `### Review round 1
decisions`.*

**s1: baseline before any change** (no library code touched; commit `17fd3d0`, plus the bench).

- **Bench.** `Benchmarks/Blas1FixedCostBenchmark.lean`, target `lean_exe blas1FixedCostBenchmark`
  (`lake build blas1FixedCostBenchmark`). Rows: `x + y`, `a • x`, `Axpy.axpy a x y`, `inner Float x y`
  at `Float^[n]` for run-time `n ∈ {2, 16, 4096, 10^6}` (`n` is `literal + (runtimeOne - 1).toNat`) and
  at the literal type `Float^[2]`; each operation is a `@[noinline]` function of its own (`addOp`,
  `smulOp`, `axpyOp`, `innerOp`, and `…Op2` at `Float^[2]`) so that the C of one call can be read; each
  is paired with a reference (`refAxpy`, `refScal`, `refDot`: tail-recursive `USize` loop over
  `Tensor.uget`/`Tensor.uset`, the bound as a parameter, the arithmetic of `tensorAxpy`/`tensorScal`/
  `tensorDot` in the same order; `x + y` is `z[i] + 1 * y[i]` as `tensorAxpy 1 y x` is). Harness as in
  `TensorOpsBenchmark` (inputs outside the timed region, output threaded to the next repetition,
  `runtimeOne` constants, `reps` doubled until a trial takes ≥ 10 ms, checksum columns: operation and
  reference make the same number of repetitions and their checksums agree to the last digit) and
  `timePair` of `ForAllBenchmark` (the two bodies alternate run by run, 15 runs each, the order swapped
  every other run). The L-BFGS rows run `lbfgsDirection` (copied verbatim from
  `SciLean/Optimization/Internal/Impl/LBFGS.lean`, generic in `{R Rs} [RealModelOps R Rs] {X}
  [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]`, specialised at `Float^[2]` by the compiler) with a
  full ring of 5 and 10 pairs in `Array X` against `lbfgsDirectionFlat`, the same recursion with the
  reference loops (`refDot`, `refAxpy`, `refScal`); the gradient is shared with the closure, so the
  first update of each direction copies it, as in the descent loop.
- **Command and conditions.** `LD_LIBRARY_PATH=.lake/build/lib taskset -c 11
  .lake/build/bin/blas1FixedCostBenchmark` (one execution is ~8 s), on the i7-1280P laptop, CPU 11
  (odd P-core thread), 6 executions back to back by a gate script that waited for load < 6 (it was
  2.1–2.6 at every start), CPU 10 ≥ 90 % and CPU 11 ≥ 97 % idle over 3 s before each; `user` = `wall` in
  all six (no suspend). The table is, per body, the minimum over the six executions of the best trial
  (the P-core clock moves between executions: the operation at `n = 2` ranges over 106–145 ns, the
  reference over 4.0–5.4 ns, so only minima of both are comparable). Baseline binary: `/tmp/numlean-g1-p3/blas1FixedCostBenchmark.before`
  (with `/tmp/numlean-g1-p3/lib/libNumLeanNative.so`, `LD_LIBRARY_PATH=/tmp/numlean-g1-p3/lib`), built
  at `17fd3d0` + `Benchmarks/Blas1FixedCostBenchmark.lean` + the lakefile entry; a later step runs old
  and new alternately, or rebuilds the baseline with `git archive 17fd3d0`.
- **Before table** (ns per call; setup = operation − reference; the reference is the loop alone):

  | `n` | operation | operation | reference | setup | ratio |
  |---|---|---:|---:|---:|---:|
  | 2 | `x + y` | 106.5 | 4.0 | 102.5 | 26.6 |
  | 2 | `a • x` | 109.7 | 4.5 | 105.2 | 24.4 |
  | 2 | `Axpy.axpy a x y` | 108.4 | 3.8 | 104.6 | 28.5 |
  | 2 | `inner Float x y` | 108.7 | 7.0 | 101.7 | 15.5 |
  | 16 | `x + y` | 119.7 | 18.1 | 101.6 | 6.6 |
  | 16 | `a • x` | 121.9 | 14.6 | 107.3 | 8.4 |
  | 16 | `Axpy.axpy a x y` | 122.4 | 18.0 | 104.4 | 6.8 |
  | 16 | `inner Float x y` | 113.4 | 10.1 | 103.3 | 11.2 |
  | 4096 | `x + y` | 4436 | 4191 | 245 | 1.06 |
  | 4096 | `a • x` | 3036 | 3319 | −282 | 0.91 |
  | 4096 | `Axpy.axpy a x y` | 4235 | 4090 | 145 | 1.04 |
  | 4096 | `inner Float x y` | 4220 | 4883 | −663 | 0.86 |
  | 10⁶ | `x + y` | 1 329 738 | 1 254 507 | 75 231 | 1.06 |
  | 10⁶ | `a • x` | 785 706 | 871 487 | −85 781 | 0.90 |
  | 10⁶ | `Axpy.axpy a x y` | 1 150 578 | 1 125 483 | 25 095 | 1.02 |
  | 10⁶ | `inner Float x y` | 1 117 114 | 1 100 976 | 16 138 | 1.01 |
  | `Float^[2]` | `x + y` | 49.5 | 3.8 | 45.7 | 13.0 |
  | `Float^[2]` | `a • x` | 49.3 | 4.3 | 45.0 | 11.5 |
  | `Float^[2]` | `Axpy.axpy a x y` | 48.3 | 3.8 | 44.5 | 12.7 |
  | `Float^[2]` | `inner Float x y` | 106.8 | 4.3 | 102.5 | 24.8 |

  Reading: the setup is ≈ 100 ns per call at run-time `n`, independent of `n` and of the operation
  (three times the cost of the whole loop at `n = 16`, and the whole cost at `n = 2`). At the literal
  type `Float^[2]` the compiler folds the shape vector into a constant, which halves the setup (≈ 45 ns)
  for `+`, `•` and `axpy`, but not for `inner` (≈ 102 ns: `Tensor.dot` is specialised, not inlined, and
  nothing folds). The rows with ratio < 1 at `n ≥ 4096` are not a negative setup: operation and reference
  run the same loads, multiply and add (`dotStrided` counts a `count` down, `refDotLoop` compares with
  `stop`; neither has a bounds check, both are unboxed `double` loops in the C), so ±14 % there is the
  difference of two tight loops of the same kind (loop control and code placement; not investigated
  further), and the setup is only measurable at small `n`. The loop-only cost is therefore known to
  about ±15 % at `n ≥ 4096`, the setup to a few ns at `n ≤ 16`.
- **L-BFGS pattern** (`Float^[2]`, ns per direction, same table conventions):

  | pairs | `lbfgsDirection` (generic) | flat loops | setup | ratio |
  |---|---:|---:|---:|---:|
  | 5 | 2061 | 230 | 1831 | 9.0 |
  | 10 | 3979 | 462 | 3517 | 8.6 |

  A direction makes `4m + 2` generic calls (`dot` and `axpy` for each pair in both loops, `γ • q`,
  `-r`): 22 and 42, and 1831/22 = 83 ns, 3517/42 = 84 ns of setup per call, which is the setup of the
  table at `Float^[2]` (10 `dot`s at ≈ 102 ns and 12 other calls at ≈ 45 ns would give 1560 ns; the
  remainder is not attributed). The specialised `lbfgsDirection`
  of the C (`lbfgsDirection … benchLbfgs_spec__0`) has no `lean_apply`: the instance arguments are
  specialised, so the whole cost is the setup of the tensor calls. In SciLean's `optim.lbfgs` the ratio is
  only 0.19/0.137 because the line search and the function evaluations are in both.
- **Allocations and setup calls per call**, from `.lake/build/ir/Benchmarks/Blas1FixedCostBenchmark.c`
  (with `NumLean/Data/HTuple/Basic.c` and `NumLean/Data/Tensor/LoopShape.c` for the callees outside the
  bench). The setup of every operation is the same sequence (`tensorAxpyImpl`, `tensorScalImpl`,
  `tensorDotImpl`: `shape.toVector.map`, `loopShape`, the stride `toVector.map`, `loopStrides`, then the
  `…Rec` kernel); a heap object is `lean_alloc_ctor`, `lean_mk_empty_array_with_capacity` or
  `lean_box_usize` (the elements of an `Array USize` are boxed, and each `lean_box_usize` allocates):
  - **Run-time `n`** (`addOp`, `smulOp`, `axpyOp`, `innerOp`): one `lean_obj_once` read of the identity
    layout (its stride) and 3–4 more once-cells (`1.0`, the rank, the offset `0`, a flag; 5
    in `addOp`/`innerOp`, 4 in `smulOp`/`axpyOp`); `lean_alloc_ctor(1, 1, 0)` (the `HTuple` leaf holding
    `n`); `HTuple.toVector` twice (shape: `lean_mk_empty_array_with_capacity(1)` + `lean_array_push`;
    stride: the same, from the once-cell layout); `Array.mapMUnsafe` twice (`Nat → USize`, one
    `lean_box_usize` per vector, in place); `Tensor.loopShape`, `Tensor.loopStrides` (no allocation, a
    `lean_nat_dec_eq` on the rank); then `axpyRec`/`scalRec`/`dotRec` (specialised at `Float` in the bench)
    reads `shape[dim]!`, `xStrides[dim]!`, `yStrides[dim]!` through `lean_array_fget_borrowed` +
    `lean_unbox_usize` behind `dim < r` and `dim + 1 < r` tests (`lean_nat_add`, `lean_nat_dec_lt`; the
    `foldRcoNativeLoop` branch for outer axes and `l_outOfBounds` are not taken) and calls the loop
    `axpyStrided`/`scalStrided`/`dotStrided` (tail-recursive on `USize`, unboxed `double`; `axpyStrided`
    and `scalStrided` call `lean_copy_byte_array` only if the storage is shared, which it is not in the
    bench). **5 heap objects per call**: 1 leaf, 2 arrays, 2 boxed `USize`; all freed at the end of the
    call (`lean_dec_ref` of the two vectors).
  - **Literal `Float^[2]`**, `addOp2`, `smulOp2`, `axpyOp2`: the shape vector is a once-cell constant
    (`addOp2___closed__4`, no leaf, no `toVector`, no `mapMUnsafe`); the stride is still built:
    `HTuple.toVector` (1 array) + `Array.mapMUnsafe` (1 `lean_box_usize`) + `loopStrides`; the same
    `axpyRec`/`scalRec` and loop. **2 heap objects per call**, 5–6 once-cells.
  - **`innerOp2`** (`Float^[2]`): `Tensor.dot` specialised and not inlined, with the same sequence as at
    run-time `n` (leaf, 2 × `toVector`, 2 × `mapMUnsafe`): **5 heap objects per call**, then `dotRec` and
    `dotStrided`.
  - Nothing in these functions is removed by the compiler: the vectors are heap `Array`s, which Lean
    never scalar-replaces (Phase 3 text).
- **Not done here** (later steps): any change to the library; the fixes, the after-table and the C check
  of the fast path.

**s2: profile-specialized layout traversal; the BLAS-1 kernels ported** (owner's step 1, "specialize
first").

- **Module.** `NumLean/Data/Tensor/LayoutWalk.lean`: `Tensor.walk1` (one layout) and `Tensor.walk2` (two
  layouts) run the index space of a shape and call `body` (the strided kernel of the last leaf) with
  the offsets, the strides and the count. The recursion is on the profile: `walk1Rec`/`walk1Then` and
  `walk2Rec`/`walk2Then` (two mutual blocks, `@[specialize body p]` and `@[specialize body p q]`),
  with the table of the step (`walk2Then (.prod a b) q` regroups to `walk2Then a (.prod b q)`, a
  `.unit` group is one element of stride 0). Extents, offsets and strides are read from the `HTuple`s;
  no `Vector`, no `Array`. Order unchanged: leaves left to right, outer axes first, the strided loop on
  the last leaf, so reductions add as before.
- **Inline entry, not `walk2` inside the mutual block.** The step text has `walk2` itself mutually
  recursive with `walk2Then` and `@[inline]`. The compiler never inlines a function of a mutual block
  (`markRecDecls` marks every function applied inside the block as recursive, and `inlineCandidate?`
  refuses recursive declarations unless `inline_if_reduce`), so the entries `walk1`/`walk2` are
  separate `@[inline]` non-recursive functions with the first `match`, and the recursion is
  `walk1Rec`/`walk2Rec`. Checked in a scratch (`/tmp/numlean-g1-p3/s2/mut/MutInline.lean`): with
  `@[inline]` on the function inside the mutual block, a rank-1 call keeps a call of it with a
  `lean_alloc_closure` for `body`, the `.leaf m` node and a boxed `Float` result.
- **Port.** `ArrayType.tensorSumImpl` (`walk1`, body `sumStrided`), `tensorDotImpl` (`walk2`,
  `dotStrided`), `tensorAxpyImpl` (`walk2`, `axpyStrided`), `tensorAxpySelfImpl` (`walk2`,
  `axpySelfStrided`), `tensorScalImpl` (`walk1`, `scalStrided`), `tensorMulImpl` (`walk2`,
  `mulStrided`); offsets `xmap.offset.toScalar.toUSize`, strides `xmap.stride` as they are. The six
  `…Rec` loops are deleted; gemv, ger, gemm and `mulAddRec` keep `loopShape`/`loopStrides` (later step; both functions were deleted in review round 1, r3, see `### Review round 1 decisions`).
  Signatures of the `…Impl`s and of the logical definitions unchanged, so no law changed.
- **Test.** `Tests/LayoutWalkKernels.lean` (in `lake exe tests`): the six kernels at `Buffer Float` and
  the generic loops at `Buffer Complex64` (`ArrayType.tensor*`, dot included) against the `Vector`
  model with `==`, on `hp()`, `hp(•)`, `hp(•,•)`, `hp(•,•,•)`, `hp((•,•),•)`, `hp((),•)`, `hp(•,())`;
  nonzero offsets, strides ≠ 1, a column-major (transposed) source, a source with a stride-0 axis
  (sum, dot, axpy, mul), disjoint stride-2 slices for `tensorAxpySelf`. Mutation check: with
  `yOff + i * xs` instead of `yOff + i * ys` in `walk2Then` the test fails (`Float64 hp(•,•) dot`).
- **C check.** Scratch `/tmp/numlean-g1-p3/s2/CCheck.lean`, `lake env lean --root=/tmp/numlean-g1-p3/s2
  -c CCheck.c CCheck.lean`, functions as in the s1 bench (`@[noinline]` `addOp`, `smulOp`, `axpyOp`,
  `innerOp` at run-time `n`, `…Op2` at `Float^[2]`, `viewAddOp` = `(A[1:5, 2:8]& + B).data` at
  `Float^[6, 10]`/`Float^[4, 6]`), plus `axpy2D`/`dot2D` (`ArrayType.tensorAxpy`/`tensorDot` at `h(m, n)`
  with the layouts as arguments) and `sum3L` (`tensorSum` at `h((a, b), c)`). In none of the
  specialized functions: an array allocation, `HTuple.toVector`, `Array.mapMUnsafe`, `loopShape`,
  `loopStrides`, `lean_alloc_closure`, `lean_apply` or `lean_box_float` (the `lean_box_float`s of the
  file are all in `___boxed` wrappers, which are not on the call path).
  - **Rank 1, run-time `n`** (`addOp`, `smulOp`, `axpyOp`, and `Tensor.dot` specialised for
    `innerOp`): one `lean_obj_once` of the identity layout, 3 `lean_ctor_get` and a `lean_usize_of_nat`
    for its stride, the once-cell offset `0`, `lean_usize_of_nat n` (`inner`: `lean_nat_mul nI nX`
    first), then **one call** of the specialised `axpyStrided`/`scalStrided`/`dotStrided` (tail-recursive
    `USize` loop, unboxed `double`). **0 heap objects per call** (before: 5).
  - **`Float^[2]`**: the same with the count the constant `2`; `innerOp2` too (before: 5 objects, now 0).
  - **Rank 2, `axpy2D`/`dot2D`**: `walk2Then` specialised at `(hp(•), hp(•))` reads the row extent and
    the two row strides and runs the row loop (`foldRcoNativeLoop`, `USize` offsets), each row a call of
    the specialised `walk2Rec` at `hp(•)` (5 `lean_ctor_get`, 3 `lean_usize_of_nat`) and of the strided
    kernel. The caller builds the run-time shape nodes `.leaf m`, `.leaf n` (2 objects; the compiler
    reuses the layout's offset cells for them when they are exclusive).
  - **Rank-2 view `viewAddOp`**: `View`'s `+` calls `tensorAxpy` at `jshape.prod h(nX)` = `h((4, 6), 1)`,
    a left-nested rank 3 whose last leaf is the element axis (`nX = 1`). The code is one regrouping
    (3 `lean_alloc_ctor(2, 4, 0)`: the `.prod b q` nodes of the shape and the two stride tuples; the
    compiler tries to reuse the input cells, which fails because the shape is a closed constant), a loop
    over 4, a loop over 6 and the strided kernel with count 1. Before the call, the view builds its
    layouts at run time (`toView` 1 object, `FinHTupleMap.pair`, `HTupleMap.comp`), unchanged here.
  - **`sum3L`** (`h((a, b), c)` at run time): the caller builds `.leaf a`, `.leaf b`, their `.prod` and
    `.leaf c` (4 objects); the regrouping builds 2 (shape, strides); then two loops and `sumStrided`.
- **What remains per call.** Reads of the layout fields (offset and stride `Nat`s through
  `lean_ctor_get` + `lean_usize_of_nat`; per row again for the inner leaf); the `HTuple` nodes of a
  run-time shape built by the caller (none at rank 1: the inline entry matches them away; `.leaf` per
  axis at rank ≥ 2, plus the inner `.prod` of a left-nested group); one regrouping node per tuple
  (shape and each stride tuple) for each left-nested `.prod`. For views, the `nX = 1` element axis makes
  the innermost kernel run with count 1: a property of `View`'s shapes (`jshape.prod h(nX)`), not of
  the walk; not changed here.

**s3: measurement after the port; the rank-1 path (owner's step 2) is not needed.**

- **Conditions.** The bench is the file of s1, unchanged (`cmp` against the saved copy), rebuilt at
  `b6650e3` (`lake build blas1FixedCostBenchmark`; the binary and its `libNumLeanNative.so` are saved in
  `/tmp/numlean-g1-p3/after/`, the baseline of s1 in `/tmp/numlean-g1-p3/`). 8 rounds, in each round the
  baseline and the new binary one after the other, the order swapped every round, each execution
  `LD_LIBRARY_PATH=<its lib> taskset -c 11 <binary>` after the same gate as in s1 (load < 6, it was
  2.8–5.4 at the starts; CPU 10 ≥ 90 % and CPU 11 ≥ 97 % idle over 3 s); `user` ≈ `wall` in all 16. The
  P-core clock moved between rounds (the baseline `x + y` at `n = 2` ranges over 98–150 ns), so the tables use
  the minimum over the 8 rounds of each body's best trial, as in s1; the last column is the median over
  the rounds of the paired ratio after/before (the two executions of a round are back to back).
- **After table** (ns per call; `ref` is the hand-written loop in the same, new binary, the same code
  as in s1; remaining setup = after − ref):

  | `n` | operation | before | after | ref | remaining setup | after/ref | paired after/before |
  |---|---|---:|---:|---:|---:|---:|---:|
  | 2 | `x + y` | 98.0 | 6.4 | 3.9 | 2.5 | 1.64 | 0.07 |
  | 2 | `a • x` | 96.7 | 5.5 | 4.1 | 1.4 | 1.34 | 0.06 |
  | 2 | `Axpy.axpy a x y` | 97.8 | 5.9 | 3.8 | 2.1 | 1.55 | 0.06 |
  | 2 | `inner Float x y` | 94.5 | 7.8 | 6.4 | 1.4 | 1.22 | 0.08 |
  | 16 | `x + y` | 103.7 | 18.8 | 17.3 | 1.5 | 1.09 | 0.18 |
  | 16 | `a • x` | 108.8 | 21.1 | 14.1 | 7.0 | 1.50 | 0.18 |
  | 16 | `Axpy.axpy a x y` | 110.7 | 20.8 | 17.3 | 3.5 | 1.20 | 0.19 |
  | 16 | `inner Float x y` | 100.6 | 14.4 | 9.6 | 4.8 | 1.50 | 0.14 |
  | 4096 | `x + y` | 3 878 | 3 801 | 3 755 | 46 | 1.01 | 0.99 |
  | 4096 | `a • x` | 2 643 | 2 824 | 2 950 | −126 | 0.96 | 1.07 |
  | 4096 | `Axpy.axpy a x y` | 3 880 | 3 770 | 3 775 | −5 | 1.00 | 0.98 |
  | 4096 | `inner Float x y` | 3 820 | 3 735 | 3 711 | 24 | 1.01 | 0.98 |
  | 10⁶ | `x + y` | 1 001 654 | 966 283 | 974 117 | −7 834 | 0.99 | 0.99 |
  | 10⁶ | `a • x` | 643 223 | 763 448 | 744 317 | 19 131 | 1.03 | 1.16 |
  | 10⁶ | `Axpy.axpy a x y` | 977 782 | 974 412 | 982 672 | −8 260 | 0.99 | 1.00 |
  | 10⁶ | `inner Float x y` | 920 952 | 933 199 | 929 892 | 3 307 | 1.00 | 1.02 |
  | `Float^[2]` | `x + y` | 45.6 | 5.1 | 3.7 | 1.4 | 1.38 | 0.11 |
  | `Float^[2]` | `a • x` | 45.1 | 4.2 | 4.1 | 0.1 | 1.02 | 0.10 |
  | `Float^[2]` | `Axpy.axpy a x y` | 43.7 | 5.0 | 3.7 | 1.3 | 1.35 | 0.12 |
  | `Float^[2]` | `inner Float x y` | 95.2 | 7.8 | 4.1 | 3.7 | 1.90 | 0.08 |

  The setup of ≈ 100 ns (≈ 45 ns at `Float^[2]`, 102 ns for its `inner`) is down to 1.4–3.7 ns at
  `n = 2`; the new calls cost 4–8 ns at `n = 2` and 14–21 ns at `n = 16`, 12–18× and 5–7× faster than
  before. The `inner` at `Float^[2]` no longer differs from the other three.
- **`n = 4096` and `10^6`: the loop is unchanged.** The strided kernels are the same functions as before.
  Their machine code in the two binaries (`objdump -d --disassemble=<kernel>` of `axpyStrided`,
  `scalStrided`, `dotStrided`, addresses stripped) is identical except for the jump targets; only the
  placement differs (the loop of `scalStrided` starts at offset `0x10` of its 64-byte line in the baseline,
  at `0x20` now). After/before is 0.97–1.07 at `n = 4096`, 0.96–1.02 at `10^6` for `+`, `axpy`, `inner`
  (best of 8 and median of the pairs). The one outlier is `a • x` at `10^6`: 1.19 (best) and 1.16 (median
  of the pairs). Against the reference of the same execution that is 0.85–0.89 for the baseline's kernel
  (in all 8 rounds) against 0.98–1.03 for the new one, while the reference
  rows of the two binaries agree (744 against 747 µs). The kernel is the same instructions, so this is
  the placement of a memory-bound loop (see the benchmarking notes), not a slower loop; I have not
  forced the placement to confirm it.
- **L-BFGS direction** (`Float^[2]`, ns per direction): 5 pairs 1839 → 274 (flat loops in the same binary
  221: ratio 1.24, was 9.0); 10 pairs 3528 → 474 (flat 411: ratio 1.15, was 8.6). The generic
  `lbfgsDirection` takes 6.7× and 7.4× less time; the remaining ≈ 52 and ≈ 62 ns per direction are 1.5–2.4 ns
  for each of the 22 and 42 generic calls. SciLean measured 0.19 ms against 0.137 ms (1.39) for the whole
  optimization, where the line search and the function evaluations are in both; the direction alone
  is now within 15–24 % of flat loops.
- **The C of the four operations** (`.lake/build/ir/Benchmarks/Blas1FixedCostBenchmark.c` at `b6650e3`;
  `…/after/Blas1FixedCostBenchmark.after.c`). No `lean_alloc_*`, no `lean_box_usize`, no
  `HTuple.toVector`, `Array.mapMUnsafe`, `loopShape`, `loopStrides`, no closure, no `lean_apply`, in the
  operation at either size. `addOp` (run-time `n`; `smulOp`, `axpyOp` are the same without the constant
  `1.0` / with the scalar argument):
  ```c
  v_map = lean_obj_once(&addOp___closed__0, …);          // Layout.id, a constant
  v_stride = lean_ctor_get(v_map, 1);
  v_value = lean_ctor_get(v_stride, 0);  v_value2 = lean_ctor_get(v_value, 0);
  v_one = lean_float_once(&addOp___closed__1, …);         // 1.0
  v_off = lean_usize_once(&addOp___closed__2, …);         // offset 0
  v_s = lean_usize_of_nat(v_value2);  v_cnt = lean_usize_of_nat(v_n);
  return axpyStrided___at___addOp_spec__0(v_one, y, v_off, v_s, z, v_off, v_s, v_cnt);
  ```
  At `Float^[2]` the count is `((size_t)2ULL)`. `innerOp`/`innerOp2` call the specialised
  `Tensor.dot` (not inlined: `lean_unsigned_to_nat(1u)` for `nX`, `n` or `2` for `nI`), which does the
  same reads, `lean_nat_mul(nI, nX)` (a multiplication of small naturals, `lean_dec` after the
  `lean_usize_of_nat`), the once-cell `0.0`, and one call of `dotStrided`.
  **What still happens per call besides the loop:** one once-cell read of the identity layout
  and the loads of its stride (3 `lean_ctor_get`, 1 `lean_usize_of_nat`); the constants (offset, scalar
  `1.0`) from once-cells (a flag test each); `lean_usize_of_nat n`; for `inner` the call of the dot
  wrapper and `nI * nX`; the call of the strided kernel (tail-recursive, unboxed `double`) with its
  prologue and, in the kernels that write (e.g. `scalStrided`), one exclusivity test per element (`cmpl $1,(%rax)`)
  as before. Nothing depends on the rank beyond the `match`, which is gone at a literal rank 1.
- **Decision on step 2: not needed.** The specialised rank-1 code is what step 2 would write: it reads
  the offset and the single stride from the layout record (the C above) and calls the strided kernel
  directly, with no vector, no allocation and no per-operation copy (the six `…Impl`s share
  `Tensor.walk1`/`walk2`). The remaining cost is 1.4–3.7 ns at `n = 2` (a few ns, within 10 % of the
  call) and, at `n = 16`, 1.5 ns for `+`, 3.5 ns for `axpy`, 4.8 ns for `inner` (the dot wrapper call and
  `nI * nX` at a run-time size, which a rank-1 path would still compute) and 7.0 ns for `a • x`. The
  last is not setup: the path before the kernel is the same reads for `+` and `•` (and `+` is at
  1.09), the extra is absent at `n = 2` (1.4 ns) and at `4096`, and the kernel `scalStrided` is
  unchanged by this phase. I did not find its cause (a candidate: the exit of the `n`-iteration loop
  of `scalStrided`, a general-stride loop, against the unit-stride `refScalLoop`; not measured), and no
  change of the operation's setup can remove it. A `stride == 1` test that selects a unit-stride kernel
  would be a change of the kernels, not of the setup; it was not made, and the loops at `n ≥ 4096` are
  at the reference already.
- **Outside this phase.** The native `Complex64` `dot`, `gemv` and `gemm`
  (`NumLean/Data/Scalars/Complex64/Impl/TensorAlgebra.lean`, `tensorDotNative`, `tensorGemvNative`,
  `tensorGemmNative`) still build their descriptor `Array Nat` on every call (`Array.emptyWithCapacity`,
  `pushIndex`, `pushStrides`, and the native kernel then reads it); the fast path of this phase is
  checked at `Float`. The generic gemv, ger and gemm loops (`gemvRowsRec` etc.) also still use
  `loopShape`/`loopStrides`.

**s4: the matrix kernels (gemv, ger, gemm) on the profile traversal.**

- **Port.** `ArrayType.tensorGemvImpl`, `tensorGerImpl` and `tensorGemmImpl` walk their row group with
  `Tensor.walk2` and nest the other groups inside the bodies, never in a continuation:
  - gemv: `walk2` over the rows (`A` row strides, `y` strides), body `gemvRowsStrided`, which for each
    of its `count` rows sums the column group with `mulAddWalk` (an `@[inline]` `walk2` with body
    `mulAddStrided`, `A` column strides and `x` strides, from `zero`) and writes
    `alpha * acc + beta * y[i]`;
  - ger: `walk2` over the rows (`x`, `A` rows), body `gerRowsStrided`: per row `ax := alpha * x[i]`,
    then a `walk2` over the columns (`y`, `A` columns) with body `gerColsStrided`;
  - gemm: `walk2` over the rows (`A` I, `C` I), body `gemmRowsStrided`: per row a `walk2` over the
    columns (`B` J, `C` J) with body `gemmColsStrided`, which per entry sums the `k` group with
    `mulAddWalk` (`A` K, `B` K) and writes `alpha * acc + beta * C[i, j]`.
  The order is the old one (rows outer, columns, then the `k` sum; leaves left to right; the old
  `for_all` over the last row axis of `gerRowsRec`/`gemmRowsRec` is now the count-down of
  `gerRowsStrided`/`gemmRowsStrided`, the same indices in the same order). Each helper that holds a
  nested walk is specialized on the inner profile: `@[specialize rc]` (`gemvRowsStrided`,
  `gerRowsStrided`), `@[specialize rk]` (`gemmColsStrided`), `@[specialize rj rk]`
  (`gemmRowsStrided`); instance arguments are always specialized, so naming the profile does not lose
  the storage. `gemvRowsStrided` and `gemmColsStrided` keep their names with new arguments
  (`Shape`/stride `HTuple`s of the inner group instead of `Vector USize`); `gerRowsStrided`,
  `gemmRowsStrided` and `mulAddWalk` are new; the six `…Rec` matrix loops are deleted
  (`### Removed names`). Signatures of the `…Impl`s and of the logical definitions, and the laws,
  unchanged. `Impl/TensorAlgebra.lean` no longer imports `LoopShape` and uses no `loopShape`,
  `loopStrides` or `toVector` (`LoopShape` stayed for `copySlice` until s5). This
  closes the last item of s3's "Outside this phase" list that is in this file (the native `Complex64`
  descriptor arrays remain).
- **Test.** `Tests/LayoutWalkKernels.lean`, `runMatrix` at `Buffer Float` and at `Buffer Complex64`
  (generic `ArrayType.tensorGemv/Ger/Gemm`, not the native kernels), exact `==` against
  `Vector.tensorGemv/Ger/Gemm`. Each group (rows, columns, `k`) is `h()`, `h(3)`, `h(4)` or
  `h(2, 3)`/`h(2, 2)`, embedded in a larger grid by an injective map with nonzero offsets and strides
  ≠ 1 (`s1` pairs); matrices are the row-major or column-major (transposed) linearization of the
  product grid composed with the pair of embeddings. gemv/ger: rows × columns `h(2,3) × h(4)`,
  `h(3) × h(2,2)`, `h(2,3) × h(2,2)`, `h() × h(4)`, `h(3) × h()`, `h() × h()`, each with a
  row-major and a transposed `A` (gemv) and a row-major and a column-major `x`; gemm: `(i, j, k)` =
  `(h(2,3), h(4), h(2,2))`, `(h(3), h(2,2), h(4))`, `(h(3), h(4), h())`, `(h(), h(3), h(2,3))`,
  `(h(4), h(), h(3))`, each with a transposed `A` and then a transposed `B`. Mutation check: swapping
  the `A` and `B` `k` strides in `gemmColsStrided` fails `Float64 i h(2,3) j h(4) k h(2,2) gemm
  transposed A`. `Tests/RankZeroKernels.lean` passes unchanged.
- **C check.** Scratch `/tmp/numlean-g1-p3/s4/c/CCheck4.lean` (`@[noinline]` `matVecOp` =
  `Tensor.matVecMul` at `Float^[m, n]`, `matMulOp` = `Tensor.matMul` at `Float^[m, k]`, `Float^[k, n]`),
  `lake env lean --root=/tmp/numlean-g1-p3/s4/c -c`. At rank-1 groups the walks vanish into their
  inline entries: gemv is the specialized `gemvRowsStrided` (tail-recursive row loop: the column
  extent and the two column strides read from their `.leaf` nodes, 5 `lean_ctor_get` + 3
  `lean_usize_of_nat`, then one call of `mulAddStrided`, then `alpha * acc + beta * y[i]` in unboxed
  `double`, `uset`); gemm is `gemmRowsStrided` (row loop, the same reads for the `j` group, one call of
  `gemmColsStrided` per row) and `gemmColsStrided` (column loop, the reads for the `k` group, one call
  of `mulAddStrided` per entry). No `Array`, `toVector`, `loopShape`, `loopStrides`,
  `lean_alloc_closure`, `lean_apply` or `lean_box_float` in any of them (`lean_box_float` only in the
  `___boxed` wrappers). Per call outside the loops, both operations build their row-major layouts at
  run time (`matVecMul`: `.leaf nI`, `.leaf nJ`, their `.prod` for `HTupleMap.rowMajorMap`; `matMul`:
  three leaves and three `.prod`s for the three `rowMajorMap`s) and the output (`Tensor.replicate`):
  `Data/Tensor/Algebra/VMul.lean`, unchanged here. Remaining per row (gemv) or per entry (gemm): the
  re-reads of the inner group's extent and strides (loop-invariant, not hoisted by the compiler).
- **Regression bench.** `tensorOpsBenchmark` (unchanged source), before = binary built at `c1ad155`
  (`/tmp/numlean-g1-p3/s4/tensorOpsBenchmark.before`), after = this step
  (`…/tensorOpsBenchmark.after`), same `libNumLeanNative.so`; 6 rounds, before and after alternately
  (order swapped every round), `taskset -c 11`, each run gated as in s1 (load < 6, CPU 10 ≥ 90 % and
  CPU 11 ≥ 97 % idle over 3 s; script `/tmp/numlean-g1-p3/s4/alt.sh`). Other jobs on the machine
  pushed the load to 13–17 between runs, and rounds 3–4 were disturbed after their start (before
  r3/r4 and after r4 took 36–39 s wall instead of 28–31 s), so the comparison is on the minima. µs per
  call, best trial of each round (7 trials), checksums equal in all 24 runs:

  | row | before (r1–r6) | after (r1–r6) | min before | min after | after/before |
  |---|---|---|---:|---:|---:|
  | `Float matVecMul` 256 | 79.5, 84.0, 108.2, 145.9, 79.2, 89.2 | 73.3, 73.3, 73.5, 107.9, 76.1, 79.1 | 79.2 | 73.3 | 0.93 |
  | `Float matMul` 128 | 3208, 3477, 5176, 7554, 3215, 3460 | 3110, 3119, 3123, 4196, 3156, 3344 | 3208 | 3110 | 0.97 |

  Per round (after/before of the minima): matVecMul 0.92, 0.87, 0.68, 0.74, 0.96, 0.89; matMul 0.97,
  0.90, 0.60, 0.56, 0.98, 0.97. Not slower in any round. The gemv gain (≈ 6 µs, 7 %) is the old per-row
  `mulAddRec` (`Vector` reads `shape[dim]!`, `dim + 1 < r` tests on `Nat`) replaced by a direct call
  of `mulAddStrided`; gemm's inner sums are 128 long, so the same saving is ≈ 3 %.

**s5: the `TensorType` and scatter kernels on the traversal; the contiguity test on the profile.**

- **Port.** `copySliceImpl`, `copySliceSelfImpl` and `swapSliceSelfImpl`
  (`NumLean/Data/ArrayType/Impl/TensorType.lean`) and `tensorScatterAddImpl`
  (`NumLean/Data/ArrayType/TensorScatter.lean`) call `Tensor.walk2` with the bodies `copyStrided`,
  `copyStridedSelf`, `swapStrided` and `scatterStrided` (in the same argument order as the earlier
  ports). Deleted: `copySliceRec`, `copySliceSelfRec`, `swapSliceSelfRec`, `scatterRec`. Signatures and
  laws unchanged.
- **Contiguity.** `Tensor.layoutCount` and `Tensor.layoutContiguous` in `LayoutWalk.lean`: the product of
  the extents (`USize`, wrapping like the old count) and the old test, walking the leaves from the last
  one (extent `1`: skipped whatever the stride; otherwise the stride must equal the product of the later
  extents). Each is an `@[inline]` entry (the first `match`, as `walk1`/`walk2`) over a
  `@[specialize p]` recursion (`layoutCountRec`, `layoutContiguousRec`); the entry matters: without it
  the C kept one `lean_alloc_ctor` for the `.leaf n` node of a run-time shape and two calls. The
  contiguous nonempty case is still one `ArrayType.copyRange`; an empty shape takes the loop.
- **`layoutGatherImpl`** (`Impl/TensorType.lean`, used by `View.extractImpl`) kept `loopShape` and
  `loopStrides` in this step: its per-block offset split (`layoutBlockBase`) divided the block number by
  the extents of the axes by index. Review round 1 (r3) ported it to `walk1` and deleted
  `layoutBlockBase` and `LoopShape.lean` (`### Review round 1 decisions`). It is the only user in `NumLean/` (the
  descriptor arrays of the native and OpenCL kernels use them outside). `loopCount`,
  `loopContiguousFrom` and `loopContiguous` are deleted from `LoopShape.lean` (no shims; listed in
  `### Removed names`); the module and `Interfaces/README.md` ("Run-time fast paths") describe the new
  test.
- **Tests.** `Tests/LayoutWalkKernels.lean` now also runs, on every profile of the file at `Buffer Float`
  and `Buffer Complex64` and compared with `==` with the `Vector` references: `copySlice` (strided
  source, broadcast source), `copySliceSelf`, `swapSliceSelf`, `tensorScatterAdd` (and into a
  stride-0 destination, where destinations repeat and accumulate in order); `layoutCount` and
  `layoutContiguous` of all five layouts per case against a `List Nat` reference; `runContiguous`
  (row-major blocks at offsets, rank 0 to 3, nested, unit factors, `layoutContiguous` must say yes for
  the blocks, and the column-major source, which is not contiguous from rank 2 on, is copied by the loop); `runRaw` (raw shapes and strides with
  the expected answer: extents `1` with any stride, wrong middle or outer strides, empty extents,
  nested products, unit factors). Mutation check: dropping the `n == 1` skip in
  `layoutContiguousRec` fails `layoutContiguous (1) stride 7` (the first version of the test did not
  catch it, since the row-major blocks with an axis of `1` have the contiguous stride; `runRaw` was added
  for that). `CopySliceContiguous`, `CopyInto`, `RankZeroKernels`, `BucketScatter` pass unchanged;
  `lake build NumLeanAll Tests` has no warnings and `lake exe tests` passes.
- **C check** (scratch `/tmp/numlean-g1-p3/s5/CCheck5.lean`,
  `lake env lean --root=/tmp/numlean-g1-p3/s5 -c CCheck5.c CCheck5.lean`; `@[noinline]` functions
  `copyIntoOp` (`CopyInto.copyInto` at `Float^[n]`, run-time `n`), `copyIntoOp2` (`Float^[2]`),
  `copy1D`, `copy2D` (`ArrayType.copySlice` with the layouts as arguments), `copySelf2D`, `swap2D`,
  `scatter2D`). In none of the functions: `HTuple.toVector`, `Array.mapMUnsafe`, `loopShape`,
  `loopStrides`, an array, a closure, `lean_apply` or `lean_box_float`.
  - **`copyInto` at `Float^[n]`: the contiguous case is one `memcpy` after the layout reads.** The body is
    the read of the identity layout (`lean_obj_once`, `lean_ctor_get` of its stride),
    `lean_usize_of_nat n`, the tests `count != 0` (`lean_usize_dec_eq`), `n == 1 || stride == 1` for the
    source and the same for the destination (inlined; no call, no allocation), then
    ```c
    v_b = dst; if (!lean_is_exclusive(b_)) b_ = lean_copy_byte_array(b_);
    __builtin_memcpy(lean_sarray_cptr(b_) + off, lean_sarray_cptr(x) + off, count * 8);
    ```
    (the copy of `dst` only if it is shared). Else the call of the specialised `copyStrided`. At
    `Float^[2]` the same, the count `2` folded (`memcpy` of 16 bytes). The one `lean_alloc_ctor`
    of the product copy `copyIntoPair` is the pair itself.
  - **Strided `copySlice`.** Rank 1 (`copy1D`): the reads of the two offsets and strides, the same
    tests (no allocation), then `copyStrided` or the `memcpy`. Rank 2 (`copy2D`, layouts as arguments):
    the row loop `walk2Then` (specialised, `USize` offsets, one `copyStrided` per row) when the
    layouts are not contiguous; the contiguity test runs on the profile (`layoutCountRec`,
    `layoutContiguousRec`, specialised, no allocation) and the `memcpy` when both pass. The caller
    builds the run-time shape `h(m, n)` (3 small `HTuple` nodes: `lean_alloc_ctor` ×3, as in the
    s2 rank-2 check), which is not the kernel's.
  - `copySelf2D`, `swap2D`, `scatter2D`: `walk2Then` around `copyStridedSelf`, `swapStrided`,
    `scatterStrided`, as the BLAS-1 kernels.

**s6: range kernels `axpyRange`, `xpayRange`, `scalRange` (SciLeanAMR 12.2, part 1).** *Superseded: the range kernels were removed in review round 1 (see `### Review round 1 decisions`); record kept as history.*

- **API choices.** `NumLean/Data/Tensor/RangeKernels.lean`, namespace `NumLean.Tensor`, binders
  `{Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] {n : Nat}`; the tensors are
  flat, `Tensor K (Fin n)`:
  `axpyRange (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) : Tensor K (Fin n)`
  (`y[i] := y[i] + a * x[i]`), `xpayRange` (same signature, `y[i] := x[i] + a * y[i]`) and
  `scalRange (a : K) (x : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n)` (`x[i] := a * x[i]`), for
  `lo ≤ i < hi`, the other entries unchanged. The range is `Nat` bounds with `hi ≤ n` (a proof
  argument, so every index of the loop is `< n`) and is empty when `hi ≤ lo` (`lo > hi` is allowed, no
  hypothesis on `lo`). The output tensor is the last tensor argument and the result, as in BLAS: the
  storage's `uset` updates it in place when it is exclusive and copies it once when it is shared
  (`lean_is_exclusive` in the C). **`x += a * d` of CG is `axpyRange a d x lo hi h`** (the output `x`
  last). The definitions are `Tensor.ofFn` with the entry formula (the specification); the entry is
  computed as the loop computes it (`y[i] + a * x[i]`, `x[i] + a * y[i]`, `a * x[i]`), so the
  floating-point result is the same. `getElem_axpyRange`, `getElem_xpayRange`, `getElem_scalRange`
  (`(axpyRange a x y lo hi h)[i] = if lo ≤ i.val ∧ i.val < hi then y[i] + a * x[i] else y[i]`, …)
  state this definition's values by `simp`; they are not algebraic laws (no reordering).
- **Run-time bodies** `ArrayType.axpyRangeImpl`, `xpayRangeImpl`, `scalRangeImpl`
  (`NumLean/Data/ArrayType/Impl/RangeKernels.lean`, `@[implemented_by]`): `axpyStrided` and
  `scalStrided` of `Impl/TensorAlgebra.lean` with stride 1 from `lo.toUSize` for
  `(hi - lo).toUSize` elements (`Nat` subtraction: `0` when `hi ≤ lo`, then the output is returned as
  it is, shared or not), and the new `ArrayType.xpayStrided` (the same shape of loop). `lcProof`
  bounds, justified by `hi ≤ n` and the sizes of arrays; docstrings as for the other bodies.
- **Not in the plan's list.** The preconditioned direction `d := r * w + β * d` of PCG is not among
  the kernels the plan lists (`axpy`, `xpay`, `scal`, `dot`, `norm2`, weighted dot, the fused
  `r := r - a*Ad` with `Σ r²w`, `Σ r²`, and `x += a*d`): it needs a weighted `xpay` (an
  element-wise product `r * w` inside the loop), so a solver with a diagonal preconditioner would
  still hand-write it. Not added here; to be decided with the fused forms.
- **Test.** `Tests/RangeKernels.lean` (imported by `Tests.lean`, `run` in `main`): at `Float^[n]`,
  `n ∈ {0, 1, 2, 7, 16, 33}`, ranges empty (`lo = hi`), full, interior, ending at `n`, and `lo > hi`; the
  compiled result against the `Tensor.ofFn` specification, compared exactly; output exclusive (a
  fresh tensor, threaded through the three kernels), shared (used again after the call: unchanged, the
  result still correct), and the same object as input `x` and output `y` (copied once, the original
  unchanged); the inputs are unchanged. Fresh tensors come from a reference read, so the compiler
  cannot merge two of them. Mutation check: reading `x` from `0` instead of `lo` in `xpayRangeImpl`
  fails `n=7 [1,6) xpay exclusive`. `lake build NumLeanAll Tests` has no warnings, `lake exe tests`
  passes.
- **C check** (scratch `/tmp/numlean-g1-p3/s6/CCheck6.lean`, `lake env lean --root=… -c`;
  `@[noinline]` `axpyOp`, `xpayOp`, `scalOp` at `Float^[n]`, run-time `n`, `lo`, `hi`). Each is
  `lean_usize_of_nat lo`, `lean_nat_sub(hi, lo)` and `lean_usize_of_nat` of it (freed with
  `lean_dec`), the constant stride `1`, then one call of the specialised `axpyStrided`, `xpayStrided`
  or `scalStrided`. That is one loop: tail-recursive, unboxed `double`, per element two inline 8-byte
  `memcpy` loads, the mul and add, and the store with the `lean_is_exclusive` test
  (`lean_copy_byte_array` only when shared, so once). No `lean_alloc_ctor`, `lean_box_float`,
  closure or `lean_apply` in any of the six functions (the `___boxed` wrappers aside).

**s7: range reductions `dotRange`, `normSqRange`, `weightedDotRange`, `norm2Range` (SciLeanAMR 12.2, part 2).** *Superseded: the range kernels were removed in review round 1 (see `### Review round 1 decisions`); record kept as history.*

- **Vocabulary and API** (`NumLean/Data/Tensor/RangeKernels.lean`). `Tensor.rangeIndices (n lo hi : Nat) :
  List (Fin n)` (`(List.finRange n).filter (lo ≤ i.val ∧ i.val < hi)`, increasing) with
  `mem_rangeIndices`. With `[Star K]` added to the binders of the element-wise kernels:
  `dotRange (x y) lo hi h : K` (`∑ star x[i] * y[i]`), `normSqRange x lo hi h`
  (`∑ star x[i] * x[i]`), `weightedDotRange (w x y) lo hi h` (`∑ (star x[i] * y[i]) * w[i]`, the
  weight last in the argument list and in the product, as `rc * rc * w`). `norm2Range` for
  `{R} [ROps R] [RCOps R K]`: `ROps.sqrt (RCOps.re (normSqRange x lo hi h))`, with no `RingOps K`
  of its own (the one of `RCOps R K` is used, in a separate section: both would be a diamond and the
  overlapping-instance linter says so).
- **Specification.** The definitions are the left fold: `dotRange_eq_foldl : dotRange x y lo hi h =
  (rangeIndices n lo hi).foldl (fun acc i => acc + star x[i] * y[i]) 0`, and the same for
  `normSqRange_eq_foldl` and `weightedDotRange_eq_foldl` (all `rfl`), `norm2Range_def`. The fold
  starts from `0` and adds in increasing `i`: no reordering law, the floating-point result is that of
  the loops.
- **Run-time bodies** (`ArrayType.dotRangeImpl`, `normSqRangeImpl`, `weightedDotRangeImpl` in
  `Impl/RangeKernels.lean`, `@[implemented_by]`): `dotStrided` with stride 1 from `lo` for `hi - lo`
  elements with the accumulator `0` (normSq: `x` against itself), and the new
  `ArrayType.weightedDotStrided` (three arrays, the accumulator a loop argument, term
  `(star x * y) * w`). `norm2Range` has no body of its own (the square root of the result).
- **Tests** (`Tests/RangeKernels.lean`): on all range cases of the element-wise kernels (n in
  {0, 1, 2, 7, 16, 33}; empty, full, interior, ending at `n`, `lo > hi`), at `Float` and `Complex64` (data
  with imaginary parts, so the conjugation of `x` matters): `dotRange`, `dotRange x x`, `normSqRange`,
  `weightedDotRange` against the fold over `rangeIndices` compared by the bits of the result (`toBits`
  of `re` and `im`), `rangeIndices` against `List.range`, and `norm2Range` at both (`R := Float`)
  against `sqrt (re fold)`. Mutation check: `star x * (y * w)` instead of `(star x * y) * w` in
  `weightedDotStrided` fails `Float n=2 [0,2) weighted dot`. `lake build NumLeanAll Tests` has no
  warnings; `lake exe tests` passes.
- **C check** (scratch `/tmp/numlean-g1-p3/s6/CCheck7.lean`; `@[noinline]` `dotOp`, `normSqOp`,
  `weightedDotOp`, `norm2Op` at `Float^[n]`, run-time `n`, `lo`, `hi`). Each is `lean_usize_of_nat lo`,
  `lean_nat_sub hi lo` and its `lean_usize_of_nat`, stride `1`, the accumulator `0.0` (a
  `lean_float_once` cell), then one call of the specialised `dotStrided` or `weightedDotStrided` that
  returns `double`. The loop is tail-recursive with `acc` as an unboxed `double` parameter: per element
  two (three) inline 8-byte `memcpy` loads, the multiplications and the add, the indices and the count.
  There is no store and no exclusivity test (the inputs are only read). In none of the functions is
  there a `lean_alloc_*`, `lean_box_float`, `lean_mk_*`, array operation, closure or `lean_apply`
  (the `___boxed` wrappers aside). `norm2Op` is the same loop and `sqrt(...)`.

**s8: fused residual update `residualUpdateRange` (SciLeanAMR 12.2, part 3).** *Superseded: the range kernels were removed in review round 1 (see `### Review round 1 decisions`); record kept as history.*

- **API.** `Tensor.ResidualUpdate (K : Type) {Ks} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] (n : Nat)`
  with the fields `r : Tensor K (Fin n)`, `weightedNormSq : K`, `normSq : K`, and
  `residualUpdateRange (a : K) (Ad w r : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) :
  ResidualUpdate K n` (`[Star K]` from the reductions' section; binders as the other range kernels).
  One pass over `[lo, hi)`: `r'[i] := r[i] - a * Ad[i]`, `s₁ += (star r'[i] * r'[i]) * w[i]`,
  `s₂ += star r'[i] * r'[i]`; `r` is the output argument (the last of the three tensors, in place when
  exclusive, copied once when shared) and unchanged outside the range. The structure is declared in
  `Impl/RangeKernels.lean` (in namespace `Tensor`, next to the loop that builds it, since the logical
  module imports the Impl module) and used by the definition in `Tensor/RangeKernels.lean`.
- **Specification.** The definition is the three computations through the new `r'` (an `ofFn`, the
  `weightedDotRange w r' r' …` and the `normSqRange r' …` of the previous step), so the sums are the
  sequential left folds from `0` in increasing `i`. Lemmas: `getElem_residualUpdateRange_r`
  (`(…).r[i] = if lo ≤ i.val ∧ i.val < hi then r[i] - a * Ad[i] else r[i]`, by `simp`),
  `residualUpdateRange_weightedNormSq` and `residualUpdateRange_normSq` (`rfl`, stated with
  `let u := residualUpdateRange …`).
- **Run-time body** (`ArrayType.residualLoop`, `residualUpdateRangeImpl`, `@[implemented_by]`): a
  tail-recursive `USize` loop with the two sums `s₁ s₂ : K` as loop arguments (unboxed `double` at
  `Float`), `sq := star v * v` computed once per element and used in both sums (the same value as the
  two separate expressions), no tuple as loop state; the structure is built once, when the count is
  exhausted. `lcProof` bounds from `hi ≤ n`.
- **Tests** (`Tests/RangeKernels.lean`, `runResidual`, at `Float`, the range cases of the other
  kernels): the residual against `r - a * Ad` on the range and `r` outside it, the two sums against
  the folds written out over `rangeIndices` of the specification residual and against
  `weightedDotRange`/`normSqRange` of the result (bits), the residual against `axpyRange (-a) Ad r`;
  with `r` exclusive, shared (used afterwards: unchanged, the result correct) and the same object as
  `Ad` (copied once, the original unchanged). Mutation check: `s₂ + v` instead of `s₂ + sq` fails
  `residual n=1 [0,1) normSq`. `lake build NumLeanAll Tests` has no warnings and `lake exe tests`
  passes.
- **C check** (scratch `/tmp/numlean-g1-p3/s6/CCheck8.lean`; `@[noinline]` `residualOp` at `Float^[n]`,
  run-time `n`, `lo`, `hi`). `residualOp` is `lean_usize_of_nat lo`, `lean_nat_sub hi lo` and its
  `lean_usize_of_nat`, the sums' start `0.0`, and one call of the specialised `residualLoop`. The loop
  is tail-recursive with `a`, `s₁`, `s₂` as `double` parameters: per element the inline 8-byte loads
  of `r` and `Ad`, `mul`, `sub`, `mul` (the square), the store of `v` with the exclusivity test
  (`lean_copy_byte_array` only when shared), the load of `w`, `mul`, and the two `add`s. No allocation,
  `lean_box_float`, closure or `lean_apply` in the loop; at the exit (count exhausted) two
  `lean_box_float` (the fields of the polymorphic structure are boxed) and one `lean_alloc_ctor(0, 3, 0)`
  for the result, once per call. There is nothing else in `residualOp` (no array, no other
  allocation).

**s9: the range kernels against hand-written loops; final records of Phase 3.** *Superseded: the range kernels were removed in review round 1 (see `### Review round 1 decisions`); record kept as history.*

- **Bench.** `Benchmarks/RangeKernelsBenchmark.lean`, `lean_exe rangeKernelsBenchmark`
  (`lake build rangeKernelsBenchmark`; `supportInterpreter`, `moreLinkLibs := #[libNumLeanNative]`).
  The seven kernels at `Float` against hand-written tail-recursive `USize` loops over
  `Tensor.uget`/`Tensor.uset` with the bound proof and the accumulators (and the residual's two
  sums) as loop arguments, in the style of `rSumsGo`/`axpyLeaf` of SciLeanAMR, the arithmetic and its
  order those of the kernels. Ranges inside a larger pool, all sizes read at run time: length 0 (empty
  ranges: the cost of the call alone), 16 (4095 blocks of a pool of 65536, from offset 3; one
  repetition sweeps the blocks as a solver does per block, the table is per kernel call), 4096 (one
  block of a pool of 16384) and 10⁶ (one block of a pool of 1.2·10⁶). The block sweeps carry the
  output and the sums as loop arguments (no tuple as loop state), so the sweep costs the same on both
  sides. Harness and `timePair` as in `Blas1FixedCostBenchmark` (kernel and loop alternate run by run;
  results consumed by a checksum, the sums are accumulated into the checksum state; the checksums of
  the two sides are equal in every row of every execution). Two control rows compare `axpyLoop` and
  `scalLoop` with a verbatim copy of themselves under another name: their ratio is the noise of code
  placement.
- **Command and conditions.** `LD_LIBRARY_PATH=.lake/build/lib taskset -c 11
  .lake/build/bin/rangeKernelsBenchmark` (~15 s), CPU 11 (odd P-core thread), the gate of s1 (load < 6
  – it was 2.5–3 at the starts –, CPU 10 ≥ 90 % and CPU 11 ≥ 97 % idle over 3 s before each
  execution), 10 executions of the final binary, `user` ≈ `wall`. Per row: the minimum over the
  executions of the best trial of the kernel and of the loop (ns per kernel call), their ratio, the
  median over the executions of the per-execution ratio, and the worst execution.
- **Table** (final binary; the code of the kernels is that of the repository at this commit):

  | len | kernel | kernel | loop | ratio | median of rounds | worst round |
  |---|---|---:|---:|---:|---:|---:|
  | 0 | `axpyRange` | 6.0 | 6.4 | 0.935 | 0.921 | 0.943 |
  | 0 | `control axpyLoop copy` | 6.3 | 6.4 | 0.986 | 0.997 | 1.014 |
  | 0 | `control scalLoop copy` | 6.3 | 6.3 | 0.992 | 0.999 | 1.020 |
  | 0 | `xpayRange` | 5.7 | 6.1 | 0.934 | 0.915 | 0.935 |
  | 0 | `scalRange` | 5.7 | 6.0 | 0.937 | 0.917 | 0.937 |
  | 0 | `dotRange` | 6.7 | 6.2 | 1.064 | 1.043 | 1.072 |
  | 0 | `normSqRange` | 6.6 | 6.3 | 1.041 | 1.040 | 1.069 |
  | 0 | `weightedDotRange` | 6.6 | 6.4 | 1.039 | 1.029 | 1.042 |
  | 0 | `residualUpdateRange` | 51.7 | 52.9 | 0.977 | 0.977 | 1.004 |
  | 16 | `axpyRange` | 22.1 | 21.9 | 1.010 | 1.001 | 1.029 |
  | 16 | `control axpyLoop copy` | 22.6 | 22.4 | 1.009 | 1.006 | 1.016 |
  | 16 | `control scalLoop copy` | 18.4 | 18.3 | 1.006 | 1.001 | 1.006 |
  | 16 | `xpayRange` | 22.9 | 22.7 | 1.008 | 0.998 | 1.031 |
  | 16 | `scalRange` | 21.5 | 21.3 | 1.011 | 1.004 | 1.024 |
  | 16 | `dotRange` | 19.0 | 18.2 | 1.043 | 1.038 | 1.058 |
  | 16 | `normSqRange` | 15.2 | 14.0 | 1.087 | 1.071 | 1.094 |
  | 16 | `weightedDotRange` | 23.5 | 23.0 | 1.025 | 1.026 | 1.038 |
  | 16 | `residualUpdateRange` | 76.9 | 76.0 | 1.012 | 1.008 | 1.023 |
  | 4096 | `axpyRange` | 4,383 | 4,386 | 0.999 | 1.005 | 1.021 |
  | 4096 | `control axpyLoop copy` | 4,323 | 4,283 | 1.009 | 1.000 | 1.026 |
  | 4096 | `control scalLoop copy` | 3,229 | 3,260 | 0.991 | 1.007 | 1.030 |
  | 4096 | `xpayRange` | 4,365 | 4,292 | 1.017 | 1.000 | 1.017 |
  | 4096 | `scalRange` | 3,336 | 3,276 | 1.018 | 1.013 | 1.108 |
  | 4096 | `dotRange` | 4,219 | 4,232 | 0.997 | 1.002 | 1.028 |
  | 4096 | `normSqRange` | 4,162 | 4,173 | 0.997 | 1.000 | 1.012 |
  | 4096 | `weightedDotRange` | 4,295 | 4,274 | 1.005 | 1.003 | 1.009 |
  | 4096 | `residualUpdateRange` | 5,511 | 5,515 | 0.999 | 1.001 | 1.017 |
  | 10⁶ | `axpyRange` | 1,161,867 | 1,162,771 | 0.999 | 1.004 | 1.018 |
  | 10⁶ | `control axpyLoop copy` | 1,162,126 | 1,148,692 | 1.012 | 1.003 | 1.018 |
  | 10⁶ | `control scalLoop copy` | 861,538 | 879,829 | 0.979 | 1.003 | 1.017 |
  | 10⁶ | `xpayRange` | 1,180,878 | 1,185,218 | 0.996 | 0.998 | 1.017 |
  | 10⁶ | `scalRange` | 861,026 | 852,179 | 1.010 | 1.009 | 1.024 |
  | 10⁶ | `dotRange` | 1,103,509 | 1,106,045 | 0.998 | 0.999 | 1.015 |
  | 10⁶ | `normSqRange` | 1,086,671 | 1,078,764 | 1.007 | 1.000 | 1.024 |
  | 10⁶ | `weightedDotRange` | 1,177,559 | 1,193,864 | 0.986 | 0.990 | 1.011 |
  | 10⁶ | `residualUpdateRange` | 1,593,973 | 1,597,155 | 0.998 | 0.994 | 1.005 |

  Every kernel is within 1.09 of its loop at every length (best against best; the worst single
  execution is 1.108, `scalRange` at 4096), and the medians are within 1.071. At 4096 and 10⁶ the
  ratios are 0.97–1.02 (a loop of identical instructions, memory-bound). The residual's loop and
  the checksums agree. The empty-range rows (≈ 6 ns per call, all of it the sweep) show that the
  call path of a kernel (two conversions `Nat → USize`, one comparison, the call) costs no more than
  the hand-written loop's own.
- **What had to change to get there** (eight builds of the bench, 6–10 executions each, are in
  `/tmp/numlean-g1-p3/s9`; the first run missed the criterion):
  1. `residualUpdateRange` was 1.16–1.17 of its loop at 4096 (1.09 at 10⁶). Cause, from the
     `objdump` of the two loops: the same instructions except for the loop control, a count
     (`dec`/`test`) and an index (`inc`) against the loop's index and a bound (`inc`, `cmp`), one
     more induction variable in a loop of 13 instructions. `residualLoop` is now controlled by the
     index alone (`idx == stop`): 1.03 at 4096 and 0.98 at 10⁶ (later 1.00 and 1.00).
  2. At 16 elements the shared count-down strided kernels (`axpyStrided`, `scalStrided`, and the
     `xpayStrided` I had added in s6) were 5–18 % over a hand-written loop (5 pushes and three
     address computations in the prologue and 4 instead of 3 loop-control instructions per element);
     the element-wise range kernels have their own single-index loops, `axpyRangeLoop`,
     `xpayRangeLoop`, `scalRangeLoop` (the step text asked to reuse the strided kernels; `xpayStrided`
     is deleted), and `normSqRange` its own `normSqLoop` (one index; `dotStrided` of `x` with itself
     counted two indices and a count). `dotRange` keeps `dotStrided` and `weightedDotRange` its
     `weightedDotStrided` (1.04 and 1.03 at 16). Same arithmetic, same order: the tests of s6–s8
     pass unchanged.
  3. The call path: `(hi - lo).toUSize` put a `Nat` subtraction, a conversion and an addition between
     the arguments and the first iteration (about 2 ns per call on the empty range, 10–20 % of a call
     on 16 elements). `rangeStop lo hi = if lo < hi then hi.toUSize else lo.toUSize` and
     `rangeCount = rangeStop - lo.toUSize` (exact since `hi ≤ n < USize.size`, and for a `lo` beyond
     `USize.size` the range is empty by the comparison, as before): the empty-range cost is now the
     loop's (0.93–1.06).
- **Code placement.** The remaining differences at 16 elements are not in the loops. The element-wise
  kernel loops and their hand-written counterparts are the same instruction sequences (`objdump
  -d --disassemble=<symbol>`, addresses and register names stripped: `axpy`, `xpay`, `scal` differ
  only in the entry test `je` / `jae`), yet the ratio of `scalRange` at 16 elements took the values
  0.83, 1.18 and 1.01 in three builds of the same source, and the loop's start address moves
  between builds (`axpy`: offset `0x10` of its 64-byte line in the kernel, `0x20` in the loop). The
  control rows (the loop against a copy of itself) are 0.98–1.02 in the final build, so the final
  numbers are close to the floor, but in other builds a row at 16 elements moved by ±15 % with no
  change in its code; a ratio of 1.0 ± 0.1 is the resolution of this bench at 16 elements.
- **IR checks of the phase** (all in the generated C, `lake env lean -c` of a scratch file or the
  `.lake/build/ir` file of the bench; the sections above have the excerpts):
  - BLAS-1 fast path (s2, s3): `x + y`, `a • x`, `Axpy.axpy`, `inner` at `Float^[n]` (run-time `n`)
    and `Float^[2]`: reads of the identity layout, then one call of the strided kernel; 0 heap objects
    per call (5 before; 2 for the literal add/smul/axpy, 5 for the literal `inner`); no array,
    `toVector`, `mapMUnsafe`, `loopShape`, `loopStrides`, closure, `lean_apply`, `lean_box_float` in
    the loops. Rank 2 (`h(m, n)` layouts, the view `A[1:5, 2:8]& + B`) and a left-nested rank 3: a row
    loop around the kernel (the caller builds the run-time shape nodes; the view's `nX = 1` axis and
    regrouping nodes are View's).
  - gemv, ger, gemm (s4): row loops with one `mulAddStrided`/`gerColsStrided` call per row or per
    entry, no array or closure; the run-time layouts of `VMul.lean` (3 and 6 nodes) are the caller's.
  - `CopyInto.copyInto` and `copySlice` (s5): the contiguity test inlined (no allocation), one
    `__builtin_memcpy` (after `lean_copy_byte_array` if `dst` is shared), the strided fallback is the
    `walk2` row loop; `copySliceSelf`, `swapSliceSelf`, `tensorScatterAdd` the same `walk2` loops.
  - Every range kernel (s6–s8, re-checked in s9 after the loop changes): `axpyRange`, `xpayRange`,
    `scalRange` one loop with the exclusivity test per element (`lean_copy_byte_array` only when
    shared); `dotRange`, `normSqRange`, `weightedDotRange` one loop returning an unboxed `double`
    with no store; `residualUpdateRange` one loop with the sums as `double` arguments and, at the exit,
    two `lean_box_float` and one `lean_alloc_ctor`. No `lean_alloc_*` (the residual's exit aside),
    `lean_box_float`, array operation, closure or `lean_apply` in any of them.
  - Not checked / left: the native `Complex64` `dot`, `gemv` and `gemm` still build their descriptor
    `Array Nat` per call (outside this phase); `layoutGatherImpl` kept `loopShape`/`loopStrides`
    until review round 1 (r3 ported it to `walk1` and deleted `LoopShape.lean`).
- **Status of the exit criterion.**
  - `lake build NumLeanAll Tests` passes with no new warnings, no unproved placeholders, `lake exe tests` passes:
    **done**.
  - Fast path, small-`n` overhead: **removed** — 100 ns → 1.4–3.7 ns per call at `n = 2`, 4–8 ns per
    call; at `n = 16` 14–21 ns (5–7× faster); the remaining cost is explained (s3: 1.5–7 ns at
    `n = 16`, the `Tensor.dot` wrapper and `nI * nX`, and an unexplained 7 ns for `a • x` at `n = 16`
    that is in the kernel and not in the setup); L-BFGS at `Float^[2]` 9.0× → 1.24× of flat loops;
    matrix kernels not slower (s4).
  - Fused kernels within 10 % of hand-written loops: **done**, with the table above (best-against-best
    ≤ 1.09 at every length, worst single execution 1.108, placement noise as above). The range kernels were removed in review round 1 (see `### Review round 1 decisions`).
  - IR checks recorded: **done** (list above).
  - Open: the Phase 3 text's idea of a `stride == 1` test selecting a unit-stride kernel was not
    needed; `d := r*w + β*d` (PCG direction) is not provided (s6).

## Phase 4: Documentation and downstream notes [done]

- README / interface docs: the moved classes, the inner-product scalar class, the complex storage
  pattern (the binder line generic code should write now), the BLAS-1 fast path and the fused
  kernels. Also fix the stale `LawfulRNorm`/`LawfulRNormInner` docstrings (Phase 1 decisions).
- **§ Downstream cleanup** in this note: per item, the SciLean `GAP(N…)` markers (file,
  declaration) and the SciLeanAMR workaround (file, what to delete or replace) that the new API
  removes, and the `### Removed names` table. Mark N25 as the precondition of SciLean's stiff plan
  Phase 2.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; docs and the
downstream table reviewed by the gate.

### Phase 4 decisions

Status: **done**, documentation only (the one Lean change is a docstring); gate passed with
`lake build NumLeanAll Tests` (3815 jobs).

- Algebra README (`NumLean/Interfaces/Algebra/README.md`):
  - Subsection "Norm laws and in-place copy": `LawfulRNorm`, `LawfulRNormInner`, `CopyInto`
    (`copyInto_eq` is a field, no `LawfulCopyInto`; `CopyInto.byValue` is a def; its instances; the
    tests).
  - § "What generic vector-space code takes": the Krylov binder lines are now the real
    `{R} [RealScalarOf X R] [ROps R] [Inner R X] …` and the complex `{C} [ComplexScalarOf X C]
    [Inner C X] …`, two declarations because an operator on `Complex64^[n]` may be only real-linear.
    The markers are fieldless `Prop` classes with an `outParam` (`RCLike/Basic.lean`, next to
    `ComplexOf`); instances `instRealScalarOfRCOps`, `instComplexScalarOfRCOps`,
    `instRealScalarOfProd`, `instComplexScalarOfProd`, `Tensor.instRealScalarOf`/`instComplexScalarOf`;
    a real space has no `ComplexScalarOf`; consistency with `ComplexOf R C` holds by construction
    and is tested (`scalarsAgree`).
  - Subsection "Complex scalars stored in tensors": `{R Rs} [RealModelOps R Rs] {K Ks}
    [ComplexModelOps R K Ks]` with `K^[m, n]`; the parents of `ComplexModelOps`; `RealModelOps` is an
    instance argument, not a parent; the `Complex64`, `Complex32` and `ℂ` instances;
    `LawfulComplexModelOps`; `ofRealData`/`reData`/`imData`, `Tensor.ofReal`/`re`/`im`. There is no
    real-case instance `ComplexModelOps R R Rs` (measured heartbeat increases), so a real `K` needs a
    separate `[RealModelOps R Rs]` version. Tests: `Tests/ComplexModel.lean`,
    `Tests/ComplexModelDiamonds.lean` (under `synthInstance.maxHeartbeats 250`).
- Interfaces README (`NumLean/Interfaces/README.md`):
  - `ComplexModelOps` in the Algebra bullet; the normalized flat length in the `HasFlatRepr` bullet
    (`Tensor.flatLength`, `flatLength_one` simp, `flatLength_eq_mul` not simp, `n * 1` no longer
    matches, `size_data` unchanged, `Tests/FlatLength.lean`).
  - § Run-time fast paths: bullet "BLAS-1 fast path" (profile-specialized `Tensor.walk1`/`walk2`, the
    rank-1 path with no heap object per call, the measured fixed cost, the three leftovers) and
    subsection "Range kernels (fused BLAS-1)" (removed in review round 1: now two sentences on slice views, see `### Review round 1 decisions`; it had the eight kernels, `Tensor.ResidualUpdate`,
    conventions, specification, within 1.09 of hand-written loops, the missing PCG direction,
    `Tests/RangeKernels.lean`); the tables stay in § Phase 3 decisions.
- `LawfulRNorm`/`LawfulRNormInner` docstrings (`RNorm/Lawful.lean`) name the real instances
  (`Tensor.instLawfulRNorm`, after the merge of review round 1, `instLawfulRNormProd`,
  `Tensor.instLawfulRNormInner`, `instLawfulRNormInnerProd`), say floats have none, and mark
  `newtonKrylov`/`minimize` as SciLean's.
- § Downstream cleanup has one entry per item, with the files and declarations to delete or replace:
  N24, N20, the Krylov solvers (no `GAP` marker), N23, N25 (the precondition of SciLean's stiff plan
  Phase 2), N27, SciLeanAMR 12.2. SciLeanAMR's `PoissonParallel.lean` is only partly replaceable
  (pieces against the pool `d`); per-block sums change AMR's association, so its bit-comparing tests
  need tolerances.
- `### Removed names` checked against `git diff 7ee1b9d HEAD -- NumLean`: only the 16 `ArrayType.…Rec`
  kernels and `loopCount`/`loopContiguousFrom`/`loopContiguous` are removed; the row for
  `gemvRowsStrided`/`gemmColsStrided` (kept, new arguments) was added. `instHasFlatReprTensor` is
  covered by the Phase 2 row.

### Review round 1 decisions

Status: **r1–r5 done** (r2 is the deletion, recorded in `### Removed names` and § Downstream cleanup). The
round's comments are PR #12, comment-519 (items 1–4).

**Summary of the round.**
- **Removed.** The range kernels (`Data/Tensor/RangeKernels.lean`, `Data/ArrayType/Impl/RangeKernels.lean`,
  their test, bench, lakefile entry and README subsection; r2); `Data/Tensor/LoopShape.lean` with
  `Tensor.loopShape`/`loopStrides` and `layoutBlockBase` (r3); the duplicate `LawfulRNorm` pair
  `instLawfulRNormReal`/`instLawfulRNormComplex` and `rnorm_eq_norm_real`/`rnorm_eq_norm_complex`,
  merged into `Tensor.instLawfulRNorm`/`Tensor.rnorm_eq_norm` over `RCLike` (r4). Every name is in
  `### Removed names`.
- **Owner decisions.** One way to do BLAS-1 on parts of a tensor: slice views `x[lo:hi]&` with the
  existing `TensorRingOps` operations. One traversal mechanism: `Tensor.walk1`/`walk2`. The fused
  residual update (`r := r - a*Ad` with `Σ r²w`, `Σ r²`) stays in SciLeanAMR. No new API in this
  round.
- **Where the evidence is.** r1: the slice-view test and bench (table, C, allocation counts, causes
  of every row above 1.2). r3: the C check of the gather, the old/new bench and the mutation checks.
  r4: the instance-search cost table (`synthInstance.maxHeartbeats`).

**r1: slice views instead of range kernels (SciLeanAMR 12.2).** No library declaration was added.

- **Test.** `Tests/SliceRangeOps.lean` (`NumLean.Tests.SliceRangeOps.run`, called in `Tests.lean`
  `main` next to `LayoutWalkKernels.run`). At `Float^[n]`, `n ∈ {0, 1, 2, 7, 16, 33}`, the ranges
  empty, full, interior and ending at `n`, with `lo`/`hi` read at run time and `lo ≤ hi`, `hi ≤ n`
  as hypotheses of the functions (the `omega` of the slice elaborator proves the bounds of
  `x[lo:hi]&`). Axpy, xpay, scal, dot and squared norm, each in two slice forms:
  - `View` (`axpyView`, `xpayView`, `scalView`, `dotView`): `(y[lo:hi]& + x[lo:hi]&).data` (axpy
    with `a = 1`), `(a • y[lo:hi]& + x[lo:hi]&).data` (xpay), `(a • x[lo:hi]&).data` (scal),
    `View.dot (x[lo:hi]&) (y[lo:hi]&)` (dot and, with `y := x`, the squared norm; the arguments need
    the type ascription `View Float (Fin (hi - lo)) (Fin n)` and parentheses: `View.dot x[lo:hi]& …`
    does not parse);
  - `Direct` (`axpyDirect`, `xpayDirect`, `scalDirect`, `dotDirect`): `TensorRingOps.tensorAxpy a x
    (x[lo:hi]&).layout y (y[lo:hi]&).layout (y[lo:hi]&).injective` and `tensorScal`/`tensorDot` the
    same way; xpay is `tensorScal a` on the `y` slice followed by `tensorAxpy 1.0` of the `x` slice
    (two passes, no fused xpay exists and none was added). Because `Float^[n]` is
    `Tensor Float (Fin n)`, the tensor itself is the argument of `TensorRingOps` (no `.flat`, no
    layout cast).
  Both forms are compared by `Float.toBits` on the whole result with a hand-written tail-recursive
  `USize` loop over `Tensor.uget`/`Tensor.uset` (`y[i] + a * x[i]`; xpay `x[i] + a * y[i]`, equal
  bit for bit to the two-pass `a * y[i] + 1 * x[i]`; `a * x[i]`; the sum from `0.0` upward), so the
  entries outside the range are compared too and also against the input; the shared inputs `x`, `y`
  (used again after the calls, so every call copies) are unchanged; a threaded chain
  (`axpyView`, `xpayDirect`, `scalDirect`) is compared with the same chain of loops. `lake exe tests`
  prints `slice range ops tests passed`.
- **Bench.** `Benchmarks/SliceRangeOpsBenchmark.lean`, `lean_exe sliceRangeOpsBenchmark`
  (`lake build sliceRangeOpsBenchmark`; ~21 s per execution). The harness, `timePair`, checksum
  convention, run-time sizes, block sweeps and the two control rows are those of
  `Benchmarks/RangeKernelsBenchmark.lean` (before r2 deletes it). Lengths 0, 2, 16 (4095 blocks of a
  pool of 65536 from offset 3, table per call), 4096 (one block of a pool of 16384) and 10⁶ (one
  block of a pool of 1.2·10⁶), all read at run time. Rows: each slice form against its loop (the
  `View` axpy against the loop with `a = 1` since the operator has no scalar; the others with the
  same `a`), and two diagnostic rows, `layout direct` and `layout view`, that build only the layout
  of a form per call and read its coefficients (the loop reads the same number from `lo`), to
  separate the construction of the layout from the walk. The checksums of the slice form and the
  loop are equal in every row of every execution.
- **Command and conditions.** `LD_LIBRARY_PATH=.lake/build/lib taskset -c 11
  .lake/build/bin/sliceRangeOpsBenchmark`, CPU 11 (odd P-core thread) of the i7-1280P, 10
  executions back to back, each after the gate of s1 (load < 6 – it was 3.0–5.3 at the starts –,
  CPU 10 idle ≥ 90.6 % and CPU 11 idle ≥ 99.0 % over 3 s; the gate waited about 18 minutes between
  executions 3 and 4 for other workflows' builds at load 50), `user` ≈ `wall` (20.6–22.7 s). Per
  row: the minimum over the executions of the best trial of the slice form and of the loop (ns per
  call), their ratio, the median over the executions of the per-execution ratio and the worst
  execution.
- **Table** (ns per call; `ratio` = slice / loop; for the control rows `slice` is the copy):

| len | row | slice | loop | ratio | median of rounds | worst round |
|---|---|---:|---:|---:|---:|---:|
| 0 | `axpy view (a = 1)` | 1,093 | 6.3 | 172.142 | 175.862 | 177.558 |
| 0 | `axpy direct` | 65.0 | 6.0 | 10.778 | 11.017 | 11.359 |
| 0 | `control axpyLoop copy` | 5.5 | 5.7 | 0.958 | 1.000 | 1.014 |
| 0 | `control scalLoop copy` | 5.8 | 5.7 | 1.009 | 1.002 | 1.082 |
| 0 | `xpay view` | 971.4 | 5.5 | 176.618 | 176.680 | 179.218 |
| 0 | `xpay direct` | 62.9 | 5.5 | 11.478 | 11.494 | 12.191 |
| 0 | `scal view` | 982.6 | 5.8 | 170.882 | 173.317 | 188.466 |
| 0 | `scal direct` | 62.6 | 5.5 | 11.403 | 11.445 | 11.717 |
| 0 | `dot view` | 1,957 | 5.5 | 356.412 | 359.908 | 375.909 |
| 0 | `dot direct` | 63.9 | 5.8 | 11.048 | 11.116 | 11.419 |
| 0 | `normSq view` | 1,999 | 5.8 | 346.969 | 356.545 | 371.180 |
| 0 | `normSq direct` | 61.5 | 5.5 | 11.130 | 11.082 | 11.134 |
| 0 | `layout direct` | 62.4 | 6.2 | 9.992 | 10.003 | 10.325 |
| 0 | `layout view` | 986.3 | 6.2 | 159.861 | 157.492 | 159.796 |
| 2 | `axpy view (a = 1)` | 1,012 | 6.7 | 150.392 | 151.402 | 161.507 |
| 2 | `axpy direct` | 65.4 | 6.8 | 9.602 | 9.600 | 9.883 |
| 2 | `control axpyLoop copy` | 6.5 | 6.8 | 0.967 | 0.994 | 1.005 |
| 2 | `control scalLoop copy` | 6.7 | 6.6 | 1.018 | 1.002 | 1.020 |
| 2 | `xpay view` | 1,223 | 8.3 | 147.221 | 153.466 | 162.509 |
| 2 | `xpay direct` | 85.3 | 7.9 | 10.807 | 10.858 | 11.245 |
| 2 | `scal view` | 1,196 | 8.3 | 143.627 | 151.979 | 153.874 |
| 2 | `scal direct` | 74.6 | 7.5 | 9.959 | 10.044 | 10.355 |
| 2 | `dot view` | 2,368 | 7.5 | 315.352 | 305.608 | 315.796 |
| 2 | `dot direct` | 75.4 | 8.1 | 9.366 | 9.370 | 9.803 |
| 2 | `normSq view` | 2,290 | 7.6 | 301.349 | 302.035 | 310.268 |
| 2 | `normSq direct` | 72.9 | 7.6 | 9.644 | 9.670 | 9.859 |
| 2 | `layout direct` | 71.9 | 7.2 | 9.943 | 10.020 | 10.992 |
| 2 | `layout view` | 1,132 | 7.3 | 154.229 | 157.195 | 161.503 |
| 16 | `axpy view (a = 1)` | 1,212 | 23.1 | 52.560 | 52.653 | 55.196 |
| 16 | `axpy direct` | 80.8 | 22.2 | 3.640 | 3.691 | 3.795 |
| 16 | `control axpyLoop copy` | 22.1 | 22.4 | 0.987 | 0.994 | 1.006 |
| 16 | `control scalLoop copy` | 23.8 | 17.8 | 1.338 | 1.288 | 1.338 |
| 16 | `xpay view` | 1,253 | 22.1 | 56.784 | 55.843 | 56.898 |
| 16 | `xpay direct` | 98.2 | 21.5 | 4.567 | 4.622 | 4.709 |
| 16 | `scal view` | 1,204 | 17.8 | 67.513 | 68.087 | 69.320 |
| 16 | `scal direct` | 83.2 | 16.9 | 4.917 | 4.695 | 4.916 |
| 16 | `dot view` | 2,650 | 15.8 | 167.314 | 167.253 | 173.094 |
| 16 | `dot direct` | 90.8 | 16.1 | 5.657 | 5.637 | 5.713 |
| 16 | `normSq view` | 2,509 | 12.4 | 201.858 | 198.269 | 205.512 |
| 16 | `normSq direct` | 82.5 | 13.0 | 6.361 | 6.317 | 6.636 |
| 16 | `layout direct` | 81.2 | 8.1 | 10.056 | 10.056 | 10.503 |
| 16 | `layout view` | 1,223 | 8.0 | 153.306 | 157.077 | 165.391 |
| 4096 | `axpy view (a = 1)` | 29,120 | 4,892 | 5.953 | 5.753 | 5.953 |
| 4096 | `axpy direct` | 4,971 | 4,897 | 1.015 | 1.014 | 1.022 |
| 4096 | `control axpyLoop copy` | 3,944 | 3,963 | 0.995 | 1.002 | 1.059 |
| 4096 | `control scalLoop copy` | 2,934 | 2,857 | 1.027 | 1.038 | 1.053 |
| 4096 | `xpay view` | 30,247 | 3,762 | 8.040 | 8.095 | 8.485 |
| 4096 | `xpay direct` | 5,946 | 3,767 | 1.578 | 1.583 | 1.622 |
| 4096 | `scal view` | 9,512 | 2,827 | 3.364 | 3.373 | 4.205 |
| 4096 | `scal direct` | 2,938 | 2,838 | 1.035 | 1.038 | 1.056 |
| 4096 | `dot view` | 17,679 | 3,899 | 4.534 | 4.591 | 7.247 |
| 4096 | `dot direct` | 3,864 | 3,748 | 1.031 | 1.022 | 1.047 |
| 4096 | `normSq view` | 17,407 | 3,691 | 4.716 | 4.609 | 7.943 |
| 4096 | `normSq direct` | 3,776 | 3,692 | 1.023 | 1.022 | 1.036 |
| 4096 | `layout direct` | 67.1 | 9.0 | 7.463 | 7.543 | 7.710 |
| 4096 | `layout view` | 979.4 | 8.7 | 113.096 | 112.636 | 114.111 |
| 1000000 | `axpy view (a = 1)` | 5,163,684 | 978,188 | 5.279 | 5.280 | 6.070 |
| 1000000 | `axpy direct` | 982,429 | 976,699 | 1.006 | 1.002 | 1.019 |
| 1000000 | `control axpyLoop copy` | 986,396 | 994,467 | 0.992 | 0.998 | 1.026 |
| 1000000 | `control scalLoop copy` | 780,508 | 770,180 | 1.013 | 1.012 | 1.094 |
| 1000000 | `xpay view` | 7,547,852 | 1,006,103 | 7.502 | 7.223 | 7.502 |
| 1000000 | `xpay direct` | 1,690,420 | 979,646 | 1.726 | 1.721 | 1.734 |
| 1000000 | `scal view` | 2,311,070 | 772,334 | 2.992 | 2.934 | 3.112 |
| 1000000 | `scal direct` | 746,654 | 733,718 | 1.018 | 0.992 | 1.029 |
| 1000000 | `dot view` | 4,047,204 | 1,025,052 | 3.948 | 3.994 | 4.105 |
| 1000000 | `dot direct` | 932,889 | 966,221 | 0.966 | 1.000 | 1.012 |
| 1000000 | `normSq view` | 5,002,622 | 1,257,673 | 3.978 | 4.014 | 4.019 |
| 1000000 | `normSq direct` | 1,260,088 | 1,255,152 | 1.004 | 1.001 | 1.013 |
| 1000000 | `layout direct` | 88.5 | 11.9 | 7.422 | 7.560 | 7.741 |
| 1000000 | `layout view` | 1,256 | 11.2 | 111.930 | 112.391 | 113.699 |

  The loops of different rows differ by up to 25 % at 4096 (3.7–4.9 µs for the same loop code in
  different rows: the buffers are allocated per row, so alignment and placement differ); the ratio
  of a row compares two bodies in the same row, alternated run by run, and is the figure to read.

- **C check.** Scratch file outside the repository (`/tmp/slr/CCheck.lean`, `lake env lean
  --root=/tmp/slr -c`): `@[noinline]` wrappers of the eight forms at `Float^[n]` with run-time `n`,
  `lo`, `hi`. Dynamic counts with `gdb -batch` on a scratch executable of the same wrappers (break
  at the function's second call, count the hits of `mi_malloc_small` – the small allocator of this
  Lean – to the return address; the wrappers' code is the code that the bench's sweeps
  inline):

  | per call | allocations | `lean_alloc_closure`, `lean_apply`, `lean_box_float`, array/`Vector` objects |
  |---|---:|---|
  | `axpyDirect`, `xpayDirect`, `scalDirect`, `dotDirect` | 4 | none |
  | `axpyView`, `xpayView`, `scalView` | 35 (+1 `mi_malloc`) | none |
  | `dotView` | 71 (+2 `mi_malloc`), two layouts | none (see below) |

  The 35 of a `View` operator are `FinHTupleMap.contiguous1D` 4, `FinHTupleMap.pair` 20,
  `HTupleMap.rowMajorMap` 4 (+1 `mi_malloc`), `HTupleMap.comp` 3, and the two `lean_alloc_ctor` of
  the wrapper (the target shape `(n, 1)`); both slices of `axpyView`/`xpayView` have the same
  layout, which the compiler builds once. `xpayView` also builds it once, for the scaling and for the addition.

  The direct form (`axpyDirect`; the xpay, scal and dot wrappers differ in the kernel calls only):

  ```c
  v_len = lean_nat_sub(hi, lo);                              // the extent hi - lo
  v_l   = FinHTupleMap_contiguous1D___redArg(lo);            // 4 lean_alloc_ctor, see below
  v_off = lean_ctor_get(v_l, 0);  lean_inc(v_off);           // read offset, stride,
  v_str = lean_ctor_get(v_l, 1);  lean_inc(v_str);  lean_dec_ref(v_l);   // free the layout object
  ... 3 × lean_ctor_get / lean_dec, 3 × lean_usize_of_nat   // offset, stride, extent as USize
  return axpyStrided__spec(a, x, off, str, y, off, str, len);  // ONE call, count = hi - lo
  ```
  `xpayDirect` is `scalStrided(a, y, off, str, len)` followed by `axpyStrided(1.0, x, off, str, y',
  off, str, len)`, `dotDirect` one `dotStrided(... , 0.0)` returning an unboxed `double`; no
  `lean_copy_byte_array` unless the destination is shared (the exclusivity test of the kernels).
  The layout (`strided1D___redArg`, called by `contiguous1D` with `inc = 1`):
  ```c
  v_1 = lean_alloc_ctor(1, 1, 0); lean_ctor_set(v_1, 0, off);       // h(off)
  v_2 = lean_alloc_ctor(1, 1, 0); lean_ctor_set(v_2, 0, inc);
  v_3 = lean_alloc_ctor(1, 1, 0); lean_ctor_set(v_3, 0, v_2);       // h(h(inc))
  v_4 = lean_alloc_ctor(0, 2, 0); lean_ctor_set(v_4, 0, v_1); lean_ctor_set(v_4, 1, v_3);
  ```
  The `View` operators (`axpyView`):
  ```c
  v_len = lean_nat_sub(hi, lo);
  v_l   = FinHTupleMap_contiguous1D___redArg(lo);                    //  4 allocations
  v_shp = lean_alloc_ctor(2, 4, 0) ...  (n, 1)                       //  the target shape, 2
  v_p   = FinHTupleMap_pair___redArg(..., v_l, closed__2 /* id h(1) */);   // 20: jshape.prod h(nX)
  v_r   = HTupleMap_rowMajorMap(...);   v_xmap = HTupleMap_comp___at...(..., v_r, v_p);  // 4 + 3
  return walk2Then__spec(x, shape(len, 1), ..., fst, snd, fst, snd, off, off, y);
  // foldRcoNativeLoop over i < hi - lo (inlined into the wrapper by clang), per i:
  //   walk2Rec__spec(.., xOff + i * xs, yOff + i * ys, acc)    (a call; 32 calls for 32 elements)
  //     3 × lean_ctor_get, 3 × lean_usize_of_nat, lean_float_once (the constant 1.0 of `+`),
  //     then axpyStrided with count = the extent of the element axis = 1, inlined by clang
  ```
  In the machine code of the executable (`objdump -d`) `walk2Rec` is a call per element, with the
  count-1 `axpyStrided` (exclusivity test `lean_is_exclusive`, `lean_copy_byte_array` on the
  shared path, one load of each operand, the store) inlined into it; the loop of `foldRcoNativeLoop`
  and `walk2Then` is inlined into the wrapper. `scalView`/`xpayView` have the same shape with
  `walk1Rec` and `scalStrided`; `dotView` is the same walk with `dotStrided` (count 1, inlined into
  the loop) returning a `double`. Its `walk2Then` switches on the rank at run time (`jrank` is a
  parameter of the specialization): the executed branch is the outer loop above; the generic `prod`
  branch, which would allocate a closure and box the accumulator, is not taken (0 calls of
  `walk2Then___redArg` and of `lean_apply_8` counted).
- **Reading of the table and causes.** The target of the review (slice path within about 10–20 % of
  the loop) is met by the `Direct` form for ranges of 4096 and 10⁶ elements for axpy, scal, dot
  and squared norm (0.97–1.04, the medians 0.99–1.04, the worst execution 1.056, the controls
  0.96–1.04), and missed by everything else. Every row above 1.2 and its cause:
  1. **`Direct`, lengths 0, 2, 16, all five operations** (ratios 3.6–11.5; 61–98 ns per call
     against 5–23 ns for the loop): the fixed cost is the construction of the slice layout,
     `contiguous1D` – 4 `lean_alloc_ctor`, read back and freed by the caller in every call
     (excerpts above, 4 allocations counted at run time). The `layout direct` row, which only
     builds that layout, costs 62.4 ns at length 0 and 81.2 ns at 16, the same as the kernel rows
     there (61.5–65.0 ns at length 0): the kernel itself (one `…Strided` call, count `hi − lo`) is
     the loop. The ~6 ns per call of the `LayoutWalk` port (Phase 3, s2/s3) is for the identity
     layout, with which the rank-1 path allocates no heap object per call; the layout of a slice
     depends on `lo` and is built per call. At 4096 the same fixed 60–70 ns is 1.5–2 % of a call, at 10⁶ nothing.
  2. **`xpay direct`, 4096 and 10⁶** (1.58, 1.73): two passes over the range, `scalStrided` and then
     `axpyStrided`, each as fast as its loop (at 10⁶ `scal direct` 746,654 + `axpy direct`
     982,429 = 1,729,083 against the 1,690,420 of `xpay direct`; at 4096 2,938 and 3,900–4,970
     against 5,946), while the loop does it in one pass (3,767 at 4096, 979,646 at 10⁶). No fused xpay exists and none was added.
  3. **`View` operators, every length** (3.0–8.0 at 4096 and 10⁶, 144–376 at 0 and 2, 53–202 at 16):
     two causes, both in the C above. *Fixed cost* of 1.0–1.3 µs per call (2.0–2.6 µs for `dot` and
     squared norm, which build two layouts): the layout of the operators is `(slice.pair (.id
     h(nX))).linearize`, `FinHTupleMap.pair` + `HTupleMap.rowMajorMap` + `HTupleMap.comp` over
     `HTuple`s, 35 allocations per call (71 for `dot`); the `layout view` row, which only builds it,
     is 0.98–1.26 µs at every length, i.e. the whole fixed cost. *Per element*:
     the layout has the extent-1 element axis (`jshape.prod h(nX)` with `nX = 1`), so the walk runs
     the outer loop over `hi − lo` and, for each element, a call of `walk2Rec`/`walk1Rec` on the
     element axis that does a count-1 kernel (32 calls counted for 32 elements): ~5.2 ns per
     element for axpy (`xpay` 7.5 = the scal pass 2.3 + the axpy pass 5.2), 2.3 for scal, 4.0 for
     dot, against 0.7–1.3 ns for the loops. The `View` operators are not a way to run BLAS-1 on a
     range of a vector.
  4. **`control scalLoop copy`, length 16** (1.338, median 1.288; the other controls 0.96–1.04): the
     same loop under two names; code placement, as recorded in s9 (the ratio at 16 elements has a
     resolution of about ±15 %, here once more).
  Rows at or below 1.2: `Direct` axpy, scal, dot and squared norm at 4096 and 10⁶ and the controls
  other than 4.
- **Verdict.** For ranges of a few thousand elements or more, the existing `TensorRingOps` calls on
  the layouts of `x[lo:hi]&` are what a range kernel was (1.00–1.04 of a hand-written loop; xpay
  1.6–1.7 because it is two passes), so SciLeanAMR 12.2 can be served by them. For the short
  ranges that a block solver calls (≤ 16 elements) the slice path costs 60–100 ns per call, 4–11×
  the loop, all of it the layout construction (4 allocations of `contiguous1D`), not the walk; and
  the `View` operators cost 1–3 µs per call plus 2–8 ns per element and should not be used on
  ranges. Both follow from the C above. No API was added to change this (review comment: record
  why, do not add an API); what would change it is outside this step (a layout of a slice that is
  not built per call, or a unit-stride entry point of the kernels), and is the owner's call.
- **Reproduce.** `lake build sliceRangeOpsBenchmark`, then the command above; the C: `lake env lean
  --root=<dir> -c out.c <dir>/CCheck.lean` for `@[noinline]` copies of the forms of
  `Tests/SliceRangeOps.lean`.

**r3: `layoutGatherImpl` on the profile walk; `LoopShape.lean` deleted (comment-519, item 3).**

- **Design taken: the preferred one, `push` onto a result with capacity.** The new internal
  `@[specialize] unsafe def ArrayType.gatherStrided (src : Ks) (idx stride count : USize) (acc : Ks)`
  pushes `uget src (idx + k * stride)` onto `acc` for `k < count` (count-down, `lcProof` bounds, as
  `copyStrided`). `layoutGatherImpl` (same signature, the run-time `View.extract`) is
  `walk1 (fun idx stride count acc => gatherStrided src.data idx stride count acc) r shape map.stride
  off (ArrayType.emptyWithCapacity m)`, with two run-time branches:
  - **contiguous** (`layoutCount ≠ 0` and `layoutContiguous`): one `ArrayType.copyRange` of `count`
    elements from `off` into `ArrayType.replicate m (uget src off)`. The destination of size `m`
    costs one fill pass: `ArrayType` has no allocation without a fill that `copyRange` could write
    into, and adding one would be new API (not in this round). Measured: the 1000-element row is
    5× faster than the old gather (0.20, table below).
  - **last leaf of extent 1**: `View.extract` gathers the shape `jshape.prod h(nX)`, whose last
    leaf at a scalar element is `h(1)`; walked as is, every element is a call of `walk1Rec` and a
    count-1 `gatherStrided` (the same flaw as the `View` operators in r1). When the profile is
    `.prod p .leaf` and that extent is `1`, `jshape` alone is walked (the offsets are the same, the
    runs are the rows of `jshape`). In a first bench run without this branch the 1000×1000 sub-block
    took 8.2 ms and the transpose 9.9 ms; with it 3.9 ms and 4.8 ms (old: 20.2 ms and 22.8 ms).
  The order of `walk1` (leaves left to right, outer axes first) is the row-major order of the source
  shape in which the logical `View.extract` (`fromFin`) numbers the elements, so the results agree
  (tests below).
- **C of `push` at `Buffer Float`** (`gatherStrided` specialised, scratch `/tmp/gather-r3/new.c`):
  per element one inline `memcpy` load from `src`, then `Buffer.push` = `trimBytes` (a
  `lean_nat_shiftr`/`lean_nat_mul` of the byte size on scalars and `Bytes.shrink`, which does
  nothing because the size is a multiple of 8), `Bytes.pushZeros` (exclusive and `capacity − size ≥
  8`: an 8-byte `memset` and `lean_sarray_set_size`) and the inline write (exclusive: an 8-byte
  `memcpy`). The reallocation branches of `shrink`/`pushZeros` and `lean_copy_byte_array` are taken
  only for a shared or full buffer; the result is created by `lean_mk_empty_byte_array(m * 8)`, so
  it is exclusive with capacity for all `m` elements and is never reallocated. No `lean_box_float`,
  no allocation in the loop. So `push` onto an exclusive buffer with capacity is in place, and the
  fallback (`walk2` + `copyStrided` into an unfilled destination) was not needed.
- **C of `View.extract` at `Float^[M, N]`** (run-time `M`, `N`; `@[noinline]` wrappers of a row
  `A[i, :]&`, a column `A[:, j]&`, the interior block `(1…M-2) × (1…N-2)` as `strided1D` pairs, and the
  transposed view `sndMap.prod fstMap`): after the layout (`extractMap`) the wrapper tests
  `layoutCount`/`layoutContiguous` (specialised recursions, no allocation); the row takes the
  contiguous branch (`lean_alloc_sarray` without fill, the `Buffer.ofUFn` fill loop of `replicate`,
  one `__builtin_memcpy`); the column calls `gatherStrided` once (count `M`, stride `N`); the block
  and the transpose call the rank-1 row loop `walk1Then` (a `foldRcoNativeLoop` over the rows, one
  `walk1Rec` per row reading extent and stride, one `gatherStrided` per row). No `Vector`, `toVector`,
  `Array` operation, `loopShape`/`loopStrides`, closure, `lean_apply` or `lean_box_float` in any of
  the gather functions; the old C had `toVector`, `Array.mapMUnsafe`, `loopShape`/`loopStrides`, and
  `ofFnBlocks` with one `layoutBlockBase` call per element (blocks of width 1, the extent-1 last
  axis). Run-time counts (`gdb`, entry breakpoint, second call, all allocations up to the return):
  row 54 small + 3 large, column 52 + 3, block 80 + 3, transpose 78 + 3, the same at 4×4 and 40×40,
  so nothing per element or per row; of these, one is the result buffer and the others, with the 3
  `lean_apply_1`, are the layout construction (`HTuple.rowMajorStride` and `HTuple.map` of
  `extractMap`'s `linearize`), unchanged by this step.
- **Bench, old against new.** Scratch `/tmp/gather-r3/Bench.lean` (outside the repository), compiled
  with `lake env lean --root=/tmp/gather-r3 -c` and `leanc -O3 -DNDEBUG -mfma -ffp-contract=off`,
  linked with the object list of the build; the old binary was built at `e21a627` (HEAD) before any
  change, with its `libNumLeanNative.so` copied beside it. Rows: the four extractions at 4×4 and
  1000×1000 (run-time sizes), each against a reference gather (`Tensor.ofFn` reading `A[(i, j)]`
  through the same index map, identical code in both binaries); harness and `timePair` of
  `SliceRangeOpsBenchmark` (alternating run by run, best of 15 runs of ≥ 10 ms). The checksums of
  extraction and reference agree in every row of every execution, and `check` compares the results
  of both at 4×4, 5×7 and 1000×1000 before timing. Conditions as in Phase 3 s1: CPU 11, 10 rounds,
  each round runs both binaries (order alternating), each execution after the gate (load < 6, CPU
  10 ≥ 90 % and CPU 11 ≥ 97 % idle over 3 s). Table: per row the minimum over the rounds of the best
  trial, old and new (ns per call), and the median and worst over the rounds of the new/old ratio
  normalised by the reference row of the same execution:

| size | view | old ns | new ns | new/old | median new/old (normalised by ref) | worst round | ref old | ref new |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 4x4 | row | 1,960 | 1,770 | 0.903 | 0.873 | 0.926 | 29.2 | 30.1 |
| 4x4 | column | 1,962 | 1,678 | 0.855 | 0.826 | 0.874 | 30.3 | 32.6 |
| 4x4 | block | 3,160 | 2,581 | 0.817 | 0.842 | 0.881 | 50.6 | 50.7 |
| 4x4 | transpose | 3,338 | 2,727 | 0.817 | 0.795 | 0.812 | 139.4 | 146.2 |
| 1000x1000 | row | 11,939 | 2,386 | 0.200 | 0.190 | 0.200 | 3,071 | 3,152 |
| 1000x1000 | column | 12,105 | 4,788 | 0.396 | 0.389 | 0.405 | 3,895 | 4,276 |
| 1000x1000 | block | 15,343,234 | 3,505,699 | 0.228 | 0.192 | 0.202 | 8,549,072 | 10,408,852 |
| 1000x1000 | transpose | 17,322,047 | 3,970,772 | 0.229 | 0.223 | 0.236 | 8,163,431 | 8,419,802 |

  Gate readings at the starts: load 2.3–5.5, CPU 10 idle ≥ 90.0 %, CPU 11 idle ≥ 99.0 %; `user` ≈
  `wall` (2.9–4.4 s per execution). The reference rows of the two binaries agree within 2–10 % at
  the minimum (the 1000×1000 block reference within 22 %: an 8 MB `ofFn` per call, dominated by page
  faults of the fresh allocation); the normalised ratio removes that. **No regression**: every
  extraction is faster in every round (worst round 0.93 for the 4×4 row). At 4×4 the call is
  1.7–2.7 µs either way, almost all of it the construction of `extractMap` (`pair`, `linearize`, the
  `HTuple.rowMajorStride` closures; about 50–80 allocations, unchanged); the gather itself went from
  an `ofFnBlocks` with one `layoutBlockBase` per element (plus two `toVector`s, two
  `Array.mapMUnsafe`s and `loopShape`/`loopStrides`) to one `gatherStrided` per row. At 1000×1000
  the row is one `memcpy` (0.20×), the column one strided push loop (0.39×), the block and the
  transpose one push loop per row (0.19–0.23×).

- **Tests.** `Tests/Gather.lean` unchanged (its `View.extract` `#guard`s pass; only its paragraph
  was reworded). `Tests/LayoutWalkKernels.lean`: `gather` (a test-local safe function
  `implemented_by` a wrapper of `ArrayType.layoutGatherImpl`, logical body as `View.extract`)
  against the elements at `refOffsets` (row-major offsets from `shape.toList` and the strides) with
  `==`: in every `runCase` profile (`hp()`, `hp(•)`, `hp(•,•)`, `hp(•,•,•)`, `hp((•,•),•)`,
  `hp((),•)`, `hp(•,())`) the five layouts (transposed source, stride-0 broadcast, strided
  destination, the two disjoint slices, nonzero offsets, strides ≠ 1); in `runContiguous` the
  contiguous block (offset ≠ 0) and the column-major one; and `runGatherAll`: the shape of
  `View.extract` with last leaf `h(1)` (strided rows, transposed, broadcast, after a unit factor,
  `hp(1)`, nested to the right so that the leaf is walked) and the empty shapes `(0,1)`, `(3,0)`;
  at `Buffer Float` and `Buffer Complex64`. `lake exe tests` passes.
- **Mutation checks** (each reverted): (1) offset and stride swapped in the `walk1` body passed to
  `gatherStrided`: `LayoutWalkKernels` fails first at `Float64 hp(•) b broadcast gather` (in the
  strided `hp(•)` case offset and stride are both 3), and `Tests/Gather.lean` fails to build (4
  `#guard`s); (2) the extent-1 test replaced by `true` (the last leaf always dropped): fails at
  `Float64 hp(•,•) x gather`, and 2 `#guard`s of `Gather.lean` (`Float × Float`, two components);
  (3) the contiguous `copyRange` read from offset 0: fails at `Float64 hp() x gather`
  (`Gather.lean` passes: its contiguous view has offset 0).
- **Deleted:** `NumLean/Data/Tensor/LoopShape.lean` (`Tensor.loopShape`, `Tensor.loopStrides`), its
  imports in `NumLean.lean` and `Impl/TensorType.lean`, and `ArrayType.layoutBlockBase`. `grep -rn
  'loopShape\|loopStrides\|LoopShape\|layoutBlockBase' NumLean Tests Benchmarks NumLean.lean` finds
  nothing. Docstrings updated: the module docstring and `layoutGatherImpl` of `Impl/TensorType.lean`,
  `View.extractImpl`/`View.extract`, the `View.extract` paragraph of `Tests/Gather.lean`, and
  `Interfaces/README.md` (BLAS-1 fast path: `layoutGatherImpl` is no longer a leftover; the native
  `Complex64` descriptor arrays remain). Rows in `### Removed names`; the NumLeanOpenCL work tree
  that uses the two functions is in § Downstream cleanup.

**r4: one `RCLike`-generic `LawfulRNorm` instance for tensors (comment-519, item 4).** Merged.
`NumLean/Data/Tensor/Algebra/LawfulRNorm.lean` has one section over `{K} [RCLike K]` (the variable
line of the `Inner` instance) with `Tensor.rnorm_eq_norm : RNorm.rnorm x = ‖x‖ := rfl` and
`Tensor.instLawfulRNorm [Module ℝ (Tensor X I)] [IsScalarTower ℝ K (Tensor X I)] : LawfulRNorm
(Tensor X I)`; `rnorm_smul` is `← algebraMap_smul K c v`, `norm_smul`, `RCLike.algebraMap_eq_ofReal`,
`RCLike.norm_ofReal`. The two instance arguments are there because a generic `RCLike K` gives no
`SMul ℝ (Tensor X I)`; at `ℝ` they are the tensor's own `Module ℝ`, at `ℂ` Mathlib's
`Module.complexToReal` with its scalar tower. `Tests/LawfulRNorm.lean` passes unchanged (including
`rnorm_nonneg_generic` at `ℂ^[3]`) with two new examples (`LawfulRNorm (Tensor (ℂ^[3]) (Fin 2))`,
`Tensor.rnorm_eq_norm` at `ℂ^[3]`). The names are updated in the `LawfulRNorm` docstring, the Algebra
README, Phase 1 decisions, Phase 4 decisions and N24 of § Downstream cleanup, and `### Removed names`
has the two rows. The fallback (keep both instances) was **not** taken. Cost of instance search,
measured as the number of `LawfulRNorm`/`LawfulRNormInner` examples of the test that fail under
`-DsynthInstance.maxHeartbeats=N` (old = the two instances, new = the merged one):

| N | old: failing example lines | new: failing example lines |
|---:|---|---|
| 500 | the 4 product examples | the 4 product examples and `ℝ^[3]`, `ℝ^[2,3]`, `Tensor (ℝ^[3]) (Fin 2)`, `ℂ^[3]`, `Tensor (ℂ^[3]) (Fin 2)` and 2 of the `rnorm_nonneg_generic` examples |
| 1000 | 3 product examples | the 4 product examples and `ℂ^[3]`, `Tensor (ℂ^[3]) (Fin 2)` |
| 2000 | 1 product example | the same 1 |
| 4000, 20000 (the default) | none | none |

So the merged instance needs a few hundred heartbeats more than the old one (between 500 and 2000
instead of below 500 at the tensor examples; the products dominate in both), far below the default
limit of 20000, and the elaboration time of the test file is unchanged (18 s, import-dominated).
Judged acceptable; a user who lowers `synthInstance.maxHeartbeats` below ~2000 sees the difference.

## Downstream cleanup

Paths are relative to `~/scilean/SciLean` (SciLean) and `~/scilean/SciLeanAMR` (SciLeanAMR), as
read on 2026-10-24 (master). Both repositories are read-only for G1: the items below are for their
own branches, each after the NumLean pin moves past G1.

- **N24, lawful norm classes (Phase 1).**
  - `SciLean/Basic.lean`: the local classes `LawfulRNorm` and `LawfulRNormInner` (`GAP(N24)` in the
    module docstring and in the docstrings of the two classes) are deleted; use
    `NumLean.LawfulRNorm` and `NumLean.LawfulRNormInner`. The `[LawfulRNorm X]` and
    `[LawfulRNormInner ℝ X]` binders elsewhere stay as they are (same names, now NumLean's).
  - `SciLean/LinearAlgebra/Internal/Spec/Norm.lean`, § "The lawful norm classes (`GAP(N24)`)":
    delete `instLawfulRNormTensorReal`, `instLawfulRNormInnerTensorReal`,
    `instLawfulRNormTensorNested`, `instLawfulRNormInnerTensorNested`,
    `instLawfulRNormTensorComplex`, `instLawfulRNormProd`, `instLawfulRNormInnerProd`. NumLean's
    are `Tensor.instLawfulRNorm` (every tensor over an `RCLike` storage scalar: `ℝ^[J]`, `ℝ^[I, J]`,
    nested, `ℂ^[J]`; it takes `[Module ℝ (Tensor X I)] [IsScalarTower ℝ K (Tensor X I)]`),
    `Tensor.instLawfulRNormInner` (over `RCLike`, also `ℂ`), `instLawfulRNormProd` and `instLawfulRNormInnerProd`. The local lemma
    `rnorm_nonneg_of_lawful` (used in `instLawfulRNormProd` there) becomes
    `LawfulRNorm.rnorm_nonneg`. The `GAP(N16)` and `GAP(N26)` items of that file are not G1 and
    stay (`rnorm_eq_norm_tensor`, `instFiniteDimensionalTensorReal`, …).
  - `SciLeanTests/Generalization/Instances.lean` (§ "The lawful norm classes (`GAP(N24)`)"; module
    docstring): the `inferInstance` checks now resolve to NumLean's instances; drop the `GAP(N24)`
    mentions.
- **N20, in-place copy (Phase 1).**
  - `SciLean/Basic.lean`: delete `CopyInto`, `LawfulCopyInto` and their instances (`GAP(N20)`: the
    `Tensor` instance in `section CopyInto`, the product instance and the `LawfulCopyInto` product
    instance in `section Prod`). NumLean's are `NumLean.CopyInto` (the law `copyInto_eq` is a field),
    `Tensor.instCopyInto`, `instCopyIntoProd` and `instCopyIntoOfRCOps`.
  - `SciLean/ODE/Internal/Spec/Vec.lean`: delete the `LawfulCopyInto (ℝ^[I])` instance,
    `copyByValue_lawful` and `copyInto_ext` (the last two are used in
    `ODE/Internal/Spec/{Fixed,Event,Adaptive,Attempt,Step}.lean`: where they build a lawful
    by-value instance, use `CopyInto.byValue X`, whose law is a field; where they prove two
    `CopyInto` instances equal, `copyInto_ext` is replaced by `CopyInto.copyInto_eq` on both).
  - Every `[LawfulCopyInto X]` binder is dropped (`[CopyInto X]` carries the law); grep finds them
    in `ODE/Internal/Spec/*.lean`, `ODE/Spec.lean`, `ODE/ImplicitSpec.lean`,
    `FiniteDifferences/Internal/Spec/Jvp.lean`, `FiniteDifferences/DerivativesSpec.lean`,
    `RootFinding/NewtonKrylovSpec.lean`, `RootFinding/Internal/Spec/NewtonKrylov.lean` and the tests
    `SciLeanTests/{ODEGeneral,RootFinding}.lean`; `LawfulCopyInto.copyInto_eq` becomes
    `CopyInto.copyInto_eq`.
  - `Impl.ODE.copyByValue` (`SciLean/ODE/Internal/Impl/Step.lean`, used in `Impl/{Fixed,Event,
    Adaptive,Error}.lean` and the Specs) → `CopyInto.byValue X`. The same local def in
    `SciLean/FiniteDifferences/Internal/Impl/Jvp.lean` (`copyByValue`, used by the pure `jvp`; its
    module docstring mentions `GAP(N20)`) and its `copyByValue_lawful` in
    `FiniteDifferences/Internal/Spec/Jvp.lean` go the same way.
- **Krylov solvers, real and complex versions (Phase 1, gate `Tests/ScalarOf.lean`; no `GAP`
  marker, owner decision 2026-10-23).** SciLean splits its Krylov solvers into real and complex
  versions (`gmres`/`gmresc`, `cg`/`cgc`, Lanczos, Arnoldi, …), as thin wrappers over one generic
  implementation in `K`. The real one is declared with `{R} [RealScalarOf X R] [Inner R X]`, the
  complex one with `{C} [ComplexScalarOf X C] [Inner C X]`; the scalar is inferred from `X`. The
  files that declare today's single-scalar form `{K} [RCOps R K] … [SMul K X] [Axpy K X]
  [Inner K X]`: `SciLean/LinearAlgebra/Iterative.lean` (`section Krylov`: `cg`, `cgInPlace`,
  `gmres`, `gmresInPlace`), `Krylov.lean` (`arnoldi`; `lanczos` is real only),
  `IterativeSpec.lean`, and under `Internal/Impl/` `CG.lean`, `GMRES.lean`, `Arnoldi.lean`,
  `Givens.lean`, `InnerNorm.lean` (the generic implementation stays in `K`).
- **N23, complex storage (Phase 2).** Replacement: `{R Rs} [RealModelOps R Rs] {K Ks}
  [ComplexModelOps R K Ks]` with `K^[k + 1, k]`. Markers:
  - `SciLean/LinearAlgebra/Types.lean`: the structure `Arnoldi` carries the storage binders
    `{Ks Kc nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]` for
    `h : K^[k + 1, k]` (`GAP(N23)` in its docstring) → `{Ks} [ComplexModelOps R K Ks]`.
  - `SciLean/LinearAlgebra/Krylov.lean`: `arnoldi`'s binders are the `variable` line
    `{K} {Ks Kc} {nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]` of
    `section Arnoldi` → `{K Ks} [ComplexModelOps R K Ks]`.
  - `SciLean/LinearAlgebra/Internal/Impl/Arnoldi.lean`: the flat row-major `Vector K ((k + 1) * k)`
    Hessenberg of `mgs`, `step`, `loop` and `hMatrix` (module docstring, `GAP(N23)`) is `K^[k + 1, k]`;
    the final `Tensor.ofFn` in `hMatrix` goes away.
  - `SciLean/LinearAlgebra/Internal/Impl/GMRES.lean`: `GMRES.Storage` fields `h`, `sn`, `g`
    (`Vector K _`, `GAP(N23)`) → `K^[m + 1, m]`, `K^[m]`, `K^[m + 1]`; `Storage.zero` and `start`
    follow.
  - Consequence of the missing real-case instance `ComplexModelOps R R Rs`: the generic code runs
    at a complex `K` only; a real `K` (`Float`) needs a `[RealModelOps R Rs]` version of the same
    function, so the real wrappers keep their own `Vector R`/`R^[…]` storage (a thin wrapper cannot
    reuse the `K`-generic body at `K := R`).
- **N25, flat length (Phase 2; precondition of SciLean's stiff plan Phase 2).** The stiff plan
  (`ai/notes/scilean_reborn_stiff_plan.md`, § Phase 2 "Stage solvers, simplified Newton,
  Newton–Krylov", and the N25 lines in its status list and in § "Skeleton: settled details") builds
  `StageSolver.dense` with the Jacobian typed `Float^[nI * 1, nI * 1]` "until NumLean normalizes the
  instance"; Phase 2 of that plan starts on the normalized length, so this item must land before it.
  `Af`-style types spelling `n * 1` no longer match the `HasFlatRepr` length in instance search.
  `R^[I]` has length `nI`, `R^[I, J]` `nI * nJ`, a product `nI + nJ`; a nested `Tensor (R^[J]) I` has
  `Tensor.flatLength nI nJ` (`= nI * nJ` by `Tensor.flatLength_eq_mul`). Markers:
  - `SciLean/ODE/Internal/Impl/Error.lean`: module docstring "At `R^[I]` the flat length is `nI * 1`
    (`GAP(N25)`)" is deleted; `wrmsNorm` (the loop of `ErrorNorm.wrms`) is typed at `[HasFlatRepr X Rs n]`
    and needs no change.
  - `SciLean/ODE/ImplicitAdapters.lean`: the module docstring paragraph "The choice of `.dense` on
    flat storage" ("`n = nI * 1`, … `nI * (nJ * 1)`, … `nI * 1 + nJ * 1`, … typed `R^[nI * 1,
    nI * 1]`") and the `StageSolver.dense` docstring ("gap N25 … `nI * 1` at `R^[I]`") are rewritten
    to the normalized lengths; the Jacobian of `StageSolver.dense` is `R^[nI, nI]` at `R^[I]`.
  - `SciLean/ODE/ImplicitMethodsSpec.lean`: `stepImplicit_theta_linear` (docstring "gap N25 … here
    `nI * 1`"): `Af : ℝ^[nI * 1, nI * 1]` and the two `ℝ^[nI * 1]` casts in `hAf` become `ℝ^[nI, nI]`
    and `ℝ^[nI]`.
  - `SciLeanTests/ODEGeneral.lean`, section `Implicit`: the docstring before the section (gap N25),
    the Jacobians typed `Float^[nI * 1, nI * 1]` and `Float^[nI * 1 + nJ * 1, nI * 1 + nJ * 1]`
    (examples with `jac`), the "oracle's types at a generic `I`" paragraphs, and the `Af` paragraph
    around `ofVector_toVector_fin2` (`ℝ^[2 * 1]` becomes `ℝ^[2]`).
  - The stiff plan's own N25 lines (status list item (4) and § "Skeleton: settled details") are
    updated when that plan is.
- **N27, fixed cost of BLAS-1 calls (Phase 3).** `SciLean/Optimization/Internal/Impl/LBFGS.lean`:
  the `GAP(N27)` comment above `lbfgsDirection` is removed; no code change is needed. The generic
  `Inner.inner`/`Axpy.axpy` calls cost a few ns, and the direction at `Float^[2]` is 1.24× (5 pairs)
  and 1.15× (10 pairs) of flat loops, where it was 9.0× and 8.6×. The `design.md` row N27
  (`ai/notes/design.md`, § 12) can be marked fixed, and the "accepted" remark in the generalization
  plan (`ai/notes/scilean_reborn_generalization_plan.md`) closed.
- **SciLeanAMR 12.2, BLAS-1 on blocks (served by slice views; review round 1).** The range kernels
  were removed (`### Review round 1 decisions`, `### Removed names`); a block `[lo, hi)` is the
  slice view `x[lo:hi]&` with the existing `TensorRingOps` operations.
  - `SciLeanAMR/Solve/Internal/Impl/PoissonCG.lean`, `PoissonMG.lean` and `PoissonParallel.lean`
    use slice views of the pools/pieces, `x[bp.off:bp.hi]&`, with `tensorAxpy`/`tensorScal`/
    `tensorDot` per block (CG's `x += α d` is `tensorAxpy α d x` on the two views; a squared norm is
    `tensorDot` of a view with itself). In `PoissonParallel.lean` the pieces are `RArray R` indexed
    from `c.lo`, so the range is `[bp.off - c.lo, bp.hi - c.lo)`; `dotDAd` and the `x` half of
    `xrUpdate` mix the pool `d` at `g` with a piece at `g - c.lo`, which the views allow (one view
    per operand, each cut at its own offset).
  - Measured cost (r1, `Benchmarks/SliceRangeOpsBenchmark.lean`, `Tests/SliceRangeOps.lean`): the
    direct `TensorRingOps` form on a slice is within 1.00–1.04 of a hand-written loop for axpy,
    scal, dot and squared norm at 4096 and 10⁶ elements (xpay 1.58–1.73, two passes); at lengths
    0–16 it costs 61–98 ns per call (3.6–11.5× the loop), all of it the layout construction; the
    `View` operators cost 1–3 µs per call and are not for ranges. Use the direct form per block.
  - Stay local in AMR: the fused residual update (`rSums`/`rSumsGo`, the residual half of
    `xrUpdate` with `sumSqW`/`sumSq`), the weighted squared norm, `direction`/`directionZ` (PCG) and
    `zipLeaf`; also `weights`/`jacobi`, `PMG.combine` and `PMG.scaleMul`.
  - Per-block sums start from `0`, so summing the block results changes the association of AMR's
    single running sum (`rSums` carries one accumulator pair across all blocks): the floating-point
    result differs slightly, within the rounding bounds, and AMR's tests that compare bits need
    tolerances there.
  - `SciLeanAMRBench/Main.lean` (`plan.axpyLeaf`, `plan.rSums` rows) follow the replaced functions.
  - `NUMLEAN_GAPS.md`: the row "12.2 fused BLAS-1 kernels" becomes "served by slice views; fused
    kernels stay in AMR". Row 16 (`xs[i]` elaboration timeout, SciLean N14) is not in G1 (owner,
    2026-10-23) and stays open.
- **`Tensor.loopShape`/`Tensor.loopStrides` removed (review round 1, r3).** NumLeanOpenCL master does
  not use them, but its work tree `opencl-backend-plan-phase-6` does
  (`NumLeanOpenCL/Data/Ring/{Basic,Gemv,Gemm,Elementwise}.lean`,
  `NumLeanOpenCL/Data/CLBuffer/Layout.lean`, `Tests/OpenCLTests/RingGemv.lean`), so it needs a local
  copy of the two functions or a port to `Tensor.walk1`/`walk2` (`layoutCount`, `layoutContiguous`)
  after the bump. SciLean, SciLeanAMR, SciLeanFEM, SciLeanFMM and SciLeanPPL do not use them.

### Removed names

| old | new | phase |
|---|---|---|
| `SciLean.LawfulRNorm` | `NumLean.LawfulRNorm` | 1 |
| `SciLean.LawfulRNormInner` | `NumLean.LawfulRNormInner` | 1 |
| `SciLean.Spec.LinearAlgebra.rnorm_nonneg_of_lawful` | `NumLean.LawfulRNorm.rnorm_nonneg` | 1 |
| `SciLean.CopyInto` | `NumLean.CopyInto` | 1 |
| `SciLean.LawfulCopyInto` (`.copyInto_eq`) | `NumLean.CopyInto.copyInto_eq` (law is a field; no `LawfulCopyInto`) | 1 |
| `SciLean.Impl.ODE.copyByValue` | `NumLean.CopyInto.byValue` | 1 |
| (none) | Phase 2 removed or renamed no names; it added `ComplexModelOps`, `Tensor.ofReal/re/im`, `Tensor.flatLength`, and changed the length index of `instHasFlatReprTensor` | 2 |
| `NumLean.ArrayType.sumRec` | (none: `Tensor.walk1` + `ArrayType.sumStrided`; internal `unsafe` kernel, no downstream use) | 3 |
| `NumLean.ArrayType.dotRec` | (none: `Tensor.walk2` + `ArrayType.dotStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.axpyRec` | (none: `Tensor.walk2` + `ArrayType.axpyStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.axpySelfRec` | (none: `Tensor.walk2` + `ArrayType.axpySelfStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.scalRec` | (none: `Tensor.walk1` + `ArrayType.scalStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.mulRec` | (none: `Tensor.walk2` + `ArrayType.mulStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.mulAddRec` | (none: `ArrayType.mulAddWalk`; internal `unsafe` kernel, no downstream use) | 3 |
| `NumLean.ArrayType.gemvRowsRec` | (none: `Tensor.walk2` + `ArrayType.gemvRowsStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.gerRowsRec` | (none: `Tensor.walk2` + `ArrayType.gerRowsStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.gerColsRec` | (none: `Tensor.walk2` + `ArrayType.gerColsStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.gemmRowsRec` | (none: `Tensor.walk2` + `ArrayType.gemmRowsStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.gemmColsRec` | (none: `Tensor.walk2` + `ArrayType.gemmColsStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.copySliceRec` | (none: `Tensor.walk2` + `ArrayType.copyStrided`; internal `unsafe` kernel, no downstream use) | 3 |
| `NumLean.ArrayType.copySliceSelfRec` | (none: `Tensor.walk2` + `ArrayType.copyStridedSelf`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.swapSliceSelfRec` | (none: `Tensor.walk2` + `ArrayType.swapStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.scatterRec` | (none: `Tensor.walk2` + `ArrayType.scatterStrided`; internal, no downstream use) | 3 |
| `NumLean.ArrayType.gemvRowsStrided`, `gemmColsStrided` | (kept: internal `unsafe` kernels with new arguments, `Shape`/stride `HTuple`s of the inner group instead of `Vector USize`; no downstream use) | 3 |
| `NumLean.Tensor.loopCount` | `NumLean.Tensor.layoutCount p shape` (profile recursion on the `Shape`, no vector) | 3 |
| `NumLean.Tensor.loopContiguous` (with `loopContiguousFrom`) | `NumLean.Tensor.layoutContiguous p shape strides` (profile recursion on the `Shape` and the stride `HTuple`, no vector; same meaning) | 3 |
| `Tensor.axpyRange`, `xpayRange`, `scalRange`, `dotRange`, `normSqRange`, `norm2Range` | `TensorRingOps.tensorAxpy` / `tensorScal` / `tensorDot` on slice views `x[lo:hi]&` (xpay as `tensorScal` then `tensorAxpy`; squared norm as `tensorDot x x`) | review 1 |
| `Tensor.weightedDotRange` | (none: no replacement; stays local in SciLeanAMR) | review 1 |
| `Tensor.residualUpdateRange`, `Tensor.ResidualUpdate` | (none: the fused residual update stays in SciLeanAMR, owner decision) | review 1 |
| `Tensor.rangeIndices`, `mem_rangeIndices`, `getElem_axpyRange`, `getElem_xpayRange`, `getElem_scalRange`, `dotRange_eq_foldl`, `normSqRange_eq_foldl`, `weightedDotRange_eq_foldl`, `getElem_residualUpdateRange_r`, `residualUpdateRange_weightedNormSq`, `residualUpdateRange_normSq`, `norm2Range_def` | (none: specification lemmas of the removed kernels) | review 1 |
| `ArrayType.axpyRangeLoop`, `xpayRangeLoop`, `scalRangeLoop`, `normSqLoop`, `weightedDotStrided`, `rangeStop`, `rangeCount`, `residualLoop`, the eight `…RangeImpl`s | (none: internal kernels of the removed range operations) | review 1 |
| `NumLean.Tensor.loopShape`, `NumLean.Tensor.loopStrides` (module `NumLean.Data.Tensor.LoopShape`) | (none: `Tensor.walk1`/`walk2`, `Tensor.layoutCount`, `Tensor.layoutContiguous`) | review 1 |
| `NumLean.ArrayType.layoutBlockBase` | (none: internal; `layoutGatherImpl` runs `Tensor.walk1` with the new internal `unsafe` kernel `ArrayType.gatherStrided`) | review 1 |
| `NumLean.Tensor.rnorm_eq_norm_real`, `NumLean.Tensor.rnorm_eq_norm_complex` | `NumLean.Tensor.rnorm_eq_norm` (generic over `RCLike`) | review 1 |
| `NumLean.Tensor.instLawfulRNormReal`, `NumLean.Tensor.instLawfulRNormComplex` | `NumLean.Tensor.instLawfulRNorm` (generic over `RCLike`; takes `[Module ℝ (Tensor X I)] [IsScalarTower ℝ K (Tensor X I)]`) | review 1 |
