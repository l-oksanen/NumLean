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
  `d := r*w + β*d` is not provided. Benches and IR checks are in `### Phase 3 decisions`.)

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; benches
recorded here (fast path: the small-`n` overhead removed or the remaining cost explained; fused
kernels within 10 % of hand-written loops); IR checks recorded.

### Phase 3 decisions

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
  `…Rec` loops are deleted; gemv, ger, gemm and `mulAddRec` keep `loopShape`/`loopStrides` (later step).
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
- **`layoutGatherImpl`** (`Impl/TensorType.lean`, used by `View.extractImpl`) keeps `loopShape` and
  `loopStrides`: its per-block offset split (`layoutBlockBase`) divides the block number by the extents
  of the axes by index, and it allocates its result anyway. It is the only user in `NumLean/` (the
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

**s6: range kernels `axpyRange`, `xpayRange`, `scalRange` (SciLeanAMR 12.2, part 1).**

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

**s7: range reductions `dotRange`, `normSqRange`, `weightedDotRange`, `norm2Range` (SciLeanAMR 12.2, part 2).**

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

**s8: fused residual update `residualUpdateRange` (SciLeanAMR 12.2, part 3).**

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

**s9: the range kernels against hand-written loops; final records of Phase 3.**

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
    `Array Nat` per call (outside this phase); `layoutGatherImpl` keeps `loopShape`/`loopStrides`.
- **Status of the exit criterion.**
  - `lake build NumLeanAll Tests` passes with no new warnings, no unproved placeholders, `lake exe tests` passes:
    **done**.
  - Fast path, small-`n` overhead: **removed** — 100 ns → 1.4–3.7 ns per call at `n = 2`, 4–8 ns per
    call; at `n = 16` 14–21 ns (5–7× faster); the remaining cost is explained (s3: 1.5–7 ns at
    `n = 16`, the `Tensor.dot` wrapper and `nI * nX`, and an unexplained 7 ns for `a • x` at `n = 16`
    that is in the kernel and not in the setup); L-BFGS at `Float^[2]` 9.0× → 1.24× of flat loops;
    matrix kernels not slower (s4).
  - Fused kernels within 10 % of hand-written loops: **done**, with the table above (best-against-best
    ≤ 1.09 at every length, worst single execution 1.108, placement noise as above).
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
    subsection "Range kernels (fused BLAS-1)" (the eight kernels, `Tensor.ResidualUpdate`,
    conventions, specification, within 1.09 of hand-written loops, the missing PCG direction,
    `Tests/RangeKernels.lean`); the tables stay in § Phase 3 decisions.
- `LawfulRNorm`/`LawfulRNormInner` docstrings (`RNorm/Lawful.lean`) name the real instances
  (`Tensor.instLawfulRNormReal`, `Tensor.instLawfulRNormComplex`, `instLawfulRNormProd`,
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
    are `Tensor.instLawfulRNormReal` (every tensor over `ℝ`: `ℝ^[J]`, `ℝ^[I, J]`, nested),
    `Tensor.instLawfulRNormComplex` (`ℂ^[J]`), `Tensor.instLawfulRNormInner` (over `RCLike`,
    also `ℂ`), `instLawfulRNormProd` and `instLawfulRNormInnerProd`. The local lemma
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
- **SciLeanAMR 12.2, fused kernels (Phase 3).**
  - `SciLeanAMR/Solve/Internal/Impl/PoissonCG.lean` (`PoissonPlan`, pools are
    `Tensor R (Fin p.poolSize)`, each leaf block is a range `[bp.off, bp.hi)` with `bp.hi.toNat ≤
    p.poolSize`): `dot` → `Tensor.dotRange u v lo hi h` per block, summed over the blocks.
    `axpyLeaf` (`y += a x`) → `Tensor.axpyRange a x y lo hi h` per block (CG's `x += α d` is
    `axpyRange α d x`). `rSumsGo`/`rSums`, together with the preceding `r := axpyLeaf (0 - α) Ad r`
    in `cg` → one `Tensor.residualUpdateRange α Ad w r lo hi h` per block, whose
    `weightedNormSq` and `normSq` are `rSums`' two components; the term `rc * rc * w` is
    NumLean's `(star r * r) * w`, and `r - α * Ad` is `r + (0 - α) * Ad` in IEEE arithmetic (apart
    from the sign of a zero at `α = 0`). `direction` (`d = r w + β d`) stays: the PCG direction is
    not provided. `zipLeaf` (a general `f`) and `weights`/`jacobi` stay.
  - Per-block sums start from `0`, so summing the block results changes the association of AMR's
    single running sum (`rSums` carries one accumulator pair across all blocks): the floating-point
    result differs slightly, within the rounding bounds, and AMR's tests that compare bits need
    tolerances there.
  - `SciLeanAMR/Solve/Internal/Impl/PoissonMG.lean`: in `mgpcg`, `x := p.axpyLeaf α d x` and
    `r := p.axpyLeaf α q r` → `axpyRange` per block, and every `p.dot` (`b b`, `r z`, `r r`, `d q`,
    `z q`) → `dotRange`/`normSqRange` per block. `directionZ` (`d = z + β d`) stays (not provided).
    The vector helpers `PMG.axpy` and `PMG.dot` on `RArray` (Chebyshev smoother and K-cycle) are
    whole-array versions of `axpyRange`/`dotRange` on `.data`; they can be replaced where the two
    arrays have the same `size` in their types (`Fin x.size` against `Fin y.size` needs a cast
    otherwise). `PMG.combine` and `PMG.scaleMul` stay.
  - `SciLeanAMR/Solve/Internal/Impl/PoissonParallel.lean` (`Chunk`, pieces are `RArray R`, i.e.
    `Tensor R (Fin size)` indexed from `c.lo`, while `d` is a pool indexed by `g`; the range kernels
    take one range for operands of the same `Fin n`). Replaceable, on the pieces and per block of the
    chunk, range `[bp.off - c.lo, bp.hi - c.lo)` (the pieces' sizes agree only propositionally, so
    the `Fin size` types need a cast): `sumSqW` → `weightedDotRange w r r` (`(star r * r)
    * w`), `sumSq` → `normSqRange`, and the `r` half of `xrUpdate` (`ro - α ad`, both pieces) fused
    with `sumSqW` and `sumSq` into one `residualUpdateRange α ad ws ro` per block. Stay: `dotDAd`
    (mixes the pool `d` at `g` with the piece `ad` at `g - c.lo`), the `x` half of `xrUpdate`
    (`xo + α d`: piece and pool), and `direction` (not provided, and it mixes `r`, `w` pieces with the
    pool `d`). They would be replaceable only after `d` is also cut into pieces, or by a kernel with
    two offsets, which G1 does not provide.
  - `SciLeanAMRBench/Main.lean` (`plan.axpyLeaf`, `plan.rSums` rows) follow the replaced functions.
  - `NUMLEAN_GAPS.md`: status row "12.2 fused BLAS-1 kernels" (and § 12, item 2) becomes **fixed**,
    except the PCG direction, which stays open; "hand-written loops stay" is replaced by the list
    above. Row 16 (`xs[i]` elaboration timeout, SciLean N14) is not in G1 (owner, 2026-10-23) and
    stays open.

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
