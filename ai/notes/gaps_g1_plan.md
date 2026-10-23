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
- **The inner-product scalar.** Mathlib's `Inner K X` takes `K` as an ordinary parameter, so it
  does not determine `K` from `X`, and `Complex64^[I]` legitimately has two instances, `Inner
  Complex64` (the Hermitian product) and `Inner Float` (its real part). Generic code such as
  SciLean's `gmres {K X} [RCOps R K] [Inner K X] … (A : X → X) (b x0 : X)` mentions `K` only in
  the instances, so `K` is never inferred and every call is `gmres (K := Float) …`. Add a marker
  class with `K` an `outParam`, like `ComplexOf` of G2a: `class InnerScalarOf (X : Type) (K :
  outParam Type) : Prop` (no fields; working name, the planner may improve it), with instances
  `InnerScalarOf (Tensor X I) K` from the element (`Float^[I] ↦ Float`, `Complex64^[I] ↦
  Complex64`, `ℝ^[I] ↦ ℝ`, nested tensors and products componentwise, the scalars themselves).
  Generic code then writes `{K : Type} [InnerScalarOf X K] [Inner K X]` and `K` is inferred from
  `X`; the real inner product on a complex space stays available by naming it. Record the final
  name, the instance set and the binder pattern here; the gate checks it on a test that mirrors
  `gmres`'s binders and calls it at `Float^[n]` and `Complex64^[n]` with no `(K := …)`.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; the moved
classes have their instances and laws; the inner-product-scalar test infers `K`; decisions recorded
here.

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
  at `n = 200` the new code is 2.4× faster, so only the fixed cost is the problem). Fix: when both
  layouts are the identity on the whole storage (the case of `x + y`, `a • x`, `axpy`, `dot`,
  `inner` on whole tensors), call a **single flat loop** over `0 … n-1` with stride 1 (one `for`
  with `uget`/`uset`, no layout objects, no recursion over axes), decided before any vector is built
  (ideally at compile time from the call site; otherwise one cheap test on the layout record, not
  on the built vectors); keep the general path for views. Also check that the general path's
  `loopContiguous` case is one flat loop. Measure first: ns per call of `dot`/`axpy`/`•`/`+` at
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

(filled in Phase 4)

### Removed names

| old | new | phase |
|---|---|---|
