# Gap batch G1: SciLean gaps (+ two of SciLeanAMR) (2026-10-23)

Owner decisions of 2026-10-22/23 (Tomáš): NumLean's lane is C1 → G2a/G2b → C2 → **G1 (this note)**
→ C3 → C4, one PR each. G1 closes the gaps that the SciLean generalization review (SciLean PR #16 on
the forge, then still named SciLeanReborn) collected, plus two SciLeanAMR gaps moved here by the G2
triage. Scope fixed on 2026-10-23: nothing else (the OpenCL hooks `tensorMax`/op-code `map` and the
`beta = 0` GEMV/GEMM flavour stay in `~/scilean/NumLeanOpenCL/NUMLEAN_GAPS.md` for a later batch).

Sources, read them for the context of each item, do not edit them (downstream repositories):
- `~/scilean/SciLean/ai/notes/design.md` §12 (SciLean's gap list; its numbers `N…` are SciLean's,
  not NumLean's own) and the `GAP(N…)` markers in `~/scilean/SciLean/SciLean/` (N20, N23, N24, N25,
  N27, N14);
- `~/scilean/SciLean/SciLean/Basic.lean`: the local classes `CopyInto`, `LawfulCopyInto`,
  `LawfulRNorm`, `LawfulRNormInner` (the reference for the moves below) and their instances
  (`SciLean/LinearAlgebra/Internal/Spec/Norm.lean`);
- `~/scilean/SciLeanAMR/NUMLEAN_GAPS.md` §12 (item 2) and §16.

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

## Phase 1: Classes moved from SciLean, the inner-product scalar, the `x[i]` timeout

- **N24, norm laws.** Move `LawfulRNorm X` (triangle inequality, `rnorm (c • v) = |c| * rnorm v`,
  continuity) and `LawfulRNormInner 𝕜 X` (`rnorm v = √⟪v, v⟫`) into NumLean, next to `RNorm`, with
  the instances at tensors (`ℝ^[I]`, `ℝ^[I, J]`) and products (SciLean's are the reference; NumLean
  already has `requiv_rnorm_prod_eq_norm₂`). Statements as SciLean's unless the gate finds a reason.
- **N20 (SciLean's), in-place copy.** Move `CopyInto X` (`copyInto x dst = x`, reusing `dst`'s
  buffer, never reading it) and `LawfulCopyInto` into NumLean's operation classes, with the tensor
  instance through `TensorType.copySlice` on the identity layout (no new `Tensor.copy`) and products
  componentwise.
- **The inner-product scalar.** `Inner K X` does not determine `K` (`Complex64^[I]` has both
  `Inner Float` and `Inner Complex64`), so every Krylov call in SciLean names it (`gmres (K :=
  Float)`). Add a class that names the inner-product scalar of `X` with `K` an `outParam` (for
  complex tensors the complex scalar, for real ones the real scalar), so that `K` is inferred from
  `X`. The planner proposes the name and the instance set; record the decision and the reason here;
  the gate checks that SciLean's Krylov signatures could drop the explicit `(K := …)` (show it on a
  small test mirroring `gmres`'s binders).
- **N14 / SciLeanAMR 16, `x[i]` inside arithmetic times out.** `tile.set ⟨dst, h⟩ (tile[(⟨dst, h⟩ :
  Fin m)] + w[(⟨k, hk⟩ : Fin _)] * u[(⟨src, h'⟩ : Fin n)])` in a generic `[FieldOps R]` context hits
  `(deterministic) timeout at whnf` (200000 heartbeats): the `GetElem` instances of `Tensor` (the
  direct one and the `UntypedIndex` one) and `R`'s `+`/`*` are unified together. Reproduce it in a
  test (`Tests/`), find the cause (instance priorities, `outParam`s of the `UntypedIndex` path,
  default instances), fix it in the instances, and keep the reproduction as a regression test that
  elaborates within the default heartbeats. If the fix needs an API change of `GetElem` on tensors,
  stop for an owner decision.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; the moved
classes have their instances and laws; the inner-product-scalar test infers `K`; the AMR 16
reproduction elaborates; decisions recorded here.

## Phase 2: Complex-scalar storage and the flat length

Workflow-step-build: changed

- **N23, storage of a complex scalar.** `RCOps R K` carries no storage for `K`, so `K^[m, n]` at a
  generic `K` needs `{Ks Kc nK} [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]`.
  Decided: complex `K` stays (no real-only fallback). The planner chooses between a storage field
  in `RCOps` and a `ComplexModelOps R K Ks` with `RealModelOps` as the case `K = R` (mirroring
  `RealModelOps R Rs`), records the choice and the reason here, and the gate checks it: the goal is
  that generic code over `[RCOps R K]` (plus the chosen storage class) writes `K^[m, n]` with no
  storage binders. Port every NumLean use. This is a hierarchy change: refactor directly, no shims
  (rule 3), the step builds are relaxed (the phase checks build everything).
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

- **N27, BLAS-1 fixed cost.** Each `Tensor` `dot`/`axpy`/`•`/`+` call rebuilds shape and stride
  vectors, slow at small `n` (SciLean's L-BFGS at `Float^[2]`: 0.19 ms against 0.137 ms with flat
  loops). Add an identity-layout fast path (contiguous, rank-1 or full tensor) that skips the layout
  machinery, chosen at compile time where the layout is the identity. Bench: the four operations at
  `n = 2, 16, 4096, 10^6` before and after (ns per call), and the SciLean L-BFGS case reproduced in
  a NumLean benchmark if it can be without SciLean (otherwise a loop of `dot`/`axpy` of the same
  shape). Laws unchanged (the fast path is the same function).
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
