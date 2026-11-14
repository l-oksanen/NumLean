# Cleanup C5b: one copy of each helper and proof (2026-11-13)

Second of five C5 cleanup plans (order and purpose: see `cleanup_c5_removal_plan.md`). This note removes
duplication: the same fact proved in several places, the same body written for the real and the complex case,
the same helper under several names. **It adds no features, changes no behaviour and renames no public
declaration** (public renames are `cleanup_c5_names_plan.md`; file moves and splits are
`cleanup_c5_layout_plan.md`).

The inventory is `ai/notes/cleanup_c5_findings.md` (line numbers as of `612b185`; the removal plan has shifted
some). Read the finding before working on it, and **verify it**. A finding that turns out wrong, or whose
unification makes the code longer or a proof slower, is recorded under `## Not unified` with the reason and
skipped.

Base: master with `cleanup_c5_removal_plan.md` merged. Never `lake update`, never `lake clean`, never build
Mathlib (it is cached).

## Owner decisions (2026-11-13, fixed)

1. The declarations kept by decision 1 of `cleanup_c5_removal_plan.md` stay as they are.
2. **Out of scope, left for later** (design experiments with their own benchmark gates): the Tensor products
   defined as the View products (A2), one kernel expression tree instead of two (K14), `Buffer.ofUFn.loop` through
   `mapUIdx.loop` (T5), generic bodies for the `Complex64`/`Complex32` functions (S2).
3. Per-type scalar binding tables stay plain: no macro, no builder (as in C4).

4. **`*_conj_eq` and `*New_eq_*` (A3): the class level is the API.** The statements in
   `Interfaces/TensorAlgebra.lean` (namespace `TensorRingOps`) stay and stay documented. The `Vector.*` statements
   stay as their proof support. The `ArrayType.*` copies (`Data/ArrayType/TensorRounding.lean`,
   `Data/ArrayType/TensorAlgebra.lean`) are deleted if each is an instance of the class statement or has no user;
   one that a float instance needs and the class statement cannot give stays, with a docstring saying so.

## Rules

1. **Reuse before define.** Before adding a shared helper, search NumLean, Mathlib and Batteries for it under
   another name. A new helper goes where the fact belongs (pure `Nat`/`List`/`Fin` facts under
   `NumLean/Mathlib/…` with a Mathlib-style name), not next to its first user.
2. **The general statement stays, the copies go.** Use sites call the shared lemma directly; no alias and no
   wrapper kept under an old private name. A public name that disappears and has a downstream user (search the
   downstream repositories, read-only) is kept as the one statement instead.
3. **Run-time code.** Items marked *run-time* change code that is compiled. For them the IR tests
   (`Tests/*IR.lean`), `scripts/codegen_check.py` and the listed benchmark must show no regression; quote the
   benchmark numbers before and after in the phase record. Bodies behind `implemented_by` stay behaviourally
   identical.
4. **Pinned text.** Error messages and generated code checked by `#guard_msgs` stay byte-identical.
5. **Statements do not change** except where an item says so. Proofs may be replaced by a call to the shared
   lemma.
6. Each phase records in this note what was unified, the lines removed, and `## Not unified`.
7. **New modules.** Add the `import` line to `NumLean.lean` (and to a hand-kept aggregate such as
   `Data/Tensor.lean`, `Data/Tensor/Algebra.lean`) by hand: running `scripts/fix-imports.sh` after adding a file
   reorders the whole of `NumLean.lean`, so revert that and keep the one line; a re-run must then leave the tree
   unchanged.
8. **Shared run-time dispatch takes its function argument inline.** A shared helper that receives a lambda used
   in several branches (like `gemvDispatch`/`gemmDispatch`) is `@[macro_inline]`, not `@[inline]`: with `@[inline]`
   the lambda stays a local closure and the generic loops lose their specialisation (25-60x on the `ref` rows of
   `gemmBatchConjBenchmark`), and the IR tests do not see it. Benchmark the generic (`ref`) rows, not only the
   kernels, for such an item.

## Phase 1: Facts proved in several areas [done]

- **Block index arithmetic** (T6, G3, H6): `i * n + j < m * n`, `(i * w + j) / w = i`, `(i * w + j) % w = j`
  and their bound variants have one home, `NumLean/Mathlib/Data/Nat/Block.lean` (it exists; add only what is
  missing there and not in Mathlib). Delete `STensor.mul_add_lt`, `TBounds.row_lt`, `TBounds.row_next_le`,
  `HasFlatRepr.block_add_lt`/`block_add_le`, the inline calculations in `Data/HTuple/Order.lean`, and the inline
  div/mod sites T6 lists. `TBounds` names that the `tbounds` tactic looks up by name stay as the tactic needs.
  **Done** (s1): added `Nat.mul_add_div_of_lt` to `Block.lean` (the `/` twin of core's `Nat.mul_add_mod_of_lt`);
  the inline div/mod proofs of `flatten_block_index`, `Vector.copyGather`, `getElem_copyGather`,
  `toVector_copyGather`, `HasFlatRepr.array_ext` (its `nX = 0` split is gone), `Tensor.ext` and
  `InjectiveView.getElem_set_ne` now use `mul_add_div_of_lt`, `mul_add_mod_of_lt`, `div_lt_of_lt_mul_comm`,
  `mod_lt_of_lt_mul`, `Nat.div_add_mod'` (30 lines added, 46 removed in the six files). `Nat.exists_block_decomp`
  (proposed in T6) was not added: the three existing lemmas give the split. The `Idx.lean` sites of H6 no longer
  exist (deleted in a3e08a7). The deletions of the other names in this bullet are for later steps.
  **Done** (s2): deleted `TBounds.row_lt`, `TBounds.row_next_le` and `STensor.mul_add_lt`; `row3_*`/`row4_*`, the
  `tbounds` tactic and the STensor generator and `flatIndex` use `Nat.mul_add_lt_mul_of_lt_of_lt_right` and
  `Nat.mul_add_le_mul_of_lt` (TBounds.lean and Generate.lean import `Block.lean`).
  **Done** (s3): deleted `HasFlatRepr.block_add_lt`/`block_add_le` (class fields and `block_le_size_*` call the `Nat`
  lemmas through `lt_of_size_eq`); the `calc`s of `rowMajorIndex_lt_numel`, `colMajorIndex_lt_numel` and the three
  inline sites in `Buffer/InPlace.lean` and `Buffer/Ops.lean` are one call each.
  Gate fix: the four unflatten theorems of `Data/HTuple/Order.lean` (`rowMajorUnflatten_lt`, `colMajorUnflatten_lt`,
  `rowMajorIndex_rowMajorUnflatten`, `colMajorIndex_colMajorUnflatten`) no longer derive the positivity of `numel` and
  call `Nat.div_lt_iff_lt_mul`/`Nat.mod_lt`: they use `Nat.div_lt_of_lt_mul_comm`, `Nat.mod_lt_of_lt_mul` (Block.lean) and
  core's `Nat.div_lt_of_lt_mul`; the `hdiv` of `rowMajorUnflatten_rowMajorIndex`/`colMajorUnflatten_colMajorIndex` is
  `Nat.mul_add_div_of_lt` (no `Nat.add_mul_div_left`). `grep 'div_lt_iff_lt_mul\|add_mul_div_left'` of the file is empty.
- **Entry of a reindexed tensor** (K5, A16): `getElem_reindex`, `getElem_reindex_of_fin`, `getElem_reindex_to_fin`
  and the private `getElem_nat_reindex` of `ViewMatMul.lean`: one family in `Data/Tensor/Reshape.lean`, no copy.
  **Done** (s5): `getElem_reindex_of_fin`, `getElem_reindex_to_fin` (now `getElem_reindex x rfl j`) moved from `Map.lean`
  to `Reshape.lean` for every element type `X`, next to `getElem_reindex`; the private `getElem_nat_reindex` of
  `ViewMatMul.lean` is deleted and `Tensor.getElem_nat_reindex` (`rfl`, any `X`) is the one public statement in
  `Reshape.lean`. The name `getElem_nat_reindex` therefore still exists: the old-name search must look for the
  private copy, not the name. `ComplexMap.lean` no longer imports `Map.lean` (nothing else needed it).
- **`|l.sum| ≤ (l.map |·|).sum`** (S10), proved six times: `List.abs_sum_map_le` and `List.norm_sum_map_le`
  under `NumLean/Mathlib/Data/List/` (or the Mathlib lemma, if one exists).
  **Done** (s4): `List.abs_sum_map_le` and `List.norm_sum_map_le` in `NumLean/Mathlib/Data/List/Sum.lean` (Mathlib has
  no List form); used in `Kernels.lean` (2), `SumTree.lean`, `Nonoverlapping.lean` and `RCOpsLoop.lean` (2), the
  only users of `List.le_sum_of_subadditive` left are the two lemmas. `abs_eval_le` and `abs_list_sum_le_magSum`
  stay as one-line corollaries in their own vocabulary.
- **Views of a tensor** (T1, A9): the `card_eq_numel` cast block (24 times in `View.lean`, 17 in
  `ViewMatMul.lean`) becomes `View.linearLayout`; the swap layout written inline (5 library sites, 13 in tests)
  becomes `Layout.swap`; one spelling (`asView`) for the identity view. *Run-time*: the view products are
  compiled; `Benchmarks` for the view matrix products before and after.
  **Done** (s9, view benchmark): `tensorOpsBenchmark`, median / min in µs, before (b1, b2) and after (a1, a2) `Layout.swap`.
  The machine was loaded by other builds, so the noise between two runs of one binary is up to 2x; `Layout.swap` is an
  `abbrev`, so the compiled code is unchanged. The runs drift upward with the load (b2 is already about 1.5x b1, and the
  `mat*ᵥmat` rows of a2 are 2x), so these numbers do not separate the change from the noise; a rerun on an idle machine
  is the real check.

  | row | b1 | b2 | a1 | a2 |
  |---|---|---|---|---|
  | `Float  inj.view + strided` | 247 / 216 | 282 / 256 | 306 / 287 | 285 / 252 |
  | `Float  strided + strided` | 179 / 178 | 282 / 253 | 306 / 294 | 226 / 181 |
  | `Float  View.dot strided` | 2692 / 2248 | 5363 / 2906 | 5642 / 5177 | 5135 / 4017 |
  | `Float  View.dot transp.` | 2378 / 2104 | 5630 / 4188 | 5901 / 5090 | 4625 / 4009 |
  | `Float  View mat*ᵥvec strided` | 15 / 15 | 18 / 17 | 25 / 25 | 40 / 38 |
  | `Float  View mat*ᵥvec transp.` | 21 / 21 | 24 / 24 | 49 / 36 | 55 / 55 |
  | `Float  View mat*ᵥmat strided` | 3415 / 3251 | 4084 / 3836 | 4577 / 4106 | 8169 / 8153 |
  | `Float  View mat*ᵥmat transp.` | 3667 / 3491 | 4316 / 4194 | 4346 / 4095 | 10576 / 9994 |
  `Layout.swap` (in `Layout.lean`) replaces the inline swap layout in `View.lean` (4), `ViewMatMul.lean`, `Transpose.lean`
  (`swapLayout` deleted; `Tests/ViewEntries.lean` used it and now writes `Layout.swap h(n) h(m)`; note the argument order is
  reversed: `swapLayout m n = Layout.swap h(n) h(m)`), and in 7 test files and the benchmark.
  **Done** (s10): `View.linearLayout` (`@[inline]`, next to `flatLayout`) replaces the 21 operand casts of
  `InjectiveView.vecMatMulAdd`/`matVecMulAdd`/`matMulAdd` and `View.vecMatMul`/`matVecMul`/`matMul`/
  `conjTransposeMatMul`/`matMulConjTranspose`/`batchMatMul` (`cast _ _ rfl` in `View.lean`: 24 → 4: `flatLayout`,
  `linearLayout`, `View.sum`, `InjectiveView.fill`); the swapped operands are `linearLayout` of the view
  `⟨A.data, A.layout.comp (Layout.swap …)⟩`; the `let …map` and `have h… := card_eq_numel` lines of the operands are gone,
  the output `reindex` keeps its. New `@[grind ←] InjectiveView.injective_linearLayout` (the disjointness side conditions of
  `matMulAdd` etc. were proved by `grind` through the unfolded cast). `ViewMatMul.lean`: `View.linearLayout` is added
  to the `simp only [View.…]` unfoldings; the `have h… := card_eq_numel` lines there stay, all are used by `Fin.cast`/
  `Fin.sum_congr'`/`simp [← h…]`; `eval_id_comp_swap_linearize`/`eval_id_linearize_prod` stay (a `val_linearLayout`
  would not shorten the proofs). Theorem statements are unchanged. Benchmark after `linearLayout` (c1, c2, c3; median / min
  µs, same binary and flags as s9; the machine was loaded, load average 3–5, so again the noise is up to 2x, but all rows
  lie inside the s9 spread b1…a2 and c1 is below b1 on every row):

  | row | c1 | c2 | c3 |
  |---|---|---|---|
  | `Float  inj.view + strided` | 89 / 85 | 78 / 76 | 72 / 70 |
  | `Float  strided + strided` | 75 / 71 | 81 / 79 | 71 / 70 |
  | `Float  View.dot strided` | 1981 / 1712 | 2387 / 2005 | 5380 / 1754 |
  | `Float  View.dot transp.` | 1600 / 1365 | 2646 / 2173 | 2519 / 2086 |
  | `Float  View mat*ᵥvec strided` | 9.9 / 9.8 | 16.9 / 16.8 | 12.1 / 12.1 |
  | `Float  View mat*ᵥvec transp.` | 14.1 / 13.8 | 24.0 / 23.9 | 17.3 / 17.3 |
  | `Float  View mat*ᵥmat strided` | 2311 / 2309 | 4077 / 4070 | 2956 / 2945 |
  | `Float  View mat*ᵥmat transp.` | 2629 / 2625 | 4919 / 4614 | 3507 / 3361 |
  **Done** (s11): `x.toView.toView` is written `x.asView` everywhere (87 sites in `View.lean`, `ViewMatMul.lean`, six test
  and benchmark files and one `Interfaces/README.md` example); only the definition of `Tensor.asView` keeps the old
  spelling, and its docstring says so. The `*_toView` theorem names stay. Six `simp only [View.…]` unfoldings in
  `ViewMatMul.lean` and `index_toView` got `Tensor.asView` in their simp sets. `asView` is an abbrev, so compiled code
  is unchanged.
- **HTuple range membership** (H4, H5): `Range.Valid` against `mem_prod_iff`/`mem_leaf_iff` and the 3-line block
  pasted 7 times; `mem_iff_le_lt` = `mem_rco_iff`; `zero_elementwiseLE_nat` twice; `val_mem_zero_shape`; `ofEntry`
  against `equivZeroRange`.
  **Done** (s6): deleted `HTuple.Range.Valid`, `valid_iff_le_lt` and `mem_iff_Valid` (no downstream use); `mem_zero_prod`
  is `mem_zero_prod_iff.2 ⟨_, _⟩`; the pasted blocks in `ForAllIn.lean`/`Fold.lean`/`RangeIterator.lean` are
  `mem_prod_iff.2 ⟨_, _⟩`, the leaf uses `mem_leaf_iff`, the unit uses `mem_iff_le_lt.2 ⟨True.intro, True.intro⟩`.
  `Enum.Valid` (`RangeIterator.lean`, the `Enum` membership) is a different predicate and stays.
  **Done** (s7): deleted `HTuple.Range.mem_rco_iff` (public name removed; `mem_iff_le_lt` stays) and the private
  `zero_elementwiseLE_nat` (`mem_zero_iff_lt` uses `HTuple.elementwiseLE_zero_nat`); `val_mem_zero_shape` keeps its
  statement with the one-line proof `mem_zero_iff_lt.2 i.isLt`; `FinHTuple.ofEntry` moved from `Fold.lean` to
  `Basic.lean` (same name and body) and `equivZeroRange.toFun := ofEntry`.
- **Small restatements** (A16, H17, K8): `eval_unitBatch_prod` (= `FinHTupleMap.eval_unitBatch`), `toReal_star'`,
  `rnorm_eq_norm`, `mem_rcoNativeEntries` (= `LawfulRcoNativeStep.mem_entries`), `Pretty.joinSep`
  (= `String.intercalate`); the scalar lemmas `neg_neg_exact`, `min_eq_neg_max_neg` of `MaxEntry.lean` move next
  to `LawfulROps`.
  **Done** (s8): deleted the private `eval_unitBatch_prod` (`FinHTupleMap.eval_unitBatch` is used), `toReal_star'`
  (`LawfulROps.star_eq`) and the private `rnorm_eq_norm` of `Lawful.lean` (the sides are defeq; `STensor.rnorm_eq_norm`
  is a different declaration and stays), `mem_rcoNativeEntries` (`LawfulRcoNativeStep.mem_entries`) and
  `FinHTuple.Pretty.joinSep` (`String.intercalate`). Public names removed: `mem_rcoNativeEntries`,
  `FinHTuple.Pretty.joinSep`. `neg_neg_exact` became Mathlib's `neg_neg` under `open scoped Bridge` (rule 1, reuse
  before define), not a moved lemma; `min_eq_neg_max_neg` moved to `LawfulROps.min_eq_neg_max_neg` in
  `Interfaces/Algebra/RCLike/Basic.lean`. Side effects: `instLawfulRNorm.rnorm_add_le` is the term
  `norm_add_le (E := Tensor X I) u v`; the emptied `section Scalar` of `Lawful.lean` is removed; the two
  `getElem_flat_rowMajor_cast` rewrites after `eval_unitBatch` in `MatrixRounding.lean` need `erw`.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; each fact above has one statement in the
library (search for the old names: none left); the view benchmark within noise.

**Status (Phase 1 done):** `lake build NumLeanAll Tests` succeeds (3962 jobs) with no warnings; `lake build` of every
`lean_exe` benchmark except `tests` succeeds (the old-name search found `HTuple.Range.mem_iff_Valid` still used in
`Benchmarks/FloatArrayTensorBenchmark.lean`, which the gate does not build; it now uses `HTuple.Range.mem_zero_iff_lt`;
the same build showed `Benchmarks/STensor/P2P.lean` broken since the `@[simp]` of `flatLength_one` was dropped in
phase-2/s4, fixed with `simpa [Tensor.flatLength_one]`). The whole-word search of NumLean, Tests and Benchmarks for the
old names is empty, except the documented single homes: `List.le_sum_of_subadditive` in `Data/List/Sum.lean`,
`getElem_reindex_of_fin`/`_to_fin`/`getElem_nat_reindex` in `Data/Tensor/Reshape.lean` (the private copy in
`ViewMatMul.lean` is gone), `STensor.rnorm_eq_norm`, the theorem name `index_mkView_swapLayout`, the `Layout.swap`
definition (the only `sndMap … fstMap`) and the `Tensor.asView` definition (the only `toView.toView`). Lines:
`git diff --stat edbe1a6 -- NumLean Tests Benchmarks` is 50 files, 376 insertions, 574 deletions (198 net removed, with
the new `Nat.mul_add_div_of_lt`, `List.abs_sum_map_le`, `List.norm_sum_map_le`, `LawfulROps.min_eq_neg_max_neg`,
`Layout.swap`, `View.linearLayout`). The view benchmark is in the s9/s10 tables: the machine was loaded, the noise is up
to 2x, and the s10 rows lie inside the s9 spread (an idle-machine rerun is the real check; the compiled code of
`Layout.swap` and `asView` is unchanged, `linearLayout` is `@[inline]`).

**Public names that disappeared** (for the downstream table of the final phase): `HTuple.Range.Valid`,
`HTuple.Range.valid_iff_le_lt`, `HTuple.Range.mem_iff_Valid`, `HTuple.Range.mem_rco_iff`, `STensor.mul_add_lt`,
`TBounds.row_lt`, `TBounds.row_next_le`, `HasFlatRepr.block_add_lt`, `HasFlatRepr.block_add_le`,
`mem_rcoNativeEntries`, `FinHTuple.Pretty.joinSep`, `Tensor.swapLayout`. Moved, same name: `FinHTuple.ofEntry`
(`Fold.lean` → `Basic.lean`), `Tensor.getElem_reindex_of_fin`/`_to_fin` (`Map.lean` → `Reshape.lean`). New:
`Nat.mul_add_div_of_lt`, `List.abs_sum_map_le`, `List.norm_sum_map_le`, `LawfulROps.min_eq_neg_max_neg`,
`Tensor.Layout.swap`, `View.linearLayout`, `Tensor.getElem_nat_reindex`.

## Phase 2: Kernels and tensor algebra [done]

- **K1** *run-time*. The host kernel bodies exist twice with identical code (`ArrayType.tensorMap…` and
  `ArrayType.complexTensorMap…`; the 8 `*Impl` wrappers are pairwise identical): one kernel-free set in
  `Data/ArrayType/TensorKernel.lean`, the two class instances become tables over it,
  `Data/ArrayType/ComplexTensorKernel.lean` is deleted. `Tests/TensorKernelIR.lean` and
  `Tests/ComplexTensorKernelIR.lean` unchanged. The in-place fast path for complex buffers is **not** added (a
  performance change).
  **Done** (s3): `ArrayType.tensorMap`, `tensorZip`, `tensorMapMax {R} [ROps R]`, `tensorMapSum {R} [Add R] [Zero R]`
  in `Data/ArrayType/TensorKernel.lean` are kernel-free and scalar-generic (one `@[implemented_by]` each), with one
  set of four `tensor*Impl` wrappers in `StridedTensorKernel.lean`; `instTensorKernelOpsOfArrayType` and
  `instComplexTensorKernelOpsOfArrayType` (and their lawful instances) are tables over them in the same file, and
  `instTensorKernelOpsBuffer` is a table over `Buffer.tensorMap/Zip`. `Data/ArrayType/ComplexTensorKernel.lean` is
  deleted. Public names that disappeared: `ArrayType.complexTensorMap`, `complexTensorZip`, `complexTensorMapMax`,
  `complexTensorMapSum`, `complexTensorMapImpl`, `complexTensorZipImpl`, `complexTensorMapMaxImpl`,
  `complexTensorMapSumImpl`; `ArrayType.tensorMap/tensorZip/tensorMapMax/tensorMapSum` (and their `*Impl`) and
  `Buffer.tensorMap/tensorZip` (and their `*Impl`) lost their tree arguments `k params hk`. Lines of the four files
  (`TensorKernel`, `ComplexTensorKernel`, `StridedTensorKernel`, `Buffer/TensorKernel`): 497 -> 348.
  `Tests/TensorKernelIR.lean` and `Tests/ComplexTensorKernelIR.lean` unchanged and passing, `lake build NumLeanAll
  Tests` with no warnings, `lake test` passes.
  Benchmark `kernelMapBenchmark` (`scripts/c_baseline.sh --bench kernel_map`, 8 rounds, pinned to cpu 11; ns per
  entry, ratio = new/ref, median over the rounds; `ref` is the hand-written loop of the same binary). Before: load
  average 1.6-1.9 at the gated rounds, but rounds 0-1 ungated (load 5-7, another job on the machine); after: all 8
  rounds gated, load 1.4-1.7 (4.6 in the last one).

  | kernel (n)         | before new | before ref | before ratio | after new | after ref | after ratio | budget |
  |--------------------|-----------:|-----------:|-------------:|----------:|----------:|------------:|-------:|
  | map_owned (1000)   | 13.06      | 11.90      | 0.945        | 13.69     | 12.22     | 0.958       | 1.1    |
  | map_shared (1000)  | 13.33      | 17.04      | 0.882        | 15.05     | 12.35     | 0.917       | 1.1    |
  | logsumexp (1000)   | 8.71       | 9.53       | 0.892        | 8.16      | 7.39      | 0.944       | 1.05   |
  | softmax (1000)     | 10.37      | 17.40      | 0.675        | 8.90      | 13.34     | 0.701       | 1.05   |
  | map_owned (10^6)   | 16.26      | 20.43      | 0.829        | 13.25     | 14.70     | 0.995       | 1.1    |
  | map_shared (10^6)  | 16.55      | 20.37      | 0.849        | 15.27     | 13.60     | 1.008       | 1.1    |
  | logsumexp (10^6)   | 8.87       | 11.42      | 0.793        | 7.12      | 7.84      | 0.851       | 1.05   |
  | softmax (10^6)     | 10.27      | 15.70      | 0.697        | 8.29      | 10.90     | 0.745       | 1.05   |

  All after ratios are inside the budget. The absolute ns of both sides move by 10-30% between the two runs (the
  `ref` side too, which this change does not touch: the before `ref` values at 1000 entries lie between 11.9 and
  17.0, so the machine noise is of that size); the `new` side did not get slower beyond it (`new` ns at 10^6: 16.3 ->
  13.2, 16.6 -> 15.3, 8.9 -> 7.1, 10.3 -> 8.3). Records: `/tmp/kmb_before.jsonl`, `/tmp/kmb_after.jsonl` (not kept
  in `perf/kernels/`).
- **K2** the `compile_kernel` rule procedures written three times: shared helpers `kernelParam?`, `kernelLit?`,
  `throwKernelUnsupported`, `collectKernelParams` in one meta module (rule 4 for the error texts).
  **Done** (s2): new meta module `NumLean/Interfaces/Kernel/CompileMeta.lean` (namespace `NumLean.KernelExpr`) with
  `isKernelLiteral`, `collectParamsOfTypes`, `assignParamVector` (moved unchanged) and the new `kernelParam?`,
  `kernelLit?`, `throwKernelUnsupported`, `collectKernelParams`; the 12 ruleprocs are 2-5-line calls of them (the
  complex `Supported:` list is `complexKernelSupported` in `ComplexCompile.lean`). Deleted public meta names:
  `KernelExpr.collectParams`, `complexKernelParam?`, `throwComplexKernelUnsupported`,
  `collectComplexKernelParams`. Lines: `Compile.lean` + `ComplexCompile.lean` 805 -> 635, plus 177 in
  `CompileMeta.lean` (812 in all: the code is shorter, the docstrings of the shared helpers are new). Error texts byte-identical
  (`#guard_msgs` in `Tests/KernelExpr.lean`, `Tests/ComplexKernelExpr.lean` unchanged and passing).
- **K4** `Tensor/Map.lean` and `Tensor/ComplexMap.lean`: the 7 theorems with identical proofs, and the same one
  level down in the two class files, are stated once at `Vector` level and used from both.
  **Done** (s4): new `NumLean/Data/Tensor/KernelEntries.lean` with `Tensor.getElem_of_toVector_eq_tensorMap`,
  `Tensor.getElem_of_toVector_eq_tensorZip` and `Tensor.tensorSum_map_reindex_eq_foldl`. The four class-level
  `get_tensorMap`/`get_tensorZip` (`TensorKernelOps`, `ComplexTensorKernelOps`) are now `exact` of the first two
  applied to the class law, and `mapSum_eq_foldl`/`cmapSum_eq_foldl` are `rw [law]; exact` of the third. Lines:
  the five touched files lose 27 and gain 16 (net -11), the new module has 67 lines, of which about 25 are proofs
  and the rest statements and docstrings, so the total grew by about 56 lines; the duplicated proofs (two 5-line blocks twice, one 6-line block twice) are gone. All statements are
  unchanged. `NumLean.lean` and the hand-kept `Data/Tensor.lean` list the module; `scripts/fix-imports.sh` leaves
  the tree unchanged.
- **K6** the five copies of the `is*Kernel*_iff` proof: one lemma or one tactic block.
  **Done** (s1): the four remaining `_iff` proofs are one line each, `simp only [Is…Kernel…, Fin.forall_fin_succ_pi,
  Fin.forall_fin_zero_pi]; rfl`, using Mathlib's `Fin.forall_fin_succ_pi` / `Fin.forall_fin_zero_pi` (no new lemma);
  the fifth copy (`isComplexKernel₂_iff`) had already gone in the removal plan.
- **A1** the entry of a cast GEMM/GEMV output, proved three to four times in `Equiv.lean`, `BatchConjMatMul.lean`,
  `MatrixRounding.lean`, `ViewMatMul.lean`: one `Data/Tensor/Algebra/Internal/ProductEntries.lean` (output
  position for `i : I`, operand reads), all private users call it.
  **Done** (s10): new `NumLean/Data/Tensor/Algebra/Internal/ProductEntries.lean` (imports `VMul.lean`, imported
  by `Equiv.lean` and the hand-kept `Data/Tensor/Algebra.lean`; no ring law, the output positions take only
  `[RingOps R] [Star R] [TensorRingOps Rs R]`). Public names: the output positions `Tensor.getElem_gemvOut`,
  `getElem_gemmOutUnit`, `getElem_gemmOut` (entry `i`, `(i, l)`, `(s, i, l)` of the cast output, for indices of
  the tensor's own index types, equals the kernel output at the leaf tuples of `toFin i`, …; then
  `get_tensorGemvNew`/`get_tensorGemmNew` or the rounding laws apply) and the operand reads
  `getElem_flat_cast`, `getElem_flat_id_cast`, `getElem_flat_rowMajor_cast`, `getElem_flat_colMajor_cast`
  (`Fin` indices, the summation index as `fromFin`). `MatrixRounding.lean` loses its `IndexLemmas` section (the six
  private lemmas `getElem_flat_of_layout_eq`, `getElem_flat_cast`, `getElem_flat_layout_id_cast`,
  `getElem_flat_rowMajor_cast`, `getElem_matVecMul_eq_tensorGemvNew`, `getElem_matMul_eq_tensorGemmNew`, 94
  lines); its private `matVecMul_entry_error_le`/`matMul_entry_error_le` now take `i : I` (so the public proofs
  lose their `fromFin_toFin` step) and call `getElem_gemvOut`/`getElem_gemmOutUnit`. File 530 -> 437 lines, new
  module 162 lines (most of it the general statements, the column-major read and `getElem_gemmOut`, which the
  remaining users `Equiv.lean`, `BatchConjMatMul.lean` take up in part 2). Public statements unchanged.
  **Done** (s11): the ten private `_fin` lemmas are gone (`Equiv.lean`: `getElem_matVecMul_fin`,
  `getElem_vecMatMul_fin`, `getElem_matMul_fin`; `BatchConjMatMul.lean`: `getElem_gemmOut_fin`,
  `getElem_gemmOutUnit_fin` and the five product `_fin` lemmas) with their 4-line wrappers. Each public entry lemma
  is now one `rw` of a shared exact entry and one `simp only` with the operand reads, e.g. `rw [batchMatMul,
  getElem_gemmOut_eq_sum (J := J)]; simp only [starIf_false, one_mul, HTuple.getElem_leaf,
  getElem_flat_batchRowMajor_cast]`. New vocabulary: `FinHTuple.ofIndex i` (an `abbrev` for the one-entry tuple
  `⟨h((toFin i).1), (toFin i).2⟩`) and `FinHTuple.sum_ofIndex` (sum over `FinHTuple h(n)` = sum over `I`) in
  `Interfaces/TensorIndexType.lean`, next to `FinHTuple.fromFin_leaf`/`sum_fromFin`. `ProductEntries.lean` gains
  the exact entries `getElem_gemvOut_eq_sum`, `getElem_gemmOutUnit_eq_sum` (it takes the unbatched layouts, so
  `eval_unitBatch` is absorbed), `getElem_gemmOut_eq_sum` (under `[CommRing R] [LawfulTensorRingOps Rs R]`) and
  the reads `getElem_flat_batchRowMajor_cast`, `getElem_flat_sharedRowMajor_cast`. The reads now take tensor
  indices (`i : I`, `j : J`), so the `fromFin_toFin` steps and `getElem_flat_of_layout_eq` are gone, and
  `MatrixRounding`'s private `matVecMul_entry_error_le`/`matMul_entry_error_le` sum over `J` (their public proofs
  lose the `IndexType.sum_fromFin` rewrite). Lines: `Equiv.lean` 358 -> 282, `BatchConjMatMul.lean` 245 -> 94,
  `MatrixRounding.lean` 437 -> 417, `ProductEntries.lean` 162 -> 241, `TensorIndexType.lean` +16; net -129.
  Public statements and `@[simp]` attributes unchanged; `Tests/BatchConjMatMul.lean`, `Tests/ViewMatMul.lean`
  unchanged and pass. `ViewMatMul.lean` (View products at linearized view layouts, not the cast layouts) is
  handled in s12.
  **Done** (s12): `ViewMatMul.lean` has one private section `ViewEntries`: `rowMajorTuple i` (an `abbrev`, the
  tuple of the canonical shape `ishape` at `Fin.cast card_eq_numel (toFin i)`), `numel_eq I` (`ishape.numel = nI`,
  for `simp`), `sum_rowMajorTuple` (sum over the tuples of `jshape` = sum over `J`) and the output positions with
  the exact law and the sum over `J`: `getElem_viewGemvOut_eq_sum`, `getElem_viewGemmOutUnit_eq_sum` (unbatched
  layouts, `eval_unitBatch` inside), `getElem_viewGemmOut_eq_sum`. The gemv form was shared too, so all six
  `getElem_*_toView` proofs call them: the four `obtain ⟨a, ha⟩ … ⟨b, hb⟩ … hw` blocks, the two gemv
  `getElem_nat_congr (by simp : …)` steps and the six `sum_fromFin`/`Fin.sum_congr'` reindexings are gone
  (`grep -c 'obtain ⟨a, ha⟩'` is 0); each proof is now `simp only [View.…]; rw [getElem_view…_eq_sum (J := J)]`,
  one `simp only` and the two operand reads. They stay private in `ViewMatMul.lean` because they need the
  `TensorIndexType` shapes and the View layouts. The six theorems (statements included) went from 166 to 70
  lines; the section with its docstrings adds 97, so the file went from 318 to 323 lines. That is about even, so the gain is one place
  for the index arithmetic, not lines. Statements of the `*_toView` theorems unchanged; `Tests/ViewMatMul.lean`
  unchanged and passes.
  **A1 total** (`git diff --stat 80bb98b`, the commit before s10): `Equiv.lean` 357 -> 282, `BatchConjMatMul.lean`
  245 -> 94, `MatrixRounding.lean` 530 -> 417, `ViewMatMul.lean` 318 -> 323 (-334 lines over the four), plus the new
  `Internal/ProductEntries.lean` (241) and `Interfaces/TensorIndexType.lean` +16 (`FinHTuple.ofIndex`,
  `sum_ofIndex`) and two import lines: 479 insertions, 554 deletions, net -75.
- **A3** by decision 4 above.
  **Done** (s5): deleted `ArrayType.tensorGemv_conj_eq`, `tensorGemm_conj_eq`, `tensorGemvNew_conj_eq`,
  `tensorGemmNew_conj_eq` (59 lines of `Data/ArrayType/TensorRounding.lean`, with the section heading) and
  `ArrayType.tensorGemvNew_eq_tensorGemv`, `tensorGemmNew_eq_tensorGemm` (30 lines of
  `Data/ArrayType/TensorAlgebra.lean`). The whole-word search over NumLean, Tests, Benchmarks, SciLean, SciLeanFEM,
  SciLeanFMM, SciLeanAMR, SciLeanGeometry, NumLeanOpenCL, NumLeanSparse, NumLeanSpecialFunctions and
  ~/Documents/sympert found no user outside the `Vector.*` / `TensorRingOps.*` statements themselves, so none was
  kept. The module docstring of `TensorRounding.lean` and the README paragraph on conjugation flags now name only
  the two levels `Vector.*` and `TensorRingOps.*`.
- **A6** the real rounding proof repeats one 12-line block six times; the complex twin already has the helper.
  **Done** (s6): one private `ArrayType.gemvEntry_error_le` in `Data/ArrayType/TensorRounding.lean` (over the
  summation shape `ks`, entry functions `p q : FinHTuple ks → R`, flags `cA cB`, `alpha`, `beta : Option R`, `c`,
  `out` and the fold equation `hout`; `none` is the scaled loop, `some` the affine loop; the conclusion is the
  `FinHTuple`-sum bound of the class fields). `tensorGemv_error_le`, `tensorGemm_error_le` are one `exact` of it,
  `tensorGemvNew_error_le`, `tensorGemmNew_error_le` the `beta = none` call plus one `simpa`; no
  `scaled_foldl_mul_error_le`/`affine_foldl_mul_error_le` call is left in the fields. Statements of the class and
  of `lawfulRoundingTensorRingOps` unchanged. `TensorRounding.lean` 172 -> 162 lines (the six 12-line blocks are
  gone, the helper with its docstring is 53 lines). Elaboration (`lake env lean -Dprofiler=true`, machine load 9-11,
  so rough): tactic execution 1.17 s -> 0.36-0.51 s, simp 285 ms -> 110-185 ms, typeclass inference 471 ms ->
  200-270 ms; faster, not slower.
- **A12** *run-time, unsafe*. The native `Complex64` wrappers repeat the descriptor code for gemv/gemvNew and
  gemm/gemmNew: one descriptor builder. The GEMM benchmark at `Complex64` before and after.
  **Done** (s9): `Complex64.gemvNativeOn` and `gemmNativeOn` in `Data/Scalars/Complex64/NativeTensorAlgebra.lean`
  build the descriptor and make the `Native.gemv`/`Native.gemm` call once per kernel, on the destination bytes and
  layout they are given and `beta : Option Complex64` (`hasBeta := beta.isSome`, `β := beta.getD ⟨0, 0⟩`, the
  generic backend's `gemvRun`/`gemmRun` pattern); the four wrappers are 2-5 lines (`Native` ones pass
  `Buffer.unsafeToByteArray y.data` and `ymap`, the `New` ones `none`, `Bytes.allocUninit (n * 16)` and
  `rowMajorMap …`). Descriptor order and capacity, flags and β parts are those of the old code, and the trust
  paragraphs stay on the four wrappers. The file is 154 -> 159 lines (two builders with docstrings replace the
  four copies of the descriptor code). `lake build NumLeanAll Tests` (no warnings) and `lake test` pass, including
  `Complex64NativeKernels`, `GemmBatchConj`, `Complex64TensorAlgebraEval`; the `guard` lines of
  `gemmBatchConjBenchmark --lines new` and `--lines ref` are equal, and equal to those of the binary before the
  change.
  Benchmarks, `taskset -c 11`, min and median over 6 alternating runs of the two binaries (machine load 5-8, shared:
  single runs vary by a factor 2 for the same binary; `gemmBatchConjBenchmark --lines new`, `_c64` kernels, native
  instance, and the `native` column of `complex64GemvBenchmark`):

  | kernel                | before min | before med | after min | after med |
  |-----------------------|-----------:|-----------:|----------:|----------:|
  | bmm_small_c64 (ms)    | 6.3        | 10.9       | 6.15      | 10.6      |
  | bmm_large_c64 (ms)    | 207        | 398        | 233       | 301       |
  | conj_tn_c64 (ms)      | 5.24       | 11         | 3.58      | 5.48      |
  | conj_nt_c64 (ms)      | 4.17       | 8.07       | 4.03      | 5.5       |
  | matmul_c64 (ms)       | 3.3        | 7.02       | 3.65      | 5.96      |
  | matmul_thin_c64 (ms)  | 3.46       | 8.34       | 3.41      | 6.55      |
  | native GEMV 1x1 (µs)  | 0.148      | 0.304      | 0.105     | 0.225     |
  | native GEMV 10x10     | 0.264      | 0.551      | 0.226     | 0.463     |
  | native GEMV 32x32     | 1.19       | 2.21       | 1.02      | 1.51      |
  | native GEMV 256x256   | 57.8       | 96.9       | 51.9      | 82.3      |
  | native GEMM 10x10     | 1.87       | 2.72       | 1.82      | 3.01      |
  | native GEMM 32x32     | 29.5       | 35.3       | 32.4      | 73        |
  | native GEMM 256x256   | 14800      | 17800      | 15300     | 26000     |

  All rows are within the run-to-run noise (the largest minimum change, `bmm_large_c64` 207 -> 233 ms, is inside the
  spread of the before runs, 207-398 ms).
- **A13** `StridedTensorAlgebra.lean`: the conjugation dispatch written twice becomes one function. *Run-time*.
  **Done** (s8): `gemvDispatch (conjA : Bool) (k : (K → K) → Ks)` and `gemmDispatch (conjA conjB : Bool)
  (k : (K → K) → (K → K) → Ks)` in `Data/ArrayType/StridedTensorAlgebra.lean` hold the only `match conjA` and `match
  conjA, conjB`; `tensorGemvImpl`, `tensorGemmImpl`, `tensorGemvNewImpl`, `tensorGemmNewImpl` call them
  (`gemmDispatch conjA conjB fun opA opB => gemmRun opA opB …`). They are `@[macro_inline]`, not `@[inline]`: with
  `@[inline]` the lambda `k` stays a local function used in four branches, is called through a closure, and the
  generic loops lose their specialisation (the `ref` rows of `gemmBatchConjBenchmark`, which call the generic
  `tensorGemm`/`tensorGemmNew` directly, went from 3-7 ms to 140-160 ms, 25-60 times slower; the IR tests did not
  catch it); `@[macro_inline]` substitutes the lambda into each branch, so the loops see literal maps again.
  The file is 507 -> 514 lines (the 20 lines of branches are replaced by two 7-line functions with docstrings).
  `lake build NumLeanAll Tests`, `lake test`, `Tests/CodegenFixtures/run.sh` pass; `Tests/MatMulNoFill.lean` and
  the other IR tests unchanged.
  Benchmarks, ns per call, `taskset -c 11` (the machine was shared, load average 6-13, so single runs vary by a
  factor 2-3 even for the same binary; the table is the minimum and the median over 8 alternating runs of the
  two binaries (`gemmBatchConjBenchmark --lines new`, the `_f64` kernels, which use the generic instance; ms) and
  over 6 alternating runs (`complex64GemvBenchmark`, the `Lean impl` column, generic loops)):

  | kernel                    | before min | before med | after min | after med |
  |---------------------------|-----------:|-----------:|----------:|----------:|
  | bmm_small_f64 (ms)        | 2.59       | 3.36       | 2.70      | 3.30      |
  | bmm_large_f64 (ms)        | 160.3      | 263.0      | 163.1     | 203.4     |
  | conj_tn_f64 (ms)          | 3.12       | 3.98       | 3.23      | 3.90      |
  | conj_nt_f64 (ms)          | 1.63       | 2.11       | 1.68      | 2.02      |
  | matmul_f64 (ms)           | 2.60       | 3.06       | 2.66      | 3.15      |
  | matmul_thin_f64 (ms)      | 1.65       | 2.22       | 1.51      | 2.19      |
  | c64 GEMV 1x1 (ns)         | 34.7       | 43.6       | 37.5      | 46.4      |
  | c64 GEMV 10x10 (ns)       | 340        | 461        | 329       | 572       |
  | c64 GEMV 32x32 (µs)       | 2.96       | 3.46       | 2.40      | 3.61      |
  | c64 GEMV 256x256 (µs)     | 147.6      | 213.4      | 107.8     | 139.1     |
  | c64 GEMM 10x10 (µs)       | 4.07       | 5.39       | 3.21      | 4.32      |
  | c64 GEMM 32x32 (µs)       | 96.7       | 130.6      | 90.6      | 108.5     |
  | c64 GEMM 256x256 (ms)     | 38.2       | 49.5       | 31.7      | 48.0      |

  All rows are equal within the noise (minima within 5% in the `_f64` rows; the c64 rows are not slower).
- **A20** `Data/Prod/Algebra/Ring.lean` proves 18 fields by hand where `Group.lean` uses the bridge.
  **Done** (s7): `LawfulSemiringOps (A × B)` and `LawfulRingOps (A × B)` in `Data/Prod/Algebra/Ring.lean` are bridge
  proofs as in `Group.lean` (`let : CommSemiring A := NumLean.Bridge.instCommSemiringOfOps`, same for `B`, `exact
  instLawfulSemiringOpsOfCommSemiring`; `instCommRingOfOps` and `instLawfulRingOpsOfCommRing` for the ring). The
  hand-written product data (`SemiringOps`, `RingOps`) is definitionally the data the bridge derives from Mathlib's
  `Prod` instances (the `exact` elaborates unchanged), so the data instances stay as they were. 70 -> 36 lines
  (34 removed); `set_option linter.unusedSimpArgs false` is gone, nothing needs it. Statements and
  `Tests/BridgeRoundTrip.lean` unchanged.

**Exit criterion:** builds with no new warnings; tests, IR tests and `scripts/codegen_check.py` unchanged; the
kernel-map and GEMM benchmarks within noise (numbers recorded).

**Status (Phase 2 done):** `lake build NumLeanAll Tests` succeeds (3964 jobs) with no warnings; `lake test` exits 0
(including `Complex64NativeKernels`, `GemmBatchConj`, `Complex64TensorAlgebraEval`); `bash
Tests/CodegenFixtures/run.sh` exits 0; `git diff --stat 330a1f5 -- 'Tests/*IR.lean' scripts/codegen_check.py
Benchmarks/CBaseline` is empty (every IR test, the codegen check and the C baselines are unchanged since the end of
Phase 1); `lake build` of every `lean_exe` benchmark target except `tests` (22 targets) succeeds, and none needed a fix.
The whole-word search of NumLean, Tests and Benchmarks for the removed names (below, the six `ArrayType.*_conj_eq` /
`*New_eq_*`, the ten private `_fin` lemmas, the six private index lemmas of `MatrixRounding`, `complexKernelParam?`,
`KernelExpr.collectParams`, `ArrayType.ComplexTensorKernel`) is empty, except the names `tensorGemv_conj_eq`,
`tensorGemm_conj_eq`, `tensorGemvNew_conj_eq`, `tensorGemmNew_conj_eq`, `tensorGemvNew_eq_tensorGemv`,
`tensorGemmNew_eq_tensorGemm`, which still exist at the two levels kept by decision 4 (`Vector.*` in
`Data/Vector/TensorAlgebra/Lemmas.lean`, `TensorRingOps.*` in `Interfaces/TensorAlgebra.lean`) and are named in the
README paragraph on conjugation flags. The same search, read-only, in SciLean, SciLeanFEM, SciLeanFMM, SciLeanAMR,
SciLeanGeometry, NumLeanOpenCL, NumLeanSparse, NumLeanSpecialFunctions and ~/Documents/sympert (sources `*.lean`,
`*.md`, `*.sh`, `*.py`, without `.lake*`, `.agentcall`, `.git`) found no use of a removed name (and none of
`ArrayType.tensorMap/Zip/MapMax/MapSum` or `Buffer.tensorMap/Zip`, whose tree arguments went away): the only text hit
is a mention of `Tensor.getElem_vecMatMul_fin` in a plan note of SciLeanFEM, which is a private lemma of the pinned
NumLean (it was private at `330a1f5` too), not a use. So no removed name is restored. Hits in `.agentcall` logs and in
copies of NumLean under the downstream `.lake*`/`.agentcall` directories are older NumLean versions, not users.

*Lines:* `git diff --stat 330a1f5 -- NumLean Tests Benchmarks scripts` is 36 files, 1093 insertions, 1397 deletions
(304 net removed), including the three new modules `Interfaces/Kernel/CompileMeta.lean` (177 lines),
`Data/Tensor/KernelEntries.lean` (67) and `Data/Tensor/Algebra/Internal/ProductEntries.lean` (241), and the deleted
`Data/ArrayType/ComplexTensorKernel.lean` (96). Per item: K1 four files 497 -> 348; K2 805 -> 812 (the code is
shorter, the docstrings of the shared helpers are new); K4 about +56 (the new module is mostly statements and
docstrings; the duplicated proofs are gone); K6 -24 (2 insertions, 14 deletions in each of `Expr.lean` and
`ComplexExpr.lean`); A1 net -75 over six files (the four users lose 334, ProductEntries is 241, and `ViewMatMul.lean`
is about even); A3 -89; A6 172 -> 162; A12 154 -> 159; A13 507 -> 514; A20 70 -> 36. Items A12 and A13 are
run-time items and grew slightly, since the shared function has its own docstring; the gain is one place for the
conjugation dispatch and one for the native descriptor.

*Benchmarks* (the numbers are those of the `**Done**` lines of K1, A13 and A12 above; the machine was shared, so the
noise was up to a factor 2-3 for single runs, and from A13 on the tables are minimum and median over alternating
runs of the old and new binaries). All rows are within the noise, and every `kernel_map` ratio is inside its budget.
K1, `kernelMapBenchmark` (`scripts/c_baseline.sh --bench kernel_map`, 8 rounds, ratio new/ref):

| kernel (n)         | before new | before ref | before ratio | after new | after ref | after ratio | budget |
|--------------------|-----------:|-----------:|-------------:|----------:|----------:|------------:|-------:|
| map_owned (1000)   | 13.06      | 11.90      | 0.945        | 13.69     | 12.22     | 0.958       | 1.1    |
| map_shared (1000)  | 13.33      | 17.04      | 0.882        | 15.05     | 12.35     | 0.917       | 1.1    |
| logsumexp (1000)   | 8.71       | 9.53       | 0.892        | 8.16      | 7.39      | 0.944       | 1.05   |
| softmax (1000)     | 10.37      | 17.40      | 0.675        | 8.90      | 13.34     | 0.701       | 1.05   |
| map_owned (10^6)   | 16.26      | 20.43      | 0.829        | 13.25     | 14.70     | 0.995       | 1.1    |
| map_shared (10^6)  | 16.55      | 20.37      | 0.849        | 15.27     | 13.60     | 1.008       | 1.1    |
| logsumexp (10^6)   | 8.87       | 11.42      | 0.793        | 7.12      | 7.84      | 0.851       | 1.05   |
| softmax (10^6)     | 10.27      | 15.70      | 0.697        | 8.29      | 10.90     | 0.745       | 1.05   |

A12, `gemmBatchConjBenchmark --lines new` `_c64` kernels and the native rows of `complex64GemvBenchmark`:

| kernel                | before min | before med | after min | after med |
|-----------------------|-----------:|-----------:|----------:|----------:|
| bmm_small_c64 (ms)    | 6.3        | 10.9       | 6.15      | 10.6      |
| bmm_large_c64 (ms)    | 207        | 398        | 233       | 301       |
| conj_tn_c64 (ms)      | 5.24       | 11         | 3.58      | 5.48      |
| conj_nt_c64 (ms)      | 4.17       | 8.07       | 4.03      | 5.5       |
| matmul_c64 (ms)       | 3.3        | 7.02       | 3.65      | 5.96      |
| matmul_thin_c64 (ms)  | 3.46       | 8.34       | 3.41      | 6.55      |
| native GEMV 1x1 (µs)  | 0.148      | 0.304      | 0.105     | 0.225     |
| native GEMV 10x10     | 0.264      | 0.551      | 0.226     | 0.463     |
| native GEMV 32x32     | 1.19       | 2.21       | 1.02      | 1.51      |
| native GEMV 256x256   | 57.8       | 96.9       | 51.9      | 82.3      |
| native GEMM 10x10     | 1.87       | 2.72       | 1.82      | 3.01      |
| native GEMM 32x32     | 29.5       | 35.3       | 32.4      | 73        |
| native GEMM 256x256   | 14800      | 17800      | 15300     | 26000     |

A13, `gemmBatchConjBenchmark --lines new` `_f64` kernels and the generic rows of `complex64GemvBenchmark`:

| kernel                    | before min | before med | after min | after med |
|---------------------------|-----------:|-----------:|----------:|----------:|
| bmm_small_f64 (ms)        | 2.59       | 3.36       | 2.70      | 3.30      |
| bmm_large_f64 (ms)        | 160.3      | 263.0      | 163.1     | 203.4     |
| conj_tn_f64 (ms)          | 3.12       | 3.98       | 3.23      | 3.90      |
| conj_nt_f64 (ms)          | 1.63       | 2.11       | 1.68      | 2.02      |
| matmul_f64 (ms)           | 2.60       | 3.06       | 2.66      | 3.15      |
| matmul_thin_f64 (ms)      | 1.65       | 2.22       | 1.51      | 2.19      |
| c64 GEMV 1x1 (ns)         | 34.7       | 43.6       | 37.5      | 46.4      |
| c64 GEMV 10x10 (ns)       | 340        | 461        | 329       | 572       |
| c64 GEMV 32x32 (µs)       | 2.96       | 3.46       | 2.40      | 3.61      |
| c64 GEMV 256x256 (µs)     | 147.6      | 213.4      | 107.8     | 139.1     |
| c64 GEMM 10x10 (µs)       | 4.07       | 5.39       | 3.21      | 4.32      |
| c64 GEMM 32x32 (µs)       | 96.7       | 130.6      | 90.6      | 108.5     |
| c64 GEMM 256x256 (ms)     | 38.2       | 49.5       | 31.7      | 48.0      |

One real regression was caught and fixed on the way: in A13 the first version of `gemvDispatch`/`gemmDispatch` used
`@[inline]`; the build and every IR test passed, but the `ref` rows of `gemmBatchConjBenchmark` (generic
`tensorGemm`/`tensorGemmNew`) went from 3-7 ms to 140-160 ms because the lambda argument stayed a local function used
in four branches. `@[macro_inline]` restored the speed, and the docstring says why. The IR tests do not cover this
call path.

*`## Not unified`:* the only entry of this phase is the K4 one (the max fact and the four `getElem_map`-family twins),
in the section at the end of this note. K1, K2, K6, A1 (all four files, including `ViewMatMul.lean`), A3, A6, A12,
A13 and A20 were done as planned. The step-notes of A1 record that `ViewMatMul.lean` ended about even in lines.

**Public names that disappeared** (for the downstream table of the final phase): `ArrayType.complexTensorMap`,
`complexTensorZip`, `complexTensorMapMax`, `complexTensorMapSum`, `complexTensorMapImpl`, `complexTensorZipImpl`,
`complexTensorMapMaxImpl`, `complexTensorMapSumImpl`; `KernelExpr.collectParams`, `complexKernelParam?`,
`throwComplexKernelUnsupported`, `collectComplexKernelParams`; `ArrayType.tensorGemv_conj_eq`,
`tensorGemm_conj_eq`, `tensorGemvNew_conj_eq`, `tensorGemmNew_conj_eq`, `tensorGemvNew_eq_tensorGemv`,
`tensorGemmNew_eq_tensorGemm`; the module `NumLean.Data.ArrayType.ComplexTensorKernel`. Private lemmas gone (no
downstream user possible): the ten `_fin` lemmas of `Equiv.lean` and `BatchConjMatMul.lean` and the `IndexLemmas`
section of `MatrixRounding.lean`. **Signature changed** (the tree arguments `k params hk` removed): `ArrayType.tensorMap`,
`tensorZip`, `tensorMapMax`, `tensorMapSum` (the last two are generic in the result type `R`) and their `*Impl`,
`Buffer.tensorMap`, `Buffer.tensorZip` and their `*Impl`; the class methods of `TensorKernelOps` and
`ComplexTensorKernelOps` are unchanged. **Moved, same name:** `instComplexTensorKernelOpsOfArrayType`,
`instLawfulComplexTensorKernelOpsOfArrayType` (`ArrayType/ComplexTensorKernel.lean` -> `ArrayType/TensorKernel.lean`);
`KernelExpr.isKernelLiteral`, `collectParamsOfTypes`, `assignParamVector` (`Kernel/Compile.lean` ->
`Kernel/CompileMeta.lean`). **New:** `KernelExpr.kernelParam?`, `kernelLit?`, `throwKernelUnsupported`,
`collectKernelParams`, `complexKernelSupported`; `Tensor.getElem_of_toVector_eq_tensorMap`,
`getElem_of_toVector_eq_tensorZip`, `tensorSum_map_reindex_eq_foldl`; `Tensor.getElem_gemvOut`, `getElem_gemmOutUnit`,
`getElem_gemmOut`, `getElem_gemvOut_eq_sum`, `getElem_gemmOutUnit_eq_sum`, `getElem_gemmOut_eq_sum`,
`getElem_flat_cast`, `getElem_flat_id_cast`, `getElem_flat_rowMajor_cast`, `getElem_flat_colMajor_cast`,
`getElem_flat_batchRowMajor_cast`, `getElem_flat_sharedRowMajor_cast`; `FinHTuple.ofIndex`, `FinHTuple.sum_ofIndex`;
`ArrayType.gemvDispatch`, `gemmDispatch`; `Complex64.gemvNativeOn`, `gemmNativeOn`. Behaviour: the generic gemv/gemm
bodies and the native descriptor bytes are unchanged.


## Phase 3: Tensor data, HTuple, Meta [done]

- **T2** four bound helpers for one fact in `Data/Tensor/Basic.lean`; the `uget`/`uset` lemmas re-prove
  `lt_size_data`.
  **Done** (s1): `Tensor.lt_size_data` moved before `offset_add_width_le_size`/`get` in `Tensor/Basic.lean`;
  `offset_add_width_le_nI_mul` and `index_lt_size` deleted (their uses call `Nat.mul_add_le_mul_of_lt` /
  `Nat.mul_add_lt_mul_of_lt_of_lt_right` through `lt_size_data`, also in `STensor/Convert.lean`); the inline
  `rw [xs.size_data]; exact h` proofs in `getElem_flat`, `uget`, `uset`, `uget_eq`, `data_uset` are `xs.lt_size_data h`
  (proof terms only, compiled code unchanged); `lt_size_data_of` is a one-line corollary. Public names removed:
  `Tensor.offset_add_width_le_nI_mul`, `Tensor.index_lt_size` (no downstream users).
- **T9** `Bucket.Certificate` and `LinearCertificate` repeat 12 fields: the second extends or contains the first.
  The paragraph pasted in four files stays in one.
  **Done** (s2): new `Bucketed.Tables` (`@[mk_iff]`, so `Bucketed.tables_iff`), `Bucketed.decideTables` and the
  instance `Bucketed.tablesDecidable`, in `Tensor/Bucket.lean`; `Certificate` and `LinearCertificate` now
  `extends Tables` and keep only their own four fields (`bucketed.valid.offsets_size` still works through the
  parent); `decideCertificate`/`decideLinearCertificate` start with `haveI := decideTables …`;
  `LinearCertificate.toCertificate` is `{ h.toTables with sorted := …, … }`. The generated
  `certificate_iff`/`linearCertificate_iff` are now `Tables … ∧ …` (no downstream user). The paragraph
  "does not specialise the body of an instance" stays only in `LookupMap.decideValid`; the copies in `Ragged.lean`
  and `Bucket.lean` are one line pointing to it. Diff of `Bucket.lean` + `Ragged.lean`: 51 lines added, 65 removed
  (net −14). `Tests/Bucket.lean`, `Tests/BucketScatter.lean` unchanged.
  Run-time check (compiled decision procedures): `trace.compiler.ir.result` of `decideTables` and
  `decideLinearCertificate` shows the `Nat.allTR.loop` specialisations reading the buffers with
  `Bytes.ltSizeDiv` / `Bytes.ureadUInt64` directly: no `Buffer.getNat!`, no closure (`pap`/`ap`) in the IR.
  Benchmark `bucketBenchmark` (N=1000000, buckets=4096), before = binary of the commit before s2, after = this
  change, 10 alternating runs each, `taskset -c 11`, ns per unit (best of 8 trials inside each run). The machine
  was shared and loaded (load average 8–18 during the runs), so single runs vary by a factor of two; the
  min over the 10 runs is the meaningful column.

  | row                  | before min | before median | after min | after median |
  |----------------------|-----------:|--------------:|----------:|-------------:|
  | `bucket?` (whole)    |     110.99 |        140.93 |    107.20 |       140.46 |
  | `Bucketed.mkLinear?` |      93.28 |        120.24 |     73.22 |       117.29 |
  | `LookupMap.mk?`      |       3.94 |          4.77 |      3.96 |         5.08 |
  | `Ragged.mk?`         |      10.78 |         12.90 |     11.27 |        13.88 |

  All rows are within noise (`LookupMap.mk?` and `Ragged.mk?` are not touched by the change and move by the
  same amount as the others).
- **T11** two shape trees in the notation code (`ShapeTree`, `IndexShape`) become one; trivial wrappers go.
  The notation tests (`Tests/TensorNotation.lean`, `#guard_msgs`) unchanged.
  **Done** (s3): `SliceNotation.lean` uses `NumLean.Tensor.IndexShape` (`NotationMeta.lean`) directly. Removed:
  `ShapeTree` (and its `Inhabited`), `ShapeTree.toTerm`, `ShapeTree.ofIndexShape`, `shapeTreeOfIndexType?`,
  `sourceShapeTreeOf`, `profileOfExpr?`, `elabKnownRank`, `leafHTupleStx`, `prodHTupleStx`, `SliceNotation.mkNatLit`
  (core `Syntax.mkNatLit`), `SliceOut.profile`, and `Notation.getExpectedTensorType` (`expectedType?.bindM (tensorType? ·)`).
  New: `IndexShape.toTerm : IndexShape → TermElabM Term` (the `HTuple.unit/leaf/prod` syntax). `buildSlice` takes
  the `IndexShape` and runs in `TermElabM` (leaf dimensions through `Term.exprToSyntax`, the `MacroM` helpers
  through `liftMacroM`); the two `internal error: expected … source shape` branches and the `sourceProfile`
  argument are gone, the user-facing error strings are unchanged. Diff of the three `NumLean` files: 49 lines
  added, 136 removed (net −87). The `none` branch of `elabTensorSliceNotation` keeps the two `synthInstance` calls
  and the `could not recover tensor shape` error; the reconstruction behind them is gone.
  Observation (pinned by the new `Tests/TensorSliceFallback.lean`, written and passing before the refactor): the
  fallback never succeeds. `mkAppM ``TensorIndexType #[I, nI]` is a partial application, so `w[1:2, 0]&` for
  `w : Tensor Float (FinHTuple h(3, 4))` fails with `failed to synthesize TensorIndexType (FinHTuple h(3, 4)) …`,
  and `indexShape?` never returns `.unit` (`whnf Unit` is `PUnit`), so `z[[]]&` for `z : Tensor Float Unit` fails
  with `failed to synthesize TensorIndexType Unit 1`. Making such slices work is a feature, not this plan.
  The notation tests are unchanged and pass.
- **H9** three parallel inverses in `FinHTupleMap` (`rangeNatInv`, `invFun evalFin`, `invFun indexFun`): one
  definition, the others stated through it or removed. *Run-time* if `rangeNatInv` is compiled: check.
  **Done** (s4): deleted `FinHTupleMap.indexFun_invFun_eq` (a restatement of `Function.invFun_eq` with an unused
  hypothesis; no downstream user); `invFun_indexFun_eq_rangeNatInv` (statement unchanged) uses `Function.invFun_eq`
  directly. `Fold.fold_layout_ext` (`Vector/LayoutMap.lean`) takes `himap'` from `map.indexFun_injective hmap`
  instead of its 9-line hand proof. The `invFun evalFin` pair was already removed by the removal plan; `invFun
  indexFun` stays as the `Fold.fold_ext` statement needs it, stated through `rangeNatInv`. 2 lines added, 16 removed.
  Not run-time: `rangeNatInv` is a `noncomputable def` (`Classical.choose`), never compiled, so no benchmark.
- **H19** the `for_all`/`for_all_fast` front end is doubled: one parser and one macro with a flag
  (`Tests/ForAllNotation.lean` unchanged).
  **Done** (s5): `Meta/ForAll/Notation.lean` has one parser `syntax forAllKeyword := "for_all " <|> "for_all_fast "`
  and one loop syntax `doForAll` (`forAllKeyword optional(atomic(ident " : ")) term " in " termBeforeDo " do " doSeq`)
  with one docstring for both keywords, one `expandDoForAll` (the keyword is antiquoted as `$kw:forAllKeyword` and
  rebuilt unchanged), one control-info handler and one `elabDoForAll`, which picks `Fold.fold` or
  `ForAllIn'.forAllIn'` from the keyword string (`forAllKeywordString`, new, the atom of the keyword node).
  Removed: the kind `doForAllFast`, `expandDoForAllFast`, `inferForAllFastControlInfo`, `elabDoForAllFast`. Diff: 26
  lines added, 43 removed (net −17). `Tests/ForAllNotation.lean` is unchanged and passes (its error texts name the
  keyword, e.g. `for_all_fast` does not support `break`). `#print` (with `pp.explicit`) of `walk1Then`, `walk2Then`,
  `walk3Then` (`LayoutWalk.lean`, `for_all`), `Vector.copySlice` (`TensorType.lean`, `for_all`) and of scratch
  loops (`for_all_fast` with `Nat`, `MProd` of two `USize`, `(i : Fin n)` binder and proof name, pattern binder;
  `for_all` with `(i : Fin n)` and an `MProd`) is identical before and after. `blas1FixedCostBenchmark` and
  `shortRowBenchmark` still build.

**Status (Phase 3 done):** `lake build NumLeanAll Tests` succeeds (3965 jobs) with no warnings; `lake test` exits 0;
`bash Tests/CodegenFixtures/run.sh` exits 0; `git diff --stat eefc4d8 -- 'Tests/*IR.lean' scripts/codegen_check.py
Benchmarks/CBaseline` is empty (every IR test, the codegen check and the C baselines are unchanged since the end of
Phase 2). The only test change since `eefc4d8` is the new `Tests/TensorSliceFallback.lean` (39 lines, pins the two
fallback errors of the slice notation before T11) and its import line in `Tests.lean`; `Tests/ForAllNotation.lean`,
`Tests/TensorNotation.lean`, `Tests/Bucket.lean`, `Tests/BucketScatter.lean` are unchanged. `lake build` of every
`lean_exe` target except `tests` (22 targets) succeeds with no warnings, and none needed a fix. The whole-word search
of NumLean, Tests and Benchmarks for the removed names (below, plus the 12 field declarations that `LinearCertificate`
repeated, which now occur once, in `Bucketed.Tables`) is empty. The same search, read-only, in SciLean, SciLeanFEM,
SciLeanFMM, SciLeanAMR, SciLeanGeometry, NumLeanOpenCL, NumLeanSparse, NumLeanSpecialFunctions, SciLeanPPL and
~/Documents/sympert (`*.lean`, `*.md`, without `.lake*`, `.agentcall`, `.git`) found no use of a removed name, and no
use of `Bucketed.certificate_iff`/`linearCertificate_iff`. So no removed name is restored.

*Lines:* `git diff --stat eefc4d8 -- NumLean Tests Benchmarks` is 10 files, 182 insertions, 283 deletions (101 net
removed), including the new test `Tests/TensorSliceFallback.lean` (39 lines). Per item: T2 -7 (`Basic.lean` and
`Convert.lean`: 15 added, 22 removed); T9 -14 (`Bucket.lean` + `Ragged.lean`: 51 added, 65 removed); T11 -87 in
`NumLean` (49 added, 136 removed) plus the 39-line test; H9 -14 (2 added, 16 removed); H19 -17 (26 added, 43 removed).

*Run-time:* only T9 (the compiled decision procedures). IR of `decideTables` and `decideLinearCertificate` reads the
buffers directly (`Bytes.ltSizeDiv`, `Bytes.ureadUInt64`), no `Buffer.getNat!`, no closure. `bucketBenchmark`, min of 10
alternating runs, ns per unit, before -> after: `bucket?` 111.0 -> 107.2, `Bucketed.mkLinear?` 93.3 -> 73.2,
`LookupMap.mk?` 3.94 -> 3.96, `Ragged.mk?` 10.8 -> 11.3; all within noise on a loaded machine (table in the T9 record).
T2 changes proof terms only; H9's `rangeNatInv` is `noncomputable`; H19 and T11 are elaboration-time only (`#print`
of the elaborated loops identical).

*`## Not unified`:* the only entry of this phase is `Tensor.lt_size_data_of` (T2), in the section at the end of this
note. T9, T11, H9 and H19 were done as planned; the T11 record notes that the slice-notation fallback never succeeds
(left as is, a feature).

**Public names that disappeared** (for the downstream table of the final phase): `Tensor.offset_add_width_le_nI_mul`,
`Tensor.index_lt_size`; `FinHTupleMap.indexFun_invFun_eq`; in the notation meta code `ShapeTree`,
`ShapeTree.toTerm`, `ShapeTree.ofIndexShape`, `shapeTreeOfIndexType?`, `sourceShapeTreeOf`, `profileOfExpr?`,
`elabKnownRank`, `leafHTupleStx`, `prodHTupleStx`, `SliceNotation.mkNatLit`, `SliceOut.profile`,
`Notation.getExpectedTensorType` (private); the `for_all_fast` front end `doForAllFast`, `expandDoForAllFast`,
`inferForAllFastControlInfo`, `elabDoForAllFast` (the surface syntax `for_all_fast` is unchanged).
**New:** `Bucketed.Tables`, `Bucketed.tables_iff`, `Bucketed.decideTables`, `Bucketed.tablesDecidable`,
`Bucketed.Certificate.toTables`, `Bucketed.LinearCertificate.toTables`; `IndexShape.toTerm`; `forAllKeywordString`,
`forAllKeyword`. `Tensor.lt_size_data` moved earlier in its file (same name). **Changed shape:**
`Bucketed.certificate_iff` and `linearCertificate_iff` are now `Tables … ∧ …`; `Bucketed.Certificate` and
`LinearCertificate` `extends Tables` (field names and projections like `valid.offsets_size` unchanged);
`buildSlice` takes an `IndexShape` and runs in `TermElabM`.

**Exit criterion:** as Phase 2, without the benchmarks unless a *run-time* item applied.

## Phase 4: STensor, AdaptiveFloat, DoubleDouble [done]

- **G1** five copies of one result-spec structure (`GrowAllSpec`, `SumSpec`, `ScaleSpec`, `MulInvariant`,
  `MulSpec`): one `ExactResult`.
  **Done** (s2, part 1): `AdaptiveFloat.ExactResult (g) (value bound) (maxSize) (s)` in `Within.lean`, right after
  `Within`, with the field names and order of the old structures. Removed public names:
  `AdaptiveFloat.GrowAllSpec`, `SumSpec` (Sum), `ScaleSpec`, `MulSpec` (Mul). Changed statements (hypotheses
  unchanged): `growAll_spec`, `sum_bound`, `scale_spec`, `mul_bound` conclude with `ExactResult` and the old
  values/bounds/sizes spelled out as arguments; their docstrings carry the old structures' sentences.
  `MulInvariant` stays until s3. Lean files +41/-69 lines.
  **Done** (s3): `AdaptiveFloat.MulInvariant` (Mul.lean) removed. `mulInvariant_step` and `mulInvariant_mulFold`
  take the accumulator's value as `{V : ℝ}` and `hacc : ExactResult (g₁ + g₂) V (growFactor F ^ mulExponent e.size J *
  (e.magSum * S)) (2 * e.size * J) acc`; they conclude with `ExactResult` at `V + e.eval * toReal y`
  / `V + e.eval * (l.map toReal).sum`, without the `∧ … .eval = …` conjunct. `mul_bound` starts the fold from
  `ExactResult (g₁ + g₂) 0 _ 0 empty` and reads the five fields off the result; `mul_spec` is unchanged.
  Lean files of s3: +35/-38 lines; whole G1 item (s2 and s3): +76/-107.
- **G2** the `det` and `perm` proofs at `AdaptiveFloat` are copy-paste pairs: one signed-fold lemma and
  `laplaceFn_spec`. `sumAll_spec` stays (SciLeanGeometry uses it).
  **Done** (s4, part 1): private `AdaptiveFloat.signedFold_spec` in `Det.lean`, generic in `[Sub (AdaptiveFloat F)]`
  and a sign `ε` with `ε ^ 2 = 1` (hypothesis `hsub`: the graded `x - y` adds `ε * y.eval`), proved once by
  `STensor.unrolledAltSum_induction`. `altSum_spec` (`ε = -1`, `sub_spec`) and `sumAll_spec` (`ε = 1` at
  `STensor.addAsSub`, `sum_spec`, `unrolledAltSum_addAsSub`) keep their statements and are now short. No public
  name changed. `Det.lean` +55/-51 lines.
  **Done** (s5, part 2): private `AdaptiveFloat.laplaceFn_spec` in `Det.lean`, generic in the `Sub` instance of
  `detFn`, the sign `ε` and the matrix function `M` (arguments `hM1` at size one, `hM2` the first-row expansion,
  and `hfold`, the signed-fold theorem at that `Sub`); one induction on `m` with `laplaceTerm_spec`.
  `detFn_spec` (`ε = -1`, `Matrix.det`, `altSum_spec`) and `permFn_spec` (`ε = 1` at `STensor.addAsSub`,
  `Matrix.permanent`, `sumAll_spec` rewritten by `unrolledAltSum_addAsSub`) are now a term each; statements and
  names unchanged, `Matrix.det_succ_row_zero` and `Matrix.permanent_succ_row_zero` occur once each. `Det.lean`
  of s5: +53/-42; whole G2 item (s4 and s5): +108/-93.
- **G4** rank-1/2 index helpers in three vocabularies (`FinHTuple.ofFin/toFin`, `ix1`, `toFin1/toFin2`,
  `flatIndex/unflatten`) without bridge lemmas: the four bridge lemmas, and proofs go through them. The compiled
  bodies stay as they are (codegen).
  **Done** (s6): `FinHTuple.ix1_eq_ofFin` (STensor/Basic), `FinHTuple.toFin1_eq_toFin` (STensor/Notation),
  `STensor.flatIndex_eq_toFin` and `STensor.unflatten_eq_fromFin` (STensor/Convert; not `@[simp]`; no import edge
  added). Rerouted: `toFin_fromFinHTuple_eq_flatIndex` (through `flatIndex_eq_toFin`) and the `h1` of
  `getElem_toTensors` (through that lemma, no `simpa`). The other hits of `rowMajorIndex`/`HTuple.leaf` in
  `STensor` are the compiled bodies, the generator and `Packed`/`Exact` (rowMajorIndex on the stored read), left
  alone. Bodies of `ix1`, `ix2`, `toFin1`, `toFin2`, `flatIndex`, `unflatten` unchanged. Lean files +29/-3.
- **G6** `STensor/Generate.lean`: `genConstLemma` is the rank-1 branch of `genShapeLemma`; the three law blocks
  share a skeleton; the fallback branches spell out `packedOps` by hand. The generated declarations stay
  identical (compare `#print` of a generated family before and after, or the IR tests).
  **Done** (s7, part 1, meta code of `Generate.lean` only): `literalFinAlts k rhs` (the literal `Fin` alternatives
  plus the unreachable `⟨_ + k, h⟩`) is used by `genStructure` (`get`) and `genShapeLemma` (the rank-1 `get_ofFn` and
  `get_const`); `genConstLemma` is gone, `genShapeLemma` emits `get_ofFn` then `get_const`. `dispatchAlts as rhs`
  (`| _, pat => rhs`) is used by `genRep`, `genGet`, `genOfFn`, `genConst`, the three blocks of `genLaws` and
  `genFlatWriter`; `coveredIndexMatch` (the destructuring `⟨leaf i, h⟩` / `⟨prod (leaf i) (leaf j), h⟩`) and `flatFin`
  (the offset `⟨i, h⟩` / `⟨i * n + j, …⟩`) are shared by `genGet` and the `get_ofFn`/`get_const` law blocks. The module
  docstring lists `get_const` among the dispatched laws. Check: a scratch dump (`/tmp/g6/g6_dump.lean`, outside the
  repository) imports `STensor.Float64`, `Float32`, `HasFlatRepr`, `Sum` and prints, for every constant under
  `NumLean.STensor.Float64.`/`Float32.`, `writeFlatImpl`, `unrolledSum`, `unrolledAltSum` (2799 constants), the
  name, kind, `inline` attribute, docstring and a structural hash of the type and of the value (binder names
  including macro scopes, so a changed `_hyg` number would show). Before (HEAD, rebuilt) and after are byte-identical.
  `Generate.lean` +99/-94 lines (the helpers and their docstrings are most of the added lines).
  **Done** (s8, part 2): the fallback branches of the generated `ns.get`, `ns.ofFn`, `ns.const` and of `ns.get_ofFn`,
  `ns.ofFn_get`, `ns.get_const` are the fields of `STensor.packedOps (storage scalar)` (`fun x i => (packedOps …).get x i`
  etc.; the helper `packedOpsT`); `Generate.lean` `public import`s `STensor.Exact` (no cycle: it imports only
  `Packed` and `Basic`). Gate, all passed: (1) IR: `set_option trace.compiler.ir.result true` around a scratch
  `generate_stensor_family Sc (scalar := Float64) (storage := Buffer)` (all 107 IR blocks: `get`, `ofFn`, `const` with their
  `_redArg`/`_lam`/`_closed` pieces and all 32 structures) is identical before/after (`cmp`, 996 kB, empty `diff`); the IR of
  scratch users `x[3]` at `h(17)`, `x[2, 3]`, `STensor.const c` and `STensor.ofFn …` at `h(5, 5)`, `STensor.ofFn …` at `h(17)` (12 IR
  blocks, 332 lines) is identical. (2) The s7 dump (name, kind, inline, docstring, structural hash of type and value, 2799
  constants): the 2094 lines of `T…` and `Rep` of both families are byte-identical; the lines that differ are only the
  dispatched `get` (+ its matchers), `ofFn`, `const`, `get_ofFn`, `ofFn_get`, `get_const` of `Float64` and `Float32`, as
  intended. (3) `bash Tests/CodegenFixtures/run.sh` exits 0, `lake test` passes, `lake build NumLeanAll Tests`
  succeeds. (4) Benchmarks, `taskset -c 11`, 8 alternating runs of the old and new binaries (`stensorFemBenchmark`
  and `stensorP2PBenchmark`, each run's min over its own 11 trials; load average 7-8, shared machine). ns per unit, min /
  median over the 8 runs, old → new, version 4 (the `STensor` API): Fem 19.76 / 22.16 → 20.77 / 24.52 (old first in each
  pair); a second set of 8 pairs with new first: 24.14 / 24.77 old, 19.59 / 24.83 new. P2P 5.78 / 5.78 → 5.63 / 5.87.
  Versions 1-3, which do not touch the generated code, move by the same few percent in Fem (v3 32.56 → 34.62 in the first
  set, 39.20 → 32.85 in the second), so the Fem differences are machine noise, ordered by which binary ran second. The
  benchmarks use only covered shapes (`h(3)`, `h(4, 3)`), the IR gate is the one that covers the fallback. Kept.
  `Generate.lean` of s8: +24/-27 lines.
- **G10** micro-proofs repeated 3–4 times in `AdaptiveFloat` (`unitRoundoff ≤ 1/4`, empty expansion,
  not-nonzero ⇒ 0): named lemmas.
  **Done** (s1): `IEEEBinary.unitRoundoff_le_one_div_four`/`_one_div_eight` (Binary.lean) replace the inline
  `hu4`/`hu8` at Grow, AdaptiveFloat/Mul, DoubleDouble/Mul (2) and DoubleDouble/Add (2). `AdaptiveFloat.size_empty`,
  `values_empty`, `magSum_empty` (simp, Basic), `toList_eq_nil_of_size_eq_zero`, `eval_eq_zero_of_size_eq_zero`,
  `magSum_eq_zero_of_size_eq_zero` (Sign) replace the `empty` re-derivations in Mul (`scale_spec`, `mul_bound`),
  Within (`within_empty`), Sum (`sum_bound`) and Sign (`sign_eq_sign_eval`). `toReal_eq_zero_of_not_isNonzero`
  (Basic) is used at `eval_ofFloat`, two sites of `sum_growList` and the `ht0` of the magnitude lemma. 67 lines
  added, 49 removed in the Lean files (the two lines `Sign.lean` and `Mul.lean` needed `size_empty` for `omega`).
- **G11** "multiple of 2^k" in two vocabularies: `OnGrid` is the one; the 15 statements with raw existentials are
  restated with it (their meaning does not change; this is the exception to rule 5).
  **Done** (s9, part 1): `Rounding.OnGrid` and `OnGrid.zero`, `neg`, `add`, `sub`, `mul`, `mono` moved, with their docstrings
  and proofs, from `Rounding/Nonoverlapping.lean` to `Rounding/BinaryFormat.lean` (after `int_mul_two_zpow_eq_of_le`, in a
  section with its own `variable {k k' : ℤ} {x y : ℝ}`); `OnGrid.two_zpow_le_abs` and `IsBinaryFloat.onGrid_emin` stay in
  `Nonoverlapping.lean`. Restated with `OnGrid` (names and meaning unchanged, since `OnGrid k x` is `∃ K : ℤ, x = K * 2 ^ k`):
  `IsBinaryFloat.exists_eq_int_mul_two_zpow_emin : OnGrid emin x`, `IsBinaryFloat.exists_eq_int_mul_of_le_abs : OnGrid (E + 1 - p) x`,
  `abs_sub_le_of_lattice (hk : OnGrid t r) (hz : OnGrid t z)`, `eq_zero_or_two_zpow_le_abs_of_lattice (hs : OnGrid t s)`,
  `isNearestFloat_of_lattice (hk : OnGrid t r)` and the internal `hz` of its proof. The proofs needed no change. The module
  docstrings of both files and the umbrella docstring `Rounding.lean` say where `OnGrid` lives. No downstream fallout in this
  repository (`lake build NumLeanAll Tests` succeeds); NumLeanSpecialFunctions (not built here) uses
  `exists_eq_int_mul_two_zpow_emin` and `isNearestFloat_of_lattice`, whose `OnGrid` statements unfold to the old ones. Lean files
  +53/-42 lines.
  **Done** (s10, part 2): restated with `Rounding.OnGrid`, names unchanged, proofs unchanged: in `ErrorFreeGrid.lean`
  `isBinaryFloat_of_lattice_emin (hk : OnGrid emin v)`, `IsBinaryFloat.exists_eq_int_mul_of_two_zpow_le : OnGrid g r`,
  `IsBinaryFloat.exists_eq_int_mul_max : OnGrid (max (E + 1 - p) emin) x`; in `DoubleWord.lean` the private
  `accurateDWPlusDW_lattice_aux` and `accurateDWPlusDW_lattice` (`∃ t, emin ≤ t ∧ OnGrid t (a + b) ∧ |th| < 2 ^ (t + 1)`) and
  `accurateDWPlusDW_exact_of_lattice (hs : OnGrid t s)`; in `DoubleDouble/Add.lean` the `hlat` (`OnGrid t (toReal sh)`).
  No caller needed a change (the existentials unfold), so none of `Nonoverlapping`, `IEEE/ErrorFree`, `IEEE/Round`,
  `AdaptiveFloat/*` was touched. Now `def OnGrid` is the only `∃ K : ℤ, x = K * 2 ^ k` in `NumLean`. With s9, the full list
  of restated statements is the s9 list plus the seven above. Lean files +7/-7 lines.
- **G12** `u_pow_le` twice; the 185 lines of pure-ℝ bookkeeping of `DoubleDouble/Mul.lean` move next to `Add`'s
  in `NumLean/Mathlib/Rounding/DoubleWord.lean`.
  **Done** (s11): the pure-ℝ lemmas of `DoubleDouble/Mul.lean` are in a new section at the end of `Rounding/DoubleWord.lean`
  (section docstring with the `M`, `η`, `e0…e3` legend), now public with docstrings: `Rounding.dwTimesFP3_bound_t`
  (was `mulF_aux_t`), `dwTimesFP3_bound_e` (`mulF_aux_e`), `dwTimesDW3_bound_tl0`, `_tl1`, `_cl2`, `_cl3`, `_final`
  (`mul_aux_0`, `_1`, `_2`, `_3`, `_final`); statements unchanged. Removed: the private `mulF_aux_t`, `mulF_aux_e`,
  `u_pow_le`, `mul_aux_0`–`mul_aux_3`, `mul_aux_final` of `Mul.lean`. There is one `private theorem u_pow_le` left, in
  `DoubleWord.lean`, the five-part form (`u ^ 2 ≤ 1/64 ∧ … ∧ u ^ 6 ≤ 1/262144`); its two uses in the addition section destructure it
  with `-` for the extra parts. `Mul.lean` has `public import NumLean.Mathlib.Rounding.DoubleWord` and calls
  `Rounding.dwTimes…`; `mulF_spec`, `mul_spec` unchanged. Lines: `Mul.lean` 528 → 359, `DoubleWord.lean` 464 → 654
  (+195/-5 and +13/-182 in the diff, the difference being the new docstrings and section header).

**Status (Phase 4 done):** `lake build NumLeanAll Tests` succeeds (3965 jobs) with no warnings; `lake test` exits 0;
`bash Tests/CodegenFixtures/run.sh` exits 0 (no `FAIL`); `git diff --stat 305701e -- 'Tests/*IR.lean'
scripts/codegen_check.py Benchmarks/CBaseline` is empty. No file of `Tests/` or `Benchmarks/` changed in this phase
(`git diff --stat 305701e -- NumLean Tests Benchmarks` lists 19 files, all in `NumLean/`), so `Tests/STensorAxioms.lean`,
`Tests/AdaptiveFloatDet.lean`, `Tests/ExactnessAxioms.lean`, `Tests/DoubleDouble.lean` and the STensor tests are
unchanged and pass. `lake build` of the 22 `lean_exe` targets other than `tests` (including `stensorFemBenchmark`,
`stensorP2PBenchmark`, `doubleDoubleBenchmark`, `adaptiveFloatDetBenchmark`) succeeds with no warnings, and none needed
a fix. The whole-word search of `NumLean`, `Tests` and `Benchmarks` for `GrowAllSpec`, `SumSpec`, `ScaleSpec`,
`MulInvariant`, `MulSpec`, `genConstLemma`, `mulF_aux_t`, `mulF_aux_e`, `mul_aux_0` … `mul_aux_3`, `mul_aux_final` is
empty; `u_pow_le` is defined once (private, `Mathlib/Rounding/DoubleWord.lean`). The same search, read-only, in SciLean,
SciLeanFEM, SciLeanFMM, SciLeanAMR, SciLeanGeometry, NumLeanOpenCL, NumLeanSparse, NumLeanSpecialFunctions, SciLeanPPL
and ~/Documents/sympert (`*.lean`, `*.md`, without `.lake*`, `.agentcall`, `.git`) found no use of a removed name; none
of them uses `growAll_spec`, `sum_bound`, `scale_spec`, `mul_bound`, `mulInvariant_step`, `mulInvariant_mulFold`;
SciLeanGeometry uses `sumAll_spec` (statement unchanged). The G11 lemmas are used only by NumLeanSpecialFunctions
(`exists_eq_int_mul_of_le_abs` in 19 places, `exists_eq_int_mul_two_zpow_emin` in 2, `isNearestFloat_of_lattice` in 2 tests;
it pins an older NumLean commit, so nothing is built there). The downstream forms were checked against the current
`NumLean` in a scratch file outside both repositories (`import NumLean.Mathlib.Rounding`, with local copies of
`two_zpow_le_sub_of_lattice` and `isBinaryFloat_one`): `obtain ⟨K, hK⟩ := h.exists_eq_int_mul_of_le_abs …`,
`obtain ⟨K, rfl⟩ := h.exists_eq_int_mul_two_zpow_emin`, a `have ha' : ∃ K : ℤ, a = K * 2 ^ (E + 1 - p) :=
ha.exists_eq_int_mul_of_le_abs …` against the `OnGrid` statement, `two_zpow_le_sub_of_lattice` (hypotheses
`∃ K : ℤ, …`) applied to `exists_eq_int_mul_two_zpow_emin`, and `isNearestFloat_of_lattice (t := …) … ⟨2 ^ 52, by
norm_num⟩` / `⟨1, by simp⟩` all elaborate (the only warnings are the unproved bodies of the two local stubs). `OnGrid` is a plain
`def`, so they unfold. So no removed name is restored.

*Lines:* `git diff --stat 305701e -- NumLean Tests Benchmarks` is 19 files, 648 insertions, 596 deletions (net +52; all
in `NumLean/`). This phase is not a net removal: its items turn copies into one generic lemma with a docstring (G2),
add helpers and docstrings (G6, G10, G4), and *move* 182 lines (G12) and 31 (G11). Lean lines per item (added/removed,
summed over the steps; a file edited by several items is counted in each, so the sum is a little above the total):
G1 +76/-107, G2 +108/-93, G4 +29/-3, G6 +123/-121 (`Generate.lean`, meta code), G10 +67/-49, G11 +60/-49, G12 +208/-187
(`Mul.lean` 528 → 359 lines, `DoubleWord.lean` 464 → 654).

*Run-time:* only G6, and its compiled output did not change: the IR of the generated `get`, `ofFn`, `const` (all 107
IR blocks of a regenerated family, covered structures included) and of five users at the fallback shapes `h(17)` and
`h(5, 5)` is byte-identical before and after s8; the s7 dump of the 2094 covered-shape declarations (`T…`, `Rep`, with
their laws) is byte-identical; only the dispatched fallback branches differ at the term level, as intended
(`STensor.packedOps` fields instead of their restatement). STensor benchmarks, `taskset -c 11`, 8 alternating runs of
the old and new binaries, ns per unit, min / median, version 4 (the `STensor` API), old → new: `stensorFemBenchmark`
19.76 / 22.16 → 20.77 / 24.52 (old first in each pair; with new first 24.14 / 24.77 → 19.59 / 24.83), `stensorP2PBenchmark`
5.78 / 5.78 → 5.63 / 5.87; versions 1-3 of Fem, which do not use the generated code, move by the same few percent, so it
is machine noise (load 7-8). The benchmarks use covered shapes only; the fallback is covered by the IR comparison. All
other items are proof-only or meta code.

*`## Not unified`:* two entries of this phase, in the section at the end of this note (the rank-2 `get_ofFn` lemma of the
generator, and the compiled index helpers of G4). G1, G2, G6, G10, G11 and G12 were done as planned; the s8 change was
kept.

**Public names that disappeared:** `AdaptiveFloat.GrowAllSpec`, `AdaptiveFloat.SumSpec`, `AdaptiveFloat.ScaleSpec`,
`AdaptiveFloat.MulSpec`, `AdaptiveFloat.MulInvariant`; in the generator `STensor.Generate.genConstLemma`; private, in
`DoubleDouble/Mul.lean`: `mulF_aux_t`, `mulF_aux_e`, `u_pow_le`, `mul_aux_0`, `mul_aux_1`, `mul_aux_2`, `mul_aux_3`,
`mul_aux_final` (the first, second and last five now public under the `dwTimes…` names below); private, in
`DoubleWord.lean`: the three-part `u_pow_le` (now the five-part one).

**Changed statements:** G1: `growAll_spec`, `sum_bound`, `scale_spec`, `mul_bound` conclude with `ExactResult g value
bound maxSize s` instead of the old structures (hypotheses unchanged); `mulInvariant_step` and `mulInvariant_mulFold`
take `{V : ℝ}` and `hacc : ExactResult (g₁ + g₂) V _ _ acc` and conclude with `ExactResult` at the new value, with no
`∧ … .eval = …` conjunct. G11 (same meaning, `OnGrid k x` is `∃ K : ℤ, x = K * 2 ^ k`): `IsBinaryFloat.exists_eq_int_mul_two_zpow_emin`,
`IsBinaryFloat.exists_eq_int_mul_of_le_abs`, `abs_sub_le_of_lattice`, `eq_zero_or_two_zpow_le_abs_of_lattice`,
`isNearestFloat_of_lattice` (`BinaryFormat.lean`); `isBinaryFloat_of_lattice_emin`, `IsBinaryFloat.exists_eq_int_mul_of_two_zpow_le`,
`IsBinaryFloat.exists_eq_int_mul_max` (`ErrorFreeGrid.lean`); `accurateDWPlusDW_lattice`, `accurateDWPlusDW_exact_of_lattice`
(`DoubleWord.lean`), and the private `accurateDWPlusDW_lattice_aux`. `mulF_spec`, `mul_spec`, `altSum_spec`, `sumAll_spec`,
`detFn_spec`, `permFn_spec` and the AdaptiveFloat `mul_spec` are unchanged.

**Moved, same name:** `Rounding.OnGrid`, `OnGrid.zero`, `OnGrid.neg`, `OnGrid.add`, `OnGrid.sub`, `OnGrid.mul`,
`OnGrid.mono`: `Mathlib/Rounding/Nonoverlapping.lean` → `Mathlib/Rounding/BinaryFormat.lean` (same namespace, so no
caller changes). `IsBinaryFloat.onGrid_emin` and `OnGrid.two_zpow_le_abs` stay in `Nonoverlapping.lean`.

**New:** `AdaptiveFloat.ExactResult`; `IEEEBinary.unitRoundoff_le_one_div_four`, `IEEEBinary.unitRoundoff_le_one_div_eight`;
`AdaptiveFloat.size_empty`, `values_empty`, `magSum_empty` (simp), `toList_eq_nil_of_size_eq_zero`,
`eval_eq_zero_of_size_eq_zero`, `magSum_eq_zero_of_size_eq_zero`, `toReal_eq_zero_of_not_isNonzero`;
`FinHTuple.ix1_eq_ofFin`, `FinHTuple.toFin1_eq_toFin`, `STensor.flatIndex_eq_toFin`, `STensor.unflatten_eq_fromFin`;
`Rounding.dwTimesFP3_bound_t`, `dwTimesFP3_bound_e`, `dwTimesDW3_bound_tl0`, `dwTimesDW3_bound_tl1`,
`dwTimesDW3_bound_cl2`, `dwTimesDW3_bound_cl3`, `dwTimesDW3_bound_final` (from the private `mulF_aux_*`/`mul_aux_*`);
meta code of the generator: `literalFinAlts`, `dispatchAlts`, `coveredIndexMatch`, `flatFin`, `packedOpsT`; private:
`AdaptiveFloat.signedFold_spec`, `AdaptiveFloat.laplaceFn_spec`. The generated declarations are unchanged (the fallback
branches of `get`, `ofFn`, `const` and their laws are now the `packedOps` fields).

**Exit criterion:** as Phase 2; the STensor benchmarks within noise if G6 changed the generator.

## Phase 5: Scalars and rounding theory [done]

- **S4** `IEEE/OfBits.lean`: two 24-line proofs differ in constants: one generic lemma over `IEEEBinary`,
  instantiated twice. (The import of `Float64`/`Float32` into the generic layer is the layout plan's.)
  **Done** (s1): `Float.Model.UnpackedFloat.bitsValue_eq_toNat` (any `Format`, from `b.toNat`); `bitsValue_binary64`/`_binary32`
  are now 10-line instantiations. `OfBits.lean`: 30 lines added, 36 removed (net −6).
- **S8** the bridge instances re-list every parent field (`instLawfulFieldOpsOfField`: 36 fields, 7 new): `__ :=`
  for the Prop-valued `Lawful*` instances. The data-carrying `Bridge.inst…OfOps` instances stay as they are
  (their defeq is tested in `Tests/BridgeRoundTrip.lean`).
  **Done** (s2): `instLawfulAddGroupOpsOfAddCommGroup`, `instLawfulGroupOpsOfCommGroup`, `instLawfulSemiringOpsOfCommSemiring`,
  `instLawfulRingOpsOfCommRing`, `instLawfulFieldOpsOfField` take their parents with `__ :=` and list only their own fields
  (`Group/Lawful.lean`, `Ring/Lawful.lean`, `Field/Lawful.lean`: 7 lines added, 72 removed). The two Group instances use `toLawfulAddMonoidOps :=`/`toLawfulMonoidOps :=` (`__ :=` is rejected there in-file); `Bridge` and data instances untouched.
- **S9** `IEEE/Binary.lean`: four proof families identical modulo add/sub/mul: one lemma per family over the
  operation.
  **Done** (s3, part 1): private `IEEEBinary.toReal_of_unpack_pack_of_isBinaryFloat` (over the model result `r`, so `fma` fits)
  carries the shared tail of `toReal_{add,sub,mul,fma}_of_isBinaryFloat`; each is now 4–5 lines, statements unchanged
  (`Binary.lean`: 22 lines added, 30 removed, net −8).
  **Done** (s4, part 2): not unified, `Binary.lean` unchanged after s3 (see `## Not unified`): the transport lemma
  `of_model₂` elaborated and built, but the nine proofs went from 36 lines to 26 plus a 15-line helper (41 lines, +5).
- **S11** the `affine_…` and `scaled_…` bounds share 15 lines of setup: a shared setup lemma (they are not
  derivable from each other; both statements stay).
  **Done** (s5, part 1): not unified, `Kernels.lean` unchanged (see `## Not unified`): a private `foldl_mul_setup` built and
  both theorems went through it, but the file got longer (21 lines added, 20 removed after trimming, net +1).
  **Done** (s6, part 2): private `norm_scaled_dotLoop_error_le` in `Interfaces/Rounding/RCOpsLoop.lean` returns `‖S‖ ≤ T` and the
  bound `μ‖α‖(T + E) + κ + ‖α‖E` on `al * dotLoop l p q` (loop finiteness, `norm_dotLoop_error_le`, `norm_mul_error_le_of_approx_right`
  and the `‖S‖ → T` weakening occur once); `norm_affine_foldl_mul_error_le` and `norm_scaled_foldl_mul_error_le` call it, and the
  affine closing `hm2`/`hm3` chain is one `linarith` (35 lines added, 42 removed, net −7; statements unchanged).
- This note: totals, `## Not unified`, and the public names that disappeared (for the downstream table of the
  names plan).

**Exit criterion:** builds with no new warnings; tests unchanged; `Tests/BridgeRoundTrip.lean` unchanged; axiom
check standard only.

**Status (Phase 5 done):** `lake build NumLeanAll Tests` succeeds (3965 jobs) with no warnings; `lake test` exits 0;
`git diff --stat 0dbb19d -- Tests` is empty (so `Tests/BridgeRoundTrip.lean`, `Tests/Audit.lean` and
`Tests/ExactnessAxioms.lean` are unchanged, and both audit modules build: standard axioms only); no proof escape (the
four banned keywords, see the Rules) is added in `git diff 0dbb19d -- NumLean`; `git diff --stat 0dbb19d -- 'Tests/*IR.lean'
scripts/codegen_check.py Benchmarks` is empty (no run-time code changed). `lake build` of the 22 `lean_exe` targets other
than `tests` succeeds with no warnings. No public name was removed (the removed code is private proof text), so no
old-name search was needed.

*Lines:* `git diff --stat 0dbb19d -- NumLean Tests Benchmarks` is 6 files, 94 insertions, 180 deletions (86 net removed;
all in `NumLean/`). Per item (added/removed): S4 `OfBits.lean` +30/-36; S8 `Group/`, `Ring/`, `Field/Lawful.lean` +7/-72;
S9 `Binary.lean` +22/-30 (only the exactness family; the other families are not unified); S11 `RCOpsLoop.lean` +35/-42
(only the complex bounds; the real ones are not unified).

*`## Not unified`:* three entries of this phase, in the section at the end of this note: the real `affine_`/`scaled_`
bounds (S11, +1 line), the `isFinite_`/`_error_le`/`isNearestFloat_` families (S9, +5 lines), the `floor`/`ceil`/`round`
block (S9).

**Public names that disappeared:** none. **Changed statements:** none (`bitsValue_binary64/32`, `toReal_{add,sub,mul,fma}_of_isBinaryFloat`,
`norm_{affine,scaled}_foldl_mul_error_le` and the five `instLawful…` keep their statements and names; the two Group
instances take the parent as `toLawfulAddMonoidOps :=`/`toLawfulMonoidOps :=`, because `__ :=` is rejected there).
**New:** `Float.Model.UnpackedFloat.bitsValue_eq_toNat`; private: `IEEEBinary.toReal_of_unpack_pack_of_isBinaryFloat`,
`norm_scaled_dotLoop_error_le`.

## Totals

`git diff --stat edbe1a6 -- NumLean Tests Benchmarks scripts` is 109 files, 2375 insertions, 3012 deletions (637 net
removed). Per phase, from the five phase records (each against the end of the previous phase; the sum is a little above
the plan-wide total because a line edited in two phases is counted in both):

| Phase | Insertions | Deletions | Net |
|---|---|---|---|
| 1 Facts proved in several areas | 376 | 574 | -198 |
| 2 Kernels and tensor algebra | 1093 | 1397 | -304 |
| 3 Tensor data, HTuple, Meta | 182 | 283 | -101 |
| 4 STensor, AdaptiveFloat, DoubleDouble | 648 | 596 | +52 |
| 5 Scalars and rounding theory | 94 | 180 | -86 |
| Sum | 2393 | 3030 | -637 |

**Public names that disappeared (all phases)**, for the downstream table of `cleanup_c5_names_plan.md`:

*Removed* (with the replacement where the phase records give one):
- Phase 1: `HTuple.Range.Valid`, `HTuple.Range.valid_iff_le_lt`, `HTuple.Range.mem_iff_Valid` (→ `HTuple.Range.mem_zero_iff_lt`),
  `HTuple.Range.mem_rco_iff` (→ `mem_iff_le_lt`), `STensor.mul_add_lt`, `TBounds.row_lt`, `TBounds.row_next_le`,
  `HasFlatRepr.block_add_lt`, `HasFlatRepr.block_add_le`, `mem_rcoNativeEntries` (→ `LawfulRcoNativeStep.mem_entries`),
  `FinHTuple.Pretty.joinSep` (→ `String.intercalate`), `Tensor.swapLayout m n` (→ `Layout.swap h(n) h(m)`).
- Phase 2: `ArrayType.complexTensorMap`, `complexTensorZip`, `complexTensorMapMax`, `complexTensorMapSum` and their
  `*Impl` (→ the generic `tensorMap`, `tensorZip`, `tensorMapMax`, `tensorMapSum`); `KernelExpr.collectParams`,
  `complexKernelParam?`, `throwComplexKernelUnsupported`, `collectComplexKernelParams` (→ `kernelParam?`,
  `throwKernelUnsupported`, `collectKernelParams`); `ArrayType.tensorGemv_conj_eq`, `tensorGemm_conj_eq`,
  `tensorGemvNew_conj_eq`, `tensorGemmNew_conj_eq`, `tensorGemvNew_eq_tensorGemv`, `tensorGemmNew_eq_tensorGemm`; the
  module `NumLean.Data.ArrayType.ComplexTensorKernel`.
- Phase 3: `Tensor.offset_add_width_le_nI_mul`, `Tensor.index_lt_size`, `FinHTupleMap.indexFun_invFun_eq`; notation meta
  code `ShapeTree`, `ShapeTree.toTerm`, `ShapeTree.ofIndexShape`, `shapeTreeOfIndexType?`, `sourceShapeTreeOf`,
  `profileOfExpr?`, `elabKnownRank`, `leafHTupleStx`, `prodHTupleStx`, `SliceNotation.mkNatLit`, `SliceOut.profile`;
  `doForAllFast`, `expandDoForAllFast`, `inferForAllFastControlInfo`, `elabDoForAllFast` (surface syntax unchanged).
- Phase 4: `AdaptiveFloat.GrowAllSpec`, `SumSpec`, `ScaleSpec`, `MulSpec`, `MulInvariant` (→ `AdaptiveFloat.ExactResult`);
  `STensor.Generate.genConstLemma`.
- Phase 5: none.
- Private (no downstream user possible): the ten `_fin` lemmas of `Equiv.lean`/`BatchConjMatMul.lean`, the `IndexLemmas`
  section of `MatrixRounding.lean`, `Notation.getExpectedTensorType`, `mulF_aux_t`, `mulF_aux_e`, `mul_aux_0..3`,
  `mul_aux_final` (now `Rounding.dwTimesFP3_bound_*`, `dwTimesDW3_bound_*`), the three-part `u_pow_le`.

*Moved, same name:* `FinHTuple.ofEntry` (`Fold.lean` → `Basic.lean`), `Tensor.getElem_reindex_of_fin`/`_to_fin`
(`Map.lean` → `Reshape.lean`), `instComplexTensorKernelOpsOfArrayType`, `instLawfulComplexTensorKernelOpsOfArrayType`
(→ `ArrayType/TensorKernel.lean`), `KernelExpr.isKernelLiteral`, `collectParamsOfTypes`, `assignParamVector`
(→ `Kernel/CompileMeta.lean`), `Tensor.lt_size_data` (earlier in its file), `Rounding.OnGrid` and `OnGrid.zero/neg/add/sub/mul/mono`
(`Nonoverlapping.lean` → `BinaryFormat.lean`).

*Changed statements or signatures:* Phase 2: the tree arguments `k params hk` are removed from `ArrayType.tensorMap`,
`tensorZip`, `tensorMapMax`, `tensorMapSum` and their `*Impl`, `Buffer.tensorMap`, `Buffer.tensorZip`. Phase 3:
`Bucketed.certificate_iff`, `linearCertificate_iff` are `Tables … ∧ …`; `Bucketed.Certificate`, `LinearCertificate`
`extends Tables`; `buildSlice` takes an `IndexShape`. Phase 4: `growAll_spec`, `sum_bound`, `scale_spec`, `mul_bound`,
`mulInvariant_step`, `mulInvariant_mulFold` conclude with `ExactResult`; the G11 `OnGrid` statements
(`IsBinaryFloat.exists_eq_int_mul_two_zpow_emin`, `exists_eq_int_mul_of_le_abs`, `abs_sub_le_of_lattice`,
`eq_zero_or_two_zpow_le_abs_of_lattice`, `isNearestFloat_of_lattice`, `isBinaryFloat_of_lattice_emin`,
`IsBinaryFloat.exists_eq_int_mul_of_two_zpow_le`, `exists_eq_int_mul_max`, `accurateDWPlusDW_lattice`,
`accurateDWPlusDW_exact_of_lattice`; same meaning). Phase 5: none.

## Not unified

- **`affine_foldl_mul_error_le` and `scaled_foldl_mul_error_le`** (`Mathlib/Rounding/Kernels.lean`): the shared setup is
  `hn0`, the loop bound, `|S| ≤ T`, `0 ≤ T`, `gamma_add_two`, `gamma_nonneg` and `|al * S| ≤ |al| * T`, 9 lines in each proof
  (the loop finiteness differs, `(hR.isFinite_mul hp).2` resp. `(hR.isFinite_mul hfin).2`). A private `foldl_mul_setup`
  returning five conjuncts (loop error, `0 ≤ T`, `|al * S| ≤ |al| * T`, `0 ≤ γ_N`, `γ_{N+2}` bound) needs a 14-line statement
  with a docstring and its `let`s, and each caller still has an `obtain` line, a `set` for `S`/`T` and (affine) the `hg2'`
  line; built and fine, but 21 lines added against 20 removed (first version: 20 against 16). Tried, reverted; both
  statements and proofs stay.

- **`isFinite_{add,sub,mul}`, `{add,sub,mul}_error_le`, `isNearestFloat_{add,sub,mul}`** (`IEEE/Binary.lean`): each proof is
  `have hc := <op>_isCanonical …; obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_<op> a b) h; rw […]; exact <model lemma> …`,
  4 lines (36 lines for the nine). A private transport lemma `of_model₂ (P) (hop) (hcan) (hP) (h) : P (unpack a) (unpack b)
  (toReal (op a b))` over the operation `op` and the model operation `mop` builds, but the predicate `P` cannot be inferred
  and restates the theorem's own statement at each call (with `unitRoundoff`/`underflowBound` already rewritten to the format's),
  so a call is 3 to 4 lines: 26 lines of calls plus the 15-line helper (docstring and signature) is 41 against 36. `div_error_le`
  does not fit either (its model lemma also takes the operand finiteness). Tried, reverted; the 4-line proofs stay.

- **The `floor`/`ceil`/`round` block** (`isFinite_floor`, `toReal_floor`, `isFinite_ceil`, `toReal_ceil`, `isFinite_round`,
  `toReal_round`, `IEEE/Binary.lean`): not add/sub/mul, and each proof is 2 to 3 lines (`rw [isFinite_iff, isFinite_iff,
  unpack_<op>_eq, isFinite_<op>ToIntegral _ (unpack_isCanonical x)]`, resp. `simp only [toReal_def]; rw [unpack_<op>_eq,
  toReal_<op>ToIntegral _ …]`), shorter than a shared lemma's statement. Kept.

- **K4, the max fact and the `getElem_map`/`getElem_cmap`/`getElem_zipWith`/`getElem_czipWith` twins**
  (`Data/Tensor/Map.lean`, `ComplexMap.lean`): the proof of `mapMax_eq_foldl`/`cmapMax_eq_foldl` after the class
  law is `simp only [Tensor.atLayout_id_ofFin]; rfl`, two lines; a shared lemma for it needs a statement of 5 lines
  and its call is as long as the two lines it replaces. The four `getElem_*` twins are `unfold; rw [getElem_reindex_of_fin,
  getElem_fin_eq_getElem_nat, <class>.get_tensor…_id]; rfl`: the only differing part is the class lemma, and a shared
  statement would have to take the `Fin`-level map as a hypothesis (an `Equiv`-shaped `reindex` round trip), which is
  longer than the 4-line proofs. Skipped.

- **`View.sum` and `InjectiveView.fill`** (`View.lean`): their casts have the target `h(n * nX)` and linearise
  `x.layout.prod cmap` (with the constant layout `cmap` of the component) resp. `Layout.id (jshape.prod h(nX))`. The only
  helpers, `linearLayout` (target `h(nI * 1)`) and `flatLayout` (`x.layout.pair (.id h(nX))`), are different layouts;
  expressing either site through them changes the layout (or needs a new equation) and makes the code longer.

- **`Tensor.lt_size_data_of`** (`Data/Tensor/Basic.lean`): now the one-line `y.lt_size_data (x.size_data ▸ hk)`; its 8
  uses are proof arguments in statements of `Data/Tensor/Algebra/Lawful.lean`, and inlining it would make each longer.
  Kept.

- **The rank-2 `get_ofFn` lemma of the generator** (`STensor/Generate.lean`, `genShapeLemma`): its match is on a pair of
  literal indices (`⟨i, _⟩, ⟨j, _⟩` for `i < m`, `j < n`, then two `omega` alternatives), the rank-1 and `get_const`
  lemmas on one literal index; `literalFinAlts` builds the latter. Unifying them would make `literalFinAlts` take a
  list of extents and produce the product of alternatives with a different unreachable pair, for one use. Kept.

- **The compiled index helpers of G4** (`ix1`, `ix2`, `toFin1`, `toFin2`, `flatIndex`, `unflatten`, and the
  `rowMajorIndex`/`HTuple.leaf` code in `STensor` bodies, the generator and `Packed`/`Exact`): the plan asks only for the
  four bridge lemmas; the bodies are what the code generator checks (IR tests), so they stay in their three vocabularies.
