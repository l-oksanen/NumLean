# Small API and lemma batch from downstream gaps (2026-11-13)

A batch of small, independent items that downstream projects (LeanAD, Sympert, SciLeanFMM, NumLeanOpenCL, SciLean)
recorded as NumLean gaps. Each item is small, and together they remove local workarounds downstream. Source:
`~/Documents/PersonalManager/projects/NumLeanGaps.md` (IDs below are the downstream ones: AD G* = LeanAD
`~/Documents/NumLeanAD/ai/notes/numlean_gaps.md`, Y* = Sympert `NUMLEAN_GAPS.md`, A* = SciLeanFMM `NUMLEAN_GAPS.md`,
O* = NumLeanOpenCL `NUMLEAN_GAPS.md`, N* = SciLean `ai/notes/design.md` §12). Read the source entry of an item before
working on it; it has the wanted signature and the workaround.

Base: master at or after `9d140b8` (GEMM plan, PR #23). Never `lake update`, never `lake clean`, never build
Mathlib (it is cached).

## Design rules (fixed)

1. **No owner decisions in this plan.** The owner is not available. An item that turns out to need a design
   decision (a new class field, a change to an existing class's laws, a choice between two reasonable APIs with
   downstream impact) is **dropped**: write one line under `## Deferred` in this note with the reason, and move on.
   Never stop the run for a decision on an item of this plan.
2. **Check before adding.** Search NumLean (and Mathlib, Batteries) for an existing definition or lemma under
   another name before adding one. If it exists, record the name under `## Already present` and add nothing,
   or at most a `@[simp]` attribute or an alias if the source entry shows the name is undiscoverable.
3. **Exact laws only in the lawful tier.** Laws that floats violate (zero laws: `0 * NaN` is NaN; algebraic
   identities of `logSumExp`) go under the `Lawful*` classes, never as unconditional `@[simp]` lemmas at a
   generic scalar. Order-independent float facts only.
4. **Normal forms.** `x[i]` with a `Nat` index is the simp normal form: entry lemmas are stated as `x[i]` and
   accessors simp *to* `getElem`. Statements readable (see the project rules).
5. **Names** follow `NumLean/Interfaces/README.md` and the existing names of the same kind (e.g. how
   `Tensor.matMul`, `View.sum`, `STensor.transpose`, `STensor.outer` are named). The STensor versions are the
   model for the Tensor versions where both should exist.
6. **No downstream edits.** Record under `## Downstream cleanup` which downstream `GAP(...)` markers or local
   workarounds each item makes removable (file and line from the source entry).

## Phase 1: Tensor operations [done]

- **`Tensor.sum`** (AD G1 = G21): sum of all entries through `tensorSum`, with its law against the fold
  (`sum_eq_sum` at `ℝ` against `Finset.sum`, in the lawful tier). Mixed `View` versions only if trivial.
  **Done** (`Tensor.sum` in `VMul.lean`, `sum_eq_sum` in `Equiv.lean`; no mixed version).
- **`Tensor.outer`** (AD G13) through `tensorGer`/`tensorGemm`, `getElem_outer`.
  **Done**: `Tensor.outer` is `matMul` of the two operands reindexed to `I × Fin 1` and `Fin 1 × J`, one
  `tensorGemmNew` into a fresh output; `getElem_outer`, and the general `Tensor.getElem_reindex` (`Reshape.lean`).
- **`Tensor.transpose`** (AD G14) of `Tensor R (I × J)`, `getElem_transpose`, as a layout (no copy) if the
  existing `View` machinery allows; otherwise a copy and a note. **Done as a copy** (see Phase 1 decisions):
  `Transpose.lean`, `Tensor.swapLayout`, `getElem_transpose`, `transpose_transpose`.
- **`Tensor.minEntry`** next to `maxEntry` (AD G2), with the same law shape; argmin/argmax only if trivial.
  **Done** (`minEntry_eq_foldl` and the `LawfulRoundingROps` laws); argmin/argmax deferred.
- **`Tensor.ofArray`/`toArray`** (AD G3) with a size proof, `getElem_ofArray`, `toArray_ofArray`; via
  `Buffer.ofArray`. **Done**, through `ArrayType.ofArray`/`toArray` of the
  storage (`Basic.lean`, section `ScalarFlat`; `size_toArray`, `getElem_ofArray`; entries in `IndexType.toFin` order).
- **`Tensor.head`/`last`** on `Fin (n + 1)` (O12a); **`Tensor.asView`** or the coercion chain that removes
  `.toView.toView` (O12b). **Done**: `head`/`last` with simp lemmas `head_eq_getElem`/`last_eq_getElem`;
  `abbrev Tensor.asView`.
- **`LookupMap.ofFn`** from `Fin m → Fin n` with `get_ofFn` (Y4); `identity` as a special case if it fits.
  **Done**: `identity n hn := ofFn n n id hn`.
- **`Buffer.extract`** with `size_extract`, `toArray_extract` (O1). **Done** (one `ByteArray.extract` lifted through
  the quotient; `get_extract` too).
- **`HasDefaultFlatRepr (X × Y)`** generic instance from the components (O3 = N21); the copies in `Tests/Gather.lean`
  are then removed. **Done** (`Interfaces/HasFlatRepr/Prod.lean`).
- **`ToString`/`Repr Complex32`** (O2), as for `Complex64`; **`Inhabited (STensor R s)`** (A8; the test in
  `Tests/STensorFmmMigration.lean` that asserts its absence is updated).
  **Done** (`Complex64` got both instances too; `Inhabited` is `⟨0⟩`).

**Exit criterion (met):** `lake build NumLeanAll Tests` with no new warnings; a test per item (bit-equal against
`Tensor.ofFn`/fold references at `Float64`); axiom check standard only.

## Phase 2: Lemmas and simp [done]

- **Zero laws** (AD G30): `matMul`/`matVecMul` with a zero operand, `dot` with zero, `axpy a x 0`; lawful tier only.
  **Done**: nine `@[simp]` laws, `matVecMul_zero_right/left`, `vecMatMul_zero_right/left`, `matMul_zero_right/left`
  (`Equiv.lean`, `MatrixEquiv`), `axpy_zero`, `dot_zero_right`, `dot_zero_left` (`Lawful.lean`); `dot_zero_left` also needs
  `LawfulRCOps` (`star 0 = 0`).
- **`getElem_set`, `getElem_set_ne`, `getElem_extract`** for views (AD G25).
  **Done** (`View.index`, `View.getElem_extract`, `InjectiveView.getElem_set`/`getElem_set_ne`; see Phase 2 decisions).
- **Curry/uncurry** (N19 = Y5): `getElem_curry`, `getElem_uncurry`, `curry_uncurry`, `uncurry_curry` in
  `Data/Tensor/Reshape.lean`.
  **Done**: `Tensor.getElem_curry`, `getElem_uncurry`, `curry_uncurry`, `uncurry_curry`, all `@[simp]`, for any element type.
- **`getElem_ofFn` on curried `⊞`** (Y3) so `(⊞ G n => f G n)[(G, n)]` simps to `f G n`; and **`flatLength_one`**
  (A7): find what relies on its `@[simp]`, drop the attribute if possible, otherwise make `getElem_ofFn` fire on
  tensors of tensors another way. Test with the downstream examples from the source entries.
  **Done**: `Function.HasUncurry.uncurry_apply_pair`/`uncurry_apply_base` (`NumLean/Mathlib/Logic/Function/HasUncurry.lean`),
  and `flatLength_one` is no longer `[simp]`.
- **Broadcast layout ∘ `cast`** eval lemma (Y6). **Done** (`FinHTupleMap.eval_cast_rowMajorMap`).
- **`Module.Finite`/`FiniteDimensional K (K^[I])`** and `finrank` (N26 = AD G17), from `linearEquivFun` or the
  existing equivalence.
  **Done**: `Tensor.instModuleFinite`, `Tensor.instModuleFree`, `Tensor.finrank_eq`, `Tensor.finrank_scalar` (`Equiv.lean`).
- **`STensor.toEuclidean_sub`** (A9) and siblings (`add`, `smul`, `neg`) if missing. **Done**: `toEuclidean_zero/add/sub/neg/smul`
  (`RealSpec.lean`, `@[simp]`).
- **Exact `logSumExp`/`softmax` lemmas** under `LawfulROps` (AD G16): `logSumExp_eq` and `softmax_eq` against the
  ℝ definitions in `NumLean/Mathlib/Analysis/SpecialFunctions/ExpLog.lean`, through the kernel-map laws of PR #22.
  **Done**: `toReal_sumExpSub`, `logSumExp_eq`, `softmax_eq` (`Algorithms/LogSumExp.lean`, section `Exact`).
- **`for_all_fast` simp set** (AD G24): the `Id` bind/pure unfolding so a `for_all_fast` body reduces by `simp`. **Done** (`ForAllIn'.run_forAllIn'`).

**Exit criterion (met):** builds with no new warnings; each lemma used once in a test (or in a proof that replaces a
manual step); axiom check standard only.

## Phase 3: Ergonomics and documentation [done]

- **`⊞` silent fallback** (Y1): when the curried form fails, report its error instead of retrying as a tuple
  binder (or report both); test with the source example.
  **Done**: `⊞` with several binders follows `elabSTensorOfFnNotation`; `Tests/TensorNotation.lean`, section
  `### Errors of curried ⊞` (`bandSum`, `#guard_msgs` on the failing curried `⊞`).
- **Mixed `Fin`/ℕ index tuples** (AD G7): `x[i, 0, j]` with `i j : Fin _`; the reflexive `UntypedIndex I I` instance
  or whatever the source entry shows is missing.
  **Done**: `UntypedIndex.instRefl` (low priority) and low-priority untyped `GetElem`/`SetElem` of `Tensor`;
  `Tests/TensorNotation.lean`, section `### Mixed Fin/ℕ index tuples`.
- **`rclikeOfRCOps` reducibility** (AD G20): `@[instance_reducible]` instead of `@[reducible]` if the `rfl` check at
  `ℝ` still passes; otherwise defer.
  **Done**: `rclikeOfRCOps` is `@[instance_reducible]`; the `rfl` checks are unchanged and
  `Tests/BridgeRoundTrip.lean` (section `RCLike`) pins the status with a `run_meta`.
- **`Fin`-binding `for_all_fast`** (AD G23), if a small macro over the existing loop suffices; otherwise defer.
  **Done**: `for_all[_fast] [h :] (i : Fin n) in 0...n do …` (`expandForAllFinBinder` in `Meta/ForAll/Notation.lean`);
  `Tests/ForAllNotation.lean`, section `### Fin binder`.
- **Docstrings**: the in-place exclusivity contract on the `Add/Sub/SMul/Axpy` instances (O12d), and the note that
  pure device expressions may be hoisted (O12e) next to `ArrayType`.
  **Done**: docstrings on `Tensor.instAdd`/`instSub`/`instSMul`/`instAxpy`/`instNeg`, `instSMulReal`/`instAxpyReal`,
  and a paragraph in the `ArrayType` module docstring.
- This note: `## Already present`, `## Deferred`, `## Downstream cleanup` complete. **Done.**

**Exit criterion (met):** builds with no new warnings; tests for the elaboration items (`#guard_msgs` on the `⊞`
error); the three sections of this note written.

## Out of scope

New `ROps` fields (`sign`, `sigmoid`, `lgamma`), `Dual`, `AdjointSpace` unification, proxy packing (AD G4, G6, G8,
G10, G11, G18, G26), native/blocked host GEMM, gathers (S2, S7), dense factorizations (N9), the USize index work
(AD G27), build-time `#eval` of tensors (Y2). Downstream repositories.

## Already present

- `View.sum` (views): the sum of the entries of a view; `Tensor.sum` does not equate with it (no mixed
  version, the layout of a view is not definitionally the identity).
- `x.mapSum fun v => v` (`Tensor.mapSum`): a sum with a fold law at floats (`mapSum_eq_foldl`).
- `Tensor.conjTransposeMatMul` (`Aᴴ B`) and `Tensor.matMulConjTranspose` (`A Bᴴ`): one GEMM that reads the
  transposed operand through its layout, no copy; `star` is the identity at a lawful real scalar, so at `ℝ` they
  are the products with a transposed operand (AD G14).
- `Tensor.getElem_set_eq`/`Tensor.getElem_set_ne`: they cover a tensor of tensors written entry by entry with
  `set` (the slab alternative of AD G25, no view needed).
- `Fin.equivZeroRange n : Fin n ≃ {i // i ∈ 0...n}` (`NumLean/Interfaces/Fold/RcoNative.lean`): the equivalence
  behind the `Fin n` binder of `for_all_fast` (AD G23); no new one was needed.
- The in-place comment of `Tensor.instAdd` (reversed operands, the left operand is usually a temporary) and the
  `instAxpyReal` docstring (mutates `y`) already stated part of the exclusivity contract (O12d); they are now
  docstrings with the full contract.

## Deferred

- argmin/argmax of a vector tensor: needs an index-returning kernel field in `TensorKernelOps` (rule 1).
- AD's `Fin.maxOps`/`Fin.minOps`: not in this plan.
- No-copy `Tensor.transpose`: `Tensor.transpose` is a copy (Phase 1 decisions); the no-copy path is
  `conjTransposeMatMul`/`matMulConjTranspose` for products (AD G14).
- `HasDefaultFlatRepr (Float64 × Float32)`: the product instance needs both components to have the same default
  storage (O3).
- `HasFlatRepr.LawfulAdd` for nested `ℝ^[3]` entries: no instance, so `Tensor.finrank_eq` is tested at `X = ℝ`
  (N26).
- A global `@[simp] toFin_fin`: not added.
- A simp lemma for mixed `Fin`/ℕ reads `x[i, 0, j]`: they are `rfl`-equal to the typed reads but go through the
  untyped `GetElem` instance, which has none (AD G7).

## Downstream cleanup

- NumLeanOpenCL `NUMLEAN_GAPS.md`, the entries on the operators' exclusivity contract and on hoisted pure
  expressions, are resolved by the docstrings of `Tensor.instAdd`/`instSub`/`instSMul`/`instAxpy`/`instNeg` and the
  `ArrayType` module docstring. The `IO.Ref` routing of its tests stays (O12d, O12e).
- LeanAD `NumLeanAD.finOfMem` (`NumLeanAD/Rules/NumLean/ForAllIn.lean` l. 58) and the `let i := finOfMem i h` of
  the primals (`Benchmarks/NumLeanADGradBench/Common.lean`, `Llsq.lean`, `KMeans.lean`, `Lstm.lean`, `Ht.lean`,
  `Det.lean`, `Ba.lean`) become `for_all_fast (i : Fin n) in 0...n do`. The body then starts with
  `let i : Fin n := ⟨j, h.2⟩` (AD G23).
- LeanAD `NumLeanAD.rclikeOfOps` (`NumLeanAD/Rules/NumLean/Basic.lean` l. 37, the `@[instance_reducible]`
  wrapper) is removable: use `letI := rclikeOfRCOps R` (AD G20).
- LeanAD `Benchmarks/NumLeanADGradBench/Lstm.lean` l. 40–42 (`abbrev weight : Fin 2`, `forget : Fin 4`, …) and
  `Ht.lean` l. 222 (`(0 : Fin 25)`) can use plain numerals where no AD rule has to match the read. A mixed read
  `x[i, 0, j]` elaborates through the untyped `GetElem` instance, which the LeanAD rules do not match (its
  E-entry at `numlean_gaps.md` l. 879) (AD G7).
- Sympert `NUMLEAN_GAPS.md` (the `⊞` fallback entry) is resolved: a failing curried `⊞` reports the curried
  reading's errors. In `Sympert/Internal/Impl/Unfold.lean` l. 132–133 the binder annotations of `g`
  (`⊞ (iq : Fin qo.nq) …`) can go where the nested `fun (m' : Fin states.nBand)` keeps its type (Y1).
- LeanAD `NumLeanAD/Rules/NumLean/ForAllIn.lean` (`Id.bind_eq_apply`, `Id.pure_eq_val`,
  `attribute [for_all_simp] Id.run`) can rely on NumLean's `simp` for the `Id` wrappers (AD G24).
- LeanAD `NumLeanAD/Rules/NumLean/LogSumExp.lean` (`Tensor.sumExp_eq_sum`, `logSumExp_eq_log_sumExp`,
  `softmax_eq`) can use `Tensor.toReal_sumExpSub`, `Tensor.logSumExp_eq` and `Tensor.softmax_eq` (AD G16).
- Sympert `Sympert/Internal/Spec/Kernels.lean` l. 107–118 (`eval_denseRows`, `eval_bcastRows` with
  `refine (FinHTupleMap.eval_cast _ _ _ _ _ _).trans ?_`) can be `simp` (Y6).
- Sympert `Sympert/Internal/Spec/Kernels.lean` l. 40–54 (local `getElem_curry`, `getElem_uncurry`) is removable: use
  `Tensor.getElem_curry`/`Tensor.getElem_uncurry` (Y5); SciLean N19 has no live site.
- Sympert `Sympert/Internal/Spec/Gauge.lean` (Phase 4, s5) drops `simp only [Function.HasUncurry.uncurry, id_eq,
  Fin.getElem_fin, Vector.getElem_ofFn]` after `rw [Tensor.getElem_ofFn]`: plain `simp` with
  `Function.HasUncurry.uncurry_apply_pair`/`_base` evaluates `(⊞ G n => f G n)[(G, n)]` (Y3).
- SciLeanFMM `SciLeanFMM/Spec/Laplace2D/FlatField.lean` l. 47–48 (`exact Tensor.getElem_ofFn _ _`, `GAP(A7)`) can
  be `simp` (A7: `flatLength_one` is no longer `[simp]`).
- LeanAD `NumLeanAD/Rules/NumLean/MatVecMul.lean` l. 46 (`Tensor.finiteDimensional`, used as `haveI` in
  `MatMul.lean` l. 71–72, 219) and SciLean `LinearAlgebra/Internal/Spec/Norm.lean`
  (`instFiniteDimensionalTensorReal`, `finrank_tensor_real`, `GAP(N26)`) are removable (N26 = AD G17): use
  the `Module.Finite` instance and `Tensor.finrank_scalar`.
- SciLeanFMM `SciLeanFMM/Impl/Real.lean` l. 17–20 (local `toEuclidean_sub`, `GAP(A9)`) is removable: use
  `STensor.toEuclidean_sub` (A9).
- LeanAD local zero laws `matVecMul_zero_right/left` (`NumLeanAD/Rules/NumLean/MatVecMul.lean` l. 121, 126),
  `vecMatMul_zero_right/left` (`VecMatMul.lean` l. 99, 104), `matMul_zero_right/left` (`MatMul.lean` l. 116, 121)
  and `dot_zero_right/left` (`Dot.lean` l. 104, 109) become `attribute [data_synth_simp] Tensor.…` (AD G30).
- LeanAD `NumLeanAD/Rules/NumLean/Replicate.lean` (`dot_replicate_one`, l. 79: the adjoint of `replicate`
  written as `dy.dot (replicate 1)`) can use `dy.sum` with `Tensor.sum_eq_sum`; also `NumLeanADGradBench.sum` in
  `Benchmarks/NumLeanADGradBench/Common.lean`, where it sums the entries of a tensor (AD G1 = G21).
- LeanAD GradBench `kmeans`: the hand-written `Fin.foldl k (fun m j => ROps.min m (d i j.succ)) (d i 0)`
  becomes `minEntry` when the distances are a tensor (AD G2).
- LeanAD `NumLeanAD/Rules/NumLean/MatVecMul.lean` (l. 109, `Tensor.ofFn fun ij : I × J => dy[ij.1] * x[ij.2]`)
  becomes `dy.outer x`, and the `vecMatMul` pullback `x ⊗ dy` likewise (AD G13).
- LeanAD `NumLeanAD/Rules/NumLean/MatMul.lean` (`Tensor.ofFn fun ji => A[ji.2, ji.1]`) becomes `A.transpose`
  (`Tensor.getElem_transpose`), or, where the transpose feeds a product, one GEMM through
  `conjTransposeMatMul`/`matMulConjTranspose` with no copy (AD G14).
- LeanAD `Benchmarks/NumLeanADGradBench/Json.lean` l. 72–145 (`vectorOf`, `matrixOf`, `matrixOfFlat`, `tensor3Of`
  build with `Tensor.ofFn fun i => a[i]'…`; `toArray`, `toArrayMat`, `toArrayIdx` read back with `Array.ofFn`) can
  use `Tensor.ofArray`/`Tensor.toArray` (AD G3).
- NumLeanOpenCL `NumLeanOpenCL/Data/CLBuffer/Copy.lean` (l. 47, the logical body of `CLBuffer.extract` and its law
  `toArray_toBuffer_extract`) become `Buffer.extract`/`Buffer.toArray_extract` (O1).
- NumLeanOpenCL `Tests/OpenCLTests/EndToEndMatrix.lean` l. 319 and 321: `.toView.toView` becomes `.asView`; the
  `x[0]'hn` element reads of its end-to-end tests become `x.head` where the length is `n + 1` (O12a, O12b).
- Sympert `Impl.packRows`/`RowMap.ofVector` (the proofs copied from `LookupMap.identity`, with the per-element
  fallback in `gatherRows`) become `LookupMap.ofFn` (Y4).
- NumLeanOpenCL `Tests/OpenCLTests/TensorNested.lean` l. 25 (`HasDefaultFlatRepr (Float32 × Float32) (Buffer Float32)`)
  is removable; l. 22 (`(CL Float32 × CL Float32) (CLBuffer Float32)`) is removable once `CL Float32` has the
  default storage `CLBuffer Float32`; SciLean N21 (O3).
- NumLeanOpenCL `NumLeanOpenCL/Data/Scalar/Basic.lean` l. 230–233: the `ToString`/`Repr` of `CLComplex32` may
  format through `Complex32`'s (O2).
- SciLeanFMM `SciLeanFMM/Impl/CellPoint.lean` l. 131 (`instInhabitedSTensor`, `GAP(A8)`) is removable; the
  `## For SciLeanFMM A6` section of the STensor plan note is outdated (A8).
- LeanAD `TapeStack` (`NumLeanAD/Rules/NumLean/Tape/Stack.lean`) can keep its stack in a view, with
  `InjectiveView.getElem_set`/`getElem_set_ne` and `View.getElem_extract` as its laws (AD G25).

## Phase 1 decisions [done]

- `ToString`/`Repr` were added to `Complex64` too: it had neither, so `Complex32` and `Complex64` get identical instances (O2).
- `Tensor.minEntry` is the negated max kernel (`-(x.mapMax fun v => -v)`), because rule 1 excludes a min field
  in `TensorKernelOps`.
- `Tensor.transpose` is a copy by one gather (`View.extract` of the swap view, the `USize`-stride
  `layoutGatherImpl`), not a no-copy view: a `View` has no entry access, so it could not carry `getElem_transpose`.
- `Tensor.ofArray a h` takes `h : a.size = n` (`n` the flat length); `getElem_ofArray` reads `a[(toFin i : ℕ)]`. There
  is no global `@[simp] toFin_fin`: it broke the `rfl`-closed proofs of `getElem_reindex_to_fin` (`Map.lean`) and of
  the `Transpose.lean` entry lemmas ("no goals"), so goals at `Fin` use `simp [IndexType.toFin]`; adding it means
  fixing those proofs.
- No bound-free `LookupMap.ofFn?` was added; `Tensor.transpose` needs only `ArrayType` and `HasDefaultFlatRepr R Rs`,
  and no `View.getElem_extract` was added (it stays in Phase 2).
- `HasDefaultFlatRepr (X × Y) Ks` needs both components on the same storage `Ks` (an `outParam`), so
  `Float64 × Float32` has none.
- Tests compare `toBits` against `Tensor.ofFn`/fold references; samples for `outer` avoid zero entries, since a
  kernel accumulating from 0 turns a `-0` product into `+0`.

## Phase 2 decisions [done]

- **`for_all_fast` simp set** (AD G24): no named `for_all_simp` set. Core's `Id.run_bind`/`Id.run_pure` already
  remove the `Id` wrappers; the one residue is `Id.run (ForAllIn'.forAllIn' …)`, removed by the `@[simp]` lemma
  `ForAllIn'.run_forAllIn'`. A `for_all_simp` attribute is registered by NumLeanAD
  (`SimpAttr.lean` l. 43), so a second registration would break its build, and a global `Id.run x = x` would
  strip the `Id.run` that `Id.run_bind`/`Id.run_pure` need.
- **A7 (`flatLength_one`)**: route 1, the attribute is dropped (`Tensor.flatLength_one` is a plain theorem);
  `getElem_ofFn` and `getElem_replicate` stay plain `@[simp]`. No proof in `NumLeanAll`/`Tests` relied on the
  attribute, so none had to name the lemma (the explicit `rw [flatLength_one]` in `STensor/Convert.lean` is unchanged).
  `Tests/FlatLength.lean` proves the nested `getElem_ofFn` examples, also an entry of an entry, by plain `simp`.
- **Y6 (`cast` layouts)**: the default proofs `hsrc`, `hdst` of `FinHTupleMap.cast` and `HTupleMap.cast` are now
  `by exact show _ by simp`, so they elaborate to terms of exactly the stated equations (before, `hdst` had type
  `h(m*nJ*1) = h(m*nJ)` where `h(h(m, nJ).numel)` was stated, and `rw [eval_cast]` failed). New pre-simp lemma
  `FinHTupleMap.eval_cast_rowMajorMap` (`@[simp ↓]`), because plain `simp` rewrites `numel` inside the cast arguments
  first. With it the 12 `simp [... Layout.rowMajor, FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval,
  HTupleMap.eval_rowMajorMap ...]` calls in `Equiv.lean`, `BatchConjMatMul.lean` and `MatrixRounding.lean` had those five
  arguments unused (linter) and lost them; no other proof depended on the old proof terms. `simpCast` is unchanged
  (its `conv_rhs` default proof has no such problem); no `fstMap`/`sndMap` `↓` lemma was needed.
- **AD G25 (view entries)**: a `View` has no entry access, so the vocabulary is `View.index v j : I`, the index of
  `v.data` that entry `j` of the view reads (`fromFinHTuple` of the layout at `toFinHTuple j`). `View.getElem_extract`
  (`v.extract[j] = v.data[v.index j]`) needs `TensorIndexType.RowMajor` on both index types, since `flatLayout`
  linearizes row-major. With the `rfl` simp lemmas `View.data_toView`, `View.data_mkView` and
  `Tensor.index_mkView_swapLayout`, the identity and swap views evaluate by `simp`; `getElem_transpose` is now proved
  from `getElem_extract` (the three private flat-offset lemmas of `Transpose.lean` are gone).
  `InjectiveView.getElem_set` (`(dst.set src).data[dst.toView.index j] = src.data[src.index j]`) and
  `getElem_set_ne` (an index `i` that no `dst.toView.index j` hits is unchanged) need `RowMajor` only on the data
  index types (`I`, and `L` for `getElem_set`), not on `J`; no `layout_set` lemma was needed.
- **Zero laws (AD G30)**: `dot_zero_right` is in the `LawfulRing` section, `dot_zero_left` in the `Normed` section
  (`star 0 = 0` from `LawfulRCOps.starAddMonoidHom`); the six product laws sit with the `MatrixEquiv` section of
  `Equiv.lean`. All `@[simp]`, none at a generic float scalar (rule 3).
- **`toEuclidean_*` (A9)**: five `@[simp]` lemmas after `toEuclidean_apply`, each `ext i; simp`; the FMM distance
  `(a - b).norm = ‖a.toEuclidean - b.toEuclidean‖` is tested.
- **`Module.Finite`/`finrank` (N26)**: `Tensor.finrank_eq` and `Tensor.finrank_scalar` (`finrank ℝ (ℝ^[I]) = nI`, simp).
  The instances are noted in the `linearEquivFun` bullet of `Interfaces/README.md`. A nested `ℝ^[3]` entry type has no
  `HasFlatRepr.LawfulAdd` instance, so `finrank_eq` is tested at `X = ℝ`.
- **`↿` (Y3)**: the two `@[simp]` rfl lemmas live in their own module `NumLean/Mathlib/Logic/Function/HasUncurry.lean`
  (imported by `Data/Tensor/Notation.lean`); the base lemma is needed (removing it breaks `Tests.TensorNotation`).
- **Curry (N19 = Y5)**: `getElem_curry` is proved by `HasFlatRepr.ext` and `getComp_getElem_eq_get` (offset arithmetic by
  `IndexType.toFin_prod`, `ring`); `getElem_uncurry` follows from it and `curry_uncurry`.
- **Exact `logSumExp`/`softmax` (AD G16)**: assumptions `[LawfulROps R] [LawfulTensorKernelOps Rs R]`, no accuracy
  assumption and no property of `maxEntry`; statements are `toReal x.logSumExp = Real.logSumExp (toRealVec x)` and
  `toReal (x.softmax[i]) = Real.softmax (toRealVec x) i`.
- **`for_all_fast` (AD G24)**: `simp` reduces a block to the bare `ForAllIn'.forAllIn'` loop; the `List.foldl` form needs
  `simp` and then `rw [LawfulForAllIn'.forAllIn'_eq_foldl]` (inside `simp` the law fires under `Id.run` first, and the
  leftover `Id.run (List.foldl …)` is not removed).

## Phase 3 decisions [done]

- **`⊞` fallback (Y1)**: the pattern of the STensor elaborator (`elabSTensorOfFnNotation`) was reused: the curried
  reading is tried first, then the tuple reading, each under `withoutErrToSorry` and failing on leftover
  metavariables; if both fail the curried reading is elaborated with error recovery, so its errors are reported.
- **Mixed index tuples (AD G7)**: `UntypedIndex.instRefl` (`UntypedIndex I I (fun _ => True)`) is low priority, and
  the untyped `GetElem`/`SetElem` instances of `Tensor` are low priority too, so fully typed reads keep the direct
  `Tensor.instGetElemTrue` and its simp lemmas. Mixed reads are `rfl`-equal to typed ones but have no simp lemma.
- **`rclikeOfRCOps` (AD G20)**: `@[instance_reducible]`; the `rfl` checks held unchanged (`Tests/ToReal.lean`,
  `RNormBridge.lean`, `BridgeRoundTrip.lean`, `TensorNormedInstances.lean`, and the `letI` in
  `Data/Tensor/Algebra/Lawful.lean`), so there is no deferral.
- **`Fin` binder (AD G23)**: a macro over the `Nat` loop, `for_all_fast h' : j in xs do let i : Fin n := ⟨j, h'.2⟩; …`;
  `elabDoForAllCore` is unchanged. The range must be a `Nat` range with upper bound `n`.
- **O12d/e**: the exclusivity contract lives in the docstrings of the `Tensor` operator instances and of
  `instSMulReal`/`instAxpyReal`; the hoisting of pure expressions in the module docstring of `ArrayType`.
- **Caveats**: the `#guard_msgs` of `### Errors of curried ⊞` pins the metavariable number (`?m.40`), so it may need
  re-pinning when elaboration changes. The `(i : Fin n)` case of `for_all[_fast]` takes over the old type-ascription
  pattern over collections of `Fin n` (unused in the repository). The new test sections of `Tests/TensorNotation.lean`
  sit before the file's `variable` block: with it in scope one `x[k, 1, j]` read hit a `whnf` heartbeat timeout in
  one run (cause not found, not reproduced at the gate).
