# Cleanup C5a: repository hygiene and dead code (2026-11-13)

First of five C5 cleanup plans, one PR each, run in this order:
`cleanup_c5_removal_plan.md` (this note) → `cleanup_c5_dedup_plan.md` → `cleanup_c5_names_plan.md` →
`cleanup_c5_layout_plan.md` → `cleanup_c5_docs_plan.md`.

C5 makes the code clean and readable for a human: it removes what is dead, keeps one copy of each helper and
proof, and puts every declaration in a file whose name says what it holds. **It adds no features and changes no
behaviour.** This note removes the dead parts first, so that the searches of the later plans are honest.

The inventory is `ai/notes/cleanup_c5_findings.md` (IDs `R…`, `K…`, `A…`, `T…`, `G…`, `S…`, `H…`; line numbers as
of `612b185`). Read the finding before working on it, and **verify it**: the reviewers built nothing, and "unused"
there means a textual search. A finding that turns out wrong is recorded under `## Findings that were wrong` in
this note and skipped, not forced through.

Base: master at or after `612b185`. Never `lake update`, never `lake clean`, never build Mathlib (it is cached).

## Owner decisions (2026-11-13, fixed)

1. **Kept, although nothing uses them today** (the owner expects future use). Do not delete, shrink or move to
   tests:
   - profile refinement: `Profile.Refines`, `coarsenMap`, `refineMap`, the heterogeneous `SMul`,
     `instModuleRefined` (H1);
   - the `.enum` HTuple iterator and `Data/RangeEnum.lean` (H3);
   - the fold theory: `Fold/Commute`, `Fold/RangeEquiv`, `Fold/Embedding`, `Fold/Filter`,
     `ListPairwiseCommutesDistinct` (H8);
   - `BijectiveView` and `HasFlatRepr.Lawful{OfNat,PowNat,PowInt,Inv,Mul,Div,Star}` (T7);
   - the C printers `toCExpr` and the `KernelCNames` tables (K7);
   - the nine `*_real` statements in `STensor/RealSpec.lean` (G5);
   - `Mathlib/AdjointSpace/Submodule.lean` (S15).
2. **Everything else in this note is removed only if the check below passes.** In doubt, keep the declaration
   and record it under `## Kept after check`.

## Rules

1. **Check before deleting.** For every declaration: search `NumLean/`, `Tests/`, `Benchmarks/` and the downstream
   repositories (read-only: `~/scilean/{SciLean,SciLeanFEM,SciLeanFMM,SciLeanAMR,SciLeanGeometry,NumLeanOpenCL}`,
   `~/Documents/sympert`) for the name (also the last name component, for dot notation), and
   check its attributes. A declaration that is `@[simp]`, `@[grind]`, an instance, or in a rule set is used
   implicitly: delete it only if the full build and the tests pass without it and no proof got longer.
2. **Delete, do not comment out.** No archive copies; git history keeps the code. Remove the imports and the
   umbrella entries of a deleted file.
3. **No replacement code.** If removing a declaration needs more than a one-line change at a use site, it is not
   dead: keep it and record it.
4. **No behaviour change.** No change to generated code of anything that stays. The tests and
   `scripts/codegen_check.py` pass unchanged.
5. **No downstream edits.** A removed public name that a downstream snapshot uses is a wrong finding (rule 1).

## Umbrella script

`scripts/fix-imports.sh` regenerates the import lists of the umbrella modules and nothing else (no
`importignore`, no `NumLeanExperimental.lean`, no `NumLeanAll.lean`, no `Tests.lean`).

1. **Umbrellas** are the root `NumLean.lean` (imports every module under `NumLean/`, recursively) and every
   `NumLean/**/Foo.lean` with a sibling directory `Foo/` (imports the direct `Foo/*.lean` modules, plus,
   recursively, the modules of every subdirectory `Foo/Bar/` that has no `Foo/Bar.lean`: the nearest umbrella
   imports them).
2. **Module detection:** a file is a module if its first line outside a leading comment is `module`; only
   modules are imported.
3. **Content of its own:** after removing comments, a file with anything besides `module`, import lines and
   `@[expose] public section` is skipped and reported on stderr (at HEAD `Meta/HierarchyGraph.lean`,
   `Data/Vector/TensorType.lean`, `Interfaces/Algebra.lean`, `Interfaces/Algebra/RNorm.lean`).
4. **Hand-kept umbrellas:** the `HAND_KEPT` array of the script lists umbrellas whose imports deliberately
   differ from their directory, each with a reason. The script skips and reports them. At HEAD: `Meta`,
   `Tactic/ApplyRuleSets`, `Data/{HTuple,ArrayType,Tensor,Vector,Prod,Buffer,ByteRepr}`, `Data/Tensor/Algebra`,
   `Data/Scalars/{Complex32,Complex64}`, `Meta/{ForAll,Visualize}`, `Interfaces/Fold` (`Buffer` omits
   `Buffer.TensorKernel`: import cycle). **Layout Phase 7 replaces them and empties the list.**
5. **Writing:** if an umbrella's set of imported modules equals the generated set, the file is left byte for
   byte unchanged (this keeps unsorted but correct umbrellas, docstrings and the `public meta import`s of
   `Interfaces/Kernel.lean`). Otherwise only the import lines are replaced by the generated list, sorted with
   `LC_ALL=C`, and a module that had a `public meta import` keeps it. On a clean checkout the script changes
   nothing.

## Kept after check

- **`HTuple.basis`, `HTuple.getAddMonoidHom` (H10):** used; see `## Findings that were wrong`.
- **`View.sum` (T7):** kept. PR #25 did not add it (it exists since 2026-06-30), but `ai/notes/small_api_batch_plan.md`
  lists it under `## Already present` as the answer for views to downstream request AD G1, and its rule 5 cites it
  as a naming model.
- **`AdjointSpace.fderivInnerCLM` (S15):** kept. It appears in the statement of `AdjointSpace.hasFDerivAt_inner`,
  as Mathlib's `fderivInnerCLM` does in `HasFDerivAt.inner`; removing it would put
  `isBoundedBilinearMap_inner.deriv` into a public statement, against the readability rule.
- **Orphan modules:** four imported from their umbrellas (`Prod.Algebra.LawfulRNorm` from `Data/Prod.lean`;
  `Tensor.Algebra.ComplexModel` and `Tensor.Algebra.ScalarOf` from `Data/Tensor/Algebra.lean`; `Tensor.CopyInto`
  from `Data/Tensor.lean`), the rest already under the root or outside the item (the six aggregators and
  `NumLean.Mathlib.Rounding` are imported by the root; the nine modules imported only by Tests or Benchmarks are
  imported by modules; `Complex32.Kernel`/`Complex64.Kernel` are kept by decision 1 and left to the layout plan's
  Phase 7). No orphan module is dead, so none is deleted.
- **`Rcc` membership (`instMembershipRccHTuple`, `mem_rcc_iff`) (H10):** no user, but the finding does not name
  it, so it stays with `Rco`.

## Findings that were wrong

- **R5 (benchmarks do not compile): stale.** `lake build floatArrayTensorBenchmark forAllBenchmark` succeeds at
  this commit with no warnings; no code was changed and neither benchmark was deleted.
- **H10 (`basis`, `getAddMonoidHom` unused): wrong.** `HTuple.basis` is used by `get_basis` and `get_basisTuple`
  and by the simp proofs of `dot_basisTuple`/`map_dot_basisTuple`; `HTuple.getAddMonoidHom` is used by
  `instModule` and `get_sum` (`HTuple/Algebra.lean`). Both stay.
- **H10 ("six unused range `Membership` kinds"): the finding names seven.** `Rci`, `Roc`, `Roo`, `Roi`, `Ric`,
  `Rio`, `Rii` were deleted with their `mem_r*_iff` lemmas.

## Test helper `check`

The 22 per-file copies of `check (name : String) (ok : Bool)` are replaced by `NumLean.Tests.Util.check`. The
per-suite failure prefixes (e.g. `Axpy eval failed: <name>`) are unified into `test failed: <name>`. This changes
the failure text only; passing output is unchanged. `Complex64NativeKernels` and `HasFlatReprOfFlatFn` keep
their own `check` (different signature).

## Phase 1: Repository hygiene [done]

- **Lakefile** (R1): remove `lean_lib Tests.TensorIndexRangeIterators` and `Tests.TensorIndexIteratorCompiler`
  (no source file). Every remaining target in `lakefile.lean` has its source. **Done** (every `lean_lib` and
  `lean_exe` root was checked against a source path).
- **Root clutter** (R2): delete the tracked `Pasted image.png`, `ProbeRowMajor.lean` (imports a module that does
  not exist) and `importignore` (both entries stale; check first that no script reads it). **Done**; nothing
  read `importignore`.
- **`scripts/fix-imports.sh`** (R2, H16): as it is, it would overwrite `NumLean/Meta/HierarchyGraph.lean` (a real
  module) and write a `NumLeanExperimental.lean`. Make it generate exactly the umbrella files that are umbrellas
  today, skip every file with content of its own, and leave the tree unchanged when run on a clean checkout
  (run it and check `git status`). The layout plan relies on it. **Done**; rules in `## Umbrella script`. The
  no-op run on a clean tree was verified by the step (script exits 0, second run changes nothing, about 2 s), not
  re-run by the gate: the layout plan re-checks it when it first uses the script.
- **Benchmarks** (R5): build `FloatArrayTensorBenchmark` and `ForAllBenchmark`. Fix a break that is a rename or an
  import; delete a benchmark whose subject no longer exists; record what was done. **Done**: both build, nothing
  changed (R5 is stale, see `## Findings that were wrong`).
- **Test helpers** (R4, K12): one `Tests/Util.lean` with the shared helpers (`rand`, `check`, `refOffsets` and the
  others the K12 entry lists); the copies in the test files are removed. A helper with a different body under
  the same name keeps its own name. Test outputs unchanged. **Done**: `Tests/Util.lean` (namespace
  `NumLean.Tests.Util`, imported by `Tests.lean`) holds `rand`, `mkFloat`, `s1`, `injective_s1`, `at0`,
  `injective_rank0`, `refOffsets`, `offsets`, `check`. Test files `open NumLean.Tests.Util` and import it
  (`public import`, plus `public meta import` where they have one). Helpers with a different body keep their
  local definition (`mkFloat` in `CopySliceContiguous`, `offsets` in `Bucket`/`Ragged`, `bitsOf`/`bitsOfVec`,
  `mkFloat32`, `injective_rank00`); a name in a file's own namespace wins over the opened `Util`. The qualified
  `GemmBatchConj.rand` in `BatchConjMatMul` became `Util.rand`. Left for the dedup plan (K12 does not list them):
  `blockMap`/`injective_blockMap` (identical in `LayoutWalkKernels` and `CopySliceContiguous`) and `srcT`
  (identical in the two `*TensorKernelLayouts` tests). See `## Test helper check`.
- `Tests/VectorRangeIterators.lean` tests HTuple iteration and is named after a deleted iterator: rename it by
  its subject (`scripts/mv`). **Done**: now `Tests/HTupleRangeRank3.lean` (namespace `Tests.HTupleRangeRank3`;
  lakefile entry, `Tests.lean` import and docstring updated).
- **README** (R6): fix the typo in `README.md`. Its content is the docs plan's. **Done** (`aimling` → `aiming`).

Not in this phase: the untracked files and the editor backups of R3 (they exist only in the owner's checkout);
the directory layout of `Tests/` (layout plan).

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; the benchmarks named above build or are
deleted with a recorded reason; `scripts/fix-imports.sh` leaves a clean tree clean.

**Status: all items done; the gate built `NumLeanAll Tests floatArrayTensorBenchmark forAllBenchmark` with no
warnings or errors.** `lake test` last ran after s5 (ends with `tests done!`); s6 only renamed a file.

## Phase 2: Dead code [done]

Each item passes rule 1 or is recorded under `## Kept after check`.

- **H2** `Data/Idx.lean` (330 lines; no user, no `IndexType` instance): delete with its imports in
  `Interfaces/IndexType.lean` and `Data/Tensor/Lookup.lean`. `Benchmarks/BucketBenchmark` has its own local `Idx`
  and stays.
  **Done**: `Data/Idx.lean` deleted with its three imports and two docstring mentions; no module needed a replacement import.
- **H7** `finViewInt`, `finViewRcoProd`, `finViewZeroHTuple` and their three theorems (aliases of
  `FinRangeView.ofEntries`); their tests use `ofEntries`.
  **Done**: the six declarations are gone; the three examples in `Tests/FoldFin.lean` go through `FinRangeView.ofEntries`.
- **H11** the grind attributes `get_tensor_elem` and `grind_prod_order` (tagged, never consumed) and
  `Data/Prod/OrderInit.lean`. The `grind =` tags on the same lemmas stay.
  **Done**: `OrderInit.lean`, both attribute registrations and all tags are gone; no proof changed.
- **H9, H10** `FinHTupleMap.compCast`, `simpCast`, `HTupleMap.joinEquiv`, `invFun_evalFin_lt_src`, `eval_invFun`,
  `mem_rangeNat_rowMajorIndex_of_eq`, `rangeNatInv_rowMajorIndex_of_eq`; `HTuple.fold`, `modify`, `eraseProfile`,
  `basis`, `getAddMonoidHom`; the six unused range `Membership` kinds.
  **Done**: all listed declarations removed except `basis` and `getAddMonoidHom` (used; see `## Findings that were wrong`); the seven unused range `Membership` kinds and their `mem_r*_iff` lemmas removed, `Rcc` kept.
- **T4** the fields `layout`, `compact_layout`, `layout_eval_tensorEquiv_eq_toFin` of `TensorIndexTypeOfRank` and
  `Layout.Compact` (used only to build themselves). Of the twin names `indexTypeOfShapeIndexType` /
  `indexTypeOfShape_indexType` one stays.
  **Done**: the three fields and `Layout.Compact` removed from `TensorIndexTypeOfRank` and its four instances; the recursive defs `indexTypeOfShapeIndexType`/`indexTypeOfShapeTensorIndexType` became the instances and the `_indexType`/`_tensorIndexType` wrappers were removed.
- **T7** (the part not kept by decision 1): `Layout.point`, `Layout.rowMajor_leaf_eq_id`, `Vector.swapSlice` and
  the commented-out field in `Interfaces/TensorType.lean`, `IndexType.enum_complete`, `mkFieldLengthSum`,
  `Bucketed.toRagged_segment_key`, `Ragged.segmentIndex_in_range`, `Tensor.copyInto_def`, `flat_uset`,
  `size_uset_data`. `View.sum`: keep if PR #25 added it on request (check `small_api_batch_plan.md`).
  **Done**: all listed declarations removed; `View.sum` kept (see `## Kept after check`).
- **A3** `get_tensorGer_rowMajor`, `get_tensorGemv_rowMajor`, `get_tensorGemm_rowMajor`; the private `VMul.dot_def`;
  `Vector.tensorProd`, `tensorDiv`, `tensorInv` with `getElem_tensorDiv`, `getElem_tensorInv`. Remove their
  mentions in `NumLean/Interfaces/README.md`. (The `*_conj_eq` levels are the dedup plan's.)
  **Done**: all listed declarations removed; the README sentence names only `get_tensorGemm`.
- **K6** `IsKernel.eval_eq`, `IsComplexKernel.eval_eq`, `IsRealKernel.eval_eq`, `isComplexKernel₂_iff`.
  **Done**: the four declarations removed.
- **G14** `STensor.get_real`, `ofFn_real`, `const_real` (`STensor/Real.lean`; they are not among the nine kept
  statements of G5), the four `getElem_*_eq_get` variants, `growBound_nonneg`,
  `isFinite_of_mem_growList`, `within_one`, `abs_snd_twoSum_le_left`, `SumTree.numLeaves`.
  **Done**: all listed declarations removed; the `GetElem` module docstring names only `getElem_eq_get`.
- **S15** `ratCast_fieldOps_real` and its two siblings become `example`s in a test; `UInt64.equivFin`,
  `IsRoundingModel.real`, `norm_eq_toReal_rnorm`, `AdjointSpace.fderivInnerCLM`.
  **Done**: the three `*_fieldOps_real` statements are `example`s in `Tests/FastLiterals.lean`; `UInt64.equivFin`, `IsRoundingModel.real`, `norm_eq_toReal_rnorm` removed; `fderivInnerCLM` kept (see `## Kept after check`).
- **Orphan modules**: the modules the H entry "Orphan modules" lists that no umbrella and no module imports,
  except those kept by decision 1: import them from the right umbrella if they are live, delete them if dead.
  **Done**: the four live orphan leaf modules are imported from their hand-kept umbrellas and the `HAND_KEPT` reasons in `scripts/fix-imports.sh` updated; running the script leaves the tree unchanged; no orphan module was dead.
- This note: `## Kept after check`, `## Findings that were wrong`, and the number of lines removed.
  **Done**: Phase 2 removed 1021 lines (net −965) (`git diff --shortstat 2127841` over `NumLean/`, `NumLean.lean`, `Tests/`, which includes `NumLean/Interfaces/README.md`: 46 files, 56 insertions, 1021 deletions).

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; tests and `scripts/codegen_check.py`
unchanged; no removed name occurs in a downstream repository (search); the three sections of this note written.

**Status (Phase 2 done):** `lake build NumLeanAll Tests` succeeds (3961 jobs) with no warnings; `lake test` ends with `tests done!`; `bash Tests/CodegenFixtures/run.sh` exits 0; `scripts/codegen_check.py` and `Benchmarks/CBaseline` are unchanged since `2127841`. The downstream search (whole-word grep over the names removed in `git diff 2127841 -- NumLean`, in `SciLean`, `SciLeanFEM`, `SciLeanFMM`, `SciLeanAMR`, `SciLeanGeometry`, `NumLeanOpenCL` and `~/Documents/sympert`) has no hit; the only match for a generic word is SciLeanFEM's own local `merge`, so no declaration was restored.
