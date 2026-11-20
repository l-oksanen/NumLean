# Merge NumLeanSparse into NumLean (2026-11-17)

NumLeanSparse (`~/scilean/NumLeanSparse`, forge `lecopivo/NumLeanSparse`, master `64d8dbb`, pinned to this
repository's master `b327aed`) was a separate package only while NumLean's C5 cleanup ran. C5 is done, the
package is written against the names of current master, and SciLeanFEM needs its CSR matrices from NumLean. This
plan moves it in: first as a plain copy that builds and passes every test and benchmark of the package, then the
entries of its `NUMLEAN_GAPS.md` (generic helpers that belong in existing NumLean files, and local duplicates of
NumLean declarations), then the documentation.

The source is read from `~/scilean/NumLeanSparse` at `64d8dbb` (read only; nothing there is edited). Its design
and the merge section are in `~/scilean/NumLeanSparse/ai/notes/sparse_first_pass_plan.md` (section "Merge into
NumLean", the table of target files) and `NUMLEAN_GAPS.md` (the entries, with proposed signatures).

## Decisions already taken (Tomáš)

1. **Scope: copy, then the gap entries, then docs, in one plan** (2026-11-17). Phase 1 is a stable point by itself.
2. **Location: a topic directory `NumLean/Sparse/`** (2026-11-17): umbrella `NumLean/Sparse.lean`, topic files
   `NumLean/Sparse/SparseVector.lean`, `CsrMatrix.lean`, … with `NumLean/Sparse/Internal/<Topic>/`. Modules
   `NumLean.Sparse.*`; the namespace stays `NumLean` (it already is). Shared infrastructure that the merge section
   places elsewhere (`IndexArray` and `IndexInteger` in `Storage/`, `CompressedPattern` in `Tensor/Compressed.lean`)
   moves there in Phase 2, not in Phase 1.
3. **No git history** (2026-11-17): a plain copy. The NumLeanSparse repository stays as the archive of its history.
4. **Merge rule: split** (2026-11-16): the sparse code keeps its kernels as definitions (no `implemented_by`, no
   `lcProof`; 2 trusted sites, checked by its `scripts/check_trusted.py`); NumLean keeps C5d rule 3 for FFI and
   `extern`. Migrating NumLean's own `implemented_by` pairs is a separate, later plan.
5. **Not in this plan:** the `IndexArray`/`LookupMap` "one index storage" unification (a later plan, after this
   one), the signed index class `IndexIntOps` and re-basing `IndexInteger` on it (`int_index_findings.md` R1, R7),
   any flip of `R^[n]` to `Idx 0 n`, the device side (NumLeanOpenCL).
6. **The `select` benchmark is over budget and stays so** (Tomáš, 2026-11-17 15:18, "ok go with (a)"): all six
   `select` kernels run at 1.6 to 1.95 times their C baseline (budget 1.5), as in NumLeanSparse's own gated record.
   This plan does not make them faster and does not change their budget; a faster `select` is a later plan.
   (The plan's own rule, not part of the decision: Rule 6 guards against a regression.)
7. **One guarded edit of an IR test** (Tomáš, 2026-11-17 13:49, "sure go with (a)"): `isFormula` in
   `checkDispatchShape` of `Tests/Sparse/DispatchCheck.lean` became `!isClosed c && (…)`; no `run_meta` assertion
   changed (Phase 1 record, section 4).
8. **Phase 2 scope** (Tomáš, 2026-11-17 20:22, "Yes I agree with 1(b) and all (2)"):
   - (1)(b): `Tensor.Ragged` stays as it is (`offsets : Buffer UInt64`). Deferred to the index-storage unification of
     decision 5 are the entry "`Ragged.offsets` and `Tensor.OffsetsValid` are fixed to `Buffer UInt64`" and the
     entries written against a `Ragged` over `IndexArray`: searchSegment as a `Ragged` search, `scatterAddScaled`,
     `scatterAddBlockMatVec`, `scatterAddScaledRows`, `Runs`/`segmentFold`, `CompressedLayout.segment` as
     `Ragged.segment`, `segmentIds`/`affinePositions`, `selectSegments`, `segmentFoldIdx`/`segmentGatherDot`,
     `segmentGatherBlockMatVec` and `segmentGatherRowsDot`. Their kernels move unchanged, under their current
     names, with `CompressedPattern`/`CompressedLayout` and the folds to `Tensor/Compressed.lean` (with an
     `Internal/` directory).
   - (2): additions only.
     - `Tensor.gatherAt` and `IndexArray.gather` are plain definitions in `Tensor/Gather.lean`. There is no
       `TensorType.copyGatherAt` and no `LookupMap` over `IndexArray`, and `Tensor.gather` keeps its universe.
     - `ArrayType.scatterBlocks` and `scatterAddBlocks` are plain definitions over `ArrayType.uset` with their
       laws. There is no class field and no `Buffer` or `TensorScatterAddOps` instance.
     - `SmallTensor.ureadFlat`/`uwriteFlat` are the safe `blockRead`/`blockWrites` in
       `SmallTensor/Internal/HasFlatRepr.lean`. Nothing is `unsafe`, and `readFlatImpl`/`writeFlatImpl` are unchanged.
     - `Tensor.transposeBlocks` is added and `Tensor.transpose` is unchanged.
     - `Buffer.usize` is a safe definition from `ByteArray.usize`, with no `implemented_by`.
     - `Buffer.size_lt_usize_size` is not added, because no proof of it exists from the available facts, short of assuming it as a new hypothesis; the size test of
       `withStorage` stays.
     - `bucketCounts` stays as it is.

9. **Cleanup before the merge** (Tomáš, 2026-11-18): the PR is not merged as it stands after Phase 3. A review of
   the PR (three read-only reviewers; the findings are the work lists of Phases 4 to 7) found repeated kernels and
   proofs, a public tier that only re-exports `Internal`, and references to plans in the code. Nothing downstream
   is bumped to the merged NumLean before this is done, so Phases 4 to 7 may change names, files and statements
   of the sparse code (Rule 9). Master `132b211` (machine-word offsets for tensor indexing, machine counter for
   `Nat` loops) was merged into the plan's branch by hand before Phase 4.
   Not in Phases 4 to 7 (they belong to the index-storage unification of decision 5): the five gather entry points
   (`Tensor.gather`, `Tensor.gatherAt`, `IndexArray.gather`, `LookupMap.comp`, `Bucketed.gather`), the two
   `OffsetsValid`, the three bounded-index predicates, the two segment APIs (`Ragged`, `CompressedPattern`),
   `countOffsets` next to `bucketCounts`/`bucketOffsets`, and any bridge between `IndexInteger` and `Idx32`/`Idx64`.
   Also not here: a general dependent-state fold in `Loop/` with a port of every hand-written `USize` recursion
   (Phase 5 removes the repeated ones only), a CSR/CSC structure with an orientation parameter (`CsrMatrix` and
   `CscMatrix` stay two structures), and faster `select` kernels (decision 6).

10. **Indexing of sparse matrices and vectors compiles to good native code** (Tomáš, 2026-11-18). Master `132b211`
   made dense tensor indexing compute its offset in machine words (`IndexType.toUSize`, `HasFlatRepr.uget`/`uset`,
   `fitsWord`; pinned by `Tests/IR/IdxIR.lean`, measured by `Benchmarks/FinIndexBench.lean`, design in
   `ai/notes/index_offset_findings.md`). The sparse element access gets the same treatment and the same evidence
   (Phase 5, item 8).

11. **Layout of master (2026-11-19)** (Tomáš): master `a22b96a` (layout by tiers, theorems in `<Type>.Lemmas`, Lean and Mathlib
   v4.36.0) is merged into the plan by hand (`2e034ee` the merge, `93447a7` and `04278ba` the port of the phase work onto its module and
   theorem names, 101 files); core holds `04278ba`. The names in the plan note and in the records of Phases 1 to 5 are the names before the
   port; Phase 7's downstream table (item 5) is written from the tree as it is then. What this plan had added to files that master deleted is
   now in `Tensor/Indirect.lean` (`gatherAt`, `IndexArray.gather`, `StableSortOf`, `countOffsets`), `Tensor/Operations.lean`
   (`transposeBlocks`), `Tensor/Lookup.lean` (`LookupMap.comp`), with the theorems in the `…Lemmas.lean` next to each, in `Tensor.Lemmas`,
   `SmallTensor.Lemmas`, `Buffer.Lemmas`. The layout rules are `NumLean/README.md` (section Layout) and `ai/skills/code-structure/SKILL.md`,
   with `NumLean/Tensor/` as the reference; read the skill before planning or reviewing Phases 6 and 7. Where the text of those phases
   disagrees with the skill, the skill wins (the consequences are written into Phases 6 and 7 below). Phase 5 restructures nothing.
   Types are written `R^[m, n]` and `R^⟦m, n⟧` in code and docstrings.

## Rules

1. **Phase 1 changes no name and no statement** of either side: only module paths, imports and the lakefile.
   Phases 2 and 3 change no statement of existing NumLean declarations (additions are fine, a moved declaration
   keeps its statement); a sparse declaration that is a duplicate of a NumLean one is deleted and its uses switch
   to the NumLean one. Every rename or deletion is listed in the phase record.
2. **Copy by script, not by retyping.** Files move with `cp`/`git mv` plus `sed` on module names, or
   `scripts/mv` (moves a module and fixes its imports) within this repository. The diff of Phase 1 must show the
   sparse sources unchanged except for `NumLeanSparse` → `NumLean.Sparse` in module names and imports.
3. **Reuse before define.** A gap entry whose declaration already exists in NumLean or Mathlib (under any name)
   is resolved by using that one, not by adding a second.
4. **Layout and imports** follow `AGENTS.md` and `scripts/lint-layout.sh`; topic files import the umbrella
   `NumLean` parts they need, not `NumLeanSparse`. Public files stay human level; proofs go under `Internal/`.
5. **Tests:** every compile-time test module is imported by `Tests.lean`; the run-time tests of the package
   (`NumLeanSparseTests/Main.lean`) run under `lake test`; the IR tests keep their assertions unchanged.
6. **Benchmarks:** the package's three benchmarks (`spmv`, `bsrmv`, `select`) keep their C baselines and budgets;
   a phase that touches a kernel reruns the affected benchmark in a gated run and appends to `perf/kernels/`.
   `spmv` and `bsrmv` must stay within budget (a ratio over its limit follows Rule 10). For `select` (decision 6) the plan's own guard is a regression
   check: the ratio of each kernel to its C baseline is compared with its ratio in section 5 of the Phase 1
   record, and a rise beyond run-to-run noise is a finding (noise is judged from the two records at hand: the package's 2-round
   run had 1.53 to 2.09 over the kernels, the 8-round run of Phase 1 has 1.62 to 1.95).
7. **Mathlib is never compiled** (no `lake clean`, `lake update`, no edits under `.lake`). The two new Mathlib
   imports of `SparseMatrixMathlib` (`Mathlib.LinearAlgebra.Matrix.Symmetric`, `Mathlib.LinearAlgebra.Matrix.PosDef`)
   are in the cache.
8. **Trusted code:** the sparse code adds no `implemented_by`, `extern`, `unsafe`, `unsafeCast` or `lcProof`
   beyond the 2 allowed sites; since Phase 4 `python3 -I scripts/check_trusted.py` checks it over all of `NumLean/`
   against `scripts/trusted_allowlist.txt` (one line `<path> <kind> <count>`; run by `scripts/lint-layout.sh`, report
   part 6, not by `lake test`). A new trusted site means a new allow-list line, reviewed.

9. **Phases 4 to 7** (decision 9) replace Rule 1 for the sparse code: names, files and statements of declarations
   that this plan added may change; statements of declarations that master had before this plan do not. Every
   rename, move and deletion is listed in the phase record, and Phase 7 rewrites the downstream record of Phase 3
   from those lists. No transitional code: no deprecated aliases, no old name kept next to the new one.
   A phase that changes a kernel or what a kernel is specialised over keeps the IR tests' properties (a test may
   change the names it probes, not what it asserts) and reruns the affected benchmarks under Rule 6.
   Code and docstrings say what the code is, not how it came to be: no reference to a plan, phase, decision, gap
   entry, the former package, or `ai/notes/`. The `git grep` of the Phase 4 exit criterion (also for `rule N` and
   `section N`) over `NumLean/`, `Tests/`, `Benchmarks/` and `scripts/` stays empty in every later phase. Run-time tests
   are registered in `Tests.lean` (`Tests/Sparse/Main.lean` is gone), test namespaces are `NumLean.Tests.<FileStem>`,
   IR tests live in `Tests/IR/`, and the benchmarks run through `scripts/bench_sparse.sh <spmv|bsrmv|select|access>`.

10. **Benchmark budgets: no decision stop** (owner, 2026-11-20; binds Phases 6 and 7 and every budget file: `spmv`, `bsrmv`, `select`,
    `access`, any other). When a gated ratio is over its limit: (1) rerun that benchmark once; (2) if it is still over, compare with the
    head of the previous phase (same day, same harness) and compare the IR of the kernel; (3) if the previous head measures the same
    within run-to-run noise, or the IR is identical, the phase did not cause it: set the limit to the measured ratio rounded up to one
    decimal, mark the kernel in the budget file as a regression check with the measured range and the date, add one line per
    re-baselined kernel to a list "Budgets re-baselined" in the phase record, and continue; (4) if the phase did cause it (the IR changed
    and the previous head is faster beyond noise), it is a finding of the step that changed the IR: fix it there or revert that change,
    as an ordinary fix step. A regression check means a rise beyond run-to-run noise is a finding. No kernel-optimisation step is
    scheduled in this plan for a kernel the phase did not change; the phase record names such kernels as later work. Limits already
    decided stay (Phase 6: `access` `csr_get_random` i32 1.9, i64 1.7, `csr_elem_matvec` 3.3; `bsrmv` `bsr3_matvec_laplace5` 1.6;
    `spvec_get_random` and `csr_matvec` 1.5); do not measure `access` again to re-open them, and reuse the gated runs already made at
    the current head where their records exist. Other workflows run on this machine, so ratios near a limit are noisy; that is known
    and is no reason to stop. A decision stop remains right only for a change of a public statement, a public signature, trusted code
    or the scope of the plan.

## Phase 1: Plain copy [done]

Copy the package into this repository so that it builds as part of NumLean, with every test and benchmark of the
package passing as it does in NumLeanSparse.

- Sources: `NumLeanSparse/**` → `NumLean/Sparse/**`, `NumLeanSparse.lean` → `NumLean/Sparse.lean`; module names
  `NumLeanSparse.X` → `NumLean.Sparse.X`. `NumLean.lean` (and `NumLeanAll.lean`) import `NumLean.Sparse`.
- Tests: `NumLeanSparseTests/*.lean` → `Tests/Sparse/*.lean`, imported by `Tests.lean`; the run-time runners of
  `NumLeanSparseTests/Main.lean` registered with the `tests` driver so that `lake test` runs them.
- Benchmarks: `NumLeanSparseBench/Main.lean` → `Benchmarks/SparseBenchmark.lean` with a `lean_exe
  sparseBenchmark` (the link arguments as for the other benchmark executables), `NumLeanSparseBench/c/` →
  `Benchmarks/CBaseline/sparse/`, `scripts/bench_{spmv,bsrmv,select}.sh` → `scripts/` with paths fixed,
  `perf/kernels/{spmv,bsrmv,select}.jsonl` → `perf/kernels/` (rename on a clash and say so).
- `scripts/check_trusted.py` → `scripts/check_trusted_sparse.py`, scanning `NumLean/Sparse/`.
- `NUMLEAN_GAPS.md` → `ai/notes/sparse_merge_gaps.md` (the work list of Phase 2), with a first line saying where
  it came from.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings; `lake test` passes, including every
run-time test of the package; the IR tests of `Tests/Sparse/` pass unchanged; `sparseBenchmark` runs the three
benchmarks within their budgets (one gated run each, appended to `perf/kernels/`); `check_trusted_sparse.py`
passes; `git grep NumLeanSparse` finds only prose that names the old repository. The record lists the module
mapping `NumLeanSparse.X` → `NumLean.Sparse.X` in full (SciLeanFEM uses it at its bump).

### Phase 1 record

Done. The package is copied (plain copy, no history) and builds as part of NumLean; where the text of the phase differs from this record, this record wins. Source: NumLeanSparse at `64d8dbb`.

#### 1. Module mapping (generated from the file lists)

The library: 117 modules, one for every `*.lean` file of `NumLean/Sparse/` (116 files) plus `NumLean/Sparse.lean` (the root). Compare with `find NumLean/Sparse -name '*.lean'`. SciLeanFEM uses this list at its bump.

- `NumLeanSparse` → `NumLean.Sparse`
- `NumLeanSparse.BlockMatrixProduct` → `NumLean.Sparse.BlockMatrixProduct`
- `NumLeanSparse.CooTensor` → `NumLean.Sparse.CooTensor`
- `NumLeanSparse.CooTensorLemmas` → `NumLean.Sparse.CooTensorLemmas`
- `NumLeanSparse.CscMatrix` → `NumLean.Sparse.CscMatrix`
- `NumLeanSparse.CscMatrixLemmas` → `NumLean.Sparse.CscMatrixLemmas`
- `NumLeanSparse.CsrCscConversion` → `NumLean.Sparse.CsrCscConversion`
- `NumLeanSparse.CsrMatrix` → `NumLean.Sparse.CsrMatrix`
- `NumLeanSparse.CsrMatrixLemmas` → `NumLean.Sparse.CsrMatrixLemmas`
- `NumLeanSparse.Gather` → `NumLean.Sparse.Gather`
- `NumLeanSparse.IndexArray` → `NumLean.Sparse.IndexArray`
- `NumLeanSparse.IndexArrayLemmas` → `NumLean.Sparse.IndexArrayLemmas`
- `NumLeanSparse.Internal.BlockMatrixProduct.Expand` → `NumLean.Sparse.Internal.BlockMatrixProduct.Expand`
- `NumLeanSparse.Internal.BlockMatrixProduct.ExpandSpec` → `NumLean.Sparse.Internal.BlockMatrixProduct.ExpandSpec`
- `NumLeanSparse.Internal.BlockMatrixProduct.Kernels` → `NumLean.Sparse.Internal.BlockMatrixProduct.Kernels`
- `NumLeanSparse.Internal.BlockMatrixProduct.KernelsSpec` → `NumLean.Sparse.Internal.BlockMatrixProduct.KernelsSpec`
- `NumLeanSparse.Internal.BlockMatrixProduct.Layout` → `NumLean.Sparse.Internal.BlockMatrixProduct.Layout`
- `NumLeanSparse.Internal.BlockMatrixProduct.RowDispatch` → `NumLean.Sparse.Internal.BlockMatrixProduct.RowDispatch`
- `NumLeanSparse.Internal.BlockMatrixProduct.ScatterDispatch` → `NumLean.Sparse.Internal.BlockMatrixProduct.ScatterDispatch`
- `NumLeanSparse.Internal.BlockMatrixProduct.ScatterKernels` → `NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernels`
- `NumLeanSparse.Internal.BlockMatrixProduct.ScatterKernelsSpec` → `NumLean.Sparse.Internal.BlockMatrixProduct.ScatterKernelsSpec`
- `NumLeanSparse.Internal.BlockMatrixProduct.Spec` → `NumLean.Sparse.Internal.BlockMatrixProduct.Spec`
- `NumLeanSparse.Internal.BlockMatrixProduct.StepSpec` → `NumLean.Sparse.Internal.BlockMatrixProduct.StepSpec`
- `NumLeanSparse.Internal.Compressed.Algebra` → `NumLean.Sparse.Internal.Compressed.Algebra`
- `NumLeanSparse.Internal.Compressed.CompressByInner` → `NumLean.Sparse.Internal.Compressed.CompressByInner`
- `NumLeanSparse.Internal.Compressed.CompressByInnerFormula` → `NumLean.Sparse.Internal.Compressed.CompressByInnerFormula`
- `NumLeanSparse.Internal.Compressed.CompressByInnerSpec` → `NumLean.Sparse.Internal.Compressed.CompressByInnerSpec`
- `NumLeanSparse.Internal.Compressed.ConversionKernels` → `NumLean.Sparse.Internal.Compressed.ConversionKernels`
- `NumLeanSparse.Internal.Compressed.CountPointers` → `NumLean.Sparse.Internal.Compressed.CountPointers`
- `NumLeanSparse.Internal.Compressed.CountPointersSpec` → `NumLean.Sparse.Internal.Compressed.CountPointersSpec`
- `NumLeanSparse.Internal.Compressed.Fold` → `NumLean.Sparse.Internal.Compressed.Fold`
- `NumLeanSparse.Internal.Compressed.GatherIndices` → `NumLean.Sparse.Internal.Compressed.GatherIndices`
- `NumLeanSparse.Internal.Compressed.Kernels` → `NumLean.Sparse.Internal.Compressed.Kernels`
- `NumLeanSparse.Internal.Compressed.Linear` → `NumLean.Sparse.Internal.Compressed.Linear`
- `NumLeanSparse.Internal.Compressed.Pattern` → `NumLean.Sparse.Internal.Compressed.Pattern`
- `NumLeanSparse.Internal.Compressed.PatternLemmas` → `NumLean.Sparse.Internal.Compressed.PatternLemmas`
- `NumLeanSparse.Internal.Compressed.Pointers` → `NumLean.Sparse.Internal.Compressed.Pointers`
- `NumLeanSparse.Internal.Compressed.Positions` → `NumLean.Sparse.Internal.Compressed.Positions`
- `NumLeanSparse.Internal.Compressed.PositionsSpec` → `NumLean.Sparse.Internal.Compressed.PositionsSpec`
- `NumLeanSparse.Internal.Compressed.Raw` → `NumLean.Sparse.Internal.Compressed.Raw`
- `NumLeanSparse.Internal.Compressed.Reindex` → `NumLean.Sparse.Internal.Compressed.Reindex`
- `NumLeanSparse.Internal.Compressed.SearchSegment` → `NumLean.Sparse.Internal.Compressed.SearchSegment`
- `NumLeanSparse.Internal.Compressed.Segment` → `NumLean.Sparse.Internal.Compressed.Segment`
- `NumLeanSparse.Internal.Compressed.SegmentLoop` → `NumLean.Sparse.Internal.Compressed.SegmentLoop`
- `NumLeanSparse.Internal.CooTensor.Compress` → `NumLean.Sparse.Internal.CooTensor.Compress`
- `NumLeanSparse.Internal.CooTensor.CompressDispatch` → `NumLean.Sparse.Internal.CooTensor.CompressDispatch`
- `NumLeanSparse.Internal.CooTensor.CompressKernel` → `NumLean.Sparse.Internal.CooTensor.CompressKernel`
- `NumLeanSparse.Internal.CooTensor.Kernels` → `NumLean.Sparse.Internal.CooTensor.Kernels`
- `NumLeanSparse.Internal.CooTensor.RunsSpec` → `NumLean.Sparse.Internal.CooTensor.RunsSpec`
- `NumLeanSparse.Internal.CooTensor.Sort` → `NumLean.Sparse.Internal.CooTensor.Sort`
- `NumLeanSparse.Internal.CooTensor.SortSpec` → `NumLean.Sparse.Internal.CooTensor.SortSpec`
- `NumLeanSparse.Internal.CooTensor.ToDense` → `NumLean.Sparse.Internal.CooTensor.ToDense`
- `NumLeanSparse.Internal.CooTensor.ToDenseSpec` → `NumLean.Sparse.Internal.CooTensor.ToDenseSpec`
- `NumLeanSparse.Internal.CscMatrix.Coo` → `NumLean.Sparse.Internal.CscMatrix.Coo`
- `NumLeanSparse.Internal.CscMatrix.ToDense` → `NumLean.Sparse.Internal.CscMatrix.ToDense`
- `NumLeanSparse.Internal.CsrMatrix.Construct` → `NumLean.Sparse.Internal.CsrMatrix.Construct`
- `NumLeanSparse.Internal.CsrMatrix.ToDense` → `NumLean.Sparse.Internal.CsrMatrix.ToDense`
- `NumLeanSparse.Internal.Gather.GatherAt` → `NumLean.Sparse.Internal.Gather.GatherAt`
- `NumLeanSparse.Internal.Gather.Kernels` → `NumLean.Sparse.Internal.Gather.Kernels`
- `NumLeanSparse.Internal.Gather.Spec` → `NumLean.Sparse.Internal.Gather.Spec`
- `NumLeanSparse.Internal.IndexArray.Dispatch` → `NumLean.Sparse.Internal.IndexArray.Dispatch`
- `NumLeanSparse.Internal.IndexArray.IndexInteger` → `NumLean.Sparse.Internal.IndexArray.IndexInteger`
- `NumLeanSparse.Internal.IndexArray.IndexIntegerLemmas` → `NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas`
- `NumLeanSparse.Internal.IndexArray.Kernels` → `NumLean.Sparse.Internal.IndexArray.Kernels`
- `NumLeanSparse.Internal.IndexArray.Predicates` → `NumLean.Sparse.Internal.IndexArray.Predicates`
- `NumLeanSparse.Internal.IndexArray.Raw` → `NumLean.Sparse.Internal.IndexArray.Raw`
- `NumLeanSparse.Internal.IndexArray.Search` → `NumLean.Sparse.Internal.IndexArray.Search`
- `NumLeanSparse.Internal.IndexArray.Storage` → `NumLean.Sparse.Internal.IndexArray.Storage`
- `NumLeanSparse.Internal.IndexArray.USize` → `NumLean.Sparse.Internal.IndexArray.USize`
- `NumLeanSparse.Internal.SparseMatrixDiagonal.Dispatch` → `NumLean.Sparse.Internal.SparseMatrixDiagonal.Dispatch`
- `NumLeanSparse.Internal.SparseMatrixDiagonal.Kernel` → `NumLean.Sparse.Internal.SparseMatrixDiagonal.Kernel`
- `NumLeanSparse.Internal.SparseMatrixDiagonal.KernelSpec` → `NumLean.Sparse.Internal.SparseMatrixDiagonal.KernelSpec`
- `NumLeanSparse.Internal.SparseMatrixMathlib.TensorEquiv` → `NumLean.Sparse.Internal.SparseMatrixMathlib.TensorEquiv`
- `NumLeanSparse.Internal.SparseMatrixProduct.Kernels` → `NumLean.Sparse.Internal.SparseMatrixProduct.Kernels`
- `NumLeanSparse.Internal.SparseMatrixProduct.KernelsSpec` → `NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixProduct.MatrixDispatch` → `NumLean.Sparse.Internal.SparseMatrixProduct.MatrixDispatch`
- `NumLeanSparse.Internal.SparseMatrixProduct.MatrixKernels` → `NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernels`
- `NumLeanSparse.Internal.SparseMatrixProduct.MatrixKernelsSpec` → `NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixProduct.RowDispatch` → `NumLean.Sparse.Internal.SparseMatrixProduct.RowDispatch`
- `NumLeanSparse.Internal.SparseMatrixProduct.ScatterDispatch` → `NumLean.Sparse.Internal.SparseMatrixProduct.ScatterDispatch`
- `NumLeanSparse.Internal.SparseMatrixProduct.ScatterKernels` → `NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernels`
- `NumLeanSparse.Internal.SparseMatrixProduct.ScatterKernelsSpec` → `NumLean.Sparse.Internal.SparseMatrixProduct.ScatterKernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixProduct.Spec` → `NumLean.Sparse.Internal.SparseMatrixProduct.Spec`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Assembly` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.Assembly`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Dispatch` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.Dispatch`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Formula` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.Formula`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Kernel` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.Kernel`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.KernelSpec` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.KernelSpec`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Rank` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.Rank`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Segments` → `NumLean.Sparse.Internal.SparseMatrixSubmatrix.Segments`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.Dispatch` → `NumLean.Sparse.Internal.SparseMatrixSymmetry.Dispatch`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.Kernels` → `NumLean.Sparse.Internal.SparseMatrixSymmetry.Kernels`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.KernelsSpec` → `NumLean.Sparse.Internal.SparseMatrixSymmetry.KernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.Spec` → `NumLean.Sparse.Internal.SparseMatrixSymmetry.Spec`
- `NumLeanSparse.Internal.SparseVector.Add` → `NumLean.Sparse.Internal.SparseVector.Add`
- `NumLeanSparse.Internal.SparseVector.Algebra` → `NumLean.Sparse.Internal.SparseVector.Algebra`
- `NumLeanSparse.Internal.SparseVector.AxpySpec` → `NumLean.Sparse.Internal.SparseVector.AxpySpec`
- `NumLeanSparse.Internal.SparseVector.Dot` → `NumLean.Sparse.Internal.SparseVector.Dot`
- `NumLeanSparse.Internal.SparseVector.Kernels` → `NumLean.Sparse.Internal.SparseVector.Kernels`
- `NumLeanSparse.Internal.SparseVector.Merge` → `NumLean.Sparse.Internal.SparseVector.Merge`
- `NumLeanSparse.Internal.SparseVector.MergeDispatch` → `NumLean.Sparse.Internal.SparseVector.MergeDispatch`
- `NumLeanSparse.Internal.SparseVector.MergeSpec` → `NumLean.Sparse.Internal.SparseVector.MergeSpec`
- `NumLeanSparse.Internal.SparseVector.OfDense` → `NumLean.Sparse.Internal.SparseVector.OfDense`
- `NumLeanSparse.Internal.SparseVector.OfDenseSpec` → `NumLean.Sparse.Internal.SparseVector.OfDenseSpec`
- `NumLeanSparse.Internal.SparseVector.ScatterSpec` → `NumLean.Sparse.Internal.SparseVector.ScatterSpec`
- `NumLeanSparse.Internal.SparseVector.ToDense` → `NumLean.Sparse.Internal.SparseVector.ToDense`
- `NumLeanSparse.Internal.SparseVector.Union` → `NumLean.Sparse.Internal.SparseVector.Union`
- `NumLeanSparse.SparseMatrixDiagonal` → `NumLean.Sparse.SparseMatrixDiagonal`
- `NumLeanSparse.SparseMatrixMathlib` → `NumLean.Sparse.SparseMatrixMathlib`
- `NumLeanSparse.SparseMatrixMathlibLemmas` → `NumLean.Sparse.SparseMatrixMathlibLemmas`
- `NumLeanSparse.SparseMatrixProduct` → `NumLean.Sparse.SparseMatrixProduct`
- `NumLeanSparse.SparseMatrixSubmatrix` → `NumLean.Sparse.SparseMatrixSubmatrix`
- `NumLeanSparse.SparseMatrixSymmetry` → `NumLean.Sparse.SparseMatrixSymmetry`
- `NumLeanSparse.SparseMatrixSymmetryLemmas` → `NumLean.Sparse.SparseMatrixSymmetryLemmas`
- `NumLeanSparse.SparseVector` → `NumLean.Sparse.SparseVector`
- `NumLeanSparse.SparseVectorLemmas` → `NumLean.Sparse.SparseVectorLemmas`
- `NumLeanSparse.SparseVectorPattern` → `NumLean.Sparse.SparseVectorPattern`

The tests: 51 modules, one for every file of `Tests/Sparse/` (22 compile-time and IR modules, 29 run-time ones), all imported by `Tests.lean`.

- `NumLeanSparseTests.BlockLayout` → `Tests.Sparse.BlockLayout`
- `NumLeanSparseTests.BlockLayoutRun` → `Tests.Sparse.BlockLayoutRun`
- `NumLeanSparseTests.BlockMatrixProduct` → `Tests.Sparse.BlockMatrixProduct`
- `NumLeanSparseTests.BlockMatrixProductIR` → `Tests.Sparse.BlockMatrixProductIR`
- `NumLeanSparseTests.BlockMatrixProductKernelsRun` → `Tests.Sparse.BlockMatrixProductKernelsRun`
- `NumLeanSparseTests.BlockMatrixProductRun` → `Tests.Sparse.BlockMatrixProductRun`
- `NumLeanSparseTests.CompressedConversionRun` → `Tests.Sparse.CompressedConversionRun`
- `NumLeanSparseTests.CompressedIR` → `Tests.Sparse.CompressedIR`
- `NumLeanSparseTests.CompressedKernelsRun` → `Tests.Sparse.CompressedKernelsRun`
- `NumLeanSparseTests.CompressedOpsRun` → `Tests.Sparse.CompressedOpsRun`
- `NumLeanSparseTests.CompressedPatternRun` → `Tests.Sparse.CompressedPatternRun`
- `NumLeanSparseTests.CompressedRawRun` → `Tests.Sparse.CompressedRawRun`
- `NumLeanSparseTests.CooTensor` → `Tests.Sparse.CooTensor`
- `NumLeanSparseTests.CooTensorCompressRun` → `Tests.Sparse.CooTensorCompressRun`
- `NumLeanSparseTests.CooTensorIR` → `Tests.Sparse.CooTensorIR`
- `NumLeanSparseTests.CooTensorRun` → `Tests.Sparse.CooTensorRun`
- `NumLeanSparseTests.CooTensorSortRun` → `Tests.Sparse.CooTensorSortRun`
- `NumLeanSparseTests.CscMatrix` → `Tests.Sparse.CscMatrix`
- `NumLeanSparseTests.CscMatrixRun` → `Tests.Sparse.CscMatrixRun`
- `NumLeanSparseTests.CsrMatrix` → `Tests.Sparse.CsrMatrix`
- `NumLeanSparseTests.CsrMatrixRun` → `Tests.Sparse.CsrMatrixRun`
- `NumLeanSparseTests.DispatchCheck` → `Tests.Sparse.DispatchCheck`
- `NumLeanSparseTests.GatherIR` → `Tests.Sparse.GatherIR`
- `NumLeanSparseTests.GatherRun` → `Tests.Sparse.GatherRun`
- `NumLeanSparseTests.IndexArray` → `Tests.Sparse.IndexArray`
- `NumLeanSparseTests.IndexArrayIR` → `Tests.Sparse.IndexArrayIR`
- `NumLeanSparseTests.IndexArrayKernelsRun` → `Tests.Sparse.IndexArrayKernelsRun`
- `NumLeanSparseTests.IndexArrayPredicatesRun` → `Tests.Sparse.IndexArrayPredicatesRun`
- `NumLeanSparseTests.IndexArrayRun` → `Tests.Sparse.IndexArrayRun`
- `NumLeanSparseTests.IndexArraySearchRun` → `Tests.Sparse.IndexArraySearchRun`
- `NumLeanSparseTests.IndexIntegerRun` → `Tests.Sparse.IndexIntegerRun`
- `NumLeanSparseTests.Main` → `Tests.Sparse.Main`
- `NumLeanSparseTests.SegmentLoop` → `Tests.Sparse.SegmentLoop`
- `NumLeanSparseTests.SparseMatrixDiagonalIR` → `Tests.Sparse.SparseMatrixDiagonalIR`
- `NumLeanSparseTests.SparseMatrixDiagonalRun` → `Tests.Sparse.SparseMatrixDiagonalRun`
- `NumLeanSparseTests.SparseMatrixMathlib` → `Tests.Sparse.SparseMatrixMathlib`
- `NumLeanSparseTests.SparseMatrixProduct` → `Tests.Sparse.SparseMatrixProduct`
- `NumLeanSparseTests.SparseMatrixProductIR` → `Tests.Sparse.SparseMatrixProductIR`
- `NumLeanSparseTests.SparseMatrixProductKernelsRun` → `Tests.Sparse.SparseMatrixProductKernelsRun`
- `NumLeanSparseTests.SparseMatrixProductRun` → `Tests.Sparse.SparseMatrixProductRun`
- `NumLeanSparseTests.SparseMatrixSubmatrix` → `Tests.Sparse.SparseMatrixSubmatrix`
- `NumLeanSparseTests.SparseMatrixSubmatrixIR` → `Tests.Sparse.SparseMatrixSubmatrixIR`
- `NumLeanSparseTests.SparseMatrixSubmatrixRun` → `Tests.Sparse.SparseMatrixSubmatrixRun`
- `NumLeanSparseTests.SparseMatrixSymmetryIR` → `Tests.Sparse.SparseMatrixSymmetryIR`
- `NumLeanSparseTests.SparseMatrixSymmetryRun` → `Tests.Sparse.SparseMatrixSymmetryRun`
- `NumLeanSparseTests.SparseVector` → `Tests.Sparse.SparseVector`
- `NumLeanSparseTests.SparseVectorAddRun` → `Tests.Sparse.SparseVectorAddRun`
- `NumLeanSparseTests.SparseVectorIR` → `Tests.Sparse.SparseVectorIR`
- `NumLeanSparseTests.SparseVectorOpsRun` → `Tests.Sparse.SparseVectorOpsRun`
- `NumLeanSparseTests.SparseVectorRun` → `Tests.Sparse.SparseVectorRun`
- `NumLeanSparseTests.UnsafeStorage` → `Tests.Sparse.UnsafeStorage`

Everything else:

- `NumLeanSparseTests` (the library root, which imported the 22 compile-time modules) → `Tests.lean`.
- `NumLeanSparseTests.Main` → `Tests.Sparse.Main`; its `def main : IO Unit` became `NumLean.Tests.Sparse.run`, called by `main` of `Tests.lean` (see 4).
- `NumLeanSparseBench.Main` → `Benchmarks.SparseBenchmark`.
- The executables: `numleansparsebench` → `sparseBenchmark` (`lean_exe` in `lakefile.lean`, run as `.lake/build/bin/sparseBenchmark`); `numleansparsetests` → `lake test`.
- The namespaces `NumLeanSparseBench.*` → `Benchmarks.SparseBenchmark.*` (`SparseMatrixProduct`, `BlockMatrixProduct`, `SparseMatrixSelect`).

#### 2. File mapping

- `scripts/check_trusted.py` → `scripts/check_trusted_sparse.py` (scans `NumLean/Sparse.lean` and `NumLean/Sparse/`; `--all` adds `Tests/Sparse/` and `Benchmarks/SparseBenchmark.lean`).
- `scripts/bench_{spmv,bsrmv,select}.sh` → `scripts/bench_{spmv,bsrmv,select}.sh` (same names; they build `sparseBenchmark` and call `scripts/c_baseline.sh`).
- `NumLeanSparseBench/c/{spmv,bsrmv,select}.{c,budget}` → `Benchmarks/CBaseline/sparse/` (only comments and paths changed).
- `perf/kernels/{spmv,bsrmv,select}.jsonl` → `perf/kernels/` (no clash, no rename).
- `NUMLEAN_GAPS.md` → `ai/notes/sparse_merge_gaps.md`, with a first line naming its origin; the paths inside it are rewritten to the NumLean ones.

#### 3. The ordered substitution list

Applied in this order to every copied file (a later one must not run before an earlier one, since the later ones are prefixes of the earlier ones):

1. `NumLeanSparseTests/` → `Tests/Sparse/`
2. `NumLeanSparseTests` → `Tests.Sparse`
3. `NumLeanSparseBench/Main.lean` → `Benchmarks/SparseBenchmark.lean`
4. `NumLeanSparseBench/c/` → `Benchmarks/CBaseline/sparse/`
5. `NumLeanSparseBench` → `Benchmarks.SparseBenchmark`
6. `numleansparsebench` → `sparseBenchmark`
7. `NumLeanSparse/` → `NumLean/Sparse/`
8. `NumLeanSparse` → `NumLean.Sparse`

s13: new `NumLean/Sparse/Compressed.lean` and `NumLean/Sparse/CompressedLemmas.lean` (listed in `NumLean/Sparse.lean` by `scripts/fix-imports.sh`, which also added `Sparse/Internal/SparseVector/Sorted` and `SparseVectorPatternLemmas`, missing since s7); `AGENTS.md` is regenerated. `Sparse/Internal/Compressed/{Linear,Segment,CompressByInner}.lean` hold only `Internal` declarations and no longer import tier 1; `Sparse/Compressed.lean` imports them. `CsrMatrix.lean`, `CsrCscConversion.lean`, `Internal/CsrMatrix/{Construct,ToDense}.lean`, `Internal/CscMatrix/ToDense.lean` and `Internal/SparseMatrixSubmatrix/{Assembly,Formula}.lean` import `Sparse.CompressedLemmas`.

#### 4. Details settled in the phase

- **Import cycle.** 31 library files had the line `public import NumLean`, which is a cycle now that `NumLean.lean` imports `NumLean.Sparse`. Each is replaced by the 14 topic umbrellas, in the order of `NumLean.lean`; the import closure is the same. `NumLean.lean` has one added line, `public import NumLean.Sparse` (between `SmallTensor` and `Storage`).
- **Test headers.** 40 test files were not modules (the 11 non-module IR files and the 29 run-time files); they got `module`, `public import` and `@[expose] public section`. `CompressedRawRun.lean` has plain `public section`. No file needed `import all`.
- **`main`.** `NumLeanSparseTests/Main.lean`'s `main` is `NumLean.Tests.Sparse.run` (it prints `sparse tests: all passed` instead of `numleansparsetests: all passed`); `Tests.lean` imports the 29 run-time modules in the old `Main.lean` order (`UnsafeStorage` first, `Main` last) and its `main` calls `NumLean.Tests.Sparse.run` just before `tests done!`.
- **One edit beyond the substitutions, by decision (a) of Tomáš (13:49).** `Tests/Sparse/DispatchCheck.lean`: `isFormula` in `checkDispatchShape` became `!isClosed c && (…)`, with a comment. Under the module name `Tests.Sparse.…` the compiler shares a closed constant between the probes of one file, and its name contains `mirrorFoldFormula._at_`, so `SparseMatrixSymmetryIR` counted it as a second call of the formula. Closed constants stay covered by the existing `isClosed` rule; no `run_meta` assertion changed. The other 10 IR files are identical to the substituted originals.
- **Lean options.** No sparse-specific Lean option or library was needed (`lakefile.lean` changed only by the `sparseBenchmark` executable, with the link arguments of the other benchmark executables).
- **Perf history.** The three `perf/kernels/` records are copied verbatim (`cmp` equal); the gated run of s6 is appended to each.
- **Running the benchmark.** `sparseBenchmark` links `libNumLeanNative.so` dynamically; the three scripts put `.lake/build/lib` on `LD_LIBRARY_PATH` in their `--lean` command (`env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/sparseBenchmark ...`), so no environment setup is needed. The s6 runs set the variable by hand, before this fix.

#### 5. Outputs

**The s6 gated runs** (8 rounds, CPU 11, load gate; commit `fe0191d`, clean tree; one line appended to each file). Ratio of Lean to C, budget 1.5:

- `spmv` (`ok=true`, load_max 3.13): `csr_matvec_laplace5_i32` 1.022, `csr_matvec_laplace5_i64` 1.049, `csr_vecmat_laplace5_i32` 1.133, `csr_vecmat_laplace5_i64` 1.135, `csr_matvec_random10_i32` 1.066, `csr_matvec_random10_i64` 1.017, `csr_vecmat_random10_i32` 1.012, `csr_vecmat_random10_i64` 1.029. NumLeanSparse had 0.85 to 1.14 at `e721d06`.
- `bsrmv` (`ok=true`, load_max 4.73, gate 6): `bsr3_matvec_laplace5_i32` 1.462, `bsr3_matvec_laplace5_i64` 1.347, `bsr3_vecmat_laplace5_i32` 1.202, `bsr3_vecmat_laplace5_i64` 1.407. Within budget; the i32 matvec and i64 vecmat are close to it. NumLeanSparse had 1.29 to 1.45 at `e721d06`.
- `select` (**`ok=false`**, load_max 1.94): `csr_diagonal_laplace5_i32` 1.950, `csr_diagonal_laplace5_i64` 1.616, `csr_submatrix_ff_laplace5_i32` 1.803, `csr_submatrix_ff_laplace5_i64` 1.820, `csr_submatrix_fc_laplace5_i32` 1.709, `csr_submatrix_fc_laplace5_i64` 1.631. All six are over the budget. NumLeanSparse's only gated record (`4ff31fe`, 2 rounds) had 1.53 to 2.09, so this is the carried-over finding, now confirmed with 8 rounds.
- **Decision taken (Tomáš, 15:18, "ok go with (a)"):** Phase 1 accepts the `select` finding as NumLeanSparse does; no kernel, budget or C source was changed. Making the select kernels faster belongs to a later plan. The harness exits 1 for an over-budget kernel and still appends the line.

**The exit-criterion checks on the final tree:**

- `lake build NumLeanAll Tests`: succeeds (4199 jobs), no warning (only `info:` lines from `Tests/Algebra/VectorSpaceDiamonds.lean`).
- `lake test`: exit 0; the output ends with `BlockLayoutTests: passed`, `BlockMatrixProductTests: passed`, `BlockMatrixProductKernelsTests: passed`, `sparse tests: all passed`, `tests done!`.
- `python3 -I scripts/check_trusted_sparse.py`: exit 0, output:

  ```
  NumLean/Sparse/Internal/IndexArray/Raw.lean:42 unsafeCast unsafeStorage
  NumLean/Sparse/Internal/IndexArray/Raw.lean:42 unsafe unsafeStorage

  NumLean/Sparse/Internal/IndexArray/Raw.lean: unsafe=1, unsafeCast=1
  ```

  (`--all` also exits 0.)
- `git grep -n NumLeanSparse`, by class (the tree outside the record):
  - **Prose that names the old repository in the other notes** (the package as a downstream user, or as one of the repositories listed): `ai/notes/cleanup_c5_dedup_plan.md` (4), `cleanup_c5_docs_plan.md` (2), `cleanup_c5_layout_plan.md` (19), `cleanup_c5_names_plan.md` (23), `int_index_plan.md` (8), `int_index_findings.md` (32).
  - **Prose in the merge plan and the gap list:** `ai/notes/sparse_merge_plan.md` (the plan text, and this record's mapping lines); `ai/notes/sparse_merge_gaps.md` (6: the origin line, its title, "wants from NumLean", and three sentences about what the package has).
  - **The copied perf history** (the `c_cmd` field of the old runs names `NumLeanSparseBench/c/<bench>.c`, the path at the time of the run; history is kept verbatim): `perf/kernels/spmv.jsonl` (2), `bsrmv.jsonl` (2), `select.jsonl` (1). The three lines of s6 have no hit.
  - **No hit** in `NumLean/`, `Tests/`, `Tests.lean`, `Benchmarks/`, `scripts/`, `c/`, `lakefile.lean`, `NumLean.lean`, `NumLeanAll.lean`, `AGENTS.md`, `README.md`.

#### 6. Left to Phase 3

`AGENTS.md` and `scripts/lint-layout.sh` (the file map, regenerated); docstring wording that names `NUMLEAN_GAPS.md` or `scripts/check_trusted.py` (the sources still say so); and the package's plan notes (`sparse_first_pass_plan.md` and the like: archive them as in the Phase 3 text).

## Phase 2: The gap entries [done]

Work through `ai/notes/sparse_merge_gaps.md` and the target table of the merge section. The table is written at
the pin's C5d layout, which is the layout of master; recheck each target file exists, and where the int-index
plan added an equivalent (e.g. in `Index/`, `Loop/`, `Storage/`), use it.

1. Shared infrastructure moves out of `NumLean/Sparse/` with `scripts/mv`: `IndexArray` (+ lemmas, internal
   files) to `Storage/IndexArray.lean`, `IndexInteger` to `Storage/IndexInteger.lean`, `CompressedPattern`,
   `CompressedLayout` and the compressed folds to `Tensor/Compressed.lean` (the folds keep `@[specialize]`).
2. Each generic helper moves to its target file (`Loop/Internal/RcoNative.lean`, `Storage/BufferOps*.lean`,
   `Interface/ArrayType*.lean`, `Tensor/{Gather,Ragged,Bucket,Lookup,Basic,Transpose}.lean`,
   `Index/IndexTypeLemmas.lean`, `SmallTensor/…`, `Mathlib/Data/Fin/Foldl.lean`, `Mathlib/Data/UInt.lean`, …)
   under the name the entry gives; the upstream-bound lemmas (Lean core, Mathlib) go to the matching
   `NumLean/Mathlib/` file.
3. The local duplicates that "go away at the merge" are deleted and their uses switched (`IndexInteger.allRange`,
   `scatterLoop`, `copyBlock`, `gatherKernel`, `bucketCounts`, `countPointers`, `positionsKernel`,
   `blockSegmentLoop`, `getElem_reindex_of_fin'`, `getElem_reindex_to_fin'`, `unrolledSum_eq_foldl_of_le`, …).
4. A proposed signature that does not compile as written, or an entry that is wrong at master, is resolved in the
   spirit of the entry and recorded; an entry that cannot be resolved without changing an existing NumLean
   statement is a `decision`.

**Exit criterion:** every entry of `ai/notes/sparse_merge_gaps.md` is marked done (with the final name and file)
or carries a reason; a search over `NumLean/` finds no second definition of what an entry moved; the public
sparse API (the topic files of `NumLean/Sparse/`) has the same statements as after Phase 1; build, `lake test`,
IR tests, `check_trusted_sparse.py` pass; the benchmarks whose kernels moved are rerun in a gated run (`spmv`, `bsrmv` within budget; `select` by the regression check of Rule 6). The IR tests may change only the names that this phase renames or deletes, each listed in the phase record, and the property each assertion checks stays the same.

### Phase 2 record

Where the record differs from the phase text above, the record wins. Names are full names; a module is a path
without `.lean`, with `/` as `.`. Sections: 1 module moves, 2 renamed and deleted declarations, 3 IR-test changes, 4 details
settled in the phase, 5 outputs, 6 left for Phase 3.

#### 1. Module moves (generated from the file lists)

Generated from `git diff -M30% --name-status 13b3695 -- NumLean Tests Benchmarks scripts` (`13b3695` is the end of Phase 1); the
percentage is git's similarity. Files whose content was merged into one module are listed under the module that took them
(`Compressed/Fold.lean` and `Compressed/Segment.lean` into `Tensor/Compressed*.lean`, `Compressed/Kernels.lean` split, the
`Compressed/ConversionKernels.lean` and `GatherIndices.lean` kernels into `Tensor/Internal/IndexArrayGather.lean`). Phase 3 updates the
downstream mapping of Phase 1 section 1 from this list: a downstream import of an old module becomes the new one.

**Moved (old → new):**

- `NumLean.Sparse.IndexArray` → `NumLean.Storage.IndexArray` (095 %)
- `NumLean.Sparse.IndexArrayLemmas` → `NumLean.Storage.IndexArrayLemmas` (099 %)
- `NumLean.Sparse.Internal.IndexArray.IndexInteger` → `NumLean.Storage.IndexInteger` (088 %)
- `NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas` → `NumLean.Storage.IndexIntegerLemmas` (071 %)
- `NumLean.Sparse.Internal.IndexArray.Dispatch` → `NumLean.Storage.Internal.IndexArray.Dispatch` (096 %)
- `NumLean.Sparse.Internal.IndexArray.Kernels` → `NumLean.Storage.Internal.IndexArray.Kernels` (094 %)
- `NumLean.Sparse.Internal.IndexArray.Predicates` → `NumLean.Storage.Internal.IndexArray.Predicates` (096 %)
- `NumLean.Sparse.Internal.IndexArray.Raw` → `NumLean.Storage.Internal.IndexArray.Raw` (084 %)
- `NumLean.Sparse.Internal.IndexArray.Search` → `NumLean.Storage.Internal.IndexArray.Search` (097 %)
- `NumLean.Sparse.Internal.IndexArray.Storage` → `NumLean.Storage.Internal.IndexArray.Storage` (096 %)
- `NumLean.Sparse.Internal.Compressed.Pattern` → `NumLean.Tensor.Compressed` (069 %)
- `NumLean.Sparse.Internal.Compressed.Fold` → `NumLean.Tensor.CompressedLemmas` (057 %)
- `NumLean.Sparse.Internal.Compressed.Kernels` → `NumLean.Tensor.Internal.Compressed.Kernels` (038 %)
- `NumLean.Sparse.Internal.Compressed.Positions` → `NumLean.Tensor.Internal.Compressed.Positions` (097 %)
- `NumLean.Sparse.Internal.Compressed.PositionsSpec` → `NumLean.Tensor.Internal.Compressed.PositionsSpec` (073 %)
- `NumLean.Sparse.Internal.Compressed.SearchSegment` → `NumLean.Tensor.Internal.Compressed.SearchSegment` (095 %)
- `NumLean.Sparse.Internal.Compressed.SegmentLoop` → `NumLean.Tensor.Internal.Compressed.SegmentLoop` (064 %)
- `NumLean.Sparse.Internal.Compressed.CountPointersSpec` → `NumLean.Tensor.Internal.CountOffsetsSpec` (080 %)
- `NumLean.Sparse.Internal.Gather.GatherAt` → `NumLean.Tensor.Internal.GatherAt.GatherAt` (075 %)
- `NumLean.Sparse.Internal.Gather.Kernels` → `NumLean.Tensor.Internal.GatherAt.Kernels` (051 %)
- `NumLean.Sparse.Internal.Gather.Spec` → `NumLean.Tensor.Internal.GatherAt.Spec` (039 %)
- `NumLean.Sparse.Internal.CooTensor.Sort` → `NumLean.Tensor.Internal.RadixSort` (058 %)
- `NumLean.Sparse.Internal.CooTensor.SortSpec` → `NumLean.Tensor.Internal.RadixSortSpec` (067 %)

**Deleted (content moved into the modules named, or the declarations deleted; section 2 has the names):**

- `NumLean.Sparse.Gather`: `Tensor.gatherAt`, `Tensor.getElem_gatherAt` → `NumLean.Tensor.Gather`
- `NumLean.Sparse.Internal.BlockMatrixProduct.Layout`: → `NumLean.SmallTensor.Convert`
- `NumLean.Sparse.Internal.Compressed.ConversionKernels`: → `NumLean.Tensor.Internal.IndexArrayGather`
- `NumLean.Sparse.Internal.Compressed.CountPointers`: → `NumLean.Tensor.Internal.CountOffsets`, `CountOffsetsDispatch`
- `NumLean.Sparse.Internal.Compressed.GatherIndices`: → `NumLean.Tensor.Internal.IndexArrayGather`, `NumLean.Tensor.Gather`
- `NumLean.Sparse.Internal.Compressed.PatternLemmas`: → `NumLean.Tensor.CompressedLemmas` (git matched `Fold.lean` to it instead)
- `NumLean.Sparse.Internal.Compressed.Pointers`: → `NumLean.Tensor.Internal.CountOffsets`
- `NumLean.Sparse.Internal.Compressed.Reindex`: deleted, uses → `Tensor.getElem_reindex_of_fin`, `Tensor.getElem_reindex_to_fin`
- `NumLean.Sparse.Internal.IndexArray.USize`: → `NumLean.Mathlib.Data.UInt`
- `NumLean.Sparse.Internal.SparseMatrixMathlib.TensorEquiv`: → `NumLean.Tensor.Algebra.ProductsLemmas`

Also deleted, not in the list because git pairs them with a new file: `NumLean.Sparse.Internal.Compressed.Fold` (→ `NumLean.Tensor.CompressedLemmas`
and `NumLean.Tensor.Compressed`), `NumLean.Sparse.Internal.CooTensor.Sort` and `SortSpec` (→ `NumLean.Tensor.Internal.RadixSort`, `RadixSortSpec`).
`NumLean.Sparse.Internal.Compressed.Segment` stays, without the `segmentLength` trio.

**New modules (no old module):**

- `NumLean.Interface.ArrayTypeScatter`
- `NumLean.Interface.ArrayTypeScatterLemmas`
- `NumLean.Mathlib.Data.Fintype.BigOperators`
- `NumLean.Mathlib.Data.Fintype.Fin`
- `NumLean.Mathlib.Data.List.Filter`
- `NumLean.SmallTensor.Internal.HasFlatReprLemmas`
- `NumLean.Tensor.Internal.Compressed.Entry`
- `NumLean.Tensor.Internal.CountOffsets`
- `NumLean.Tensor.Internal.CountOffsetsDispatch`
- `NumLean.Tensor.Internal.IndexArrayGather`
- `NumLean.Tensor.Internal.LookupMapRead`
- `NumLean.Tensor.RadixSort`
- `Tests.Storage.BufferUSize`
- `Tests.Tensor.TransposeBlocks`

The Phase 2 files that are not in `NumLean/` but changed with it: `Tests/Sparse/*` (imports and names), `scripts/check_trusted_sparse.py`
(scans the moved and new files), `scripts/fix-imports.sh` output (`NumLean/Sparse.lean`, `Storage.lean`, `Tensor.lean`, `Interface.lean`, `SmallTensor.lean`,
`Mathlib.lean`) and `AGENTS.md`. The `NumLean/Mathlib/` files declare no `NumLean` name; no moved or new file imports a topic umbrella or a
`NumLean.Sparse.*` module, except `Tensor/Basic.lean` and `Tensor/Map.lean`, which already imported umbrellas before Phase 2.

#### 2. Renamed and deleted declarations

Old full name → new full name and file, or "deleted, uses → X". Grouped by gap entry (the entry's heading in `ai/notes/sparse_merge_gaps.md`
is in each title; its status line there has the final names too), then the declarations that no entry names (kernel renames, `entry`). Statements are unchanged
unless the bullet says so.

##### 2.1 Upstream-bound lemmas (`NumLean/Mathlib/`) and `Buffer.get_uset_eq_ite`  [gaps: `Fin.foldl` that adds / of a Bool test; smaller gaps `USize.lean`, `List.card_filter_getElem`, `KernelSpec.lean`]

- `NumLean.IndexArray.Internal.toNat_add_lt_of_lt`, `toNat_mul_of_lt`, `toNat_succ_of_lt`, `toNat_toUSize_of_lt`,
  `toNat_toUSize_mul_toUSize`, `toNat_affine_toUSize`, `toNat_mul_block`, `toNat_mul_toUSize_block`,
  `toNat_add_toUSize` → `USize.<same name>` in `NumLean/Mathlib/Data/UInt.lean` (statements unchanged).
- `NumLean.IndexArray.Internal.pow31_le_usizeSize` → `USize.pow31_le_size`, `NumLean/Mathlib/Data/UInt.lean`.
- `NumLean.IndexArray.Internal.toNat_add_of_lt`: deleted, uses → `USize.toNat_add_of_lt_size` (implicit arguments).
  `toNat_toUSize_of_lt` is kept: it is `USize.toNat_ofNat_of_lt'` stated for `Nat.toUSize`, which the call sites use.
- Module `NumLean.Sparse.Internal.IndexArray.USize`: deleted (content in `NumLean/Mathlib/Data/UInt.lean`).
- `Fin.foldl_add_eq_add_sum` (`_root_` lemma of `Sparse/Internal/Compressed/Fold.lean`) → `Fin.foldl_add_eq_add_sum`,
  `NumLean/Mathlib/Data/Fin/Foldl.lean`; `Fin.foldl_add_eq_sum` is now its case `a = 0` (statement unchanged).
- `NumLean.Fin.foldl_eq_true_iff` → `Fin.foldl_eq_true_iff`, `NumLean/Mathlib/Data/Fin/Foldl.lean`.
- `NumLean.CompressedPattern.Internal.foldl_ite_eq` → `Fin.foldl_ite_eq`, `NumLean/Mathlib/Data/Fin/Foldl.lean`.
- `NumLean.CompressedPattern.Internal.foldl_append_of_step` → `Fin.foldl_append_of_step`,
  `NumLean/Mathlib/Data/Fin/Foldl.lean`.
- `NumLean.CompressedPattern.Internal.toNat_foldl_ite_add_one` → `UInt64.toNat_foldl_ite_add_one`,
  `NumLean/Mathlib/Data/UInt.lean`.
- `NumLean.CompressedPattern.Internal.map_filter_congr` → `List.map_filter_congr`, `NumLean/Mathlib/Data/List/Filter.lean` (new).
- `NumLean.List.card_filter_getElem` → `List.card_filter_getElem`, `NumLean/Mathlib/Data/Fintype/Fin.lean` (new).
- `NumLean.CompressedPattern.Internal.sum_filter_castSucc_lt` → `Fin.sum_filter_castSucc_lt`,
  `NumLean/Mathlib/Data/Fintype/BigOperators.lean` (new).
- `NumLean.CompressedPattern.Internal.get_uset_eq_ite` (`Buffer UInt64`) → `NumLean.Buffer.get_uset_eq_ite`
  (every `Buffer K`), `NumLean/Storage/BufferOpsLemmas.lean`.

##### 2.2 Small `Tensor`, `Index` and `SmallTensor` lemmas and the primed reindex lemmas

- `Tensor.getElem_reindex_of_fin'` and `Tensor.getElem_reindex_to_fin'`: deleted, uses → `Tensor.getElem_reindex_of_fin` and
  `Tensor.getElem_reindex_to_fin` (`NumLean/Tensor/Reshape.lean`; same statements). Module
  `NumLean.Sparse.Internal.Compressed.Reindex`: deleted.
- `Tensor.toFin_pair`, `Tensor.val_toFin_pair` (`Internal/Compressed/Linear.lean`) → `IndexType.toFin_pair`,
  `IndexType.val_toFin_pair`, `NumLean/Index/Instances/IndexType.lean`.
- `NumLean.CompressedLayout.Internal.getElem_eq_get_data` → `Tensor.getElem_eq_get_data`, `NumLean/Tensor/Internal/Flat.lean`
  (not `Basic.lean`: the proof uses `Tensor.getElem_eq_getElem_flat`, which is in `Flat.lean`).
- `NumLean.Tensor.matrixEquiv_transpose` (`Internal/SparseMatrixMathlib/TensorEquiv.lean`) → `Tensor.matrixEquiv_transpose`,
  `NumLean/Tensor/Algebra/ProductsLemmas.lean`. Module `NumLean.Sparse.Internal.SparseMatrixMathlib.TensorEquiv`: deleted.
- `NumLean.SmallTensor.size_flat_blocks`, `blockIndex_lt`, `getElem_getElem_eq_getElem_flat` → same names,
  `NumLean/SmallTensor/Convert.lean`. Module `NumLean.Sparse.Internal.BlockMatrixProduct.Layout`: deleted.
- `NumLean.Internal.getElem_sum_stensor` → `SmallTensor.getElem_sum`, `NumLean/SmallTensor/Equiv.lean`.
- `NumLean.Internal.matVecMul_zero_left`, `NumLean.Internal.transpose_matVecMul_zero_left` →
  `SmallTensor.matVecMul_zero_left`, `SmallTensor.transpose_matVecMul_zero_left`, `NumLean/SmallTensor/LinAlgLemmas.lean`
  (not `Equiv.lean`: the proofs use `SmallTensor.matrixEquiv_mulVec`, in `LinAlgLemmas.lean`, which imports `Equiv.lean`).

##### 2.3 Early-exit and `USize` loops in `Loop/`; `IndexInteger.allRange`

- `NumLean.IndexInteger.rcoNativeEntriesFrom_usize_map_toNat` → `NumLean.rcoNativeEntriesFrom_usize_map_toNat`,
  `NumLean/Loop/Internal/RcoNative.lean`.
- `NumLean.CompressedPattern.Internal.rangeLoop_eq_foldl` (with `toUSize_add_lt` and the private helpers) and
  `NumLean.CompressedPattern.Internal.obs_foldl_eq_foldl` → `NumLean.rangeLoop_eq_foldl`, `NumLean.toUSize_add_lt`,
  `NumLean.obs_foldl_eq_foldl`, `NumLean/Loop/Internal/RcoNative.lean` (statements unchanged).
- `NumLean.SparseVector.Internal.scatter_obs_eq_foldl`, `foldl_write_of_eq`, `foldl_write_of_forall_ne`,
  `foldl_update_of_eq`, `foldl_update_of_forall_ne` → same names in `NumLean`, `NumLean/Loop/Internal/RcoNative.lean`.
  The entry of `sparse_merge_gaps.md` proposes `Interface/ArrayTypeLemmas.lean`; they go to `Loop/` because the
  specification of every scatter kernel uses them and none of them mentions an `ArrayType`.
- New: `NumLean.allRcoNative`, `allRcoNativeLoop`, `allRcoNativeLoop_eq_all`, `allRcoNative_eq_true`
  (`NumLean/Loop/Internal/RcoNative.lean`).
- `NumLean.IndexInteger.allRange`, `allRange.loop`, `allRange.loop_eq_true_iff`, `allRange_eq_true_iff`: deleted, uses →
  `allRcoNative (start...stop) fun k hk => p (uget s k _)` (`IndexArray.Internal.boundedKernel` and its proof,
  `below32` and `below64` of `Tests/Sparse/IndexArrayIR.lean`, `belowKernel` of `Tests/Sparse/IndexIntegerRun.lean`).
  `IndexInteger.allAdjacent` stays (it carries the previous entry and reads each entry once). `Buffer.allRange` and
  `Buffer.allAdjacent` are not added: these loops run over `IndexInteger.Store`, which is also `Array Nat`, so a
  `Buffer`-only form would have no caller.

##### 2.4 `IndexArray` and `IndexInteger` in `Storage/`

- Module moves (old → new), declaration names unchanged: `NumLean.Sparse.IndexArray` → `NumLean.Storage.IndexArray`;
  `NumLean.Sparse.IndexArrayLemmas` → `NumLean.Storage.IndexArrayLemmas`;
  `NumLean.Sparse.Internal.IndexArray.IndexInteger` → `NumLean.Storage.IndexInteger`;
  `NumLean.Sparse.Internal.IndexArray.IndexIntegerLemmas` → `NumLean.Storage.IndexIntegerLemmas`;
  `NumLean.Sparse.Internal.IndexArray.{Dispatch, Kernels, Predicates, Raw, Search, Storage}` →
  `NumLean.Storage.Internal.IndexArray.{Dispatch, Kernels, Predicates, Raw, Search, Storage}`.
  `NumLean/Sparse/Internal/IndexArray/` and `NumLean/Sparse/IndexArray*.lean` are gone. `Storage/IndexInteger.lean`,
  `Storage/Internal/IndexArray/Raw.lean` and `Storage/Internal/IndexArray/Storage.lean` imported all fourteen topic
  umbrellas; they now import the specific modules they use (`Loop.Internal.RcoNative`, `Storage.Buffer*`,
  `Mathlib.Data.UInt`, `Mathlib.Data.Nat.All`). `scripts/check_trusted_sparse.py` scans the moved files too, and its
  `unsafeStorage` entries (`unsafe`, `unsafeCast`, 1 each) name `NumLean/Storage/Internal/IndexArray/Raw.lean`.
- `NumLean.IndexArray.offsetsValid_ofBuffer64_iff` (`Internal/IndexArray/Raw.lean`) → same name, `NumLean/Tensor/Ragged.lean`
  (next to `Tensor.OffsetsValid`, which it names), so that `Storage/` imports nothing of `Tensor/`; `Ragged.lean` imports
  `NumLean.Storage.Internal.IndexArray.Raw`. Statement unchanged.

##### 2.5 `Tensor.countOffsets` for `countPointers`

- `NumLean.CompressedPattern.countPointers` → `NumLean.Tensor.countOffsets` (`NumLean/Tensor/Bucket.lean`; parameter `nSeg` →
  `nBuckets`); `getElem_countPointers`, `offsetsValid_countPointers`, `getElem_countPointers_last`, `lt_countPointers_iff`,
  `countPointers_le_and_lt_iff` (`CompressedPattern.`) → `Tensor.getElem_countOffsets`, `Tensor.offsetsValid_countOffsets`,
  `Tensor.getElem_countOffsets_last`, `Tensor.lt_countOffsets_iff`, `Tensor.countOffsets_le_and_lt_iff` (statements unchanged).
- `NumLean.CompressedPattern.Internal.{countPointers, countPointersFormula, countPointersArray, countPointersArray_eq,
  countPointers_eq, getElem_countPointers, countPointersKernel, countPointersKernel_eq, countLoop, prefixLoop, CountFit}` and
  the lemmas of the counting loop (`toNat_get_countLoop_aux`, `toNat_get_countLoop`, `size_prefixLoop`, `uget_prefixLoop_of_lt`,
  `toNat_uget_prefixLoop_of_le`, `sum_card_filter_eq_card_filter_lt`, …) → the same names with `countPointers` → `countOffsets`
  in `NumLean.Tensor.Internal` (`countLoop`, `prefixLoop`, `CountFit` unchanged), files `Tensor/Internal/CountOffsets.lean`
  (kernel, formula, array), `CountOffsetsSpec.lean`, `CountOffsetsDispatch.lean` (dispatch, laws). Three files, not the two
  of the step: the dispatch needs the spec, which needs the kernel.
- Local theorems `countPointersKernel_selectionTable` (`Internal/SparseMatrixSubmatrix/KernelSpec.lean`),
  `lt_countPointers_iff_of_sort` and `countPointers_segment_iff_of_sort` (`Internal/Compressed/CompressByInnerSpec.lean`) →
  `countOffsetsKernel_selectionTable`, `lt_countOffsets_iff_of_sort`, `countOffsets_segment_iff_of_sort`.
- Modules deleted: `NumLean.Sparse.Internal.Compressed.Pointers`, `CountPointers`, `CountPointersSpec`. The positions part of
  `Internal/Compressed/Kernels.lean` stays.

##### 2.6 `CompressedPattern`, `CompressedLayout` and the folds in `Tensor/Compressed.lean`; `entry`

- Module moves (old → new), declaration names unchanged: `NumLean.Sparse.Internal.Compressed.Pattern` → `NumLean.Tensor.Compressed`
  (`CompressedPattern`, `CompressedLayout`, with `CompressedPattern.segmentLength`, `start_add_segmentLength`,
  `start_add_segmentLength_le` from `Compressed/Segment.lean`, and `CompressedLayout.segmentPosition`, `innerIndex`,
  `foldSegment`, `foldInner`, `foldStored`, still `@[specialize]`, from `Compressed/Fold.lean`);
  `NumLean.Sparse.Internal.Compressed.PatternLemmas` → `NumLean.Tensor.CompressedLemmas` (with `innerIndex_segmentPosition_injective`,
  `get_innerIndex_segmentPosition`, `get_eq_zero_of_not_mem`, `foldSegment_add_eq_sum`, `foldInner_add_eq_sum` from `Fold.lean`);
  `NumLean.Sparse.Internal.Compressed.{SegmentLoop, SearchSegment, Positions, PositionsSpec, Kernels}` →
  `NumLean.Tensor.Internal.Compressed.{SegmentLoop, SearchSegment, Positions, PositionsSpec, Kernels}`.
  `NumLean.Sparse.Internal.Compressed.Fold` is deleted (its imports → `NumLean.Tensor.CompressedLemmas`). `Segment`, `Linear`,
  `Algebra`, `Raw`, `CompressByInner*`, `ConversionKernels`, `GatherIndices` stay in `NumLean/Sparse/Internal/Compressed/`.
- `NumLean.SparseVector.Internal.entry`, `entry_map`, `entry_add` (`Internal/SparseVector/Algebra.lean`) →
  `NumLean.Tensor.Internal.entry`, `entry_map`, `entry_add`, `NumLean/Tensor/Internal/Compressed/Entry.lean` (statements
  unchanged); the uses in `Sparse/` switch. No IR test changes: no IR test names a moved or renamed declaration.

##### 2.7 `Tensor.gatherAt` and `IndexArray.gather`

- `Tensor.gatherAt`, `Tensor.getElem_gatherAt` (`NumLean/Sparse/Gather.lean`) → same names, `NumLean/Tensor/Gather.lean`
  (statements unchanged). Module `NumLean.Sparse.Gather`: deleted.
- Modules `NumLean.Sparse.Internal.Gather.{GatherAt,Kernels,Spec}` → `NumLean.Tensor.Internal.GatherAt.{GatherAt,Kernels,Spec}`;
  namespace `Gather.Internal` → `Tensor.Internal`. `Gather.Internal.gatherKernel` → `Tensor.Internal.gatherAtKernel`,
  `fit_of_gatherKernel_eq_some` → `fit_of_gatherAtKernel_eq_some`, `getElem_gatherKernel` → `getElem_gatherAtKernel`.
  In these files the index-store operations are written `IndexInteger.size` and `IndexInteger.uget`, because
  `Tensor.Internal` has its own `uget`. `Compressed.gatherKernel` (`ConversionKernels.lean`) is another function and
  keeps its name.
- `NumLean.CompressedLayout.Internal.gatherLoop`, `gatherKernel`, `gatherLoop_inv`, `entry_wrap_eq`, `getElem_gatherKernel`
  (`Internal/Compressed/ConversionKernels.lean`, `GatherIndices.lean`) → `NumLean.IndexArray.Internal.gatherLoop`, `gatherKernel`,
  `gatherLoop_inv`, `entry_wrap_eq`, `getElem_gatherKernel`, `NumLean/Tensor/Internal/IndexArrayGather.lean`; generalised from
  `LookupMap n n` to `LookupMap m n` (the kernel tests `m < USize.size` itself). `gatherIndicesFormula`, `gatherIndicesArray`,
  `gatherIndicesArray_eq`, `gatherIndices`, `gatherIndices_eq`, `getElem_gatherIndices` → `IndexArray.Internal.gatherFormula`,
  `gatherArray`, `gatherArray_eq`, `gather`, `gather_eq`, `getElem_gather` (no `bound` argument; the formula builds `Nat`s, new
  `getElem_gatherFormula`). New tier-1 declarations in `NumLean/Tensor/Gather.lean`: `IndexArray.gather`, `IndexArray.getElem_gather`,
  `IndexArray.Bounded.gather` (replaces `bounded_gatherIndices`). Modules `Compressed.ConversionKernels` and `Compressed.GatherIndices`: deleted.
- `NumLean.CooTensor.Internal.uget_table_lt`, `sourceAt` (`Internal/CooTensor/Kernels.lean`) and `toNat_sourceAt`
  (`Internal/CooTensor/RunsSpec.lean`) → `NumLean.Tensor.LookupMap.Internal.uget_table_lt`, `sourceAt`, `toNat_sourceAt`
  (for `LookupMap m n`), `NumLean/Tensor/Internal/LookupMapRead.lean`; the users in `CooTensor/Kernels.lean`, `RunsSpec.lean` and
  `Compressed/CompressByInner.lean` switch. `CompressByInner`'s `Internal.sorted_gatherIndices_of_sort` →
  `Internal.sorted_gather_of_sort`.

##### 2.8 `ArrayType.scatterBlocks` and `scatterAddBlocks`

- `NumLean.SparseVector.Internal.copyBlock`, `copyBlock.loop`, `axpyBlock`, `axpyBlock.loop`, `BlockOp`, `scatterLoop`
  (`Internal/SparseVector/Kernels.lean`) → deleted; replaced by `NumLean.ArrayType.scatterBlocks` and `ArrayType.scatterAddBlocks`
  (`NumLean/Interface/ArrayTypeScatter.lean`, `@[inline]`, no `implemented_by`, no instance), with the helpers
  `ArrayType.Internal.writeBlockLoop`, `writeBlock`, `addBlockLoop`, `addBlock` and the generic loop `ArrayType.Internal.blocksLoop`,
  `ArrayType.ScatterFit`. The new file is in `Interface/` and not `Interface/ArrayType.lean`, because it is written against
  `IndexInteger.Store` and `Storage/Internal/BufferBuild.lean` imports `ArrayType.lean` and `ArrayTypeLemmas.lean` (a cycle).
  Signature: the proposal's `hmap` is by `USize` index, plus `hfit : ArrayType.ScatterFit m width (size dst)`.
- `SparseVector.Internal.get_scatterLoop`, `get_copyBlock`, `get_axpyBlock` → `ArrayType.get_scatterBlocks`,
  `ArrayType.get_scatterAddBlocks`, `ArrayType.Internal.get_blocksLoop`, `ArrayType.Internal.get_writeBlock`,
  `ArrayType.Internal.get_addBlock` (`NumLean/Interface/ArrayTypeScatterLemmas.lean`), plus the new corollaries
  `get_scatterBlocks_of_injective`, `get_scatterBlocks_of_forall_ne` and `size_scatterBlocks`, `size_scatterAddBlocks`.
  `SparseVector.Internal.get_blockLoop` and `mem_block_iff` → `ArrayType.get_blockLoop`, `ArrayType.mem_block_iff` (not deleted:
  `SparseMatrixProduct/MatrixKernelsSpec.lean` and `BlockMatrixProduct/KernelsSpec.lean` use them; their uses switch).
  `SparseVector.Internal.size_uset` (a duplicate of `ArrayType.size_uset`): deleted.
- `scatterKernel` and `scatterAddKernel` (`Internal/SparseVector/Kernels.lean`) call the two operations; `getComp_scatterKernel`,
  `getElem_scatterKernel` and `get_scatterAddKernel` (`Internal/SparseVector/ScatterSpec.lean`) are proved from the new laws (same statements).
  The COO scatter-add stays (it adds whole `X`s with `X`'s `+`).

##### 2.9 `LookupMap.comp` and the radix sort

- `NumLean.CooTensor.Internal.lookupComp` → `NumLean.Tensor.LookupMap.comp`, `get_lookupComp` → `Tensor.LookupMap.get_comp`
  (`NumLean/Tensor/Lookup.lean`; the table is built with `Buffer.ofFn`, not `Tensor.gather`); `lookupTensor` →
  `Tensor.LookupMap.toTensor`; `CooTensor.Internal.getNat!_data_eq` → `Tensor.getNat!_data_eq`; `getNat!_lookupComp`: deleted (no user).
- `NumLean.CooTensor.Internal.StableSortOf` (with `surjective`, `bijective`, `congr`, `eq_sort`, `comp`) → `NumLean.Tensor.StableSortOf`,
  `NumLean/Tensor/Bucket.lean`. `sortPermutation` → `Tensor.radixSortAt?` (`NumLean/Tensor/RadixSort.lean`, a wrapper of the kernel
  `Tensor.Internal.radixSortAt?`), `sortPermutation_spec` → `Tensor.radixSortAt?_spec` (and `Tensor.Internal.radixSortAt?_spec`),
  `sortPermutationStorage` → `Tensor.Internal.radixSortStorage`; new `Tensor.radixSort?` and `Tensor.radixSort?_spec` (64-bit keys).
  The new tier-1 file is `Tensor/RadixSort.lean`, not `Tensor/Bucket.lean` as the step says: the kernel calls `bucket?`, so `Bucket.lean`
  cannot import it. Kernel pieces `wordDigits`, `natDigits`, `passDigits`, `passBuckets`, `bucketPass`, `radixLoop`, `boundBits`,
  `sortPlan` and the proofs (`stableSortOf_bucketPass`, `bucket?_keys`, `sortPlan_spec`, `getNat!_passDigits`, `radixLoop_spec`,
  `sortPasses_spec`, `passDigits_sortPlan`, …) → `NumLean.Tensor.Internal.*`, `NumLean/Tensor/Internal/RadixSort.lean` and `RadixSortSpec.lean`.
  Modules `NumLean.Sparse.Internal.CooTensor.Sort` and `SortSpec`: deleted. Not added (reasons in the gap file): `Sorted`,
  `Sorted.Certificate`, `inverse`, `Tensor.bucket?_eq_some_of_keysInRange`.

##### 2.10 Small tensor reads and writes at a `USize` offset, `unrolledSum_eq_foldl`, `Tensor.transposeBlocks`

- `CompressedLayout.Internal.blockRead` → `SmallTensor.ureadFlat` (any shape), `blockWrites` → `SmallTensor.uwriteFlat` (rank 1, `SmallTensor R h(m)`),
  `CompressedLayout.Internal.BlockWrites` (with `andThen`) → `SmallTensor.BlockWrites`, all in `NumLean/SmallTensor/Internal/HasFlatRepr.lean`; the laws
  `getElem_blockRead` → `SmallTensor.getElem_ureadFlat`, `get_blockWrites` → `SmallTensor.get_uwriteFlat`, `size_blockWrites` → `SmallTensor.size_uwriteFlat`,
  `BlockWrites.run_unrolledSum` → `SmallTensor.BlockWrites.run_unrolledSum` in the new `NumLean/SmallTensor/Internal/HasFlatReprLemmas.lean`.
  Still safe, no `unsafe`, `implemented_by` or `lcProof`; `readFlatImpl` and `writeFlatImpl` unchanged (decision 8(2)). The entry's any-shape writer has no caller
  and is not added. The local theorems `blockRead_eq_getElem` and `getElem_blockWrites` (`KernelsSpec.lean`) are renamed `ureadFlat_eq_getElem` and `getElem_uwriteFlat_block`.
- `SmallTensor.unrolledSum_eq_foldl` → `NumLean/SmallTensor/Internal/Sum.lean`, statement unchanged; `SmallTensor.unrolledSum_eq_foldl_of_le` is a private helper there,
  its public name disappears.
- `Tensor.transposeBlocks`, `Tensor.getElem_transposeBlocks`, `Tensor.transposeBlocks_eq_transpose` (new, `NumLean/Tensor/Transpose.lean`): the transpose of `Tensor X (I × J)` for any
  `X` with a flat representation, one `Tensor.ofFn`; `Tensor.transpose` and its lemmas unchanged (decision 8(2)). `toDense_transpose` of the compressed matrices for every entry
  type is not added (public sparse API keeps its Phase 1 statements; the entrywise `getElem_toDense_transpose` already holds for every `X`). New test
  `Tests/Tensor/TransposeBlocks.lean`, imported by `Tests.lean`.

##### 2.11 `Buffer.usize`, `Buffer.pushAt` and the loops that use `pushAt`

- `Buffer.usize`, `Buffer.usizeCold` (new, `NumLean/Storage/Buffer.lean`), with `Buffer.usize_ofByteArray`, `Buffer.toNat_usize_le`, `Buffer.toNat_usize`,
  `Buffer.usize_eq` (`NumLean/Storage/BufferLemmas.lean`): safe, no `implemented_by` (decision 8(2)). **Well-definedness of `usize`, settled:** the quotient
  `ByteArray.usize / n.toUSize` respects `Buffer.Rel` exactly when the wrap of the byte count at `USize.size` cuts whole elements, i.e. when `n` divides
  `USize.size`; for other `n` it does not (`n = 3`: `2 ^ 64 - 1` and `2 ^ 64 + 1` bytes are the same number of elements, with quotients `(2 ^ 64 - 1) / 3`
  and `0`). Rather than a hypothesis on `usize`, the body tests `2 ^ 32 / n * n = 2 ^ 32 ∧ n.toUSize.toNat = n` (written with `/` and `*`, which the
  compiler folds at a literal `n`; `Nat.mod` and `∣` do not fold) and takes the `Nat` quotient `usizeCold` (out of line) otherwise, so `usize` has the
  entry's signature; the proof is `USize.toNat_toUSize_div_toUSize`. The entry's `toNat_usize (h : xs.size < USize.size)` is false for `n > 1` (`n = 8`:
  `2 ^ 62` elements are `2 ^ 65` bytes, which wrap to `0`), so `toNat_usize` and `usize_eq` take `h : xs.size * n < USize.size` (the bytes fit).
- `Buffer.pushAt`, `Buffer.pushAt_eq`, `Buffer.pushAt_ofByteArray`, `Buffer.size_pushAt` (new, `NumLean/Storage/BufferOps.lean`, `BufferOpsLemmas.lean`),
  with the byte helpers `Buffer.pushAtBytes`, `Buffer.rel_pushAtBytes`, `Buffer.pushCold`, `Buffer.pushAtBody`, `Buffer.pushAtBody_eq`
  (`NumLean/Storage/Internal/BufferOps.lean`): the entry's signature, safe. The byte offset is `k * n.toUSize`; the body tests that `n` fits a `USize` and
  that the product does not wrap (`k * n.toUSize / n.toUSize = k`), and otherwise calls the out-of-line `pushCold` (`push`), so `pushAt_eq` has no
  hypothesis. Trailing bytes are not cut (`x` is written over them). At a literal `n` the test of `n` folds away; in a loop specialised over a
  `ByteRepr` instance (`n` a run-time argument) it is computed (`USize.ofNat`, `USize.toNat`, `Nat.decEq`, no `Nat.mul` or `Nat.shiftRight`).
- `USize.toNat_mul_toUSize_le`, `USize.toNat_mul_toUSize_of_div_eq`, `USize.dvd_size_of_div_mul_eq`, `USize.toNat_toUSize_div_toUSize` (new,
  `NumLean/Mathlib/Data/UInt.lean`). New test `Tests/Storage/BufferUSize.lean` (values, trailing bytes, a 3-byte element, and the IR check of a copy loop
  into a `Buffer UInt64` with `usize` and `pushAt`: `assertHotPath` with no exemption, and no `usizeCold` in the IR), imported by `Tests.lean`.
- Not added: `Buffer.size_lt_usize_size` (decision 8(2)); `withStorage` keeps its size test.
- s14.1 (`pushAt` in `IndexInteger`): new class fields `IndexInteger.pushAt (s : Store) (k : USize) (hk : k.toNat = size s) (x : ι) : Store`
  and `IndexInteger.pushAt_eq : pushAt s k hk x = push s x` (`NumLean/Storage/IndexInteger.lean`), instances `Buffer.pushAt`/`Buffer.pushAt_eq` at
  `UInt32` and `UInt64`, `Array.push`/`rfl` at `Nat`; new lemma `IndexInteger.size_pushAt` (`@[simp]`, `IndexIntegerLemmas.lean`). The loops
  that call `pushAt` are in the s14.2 and s14.3 bullets below. **`Buffer.pushCold` (s13) deleted**, replaced by the instance-free `Buffer.growCold (n : Nat) (bs : ByteArray) : ByteArray`
  and `Buffer.endCold (n : Nat) (bs : @& ByteArray) : Nat` (`@[noinline]`), with the lemma `Buffer.endCold_add_le_size_growCold`
  (`NumLean/Storage/Internal/BufferOps.lean`); the cold branch of `Buffer.pushAtBody` writes the element through the instance in the caller, at
  `endCold n bs` in `growCold n bs`. `pushAtBody_eq`, `Buffer.pushAt_eq`, `Buffer.pushAt_ofByteArray` and `Buffer.size_pushAt` keep their
  statements. Reason (found in the blocked attempt of s14): as a `nospecialize` call taking the `ByteRepr` instance, `pushCold` made every
  specialised loop that pushes with `pushAt` build the instance as closed constants (`pap NumLean.Bytes.readUInt32._boxed`, …) and box the
  element, which the IR checks of `CompressedIR`, `CooTensorIR` and `SparseMatrixSubmatrixIR` reject. **`IndexInteger.usize` stays** the definition
  `(size s).toUSize`: it is not a class field and does not use `Buffer.usize`; `toNat_usize` and `toNat_usize_le` are unchanged. Under the
  `n < USize.size` that `withStorage` gives, `Buffer.usize` is not exact at `UInt64`: `2 ^ 61` words are `2 ^ 64` bytes on a 64-bit platform,
  `ByteArray.usize` wraps to `0`, and `Buffer.toNat_usize` needs `size * 8 < USize.size`, so `toNat_usize (h : size s < USize.size)` would be false;
  decision 8(2) keeps the size test of `withStorage` and adds no size bound. The full-range size reads keep one `Nat.shiftRight` per call, before
  the loops, as the IR tests already allow.
- s14.2 (the loops that hold their count call `IndexInteger.pushAt`): `Tensor.Internal.prefixLoop` (`Tensor/Internal/CountOffsets.lean`; count
  `s + 1`, the push is `pushAt out (s + 1)`; new last argument `hout : size out = s.toNat + 1`, passed by `countOffsetsKernel`, the rank table
  and `submatrixPointers` from the one-entry initial store), `IndexArray.Internal.gatherLoop` (`Tensor/Internal/IndexArrayGather.lean`; count `p`,
  the push is `pushAt out p`; new argument `hout : IndexInteger.size out = p.toNat`, `gatherKernel` passes `size_emptyWithCapacity m`) and
  `CooTensor.Internal.runLoop` (`Sparse/Internal/CooTensor/Kernels.lean`; count `runs`, the new-run push is `pushAt idx runs`; new arguments
  `hidx : size idx = runs.toNat` and `hrp : runs.toNat ≤ p.toNat`, which gives `(runs + 1).toNat = runs.toNat + 1`; `runNumbers` passes the size
  of the one-entry initial store and `Nat.le_refl _`). The single pushes into an empty store before these loops stay `push`. **Internal lemma
  statements that gained the loop's argument** (conclusions unchanged, proofs unfold with `pushAt_eq`): `Tensor.Internal.size_prefixLoop`,
  `Tensor.Internal.uget_prefixLoop_of_lt`, `Tensor.Internal.toNat_uget_prefixLoop_of_le` (and the private step lemmas `prefixLoop_of_lt`,
  `prefixLoop_of_not_lt`), `IndexArray.Internal.gatherLoop_inv` (the size hypothesis is now the dependent binder
  `∀ hsz : IndexInteger.size out = p.toNat`), `CooTensor.Internal.runLoop_inv` (binds `hidx` and `hrp`). No tier-1 or topic-file statement
  changed, and no test file. **IR** (a temporary probe, not committed, walking the IR reachable from the probes of `CompressedIR`,
  `CooTensorIR` and `SparseMatrixSubmatrixIR`, and a `countOffsets` probe with a 64-bit output): `prefixLoop` at each output width (`UInt32`,
  `UInt64`, `Nat`), `gatherLoop` (each storage) and `runLoop` have no `Nat.shiftRight` and no `Nat.mul` any more; the push is `pushZeros` and
  `uwriteUInt32`/`uwriteUInt64` at a `USize` offset, with the call of `growCold` in the cold branch, and `Array.push` at `Nat`. `runLoop` at the
  `Nat` input storage keeps its `Nat.beq` key comparison. `submatrixSegmentFill` still pushes with `push` and keeps `Nat.shiftRight` and
  `Nat.mul`.
- s14.3 (the positions kernel pushes with `pushAt`): `CompressedPattern.Internal.positionsSegment`
  (`Tensor/Internal/Compressed/Kernels.lean`; count `k`, the push is `pushAt out k`; new argument `hout : size out = k.toNat`) and
  `CompressedPattern.Internal.positionsLoop` (new argument `hout : size out = cur.toNat`). **Shape change of `positionsLoop`:** the start `cur` of a
  segment is its count only if every segment starts where the previous one ended, which the clamp `stop := if next ≤ nx then next else nx` does
  not give on arbitrary pointers. So the clamp is replaced by the test `if hseg : cur ≤ next ∧ next ≤ nx then <segment from cur to next, go on at
  o + 1 from next> else out`; the pointers of a pattern never fail it, and on other pointers no theorem says anything (the result then has the
  wrong size, and `positionsRun` gives `none`). `positionsRun` starts at `cur = 0`, the first pointer of a pattern, into `emptyWithCapacity nnz`,
  instead of reading `pointers[0]`. `positionsLoop` is therefore no longer one of the segment loops of `Tensor/Internal/Compressed/SegmentLoop.lean`
  (docstring updated, and the two docstrings of `SparseMatrixProduct/Kernels.lean` and `ScatterKernels.lean` that said "as `positionsLoop`"),
  and **its `example` is removed from `Tests/Sparse/SegmentLoop.lean`** (not an IR test), since it stated the clamped shape. `size_positionsSegment`
  moved from `PositionsSpec.lean` to `Kernels.lean` (the loop over the segments needs it in a proof term), statement as before plus `hout`.
  **Statements:** `positionsRun_get`, `positionsKernel_eq` and `positionsKernelNat_eq` are unchanged; `uget_positionsSegment_of_lt`,
  `uget_positionsSegment_of_le`, `size_positionsLoop`, `uget_positionsLoop_of_lt` and `uget_positionsLoop_of_le` (`PositionsSpec.lean`) take the
  size argument, with their conclusions unchanged (proofs unfold with `pushAt_eq`). No `Tests/Sparse/*IR.lean` change. **IR** (a temporary
  probe, not committed, walking the IR reachable from a `positions` probe at the `UInt32` output, bound `2 ^ 20` as in `CompressedIR.lean`, and at
  the `UInt64` output, bound `2 ^ 40`): `positionsSegment` and `positionsLoop` have no `Nat.shiftRight` and no `Nat.mul` any more (and no `box` or
  `pap`); the push is `pushZeros` and `uwriteUInt32`/`uwriteUInt64` at a `USize` offset, with `growCold` in the cold branch.
- s14, summary. **Loops that push with `pushAt`:** `Tensor.Internal.prefixLoop`, `IndexArray.Internal.gatherLoop`, `CooTensor.Internal.runLoop`
  (s14.2), `CompressedPattern.Internal.positionsSegment` and `positionsLoop` (s14.3); none of them has `Nat.shiftRight` or `Nat.mul` in its IR.
  **Loops that keep `push`, with reasons:** `CompressedPattern.Internal.submatrixSegmentFill`, because its count (the kept positions so far) is
  not at hand: the segment loop returns only the store, and passing the count back to the loop over the segments would mean a pair per segment,
  which the IR check forbids; `SparseVector.Internal.mergeLoop` and `compactLoop`, because their output count is not a loop variable (the merge
  pushes once per union position, not once per `i + j`; the compaction once per kept position); the single pushes into an empty store before the
  loops (`countOffsetsKernel`, the rank table, `submatrixPointers`, `runNumbers`), once per call. The `allow`s of `Nat.shiftRight` and `Nat.mul` stay
  in the IR test files unchanged: those of `CompressedIR.lean` now match nothing in the positions, prefix and gather loops, and those of
  `SparseMatrixSubmatrixIR.lean` and `SparseVectorIR.lean` are still used by the fill and the merge.

#### 3. IR-test changes

`git diff 13b3695 -- 'Tests/Sparse/*IR.lean' Tests/Sparse/DispatchCheck.lean` changes only the names below, docstring paths and the `allRange` probe calls.
**Every assertion is unchanged**, and the property each checks (no closure, no instance object, no boxing, `Nat.shiftRight` and `Nat.mul` only
where `allow`ed) is the same; all pass. `BlockMatrixProductIR`, `SparseMatrixProductIR`, `SparseMatrixDiagonalIR` and `SparseMatrixSymmetryIR` are unchanged; s14
changed no test file except the removed `example` of `positionsLoop` in `Tests/Sparse/SegmentLoop.lean` (not an IR test).

| file | old → new |
| --- | --- |
| `Tests/Sparse/IndexArrayIR.lean` | the bodies of the probes `below32` and `below64`: `IndexInteger.allRange …` → `allRcoNative (0...usize s) fun k hk => …`; `IndexArray.Internal.toNat_toUSize_of_lt` → `USize.toNat_toUSize_of_lt` in two proofs |
| `Tests/Sparse/CompressedIR.lean` | `countPointersProbe` → `countOffsetsProbe`; `CompressedPattern.Internal.countPointers` → `Tensor.Internal.countOffsets`; `…countPointersFormula` → `Tensor.Internal.countOffsetsFormula`; `NumLean.CompressedPattern.Internal.{countLoop, prefixLoop}` → `NumLean.Tensor.Internal.{countLoop, prefixLoop}`; `NumLean.CompressedPattern.countPointers` → `NumLean.Tensor.countOffsets`; `NumLean.Gather.Internal.gatherKernel` → `NumLean.Tensor.Internal.gatherAtKernel`; probe `gatherIndicesProbe x bound hb perm` → `gatherProbe x perm`; `NumLean.CompressedLayout.Internal.gatherLoop` → `NumLean.IndexArray.Internal.gatherLoop`; `CompressedLayout.Internal.gatherIndicesFormula` → `IndexArray.Internal.gatherFormula`; `NumLean.CompressedLayout.Internal.gatherIndices` → `NumLean.IndexArray.Internal.gather`; `NumLean.CooTensor.Internal.sortPermutation` → `NumLean.Tensor.Internal.radixSortAt?` |
| `Tests/Sparse/SparseMatrixSubmatrixIR.lean` | the two `named` strings `NumLean.CompressedPattern.Internal.{countLoop, prefixLoop}` → `NumLean.Tensor.Internal.{countLoop, prefixLoop}` |
| `Tests/Sparse/CooTensorIR.lean` | `CooTensor.Internal.sortPermutationStorage` → `Tensor.Internal.radixSortStorage`; `NumLean.CooTensor.Internal.sortPermutation` → `NumLean.Tensor.Internal.radixSortAt?`; `NumLean.CooTensor.Internal.bucketPass` → `NumLean.Tensor.Internal.bucketPass` |
| `Tests/Sparse/DispatchCheck.lean` | a comment only: `scatterLoop` → `ArrayType.Internal.blocksLoop` |
| `Tests/Sparse/GatherIR.lean`, `SparseVectorIR.lean` | docstring paths and the imports that `scripts/mv` rewrote |

The run tests change likewise: `GatherRun.lean` (`gatherKernel` → `gatherAtKernel`, one label), `CooTensorSortRun.lean` and `CompressedConversionRun.lean`
(`sortPermutationStorage`, `sortPlan`), `CompressedKernelsRun.lean` (names), `IndexIntegerRun.lean` (`belowKernel` calls `allRcoNative`, and the new `checkAllRcoNativeRanges`).
New tests: `Tests/Tensor/TransposeBlocks.lean` and `Tests/Storage/BufferUSize.lean`, both imported by `Tests.lean`. The details of each IR change are in the
bullets of section 2, which this table summarises:

- IR test change: `Tests/Sparse/IndexArrayIR.lean`, the bodies of the probes `below32` and `below64` call `allRcoNative`
  instead of `allRange`; every assertion is unchanged.
- IR test changes (names only; every assertion is unchanged): `Tests/Sparse/CompressedIR.lean`: the probe `countPointersProbe` →
  `countOffsetsProbe`, `CompressedPattern.Internal.countPointers` → `Tensor.Internal.countOffsets`, `…countPointersFormula` →
  `Tensor.Internal.countOffsetsFormula`, `NumLean.CompressedPattern.Internal.{countLoop, prefixLoop}` →
  `NumLean.Tensor.Internal.{countLoop, prefixLoop}`, `NumLean.CompressedPattern.countPointers` → `NumLean.Tensor.countOffsets`;
  `Tests/Sparse/SparseMatrixSubmatrixIR.lean`: the two `named` strings `NumLean.CompressedPattern.Internal.{countLoop, prefixLoop}`
  → `NumLean.Tensor.Internal.{countLoop, prefixLoop}`.
- IR: `Tests/Sparse/CompressedIR.lean` changes only the name `NumLean.Gather.Internal.gatherKernel` →
  `NumLean.Tensor.Internal.gatherAtKernel` (and the docstring); `GatherRun.lean` changes the name in a check label.
- IR test changes (names, and the probe's arguments): `Tests/Sparse/CompressedIR.lean`: the probe `gatherIndicesProbe x bound hb perm` →
  `gatherProbe x perm` (the call is `IndexArray.Internal.gather`, which has no `bound`), `NumLean.CompressedLayout.Internal.gatherLoop` →
  `NumLean.IndexArray.Internal.gatherLoop`, `CompressedLayout.Internal.gatherIndicesFormula` → `IndexArray.Internal.gatherFormula`,
  `NumLean.CompressedLayout.Internal.gatherIndices` → `NumLean.IndexArray.Internal.gather`; every assertion is unchanged and passes.
- IR test change: `Tests/Sparse/DispatchCheck.lean`, a comment only: `scatterLoop` → `ArrayType.Internal.blocksLoop`. No assertion
  of `SparseVectorIR`, `CooTensorIR` or `SparseMatrixProductIR` changed, and all pass.
- IR test changes (names only; every assertion is unchanged and passes): `Tests/Sparse/CooTensorIR.lean`: `CooTensor.Internal.sortPermutationStorage` →
  `Tensor.Internal.radixSortStorage`, `NumLean.CooTensor.Internal.sortPermutation` → `NumLean.Tensor.Internal.radixSortAt?`,
  `NumLean.CooTensor.Internal.bucketPass` → `NumLean.Tensor.Internal.bucketPass`; `Tests/Sparse/CompressedIR.lean`:
  `NumLean.CooTensor.Internal.sortPermutation` → `NumLean.Tensor.Internal.radixSortAt?`. The run tests `CooTensorSortRun.lean` and
  `CompressedConversionRun.lean` switch `sortPermutationStorage` and `CooTensor.Internal.sortPlan` likewise.

#### 4. Details settled in the phase

**Decision 8** (Tomáš, 2026-11-17 20:22) is the scope of the phase: `Tensor.Ragged` stays with `offsets : Buffer UInt64`, the entries written
against a `Ragged` over `IndexArray` are deferred to the index-storage unification (decision 5) with their kernels moved unchanged, and the
declarations of (2) are additions only. Every resolution below is "in the spirit of the entry" (phase text, item 4); none changes an existing NumLean statement,
and none was a `decision` beyond decision 8.

**Signatures that differ from the proposals of the gap file.**
- `ArrayType.scatterBlocks` and `scatterAddBlocks`: the table is indexed by `USize` as the local loop does (`hmap : ∀ k hk, toNat (uget map k hk) * width + width ≤ size dst`),
  and there is one extra hypothesis `hfit : ArrayType.ScatterFit m width (size dst)`, which holds the `USize` fit facts of the loop. The laws
  are folds in table order, valid with repeated positions (`get_scatterBlocks`, `get_scatterAddBlocks`), with injective-table corollaries.
- `IndexArray.gather` has no `bound` argument: the entry-type dispatch needs only `n < USize.size`, and the cold formula builds `Nat` storage, which is always valid. The kernel tests
  `m < USize.size` itself and returns `none` otherwise (generalised from `LookupMap n n` to `LookupMap m n`).
- `SmallTensor.uwriteFlat` is for rank 1 (`SmallTensor R h(m)`); the entry's any-shape writer has no caller and is not added. `ureadFlat` is for any shape.
- `Buffer.toNat_usize` and `Buffer.usize_eq` take `xs.size * n < USize.size` (the bytes fit), because the entry's `xs.size < USize.size` is false for `n > 1` (`n = 8`: `2 ^ 62` elements are `2 ^ 65` bytes, which wrap to `0`).
- `Tensor.radixSortAt?` returns `Option (LookupMap n n)`, and `Tensor.radixSort?` is the new 64-bit case; `LookupMap.comp` builds its table with `Buffer.ofFn` (one word per entry of `inner`, no bound on `n`) instead of `Tensor.gather`.
- `SmallTensor.getElem_sum` is stated for vectors only (the proof goes through `vecEquiv`), statement unchanged; it is not generalised to every shape.

**File choices.**
- `ArrayType.scatterBlocks` and its laws are in `Interface/ArrayTypeScatter.lean` and `ArrayTypeScatterLemmas.lean`, not `ArrayType.lean`: they are written against `IndexInteger.Store`, and
  `Storage/Internal/BufferBuild.lean` imports `ArrayType.lean` and `ArrayTypeLemmas.lean`, so importing `Storage/IndexInteger.lean` there would be a cycle.
- The scatter lemma `scatter_obs_eq_foldl` (with `foldl_write_of_*`, `foldl_update_of_*`) is in `Loop/Internal/RcoNative.lean`, not `Interface/ArrayTypeLemmas.lean`: the specification of every scatter kernel uses it and none mentions an `ArrayType`.
- `IndexArray.offsetsValid_ofBuffer64_iff` is in `Tensor/Ragged.lean`, next to `Tensor.OffsetsValid`, so that `Storage/` imports nothing of `Tensor/`.
- `Tensor.getElem_eq_get_data` is in `Tensor/Internal/Flat.lean`, not `Basic.lean`: its proof uses `getElem_eq_getElem_flat`, which is in `Flat.lean` (which imports `Basic.lean`).
- `SmallTensor.matVecMul_zero_left` and `transpose_matVecMul_zero_left` are in `SmallTensor/LinAlgLemmas.lean`, not `Equiv.lean`: they use `matrixEquiv_mulVec`, in `LinAlgLemmas.lean`, which imports `Equiv.lean`.
- `Tensor.radixSortAt?` is in the new `Tensor/RadixSort.lean`, not `Bucket.lean`: the kernel calls `bucket?`, so `Bucket.lean` cannot import it. `StableSortOf` is in `Bucket.lean`.
- The counting kernel is three files (`CountOffsets`, `CountOffsetsSpec`, `CountOffsetsDispatch`), not two: the dispatch needs the spec, which needs the kernel.

**`Buffer.usize` is well defined.** `ByteArray.usize / n.toUSize` respects `Buffer.Rel` exactly when `n` divides `USize.size`; for other `n` it does not (`n = 3`: `2 ^ 64 - 1` and `2 ^ 64 + 1` bytes
are the same number of elements, with quotients `(2 ^ 64 - 1) / 3` and `0`). So the body tests `2 ^ 32 / n * n = 2 ^ 32 ∧ n.toUSize.toNat = n` (folded by the compiler at a literal `n`) and takes the `Nat` quotient
`usizeCold` otherwise, and `usize` has the entry's signature, with no `implemented_by`.

**The loops that use `pushAt`** (s14): `Tensor.Internal.prefixLoop`, `IndexArray.Internal.gatherLoop`, `CooTensor.Internal.runLoop`, `CompressedPattern.Internal.positionsSegment` and `positionsLoop`, each with its
count as a new proof argument; none has `Nat.shiftRight` or `Nat.mul` in its IR. `Buffer.pushCold` of s13 was replaced by the instance-free `growCold` and `endCold`, because a `nospecialize` call taking the `ByteRepr`
instance made every specialised loop build the instance as closed constants and box the element. `positionsLoop` tests `cur ≤ next ∧ next ≤ nx` instead of clamping (the start of a segment is its count only if
the previous segment ended there), `positionsRun` starts at `cur = 0`, and the `positionsLoop` example of `Tests/Sparse/SegmentLoop.lean` is removed. The loops that keep `push`: `submatrixSegmentFill`,
`mergeLoop`, `compactLoop` (their count is not at hand) and the single pushes before the loops. `IndexInteger.usize` stays the definition `(size s).toUSize` and does not use `Buffer.usize`.

**Not added, and why.**
- `Sorted`, `Sorted.Certificate` and `inverse`: the order is the theorem `radixSortAt?_spec`, and no caller uses an inverse.
- `Tensor.bucket?_eq_some_of_keysInRange`: its proof needs what `bucketCounts` and `bucketMaps` compute, which no theorem states, and they stay as they are (decision 8(2)), so the `none` fallbacks of `compressKernel` and `compressByInnerKernel` stay.
- `Buffer.allRange` and `Buffer.allAdjacent`: the loops run over `IndexInteger.Store`, which is also `Array Nat`, so a `Buffer`-only form has no caller. `IndexInteger.allAdjacent` stays.
- `Buffer.size_lt_usize_size`: no proof of it exists from the available facts (decision 8(2)), and `withStorage` keeps its size test.
- The compressed `toDense_transpose` for every entry type: the public sparse API keeps its Phase 1 statements, and the entrywise `getElem_toDense_transpose` already holds for every `X`; `Tensor.transposeBlocks` is added, `Tensor.transpose` unchanged.
- `TensorType.copyGatherAt`, a `LookupMap` over `IndexArray`, a universe change of `Tensor.gather`, and a `Buffer` or `TensorScatterAddOps` instance of `scatterBlocks` (decision 8(2)); the COO scatter-add stays, because it adds whole `X`s with `X`'s `+`.
- `readFlatImpl` and `writeFlatImpl` are unchanged; `bucketCounts` is unchanged.
- `toNat_toUSize_of_lt` is kept (it is `USize.toNat_ofNat_of_lt'` stated for `Nat.toUSize`, which the call sites use).

#### 5. Outputs

**The exit-criterion checks (s15).**

- **Gap file.** Every `###` entry of `ai/notes/sparse_merge_gaps.md` (30) and every bullet of "Smaller gaps" (8) has one status line:
  `grep -c 'Status (Phase 2)' ai/notes/sparse_merge_gaps.md` is 38. The entries deferred by decision 8(1)(b) say "not done — deferred:
  needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8)" and name where their kernels are:
  `Ragged.offsets` and `Tensor.OffsetsValid` (with `IndexArray` and `IndexArray.OffsetsValid` in `Storage/IndexArray.lean`), the search in
  one segment (`searchSegment` in `Tensor/Internal/Compressed/SearchSegment.lean`, `lowerBoundLoop` in `Storage/Internal/IndexArray/Kernels.lean`),
  the segmented selection and the runs (stay in `Sparse/Internal/SparseMatrixSubmatrix/` and `CooTensor/`), the segment of an `IndexArray` (done:
  `IndexArray.extract`, `getElem_extract`, `Sorted.extract`; the `Ragged` part deferred), the segment of each value, the CSR and BSR products and
  the products with a dense matrix (stay in `Sparse/Internal/SparseMatrixProduct/` and `BlockMatrixProduct/`), and the scaled segment forms of
  the scatter-add. "Code generation of `SmallTensor.matVecMul` at a concrete scalar": not done, the entry proposes no declaration. The two
  statuses of the scatter-of-blocks entry are one line. The intro of the file now says that it is the Phase 2 work list with statuses.
- **No second definition.** For the 173 declaration names of the running list above (moved, new, or deleted), a scan of every declaration
  (`def`, `theorem`, `lemma`, `structure`, `class`, `abbrev`, `instance`, `inductive`, `opaque`) in `NumLean/**/*.lean` finds: 148 names with
  exactly one definition, at the file the list gives, and none for the deleted names (`getElem_reindex_of_fin'`, `getElem_reindex_to_fin'`,
  `getElem_sum_stensor`, `pow31_le_usizeSize`, `allRange`, `countPointers*`, `gatherIndices*`, `bounded_gatherIndices`, `copyBlock`,
  `axpyBlock`, `BlockOp`, `scatterLoop`, `get_scatterLoop`, `get_copyBlock`, `get_axpyBlock`, `lookupComp`, `get_lookupComp`, `lookupTensor`,
  `getNat!_lookupComp`, `sortPermutation*`, `blockRead`, `blockWrites`, `getElem_blockRead`, `get_blockWrites`, `size_blockWrites`, `pushCold`,
  `gatherKernel` in `Gather.Internal`, `loop_eq_true_iff` of `allRange`). The other 25 short names have several definitions, and the full names
  (namespaces resolved) are all different: the tier-1 statement and its `Internal` dispatch (`Tensor.countOffsets`/`Tensor.Internal.countOffsets`,
  `getElem_countOffsets`, `offsetsValid_countOffsets`, `getElem_countOffsets_last`, `lt_countOffsets_iff`, `countOffsets_le_and_lt_iff`,
  `Tensor.gatherAt`/`Tensor.Internal.gatherAt`, `getElem_gatherAt`, `Tensor.radixSortAt?`/`Tensor.Internal.radixSortAt?` and its `_spec`), and
  unrelated declarations with the same last component (`Buffer.usize`/`IndexInteger.usize`, `toNat_usize`, `size_pushAt`, `ArrayType.size_uset`/
  `Buffer.size_uset`, `Tensor.LookupMap.comp`/`StableSortOf.comp`/`HTupleMap.comp`, `LookupMap.toTensor`/`SmallTensor.toTensor`,
  `Tensor.LookupMap.Internal.sourceAt`/`Tensor.Bucketed.sourceAt`, `Tensor.Internal.entry`/`IndexArray.Internal.entry`, `entry_map`,
  `CompressedPattern.segmentLength`/`Tensor.Ragged.segmentLength`, `Tensor.matrixEquiv_transpose`/`SmallTensor.matrixEquiv_transpose`/
  `CsrMatrix.matrixEquiv_transpose`, `Tensor.matVecMul_zero_left`/`SmallTensor.matVecMul_zero_left`, `IndexArray.Internal.gatherKernel`).
  `IndexInteger.allAdjacent.loop_eq_true_iff` stays with `allAdjacent`.
- **Public sparse API.** The headers (name, binders, type, after removing comments and attributes) of all 371 declarations of the 21 topic files
  that `NumLean/Sparse/` had at `13b3695` (`NumLean/Sparse/*.lean`, `Storage/IndexArray.lean`, `Storage/IndexArrayLemmas.lean`, and `Sparse/Gather.lean`
  as `Tensor/Gather.lean`) were compared with the current ones by a script (`git show 13b3695:<old>` against the current file, namespaces
  resolved): none is gone and none changed. `Tensor/Gather.lean` has five declarations that the old `Sparse/Gather.lean` had not (`Tensor.gather` and `Tensor.getElem_gather`, which master's file already had, and the new `IndexArray.gather`, `IndexArray.getElem_gather`, `IndexArray.Bounded.gather`). `git diff -M 13b3695` of those files
  changes only imports, docstrings and proofs. No exception.
- **Trusted code.** `scripts/check_trusted_sparse.py` now also scans the files that Phase 2 created from sparse code (`PHASE2_FILES` and
  `PHASE2_DIRS`: `Tensor/Compressed*.lean`, `Tensor/Internal/Compressed/`, `Tensor/Internal/GatherAt/`, `CountOffsets*`, `IndexArrayGather`,
  `LookupMapRead`, `RadixSort*`, `Tensor/RadixSort.lean`, `Interface/ArrayTypeScatter*.lean`, `SmallTensor/Internal/HasFlatReprLemmas.lean`, the three new
  `Mathlib/` files). It exits 0, also with `--all`; the only site is still `unsafeStorage` in `Storage/Internal/IndexArray/Raw.lean`. For the
  other files of `git diff 13b3695 -- NumLean` (the 130 files added, renamed or changed), the sites
  (`unsafe`, `unsafeCast`, `implemented_by`, `extern`, `lcProof`, comments and strings removed, by the checker's own scanner) of the new version
  are not more than those of the old version, for each file: none added. The word `lcProof` or `implemented_by` appears in four added docstring lines
  that say that there is none.
- **IR tests.** `git diff 13b3695 -- 'Tests/Sparse/*IR.lean' Tests/Sparse/DispatchCheck.lean` changes only names that the list above renames or
  deletes, docstring paths, and the `allRange` probe calls of s3; every assertion is the same: `CompressedIR.lean` (`countPointers*` → `countOffsets*`,
  `countLoop`/`prefixLoop` namespace, `gatherIndices*` → `IndexArray.Internal.gather*` with the probe `gatherProbe x perm`, `sortPermutation` →
  `radixSortAt?`, `Gather.Internal.gatherKernel` → `Tensor.Internal.gatherAtKernel`), `CooTensorIR.lean` (`sortPermutationStorage` →
  `radixSortStorage`, `bucketPass`, `sortPermutation`), `SparseMatrixSubmatrixIR.lean` (the two `named` strings), `IndexArrayIR.lean` (the bodies of
  `below32`, `below64`, and `IndexArray.Internal.toNat_toUSize_of_lt` → `USize.toNat_toUSize_of_lt` in two proofs), `GatherIR.lean`,
  `SparseVectorIR.lean`, `DispatchCheck.lean` (docstring paths and one comment). `BlockMatrixProductIR.lean`, `SparseMatrixProductIR.lean` and
  `SparseMatrixDiagonalIR.lean` and `SparseMatrixSymmetryIR.lean` are unchanged. (s14 changed no test file.)
- **Build and tests.** `lake build NumLeanAll Tests` and `lake test` pass with no new warning (results in the answer of the step). The
  benchmarks of the exit criterion are not run in this step.

**The gated benchmark runs (s16).**

Tree: commit `d3e691a` (the end of s15), clean except for the three `perf/kernels/` files the runs append to. Each benchmark: `scripts/bench_<name>.sh --rounds 8`
(CPU 11, load gate at its defaults), one benchmark at a time on the machine, which is shared with other sessions (load average 2 to 4 during the runs).
Six lines were appended in all: `spmv` ×2, `bsrmv` ×2, `select` ×2 (the first set, then a rerun of each). Ratio of Lean to C (median of the rounds), budget 1.5.
The Phase 1 numbers are those of section 5 (`fe0191d`).

| kernel | Phase 1 (`fe0191d`) | run 1 | run 2 (rerun) |
| --- | --- | --- | --- |
| `csr_matvec_laplace5_i32` | 1.022 | 1.193 (ungated) | **1.085** |
| `csr_matvec_laplace5_i64` | 1.049 | 1.273 (ungated) | **1.147** |
| `csr_vecmat_laplace5_i32` | 1.133 | 1.351 (ungated) | **1.218** |
| `csr_vecmat_laplace5_i64` | 1.135 | 1.379 (ungated) | **1.244** |
| `csr_matvec_random10_i32` | 1.066 | 1.063 (ungated) | **1.027** |
| `csr_matvec_random10_i64` | 1.017 | 1.055 (ungated) | **1.039** |
| `csr_vecmat_random10_i32` | 1.012 | 1.175 (ungated) | **0.963** |
| `csr_vecmat_random10_i64` | 1.029 | 1.110 (ungated) | **1.086** |
| `bsr3_matvec_laplace5_i32` | 1.462 | **1.544 (over)** | **1.432** |
| `bsr3_matvec_laplace5_i64` | 1.347 | 1.402 | **1.377** |
| `bsr3_vecmat_laplace5_i32` | 1.202 | 1.187 | **1.169** |
| `bsr3_vecmat_laplace5_i64` | 1.407 | 1.400 | **1.337** |
| `csr_diagonal_laplace5_i32` | 1.950 | 1.993 | 2.159 |
| `csr_diagonal_laplace5_i64` | 1.616 | 1.698 | 1.841 |
| `csr_submatrix_ff_laplace5_i32` | 1.803 | 2.105 | 2.161 |
| `csr_submatrix_ff_laplace5_i64` | 1.820 | 1.990 | 1.924 |
| `csr_submatrix_fc_laplace5_i32` | 1.709 | 1.797 | 1.584 |
| `csr_submatrix_fc_laplace5_i64` | 1.631 | 1.637 | 1.498 |

- **`spmv`: within budget.** Run 1 was **ungated** (`gated: false`, 6 of 8 rounds gated, load_max 6.67: another session was running); it does not settle the budget
  and is not quoted as a result. Its ratios are higher (1.19 to 1.38 on the Laplace kernels) than in either gated run, with a C side that was also faster, which is what
  a loaded machine does. The rerun is gated (8 of 8, load_max 4.22) and all eight ratios are at most 1.244 (`ok`), the same range as Phase 1 (1.01 to 1.14) up to
  the Laplace kernels, which are 0.06 to 0.11 higher; their absolute Lean times are lower than in Phase 1 (4.57 against 4.95 ms for `matvec_laplace5_i32`), so the rise is the C baseline
  (4.19 against 4.76 ms) and the machine, not the kernel.
- **`bsrmv`: within budget.** Run 1 (gated, load_max 3.62) had `bsr3_matvec_laplace5_i32` at 1.544, over 1.5, with a C baseline of 24.9 ms (Phase 1: 23.9 ms) and a Lean time
  of 38.9 ms (Phase 1: 32.8 ms), so it was a slow Lean round set; the other three were within. The rerun (gated, load_max 2.62) is within budget: 1.432, 1.377, 1.169, 1.337, all at or below
  the Phase 1 ratios (1.462, 1.347, 1.202, 1.407) except `bsr3_matvec_laplace5_i64` (+0.03). As the goal says, the over-budget kernel was rerun once and passes, so no IR comparison with `13b3695`
  was made. The BSR kernels changed in this phase only through `SmallTensor.ureadFlat` and `uwriteFlat` (s11), and `BlockMatrixProductIR` passes unchanged.
- **`select`: over budget as before (decision 6), no regression found.** Both runs gated, 8 of 8 (load_max 2.32 and 2.80); all six kernels over 1.5 in run 1, five of six in run 2.
  The ratios of both runs are inside or at the edge of the run-to-run noise of the two earlier records (1.53 to 2.09 over the kernels, and 1.62 to 1.95 at Phase 1):
  run 1 has 1.64 to 2.11 and run 2 has 1.50 to 2.16. Three values are above 2.09: `ff_i32` 2.105 and 2.161 and `diagonal_i32` 2.159. These are ratios, and the Lean times behind
  them are **not** higher than at Phase 1: `ff_i32` 43.9 ms at Phase 1, 37.8 and 41.0 ms now; `ff_i64` 47.8, 39.4, 43.7; `diagonal_i32` 6.65, 5.91, 6.21; `diagonal_i64` 6.76, 6.24, 6.38;
  `fc_i32` 14.4, 11.9, 13.2; `fc_i64` 15.3, 12.9, 14.5. The C baselines moved more than the Lean side (`ff_i32` 22.7 ms at Phase 1, 19.0 and 20.9 ms now: the C loop is
  10 to 17 % faster in these runs), and they differ by up to 10 % between the two runs of this step on the same tree. So the rise of the ratio comes from the C side, not from a
  slower kernel. I did not compare the IR with `13b3695`: no Lean time rose, and every IR assertion of the select kernels (`SparseMatrixSubmatrixIR`, `SparseMatrixDiagonalIR`) passes unchanged.
  If Tomáš wants a stricter check than the ratio (for example the Lean time alone, or an interleaved run against a build of `13b3695`), that is a separate run.

#### 6. Left to Phase 3

- **Docstrings that name NumLeanSparse paths.** `grep -rl NUMLEAN_GAPS NumLean Tests Benchmarks` finds 16 files that say "(`NUMLEAN_GAPS.md`)", a file of the package that is not in this repository; the content is `ai/notes/sparse_merge_gaps.md`. A search for the old relative paths
  (`Internal/IndexArray/`, `Internal/Gather/`, `Compressed/Fold`, `Pattern`, `Reindex`, `ConversionKernels`, `GatherIndices`, `CountPointers`, `Internal/CooTensor/Sort`, `Sparse/IndexArray`) in docstrings finds 32 files whose text still names a Phase 1 location; the moved
  files and the running list above give the new ones. No file names `NumLeanSparse`.
- **`AGENTS.md`** matches `scripts/lint-layout.sh --agents`, but `Sparse/` is still one heading plus `Internal/` counts, and the new files of `Storage/`, `Tensor/` and `Interface/` are in it only by their headings: Phase 3 checks that the module docstrings
  read as the Phase 3 text asks and that `NumLean/README.md` gets the section on the sparse formats.
- **The archived plan notes**: `sparse_first_pass_plan.md`, `sparse_fem_support_plan.md` and `sparse_kernel_definitions_plan.md` (Phase 3 text), with the `Workflow-archived` line.
- **The downstream mapping** of Phase 3 is sections 1 and 2 above, on top of the Phase 1 mapping; SciLeanFEM imports `NumLean` or `NumLean.Sparse.*`.
- **Deferred by decision 8** to the index-storage unification (decision 5): the nine `Ragged`-over-`IndexArray` entries of the gap file, the scaled segment forms of the scatter-add, and a rebasing of `bucketCounts`.
- **Noted by the Phase 2 gate (not blocking).** `foldl_write_of_eq`, `foldl_write_of_forall_ne`, `foldl_update_of_eq`, `foldl_update_of_forall_ne` and `obs_foldl_eq_foldl` are pure `Fin.foldl` lemmas, but they sit in the root namespace `NumLean`
  in `Loop/Internal/RcoNative.lean` (s3), not in `NumLean/Mathlib/Data/Fin/Foldl.lean`; there `Fin.foldl_ite_eq` is a special case of `foldl_write_of_eq`. They are tier-3 helpers with all uses switched. Phase 3 may move them
  to `Mathlib/Data/Fin/Foldl.lean` (under `Fin.`) and derive `Fin.foldl_ite_eq` from `foldl_write_of_eq`, if that is done by `scripts/mv`-style renames with every use switched and no statement changed; otherwise it stays. **Done in Phase 3 (s4):** the five lemmas are `Fin.obs_foldl_eq_foldl`, `Fin.foldl_write_of_eq`, `Fin.foldl_write_of_forall_ne`, `Fin.foldl_update_of_eq`, `Fin.foldl_update_of_forall_ne` in `Mathlib/Data/Fin/Foldl.lean`, and `Fin.foldl_ite_eq` is derived from `Fin.foldl_write_of_eq` (Phase 3 record, sections 2 and 4).
- **Gate verdict on the benchmarks.** `spmv` and `bsrmv` are within budget in the gated reruns (s16). `select` (decision 6) has `ff_i32` 2.105 and 2.161 and `diagonal_i32` 2.159 over its Phase 1 range, but its Lean times are below Phase 1 and
  the Lean median over the C median rises only about 3 %, so the gate accepts the judgment of section 5 that this is the C side and not a regression. The gate relied on s15 for `lake test` and `check_trusted_sparse.py` (nothing but notes and
  `perf/` changed after s15).


## Phase 3: Documentation and close [done]

- `NumLean/README.md` gets a short section on sparse formats (what exists, where); the module docstrings of
  `NumLean/Sparse/` and of the moved files name NumLean paths, not NumLeanSparse ones; `AGENTS.md` matches
  `scripts/lint-layout.sh --agents`.
- The package's plan notes are copied for reference as `ai/notes/sparse_first_pass_plan.md`,
  `ai/notes/sparse_fem_support_plan.md` and `ai/notes/sparse_kernel_definitions_plan.md`, each with a
  `Workflow-archived: merged from NumLeanSparse 2026-11-17, kept as a record` line so that they are not run.
- Phase 3 also takes the items of "6. Left for Phase 3" of the Phase 2 record (the `NUMLEAN_GAPS.md` and Phase 1 path
  citations in docstrings, the optional move of the `Fin.foldl` scatter lemmas to `Mathlib/Data/Fin/Foldl.lean`).
- The record of this plan lists, for downstream: the module mapping (from Phase 1, updated by Phase 2's moves),
  every renamed or deleted declaration, and what SciLeanFEM's bump needs (import `NumLean` or `NumLean.Sparse.*`
  instead of `NumLeanSparse.*`).

**Exit criterion:** `lake build NumLeanAll Tests`, `lake test`, `scripts/lint-layout.sh` pass; README section and
docstrings checked by the gate; the downstream mapping is complete.

### Phase 3 record

This is the record for downstream (SciLeanFEM and anyone who imported NumLeanSparse), now at the final names of Phase 7: sections 1, 2 and 3 are written against the tree after Phases 4 to 7 and the port to master's layout, from NumLeanSparse `64d8dbb`. Where it differs from the text of Phase 3 above, this record wins.

#### 1. Module mapping (NumLeanSparse `64d8dbb` → final modules)

One line for every module of NumLeanSparse at `64d8dbb`, with its target at the final tree (Phase 7). The lines are composed from this record's table of Phase 3 (Phase 1 section 1 with the moves and deletions of Phase 2) and the later changes of the files: the port to master's layout (decision 11: `93447a7`, `04278ba`; `git diff -M --name-status 010fb117 HEAD -- NumLean Tests` for the renames and deletions) and section 3 of the records of Phases 4, 5, 6 and 7, which also give the merges that rename detection misses (`Operations`, `LinAlg`, the internal splits and merges). They were generated by a script kept outside the repository, not typed. A module that is deleted names the modules that hold its declarations and the section of the record that lists them; the declarations themselves are in section 2 and in sections 1 and 2 of the later records. Where a module is split or merged, every module that took part of it is a target. A tier-1 target is followed by its lemma file when it has one and NumLeanSparse had no separate lemma module for it: since decision 11 the theorems of the module are there.

The library (117 modules):

- `NumLeanSparse` → `NumLean.Sparse`
- `NumLeanSparse.BlockMatrixProduct` → `NumLean.Sparse.LinAlg`, `NumLean.Sparse.LinAlgLemmas`
- `NumLeanSparse.CooTensor` → `NumLean.Sparse.CooTensor`
- `NumLeanSparse.CooTensorLemmas` → `NumLean.Sparse.CooTensorLemmas`
- `NumLeanSparse.CscMatrix` → `NumLean.Sparse.CscMatrix`
- `NumLeanSparse.CscMatrixLemmas` → `NumLean.Sparse.CscMatrixLemmas`
- `NumLeanSparse.CsrCscConversion` → `NumLean.Sparse.Operations`, `NumLean.Sparse.OperationsLemmas`
- `NumLeanSparse.CsrMatrix` → `NumLean.Sparse.CsrMatrix`
- `NumLeanSparse.CsrMatrixLemmas` → `NumLean.Sparse.CsrMatrixLemmas`
- `NumLeanSparse.Gather` → deleted; its declarations are in `NumLean.Tensor.Indirect`, `NumLean.Tensor.IndirectLemmas` (Phase 2 record 2.7)
- `NumLeanSparse.IndexArray` → `NumLean.Storage.IndexArray`
- `NumLeanSparse.IndexArrayLemmas` → `NumLean.Storage.IndexArrayLemmas`
- `NumLeanSparse.Internal.BlockMatrixProduct.Expand` → `NumLean.Sparse.Internal.BlockProduct.Expand`
- `NumLeanSparse.Internal.BlockMatrixProduct.ExpandSpec` → `NumLean.Sparse.Internal.BlockProduct.Expand`
- `NumLeanSparse.Internal.BlockMatrixProduct.Kernels` → `NumLean.Sparse.Internal.BlockProduct.RowKernels`
- `NumLeanSparse.Internal.BlockMatrixProduct.KernelsSpec` → `NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec`
- `NumLeanSparse.Internal.BlockMatrixProduct.Layout` → deleted; its declarations are in `NumLean.SmallTensor.Convert` (Phase 2 record 2.2)
- `NumLeanSparse.Internal.BlockMatrixProduct.RowDispatch` → `NumLean.Sparse.Internal.BlockProduct.RowDispatch`
- `NumLeanSparse.Internal.BlockMatrixProduct.ScatterDispatch` → `NumLean.Sparse.Internal.BlockProduct.ScatterDispatch`
- `NumLeanSparse.Internal.BlockMatrixProduct.ScatterKernels` → `NumLean.Sparse.Internal.BlockProduct.ScatterKernels`
- `NumLeanSparse.Internal.BlockMatrixProduct.ScatterKernelsSpec` → `NumLean.Sparse.Internal.BlockProduct.ScatterKernelsSpec`
- `NumLeanSparse.Internal.BlockMatrixProduct.Spec` → `NumLean.Sparse.Internal.BlockProduct.FoldLaws`
- `NumLeanSparse.Internal.BlockMatrixProduct.StepSpec` → `NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec`
- `NumLeanSparse.Internal.Compressed.Algebra` → deleted; its declarations are in `NumLean.Tensor.Compressed`, `NumLean.Tensor.CompressedLemmas` (Phase 6 record 3, s6)
- `NumLeanSparse.Internal.Compressed.CompressByInner` → `NumLean.Sparse.Internal.Compressed.Kernels`, `NumLean.Sparse.Internal.Compressed.KernelsSpec`, `NumLean.Sparse.Internal.Compressed.Dispatch`
- `NumLeanSparse.Internal.Compressed.CompressByInnerFormula` → `NumLean.Sparse.Internal.Compressed.Formula`
- `NumLeanSparse.Internal.Compressed.CompressByInnerSpec` → `NumLean.Sparse.Internal.Compressed.Formula`
- `NumLeanSparse.Internal.Compressed.ConversionKernels` → deleted; its declarations are in `NumLean.Tensor.Internal.IndexArrayGather` (Phase 2 record 2.7)
- `NumLeanSparse.Internal.Compressed.CountPointers` → deleted; its declarations are in `NumLean.Tensor.Internal.CountOffsets`, `NumLean.Tensor.Internal.CountOffsetsDispatch` (Phase 2 record 2.5)
- `NumLeanSparse.Internal.Compressed.CountPointersSpec` → `NumLean.Tensor.Internal.CountOffsetsSpec`
- `NumLeanSparse.Internal.Compressed.Fold` → `NumLean.Tensor.CompressedLemmas` (its content is in `NumLean.Tensor.CompressedLemmas` and `NumLean.Tensor.Compressed`; Phase 2 record 2.6)
- `NumLeanSparse.Internal.Compressed.GatherIndices` → deleted; its declarations are in `NumLean.Tensor.Internal.IndexArrayGather`, `NumLean.Tensor.Indirect`, `NumLean.Tensor.IndirectLemmas` (Phase 2 record 2.7)
- `NumLeanSparse.Internal.Compressed.Kernels` → `NumLean.Tensor.Internal.Compressed.Kernels`
- `NumLeanSparse.Internal.Compressed.Linear` → `NumLean.Sparse.Internal.Compressed.Linear`
- `NumLeanSparse.Internal.Compressed.Pattern` → `NumLean.Tensor.Compressed`
- `NumLeanSparse.Internal.Compressed.PatternLemmas` → deleted; its declarations are in `NumLean.Tensor.CompressedLemmas` (Phase 2 record 2.6)
- `NumLeanSparse.Internal.Compressed.Pointers` → deleted; its declarations are in `NumLean.Tensor.Internal.CountOffsets` (Phase 2 record 2.5)
- `NumLeanSparse.Internal.Compressed.Positions` → `NumLean.Tensor.Internal.Compressed.Dispatch`
- `NumLeanSparse.Internal.Compressed.PositionsSpec` → `NumLean.Tensor.Internal.Compressed.KernelsSpec`
- `NumLeanSparse.Internal.Compressed.Raw` → deleted; its declarations are in `NumLean.Tensor.Compressed`, `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` (its theorems are in the lemma files of the three; Phase 4 record 3, s17)
- `NumLeanSparse.Internal.Compressed.Reindex` → deleted; its declarations are deleted and the uses take `Tensor.getElem_reindex_of_fin` and `Tensor.getElem_reindex_to_fin` of `NumLean.Tensor.BasicLemmas` (Phase 2 record 2.2)
- `NumLeanSparse.Internal.Compressed.SearchSegment` → `NumLean.Tensor.Internal.Compressed.SearchSegment`
- `NumLeanSparse.Internal.Compressed.Segment` → `NumLean.Sparse.Internal.Compressed.Segment`
- `NumLeanSparse.Internal.Compressed.SegmentLoop` → `NumLean.Tensor.Internal.Compressed.SegmentLoop`
- `NumLeanSparse.Internal.CooTensor.Compress` → `NumLean.Sparse.Internal.CooTensor.CompressFormula`
- `NumLeanSparse.Internal.CooTensor.CompressDispatch` → `NumLean.Sparse.Internal.CooTensor.CompressDispatch`
- `NumLeanSparse.Internal.CooTensor.CompressKernel` → `NumLean.Sparse.Internal.CooTensor.KernelsSpec`
- `NumLeanSparse.Internal.CooTensor.Kernels` → `NumLean.Sparse.Internal.CooTensor.Kernels`
- `NumLeanSparse.Internal.CooTensor.RunsSpec` → `NumLean.Sparse.Internal.CooTensor.KernelsSpec`
- `NumLeanSparse.Internal.CooTensor.Sort` → `NumLean.Tensor.Internal.RadixSort`
- `NumLeanSparse.Internal.CooTensor.SortSpec` → `NumLean.Tensor.Internal.RadixSortSpec`
- `NumLeanSparse.Internal.CooTensor.ToDense` → `NumLean.Sparse.Internal.CooTensor.ToDenseFormula`
- `NumLeanSparse.Internal.CooTensor.ToDenseSpec` → `NumLean.Sparse.Internal.CooTensor.KernelsSpec`, `NumLean.Sparse.Internal.CooTensor.ToDenseDispatch`
- `NumLeanSparse.Internal.CscMatrix.Coo` → deleted; its only theorem, `CompressedPattern.Lemmas.getElem_columnMajor_eq_swap`, was deleted with its one use (`toCoo_eq_transpose` is `rfl` now; Phase 4 record 3, s14)
- `NumLeanSparse.Internal.CscMatrix.ToDense` → `NumLean.Sparse.Internal.CscMatrix.Dispatch`
- `NumLeanSparse.Internal.CsrMatrix.Construct` → `NumLean.Sparse.Internal.CsrMatrix.Linear`
- `NumLeanSparse.Internal.CsrMatrix.ToDense` → `NumLean.Sparse.Internal.CsrMatrix.Linear`
- `NumLeanSparse.Internal.Gather.GatherAt` → `NumLean.Tensor.Internal.GatherAt.Dispatch`
- `NumLeanSparse.Internal.Gather.Kernels` → `NumLean.Tensor.Internal.GatherAt.Kernels`
- `NumLeanSparse.Internal.Gather.Spec` → `NumLean.Tensor.Internal.GatherAt.KernelsSpec`
- `NumLeanSparse.Internal.IndexArray.Dispatch` → `NumLean.Storage.Internal.IndexArray.WithStorage`
- `NumLeanSparse.Internal.IndexArray.IndexInteger` → `NumLean.Storage.IndexInteger`
- `NumLeanSparse.Internal.IndexArray.IndexIntegerLemmas` → `NumLean.Storage.IndexIntegerLemmas`
- `NumLeanSparse.Internal.IndexArray.Kernels` → `NumLean.Storage.Internal.IndexArray.Kernels`, `NumLean.Storage.Internal.IndexArray.KernelsSpec`, `NumLean.Storage.Internal.IndexArray.Formula`, `NumLean.Storage.Internal.IndexArray.Dispatch`, `NumLean.Storage.Internal.IndexArray.Adjacent`
- `NumLeanSparse.Internal.IndexArray.Predicates` → `NumLean.Storage.Internal.IndexArray.Formula`
- `NumLeanSparse.Internal.IndexArray.Raw` → `NumLean.Storage.Internal.IndexArray.Raw`
- `NumLeanSparse.Internal.IndexArray.Search` → `NumLean.Storage.Internal.IndexArray.Formula`
- `NumLeanSparse.Internal.IndexArray.Storage` → `NumLean.Storage.Internal.IndexArray.Storage`
- `NumLeanSparse.Internal.IndexArray.USize` → deleted; its declarations are in `NumLean.Mathlib.Data.UInt` (Phase 2 record 2.1)
- `NumLeanSparse.Internal.SparseMatrixDiagonal.Dispatch` → `NumLean.Sparse.Internal.Diagonal.Dispatch`
- `NumLeanSparse.Internal.SparseMatrixDiagonal.Kernel` → `NumLean.Sparse.Internal.Diagonal.Kernels`
- `NumLeanSparse.Internal.SparseMatrixDiagonal.KernelSpec` → `NumLean.Sparse.Internal.Diagonal.KernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixMathlib.TensorEquiv` → deleted; its declarations are in `NumLean.Tensor.LinAlgLemmas` (Phase 2 record 2.2)
- `NumLeanSparse.Internal.SparseMatrixProduct.Kernels` → `NumLean.Sparse.Internal.Product.RowKernels`
- `NumLeanSparse.Internal.SparseMatrixProduct.KernelsSpec` → `NumLean.Sparse.Internal.Product.RowKernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixProduct.MatrixDispatch` → `NumLean.Sparse.Internal.Product.MatrixDispatch`
- `NumLeanSparse.Internal.SparseMatrixProduct.MatrixKernels` → `NumLean.Sparse.Internal.Product.MatrixKernels`
- `NumLeanSparse.Internal.SparseMatrixProduct.MatrixKernelsSpec` → `NumLean.Sparse.Internal.Product.MatrixKernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixProduct.RowDispatch` → `NumLean.Sparse.Internal.Product.RowDispatch`
- `NumLeanSparse.Internal.SparseMatrixProduct.ScatterDispatch` → `NumLean.Sparse.Internal.Product.ScatterDispatch`
- `NumLeanSparse.Internal.SparseMatrixProduct.ScatterKernels` → `NumLean.Sparse.Internal.Product.ScatterKernels`
- `NumLeanSparse.Internal.SparseMatrixProduct.ScatterKernelsSpec` → `NumLean.Sparse.Internal.Product.ScatterKernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixProduct.Spec` → `NumLean.Sparse.Internal.Product.FoldLaws`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Assembly` → `NumLean.Sparse.Internal.Submatrix.Assembly`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Dispatch` → `NumLean.Sparse.Internal.Submatrix.Dispatch`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Formula` → `NumLean.Sparse.Internal.Submatrix.Formula`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Kernel` → `NumLean.Sparse.Internal.Submatrix.Kernels`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.KernelSpec` → `NumLean.Sparse.Internal.Submatrix.KernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Rank` → `NumLean.Sparse.Internal.Submatrix.Rank`
- `NumLeanSparse.Internal.SparseMatrixSubmatrix.Segments` → `NumLean.Sparse.Internal.Submatrix.Segments`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.Dispatch` → `NumLean.Sparse.Internal.Symmetry.Dispatch`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.Kernels` → `NumLean.Sparse.Internal.Symmetry.Kernels`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.KernelsSpec` → `NumLean.Sparse.Internal.Symmetry.KernelsSpec`
- `NumLeanSparse.Internal.SparseMatrixSymmetry.Spec` → `NumLean.Sparse.Internal.Symmetry.FoldLaws`
- `NumLeanSparse.Internal.SparseVector.Add` → `NumLean.Sparse.Internal.SparseVector.MergeFormula`
- `NumLeanSparse.Internal.SparseVector.Algebra` → deleted; its declarations are in `NumLean.Storage.HasFlatRepr.Lawful` (Phase 4 record 3)
- `NumLeanSparse.Internal.SparseVector.AxpySpec` → `NumLean.Sparse.Internal.SparseVector.AxpyDispatch`
- `NumLeanSparse.Internal.SparseVector.Dot` → `NumLean.Sparse.Internal.SparseVector.Dot`
- `NumLeanSparse.Internal.SparseVector.Kernels` → `NumLean.Sparse.Internal.SparseVector.Kernels`
- `NumLeanSparse.Internal.SparseVector.Merge` → `NumLean.Sparse.Internal.SparseVector.MergeKernels`
- `NumLeanSparse.Internal.SparseVector.MergeDispatch` → `NumLean.Sparse.Internal.SparseVector.MergeDispatch`
- `NumLeanSparse.Internal.SparseVector.MergeSpec` → `NumLean.Sparse.Internal.SparseVector.MergeKernelsSpec`
- `NumLeanSparse.Internal.SparseVector.OfDense` → `NumLean.Sparse.Internal.SparseVector.OfDenseFormula`
- `NumLeanSparse.Internal.SparseVector.OfDenseSpec` → `NumLean.Sparse.Internal.SparseVector.KernelsSpec`, `NumLean.Sparse.Internal.SparseVector.OfDenseDispatch`
- `NumLeanSparse.Internal.SparseVector.ScatterSpec` → `NumLean.Sparse.Internal.SparseVector.KernelsSpec`
- `NumLeanSparse.Internal.SparseVector.ToDense` → `NumLean.Sparse.Internal.SparseVector.ToDenseDispatch`
- `NumLeanSparse.Internal.SparseVector.Union` → deleted; its declarations are in `NumLean.Sparse.SparseVector.Pattern`, `NumLean.Sparse.Internal.SparseVector.MergeFormula` (`decideMem`, `sortedLT_toList` and `eq_of_mem` moved to `Pattern`, the rest of the merge model into `MergeFormula`; Phase 5 record 3, s19)
- `NumLeanSparse.SparseMatrixDiagonal` → `NumLean.Sparse.Operations`, `NumLean.Sparse.OperationsLemmas`
- `NumLeanSparse.SparseMatrixMathlib` → `NumLean.Sparse.Bridge.Matrix`
- `NumLeanSparse.SparseMatrixMathlibLemmas` → `NumLean.Sparse.Bridge.PosDef`
- `NumLeanSparse.SparseMatrixProduct` → `NumLean.Sparse.LinAlg`, `NumLean.Sparse.LinAlgLemmas`
- `NumLeanSparse.SparseMatrixSubmatrix` → `NumLean.Sparse.Operations`, `NumLean.Sparse.OperationsLemmas`
- `NumLeanSparse.SparseMatrixSymmetry` → `NumLean.Sparse.Operations`
- `NumLeanSparse.SparseMatrixSymmetryLemmas` → `NumLean.Sparse.OperationsLemmas`
- `NumLeanSparse.SparseVector` → `NumLean.Sparse.SparseVector`
- `NumLeanSparse.SparseVectorLemmas` → `NumLean.Sparse.SparseVectorLemmas`
- `NumLeanSparse.SparseVectorPattern` → `NumLean.Sparse.SparseVector.Pattern`, `NumLean.Sparse.SparseVector.PatternLemmas`

The tests (51 modules):

- `NumLeanSparseTests.BlockLayout` → `Tests.SmallTensor.BlockLayout`
- `NumLeanSparseTests.BlockLayoutRun` → `Tests.SmallTensor.BlockLayoutRun`
- `NumLeanSparseTests.BlockMatrixProduct` → `Tests.Sparse.BlockProduct`
- `NumLeanSparseTests.BlockMatrixProductIR` → `Tests.IR.BlockProductIR`
- `NumLeanSparseTests.BlockMatrixProductKernelsRun` → `Tests.Sparse.BlockProductKernelsRun`
- `NumLeanSparseTests.BlockMatrixProductRun` → `Tests.Sparse.BlockProductRun`
- `NumLeanSparseTests.CompressedConversionRun` → `Tests.Sparse.CompressedConversionRun`
- `NumLeanSparseTests.CompressedIR` → `Tests.IR.CompressedIR`
- `NumLeanSparseTests.CompressedKernelsRun` → `Tests.Tensor.CompressedKernelsRun`
- `NumLeanSparseTests.CompressedOpsRun` → `Tests.Sparse.CompressedOpsRun`
- `NumLeanSparseTests.CompressedPatternRun` → `Tests.Tensor.CompressedPatternRun`
- `NumLeanSparseTests.CompressedRawRun` → `Tests.Sparse.CompressedRawRun`
- `NumLeanSparseTests.CooTensor` → `Tests.Sparse.CooTensor`
- `NumLeanSparseTests.CooTensorCompressRun` → `Tests.Sparse.CooTensorCompressRun`
- `NumLeanSparseTests.CooTensorIR` → `Tests.IR.CooTensorIR`
- `NumLeanSparseTests.CooTensorRun` → `Tests.Sparse.CooTensorRun`
- `NumLeanSparseTests.CooTensorSortRun` → `Tests.Tensor.RadixSortRun`
- `NumLeanSparseTests.CscMatrix` → `Tests.Sparse.CscMatrix`
- `NumLeanSparseTests.CscMatrixRun` → `Tests.Sparse.CscMatrixRun`
- `NumLeanSparseTests.CsrMatrix` → `Tests.Sparse.CsrMatrix`
- `NumLeanSparseTests.CsrMatrixRun` → `Tests.Sparse.CsrMatrixRun`
- `NumLeanSparseTests.DispatchCheck` → `Tests.IR.DispatchCheck`
- `NumLeanSparseTests.GatherIR` → `Tests.IR.GatherIR`
- `NumLeanSparseTests.GatherRun` → `Tests.Tensor.GatherRun`
- `NumLeanSparseTests.IndexArray` → `Tests.Storage.IndexArray`
- `NumLeanSparseTests.IndexArrayIR` → `Tests.IR.IndexArrayIR`
- `NumLeanSparseTests.IndexArrayKernelsRun` → `Tests.Storage.IndexArrayKernelsRun`
- `NumLeanSparseTests.IndexArrayPredicatesRun` → `Tests.Storage.IndexArrayPredicatesRun`
- `NumLeanSparseTests.IndexArrayRun` → `Tests.Storage.IndexArrayRun`
- `NumLeanSparseTests.IndexArraySearchRun` → `Tests.Storage.IndexArraySearchRun`
- `NumLeanSparseTests.IndexIntegerRun` → `Tests.Storage.IndexIntegerRun`
- `NumLeanSparseTests.Main` → deleted; its declarations are in `Tests.lean` (its registrations are in `Tests.lean`, which calls each `run`)
- `NumLeanSparseTests.SegmentLoop` → `Tests.Tensor.CompressedSegmentLoop`
- `NumLeanSparseTests.SparseMatrixDiagonalIR` → `Tests.IR.SparseDiagonalIR`
- `NumLeanSparseTests.SparseMatrixDiagonalRun` → `Tests.Sparse.DiagonalRun`
- `NumLeanSparseTests.SparseMatrixMathlib` → `Tests.Sparse.Bridge`
- `NumLeanSparseTests.SparseMatrixProduct` → `Tests.Sparse.Product`
- `NumLeanSparseTests.SparseMatrixProductIR` → `Tests.IR.SparseProductIR`
- `NumLeanSparseTests.SparseMatrixProductKernelsRun` → `Tests.Sparse.ProductKernelsRun`
- `NumLeanSparseTests.SparseMatrixProductRun` → `Tests.Sparse.ProductRun`
- `NumLeanSparseTests.SparseMatrixSubmatrix` → `Tests.Sparse.Submatrix`
- `NumLeanSparseTests.SparseMatrixSubmatrixIR` → `Tests.IR.SparseSubmatrixIR`
- `NumLeanSparseTests.SparseMatrixSubmatrixRun` → `Tests.Sparse.SubmatrixRun`
- `NumLeanSparseTests.SparseMatrixSymmetryIR` → `Tests.IR.SparseSymmetryIR`
- `NumLeanSparseTests.SparseMatrixSymmetryRun` → `Tests.Sparse.SymmetryRun`
- `NumLeanSparseTests.SparseVector` → `Tests.Sparse.SparseVector`
- `NumLeanSparseTests.SparseVectorAddRun` → `Tests.Sparse.SparseVectorAddRun`
- `NumLeanSparseTests.SparseVectorIR` → `Tests.IR.SparseVectorIR`
- `NumLeanSparseTests.SparseVectorOpsRun` → `Tests.Sparse.SparseVectorOpsRun`
- `NumLeanSparseTests.SparseVectorRun` → `Tests.Sparse.SparseVectorRun`
- `NumLeanSparseTests.UnsafeStorage` → `Tests.Storage.UnsafeStorage`

Everything else, carried over from Phase 1 section 1:

- `NumLeanSparseTests` (the library root, which imported the compile-time modules) → `Tests.lean`.
- The `def main : IO Unit` of `NumLeanSparseTests.Main` became `NumLean.Tests.Sparse.run` (Phase 1), and the run-time test modules are registered in `Tests.lean`, whose `main` calls each `run` (`Tests/Sparse/Main.lean` no longer exists; its line is in the test list above).
- `NumLeanSparseBench.Main` → `Benchmarks.SparseBenchmark` (and `Benchmarks.SparseIndexBench` for the element access, built as `sparseIndexBench`).
- The executables: `numleansparsebench` → `sparseBenchmark` (`lean_exe` in `lakefile.lean`, run as `.lake/build/bin/sparseBenchmark`, or by `scripts/bench_sparse.sh <spmv|bsrmv|select|access>`); `numleansparsetests` → `lake test`.
- The namespaces `NumLeanSparseBench.*` → `Benchmarks.SparseBenchmark.*` (`Product`, `BlockProduct`, `Select`; they were `SparseMatrixProduct`, `BlockMatrixProduct` and `SparseMatrixSelect` until Phase 7).

New modules with no NumLeanSparse source (the list 'New modules' of Phase 2 section 1), at their final names:

- `NumLean.Interface.ArrayTypeScatter` → `NumLean.Storage.Scatter`
- `NumLean.Interface.ArrayTypeScatterLemmas` → `NumLean.Storage.ScatterLemmas`
- `NumLean.Mathlib.Data.Fintype.BigOperators`
- `NumLean.Mathlib.Data.Fintype.Fin`
- `NumLean.Mathlib.Data.List.Filter`
- `NumLean.SmallTensor.Internal.HasFlatReprLemmas`
- `NumLean.Tensor.Internal.Compressed.Entry`
- `NumLean.Tensor.Internal.CountOffsets`
- `NumLean.Tensor.Internal.CountOffsetsDispatch`
- `NumLean.Tensor.Internal.IndexArrayGather`
- `NumLean.Tensor.Internal.LookupMapRead`
- `NumLean.Tensor.RadixSort`
- `Tests.Storage.BufferUSize` → deleted in Phase 4 (record 3); its `pushAt` guards and `copyByPush` are in `Tests.Storage.BufferPushAt`
- `Tests.Tensor.TransposeBlocks`

Modules created in Phases 4 to 7 that have no NumLeanSparse source of their own:

- `NumLean.Sparse.Compressed` (Phase 6 s13: the compressed layout read as sparse vectors, declared in tier 1)
- `NumLean.Sparse.CompressedLemmas` (Phase 6 s13: its theorems)
- `NumLean.Sparse.Internal.SparseVector.Get` (Phase 5 s29: `v[i]` on machine words)
- `NumLean.Sparse.Internal.SparseVector.GetEntry` (Phase 6 s9: `get_eq_entry`)
- `NumLean.Sparse.Internal.SparseVector.Sorted` (Phase 6 s7: the sortedness facts of `SparseVector.Pattern`)
- `NumLean.Tensor.Internal.Compressed.Get` (Phase 5 s29: `A[i, j]` on machine words)
- `NumLean.Storage.Internal.IndexArray.Fit` (Phase 5 as `Fits`, renamed in Phase 7 s12: the size predicates of the index storage)
- `NumLean.Storage.Internal.Scatter` (Phase 6 s5: the scatter loops and their laws)
- `NumLean.Tensor.RadixSortLemmas` (Phase 6 s5: the theorems of `Tensor.radixSort?`)

A downstream import of `NumLeanSparse` becomes `import NumLean` (everything) or `import NumLean.Sparse` (the sparse topic, which imports every file of `NumLean/Sparse/`). An import of one module `NumLeanSparse.X` becomes the module or modules on its line above; where a module moved out of `NumLean/Sparse/` (Phase 2), or was merged (`Operations`, `LinAlg`), import the new module. The declaration names, from NumLeanSparse to the final ones, are in section 2. The test root `NumLeanSparseTests` becomes `Tests` (`Tests.lean`).

Check (a script outside the repository, run on this tree at the head of Phase 7). Counts: 117 library lines (15 keep their module name under `NumLean.Sparse.*`, 64 are renamed, merged or split within `NumLean.Sparse.*` by Phases 4 to 7, 23 moved out of `NumLean/Sparse/` by Phase 2, 15 are deleted: the 10 of Phase 3 and `Compressed.Algebra`, `Compressed.Raw`, `CscMatrix.Coo`, `SparseVector.Algebra` and `SparseVector.Union`) and 51 test lines (14 keep their module name, 36 are renamed or moved, 1 is deleted: `Main`); of the 50 tests that remain, 25 are in `Tests.Sparse.*`, 11 in `Tests.IR.*`, 7 in `Tests.Storage.*`, 5 in `Tests.Tensor.*` and 2 in `Tests.SmallTensor.*`. Every backticked target module is a file at `HEAD` (`Tests` is `Tests.lean`). The 79 files of `NumLean/Sparse/` and `NumLean/Sparse.lean` (counted together) are each the target of at least one line above, or are listed among the modules created in Phases 4 to 7 (an added lemma file is the target of the lines whose tier-1 module it follows); every one of the 25 files of `Tests/Sparse/` is the target of a test line; and every source module of NumLeanSparse is on exactly one line.

#### 2. Renamed and deleted declarations (NumLeanSparse `64d8dbb` → final names)

Phase 1 renamed nothing (Rule 1), so the names of NumLeanSparse `64d8dbb` are those of this repository at `13b3695`. The table has one line for every public library declaration of `64d8dbb` whose full name is not the same today, and for every one whose name is the same but which is no longer in a module that section 1 gives for its old module. A line is `` `old` → `new` (`module`; source) ``, or `` `old` → deleted; use `X` (source) `` with the declarations that do its work now, or `` `old` → deleted, no replacement (source) ``. Names without `NumLean.` belong to the namespaces of core, Batteries or Mathlib (`Fin`, `List`, `Nat`, `Option`, `USize`, `UInt64`). The source is the record that has the change: "Phase 2" is section 2 of the Phase 2 record, as the earlier version of this section wrote it out (2.1 to 2.13), and "Phase N sK" is step K of the record of Phase N (sections 1 and 2; the Phase 7 renames are appended to section 2 of the Phase 4 record). "`Lemmas`" is the move of theorems into `T.Lemmas` (decision 11): `T.foo` → `T.Lemmas.foo`, with a nested type below `Lemmas` (`SparseVector.Pattern.foo` → `SparseVector.Lemmas.Pattern.foo`, `IndexArray.Bounded.mono` → `IndexArray.Lemmas.Bounded.mono`); the steps that did it are Phase 4 s10, s13 and s15 and Phase 6 s3, s6, s7 and s12. A declaration that was renamed in several phases has one line, from its old name to its final one, and names the phases. Where a statement changed with the name, the record of the source says how. The names `CsrMatrix.Lemmas.getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul` (and the `CscMatrix` and block ones) are the sum laws today; the fold laws that had these names in NumLeanSparse are the `…_eq_foldSegment` and `…_eq_foldInner` lines below.

Left out:

- the 686 declarations whose name is unchanged and whose module today is one of the modules on the line of their old module in section 1, so section 1 gives their import;
- private declarations, generated ones (constructors named `mk`, `rec`, equation lemmas, anonymous instances) and the declarations that the merge added (they have no old name; Phase 2 section 2 and the later records list them);
- the tests (`NumLeanSparseTests.*`) and the benchmark (`NumLeanSparseBench.Main`): downstream does not import them. The renamed test declarations are in the records (Phase 3: `CompressedIRTests.countPointersProbe` → `countOffsetsProbe`, `gatherIndicesProbe` → `gatherProbe`; Phase 7: section 2 of the Phase 4 record, s12, and of the Phase 7 record, s4).

The table, 741 lines in the order of the old names:

- `Fin.foldl_add_eq_add_sum` → `Fin.foldl_add_eq_add_sum` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2: same name, another file)
- `NumLean.CompressedLayout.Internal.BlockWrites` → `NumLean.SmallTensor.BlockWrites` (`NumLean.SmallTensor.Internal.HasFlatRepr`; Phase 2)
- `NumLean.CompressedLayout.Internal.BlockWrites.andThen` → `NumLean.SmallTensor.BlockWrites.andThen` (`NumLean.SmallTensor.Internal.HasFlatRepr`; Phase 2)
- `NumLean.CompressedLayout.Internal.BlockWrites.run` → `NumLean.SmallTensor.BlockWrites.run` (`NumLean.SmallTensor.Internal.HasFlatRepr`; Phase 2: the field of `SmallTensor.BlockWrites`)
- `NumLean.CompressedLayout.Internal.BlockWrites.run_unrolledSum` → `NumLean.SmallTensor.BlockWrites.run_unrolledSum` (`NumLean.SmallTensor.Internal.HasFlatReprLemmas`; Phase 2)
- `NumLean.CompressedLayout.Internal.blockProductLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart` (Phase 5 s12: the segment walk with the step `blockStep`)
- `NumLean.CompressedLayout.Internal.blockRead` → `NumLean.SmallTensor.ureadFlat` (`NumLean.SmallTensor.Internal.HasFlatRepr`; Phase 2; any shape)
- `NumLean.CompressedLayout.Internal.blockRead_eq_getElem` → `NumLean.CompressedLayout.Internal.ureadFlat_eq_getElem` (`NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec`; Phase 2)
- `NumLean.CompressedLayout.Internal.blockScatterLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart` (Phase 5 s12: the segment walk with the step `blockScatterStep`)
- `NumLean.CompressedLayout.Internal.blockScatterSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart` (Phase 5 s12: the segment walk with the step `blockScatterStep`)
- `NumLean.CompressedLayout.Internal.blockSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart` (Phase 5 s12: the segment walk with the step `blockStep`)
- `NumLean.CompressedLayout.Internal.blockWrites` → `NumLean.SmallTensor.uwriteFlat` (`NumLean.SmallTensor.Internal.HasFlatRepr`; Phase 2; rank 1, `SmallTensor R h(m)`)
- `NumLean.CompressedLayout.Internal.bounded_gatherIndices` → `NumLean.IndexArray.Lemmas.Bounded.gather` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.Internal.countPointers_segment_iff_of_sort` → `NumLean.CompressedLayout.Internal.countOffsets_segment_iff_of_sort` (`NumLean.Sparse.Internal.Compressed.Formula`; Phase 2)
- `NumLean.CompressedLayout.Internal.entry_wrap_eq` → `NumLean.IndexArray.Internal.entry_wrap_eq` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.fit_of_blockProductKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s12)
- `NumLean.CompressedLayout.Internal.fit_of_blockScatterKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s12)
- `NumLean.CompressedLayout.Internal.fit_of_mirrorFoldKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s13)
- `NumLean.CompressedLayout.Internal.fit_of_rowMatrixKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.fit_of_scatterMatrixKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.fit_of_scatterProductKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s9)
- `NumLean.CompressedLayout.Internal.fit_of_segmentProductKernel_eq_some` → deleted; use `Option.dite_none_right_eq_some` (Phase 5 s10)
- `NumLean.CompressedLayout.Internal.gatherIndices` → `NumLean.IndexArray.Internal.gather` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2; no `bound` argument)
- `NumLean.CompressedLayout.Internal.gatherIndicesArray` → `NumLean.IndexArray.Internal.gatherArray` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.gatherIndicesArray_eq` → `NumLean.IndexArray.Internal.gatherArray_eq` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.gatherIndicesFormula` → `NumLean.IndexArray.Internal.gatherFormula` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.gatherIndices_eq` → `NumLean.IndexArray.Internal.gather_eq` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.gatherKernel` → `NumLean.IndexArray.Internal.gatherKernel` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2; generalised from `LookupMap n n` to `LookupMap m n`)
- `NumLean.CompressedLayout.Internal.gatherLoop` → `NumLean.IndexArray.Internal.gatherLoop` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2; generalised from `LookupMap n n` to `LookupMap m n`)
- `NumLean.CompressedLayout.Internal.gatherLoop_inv` → deleted; use `NumLean.IndexArray.Internal.toList_gatherLoop` (Phase 5 s6)
- `NumLean.CompressedLayout.Internal.getElem_blockRead` → `NumLean.SmallTensor.getElem_ureadFlat` (`NumLean.SmallTensor.Internal.HasFlatReprLemmas`; Phase 2)
- `NumLean.CompressedLayout.Internal.getElem_blockScatterSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.obs_segmentWalk_eq_foldInner`, `NumLean.CompressedLayout.Internal.getElem_blockScatterStep` (Phase 5 s12)
- `NumLean.CompressedLayout.Internal.getElem_blockSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.obs_segmentWalk_eq_foldSegment`, `NumLean.CompressedLayout.Internal.getElem_blockStep` (Phase 5 s12)
- `NumLean.CompressedLayout.Internal.getElem_blockWrites` → `NumLean.CompressedLayout.Internal.getElem_uwriteFlat_block` (`NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec`; Phase 2)
- `NumLean.CompressedLayout.Internal.getElem_eq_get_data` → `NumLean.Tensor.Lemmas.getElem_eq_get_data` (`NumLean.Tensor.Internal.Flat`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.Internal.getElem_gatherIndices` → `NumLean.IndexArray.Internal.getElem_gather` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.getElem_gatherKernel` → `NumLean.IndexArray.Internal.getElem_gatherKernel` (`NumLean.Tensor.Internal.IndexArrayGather`; Phase 2)
- `NumLean.CompressedLayout.Internal.get_blockWrites` → `NumLean.SmallTensor.get_uwriteFlat` (`NumLean.SmallTensor.Internal.HasFlatReprLemmas`; Phase 2)
- `NumLean.CompressedLayout.Internal.get_rowAxpyLoop` → deleted; use `NumLean.CompressedPattern.Internal.obs_segmentWalk_eq_foldSegment` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.get_scatterAxpyLoop` → deleted; use `NumLean.CompressedPattern.Internal.obs_segmentWalk_eq_foldInner` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.get_scatterSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.obs_segmentWalk_eq_foldInner` (Phase 5 s9)
- `NumLean.CompressedLayout.Internal.lt_countPointers_iff_of_sort` → `NumLean.CompressedLayout.Internal.lt_countOffsets_iff_of_sort` (`NumLean.Sparse.Internal.Compressed.Formula`; Phase 2)
- `NumLean.CompressedLayout.Internal.mirrorFoldLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalk`, `NumLean.CompressedLayout.Internal.mirrorFoldStep` (Phase 5 s13)
- `NumLean.CompressedLayout.Internal.mirrorSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkSegment`, `NumLean.CompressedLayout.Internal.mirrorFoldStep` (Phase 5 s13)
- `NumLean.CompressedLayout.Internal.mirrorSegmentLoop_eq_foldSegment` → deleted; use `NumLean.CompressedLayout.Internal.mirrorFoldKernel_eq`, `NumLean.CompressedPattern.Internal.segmentWalk_eq_foldl` (Phase 5 s13)
- `NumLean.CompressedLayout.Internal.rowAxpyLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart`, `NumLean.CompressedLayout.Internal.rowMatrixStep` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.rowMatrixLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart`, `NumLean.CompressedLayout.Internal.rowMatrixStep` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.scatterAxpyLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart`, `NumLean.CompressedLayout.Internal.scatterMatrixStep` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.scatterMatrixLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkStart`, `NumLean.CompressedLayout.Internal.scatterMatrixStep` (Phase 5 s11)
- `NumLean.CompressedLayout.Internal.scatterProductLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalk`, `NumLean.CompressedLayout.Internal.scatterProductStep` (Phase 5 s9)
- `NumLean.CompressedLayout.Internal.scatterSegmentLoop` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalkSegment`, `NumLean.CompressedLayout.Internal.scatterProductStep` (Phase 5 s9)
- `NumLean.CompressedLayout.Internal.size_blockWrites` → `NumLean.SmallTensor.size_uwriteFlat` (`NumLean.SmallTensor.Internal.HasFlatReprLemmas`; Phase 2)
- `NumLean.CompressedLayout.Internal.sorted_gatherIndices_of_sort` → `NumLean.CompressedLayout.Internal.sorted_gather_of_sort` (`NumLean.Sparse.Internal.Compressed.Formula`; Phase 2)
- `NumLean.CompressedLayout.Internal.stableSortOf_sortPermutation` → `NumLean.CompressedLayout.Internal.stableSortOf_radixSortAt?` (`NumLean.Sparse.Internal.Compressed.Formula`; Phase 2)
- `NumLean.CompressedLayout.Internal.toNat_mul_toUSize_add_le` → deleted, no replacement (Phase 4: inlined into its one use in `diagonalKernel`)
- `NumLean.CompressedLayout.Internal.toNat_mul_toUSize_of_le` → `USize.toNat_mul_toUSize_of_le` (`NumLean.Mathlib.Data.UInt`; Phase 4)
- `NumLean.CompressedLayout.compressByInner` → `NumLean.CompressedLayout.compressByInner` (`NumLean.Sparse.Compressed`; Phase 4 s13: same name, another file)
- `NumLean.CompressedLayout.entry_segment` → `NumLean.CompressedLayout.Internal.entry_segment` (`NumLean.Sparse.Internal.Compressed.Segment`; Phase 4 s13)
- `NumLean.CompressedLayout.foldInner_add_eq_sum` → `NumLean.CompressedLayout.Lemmas.foldInner_add_eq_sum` (`NumLean.Tensor.CompressedLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.foldSegment_add_eq_sum` → `NumLean.CompressedLayout.Lemmas.foldSegment_add_eq_sum` (`NumLean.Tensor.CompressedLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.getElem_segment` → `NumLean.CompressedLayout.Lemmas.getElem_segment` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.getElem_segmentValues` → `NumLean.CompressedLayout.Lemmas.getElem_segmentValues` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_addSamePattern` → `NumLean.CompressedLayout.Lemmas.get_addSamePattern` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_compressByInner` → `NumLean.CompressedLayout.Lemmas.get_compressByInner` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_eq_getElem_toLinear` → `NumLean.CompressedLayout.Lemmas.get_eq_getElem_toLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_eq_zero_of_not_mem` → `NumLean.CompressedLayout.Lemmas.get_eq_zero_of_not_mem` (`NumLean.Tensor.CompressedLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.get_innerIndex_segmentPosition` → `NumLean.CompressedLayout.Lemmas.get_innerIndex_segmentPosition` (`NumLean.Tensor.CompressedLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.get_neg` → `NumLean.CompressedLayout.Lemmas.get_neg` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_ofLinear` → `NumLean.CompressedLayout.Lemmas.get_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_of_find_eq_none` → `NumLean.CompressedLayout.Lemmas.get_of_find_eq_none` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_of_find_eq_some` → `NumLean.CompressedLayout.Lemmas.get_of_find_eq_some` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_smul` → `NumLean.CompressedLayout.Lemmas.get_smul` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.get_zero` → `NumLean.CompressedLayout.Lemmas.get_zero` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedLayout.innerIndex_segmentPosition_injective` → `NumLean.CompressedLayout.Lemmas.innerIndex_segmentPosition_injective` (`NumLean.Tensor.CompressedLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedLayout.ofLinear` → `NumLean.CompressedLayout.ofLinear` (`NumLean.Sparse.Compressed`; Phase 4 s13: same name, another file)
- `NumLean.CompressedLayout.segment` → `NumLean.CompressedLayout.segment` (`NumLean.Sparse.Compressed`; Phase 4 s13: same name, another file)
- `NumLean.CompressedLayout.segmentValues` → `NumLean.CompressedLayout.Internal.segmentValues` (`NumLean.Sparse.Internal.Compressed.Segment`; Phase 4 s13)
- `NumLean.CompressedLayout.segmentView` → `NumLean.CompressedLayout.Internal.segmentView` (`NumLean.Sparse.Internal.Compressed.Segment`; Phase 4 s13)
- `NumLean.CompressedPattern.Internal.CountFit` → `NumLean.Tensor.Internal.CountFit` (`NumLean.Tensor.Internal.CountOffsets`; Phase 2)
- `NumLean.CompressedPattern.Internal.StoreHolds` → deleted; use `NumLean.IndexInteger.toList` (Phase 5: `StoreHolds s l` is `toList s = l`)
- `NumLean.CompressedPattern.Internal.StoreHolds.push` → deleted; use `NumLean.IndexInteger.toList_push` (Phase 5)
- `NumLean.CompressedPattern.Internal.countLoop` → `NumLean.Tensor.Internal.countLoop` (`NumLean.Tensor.Internal.CountOffsets`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointers` → `NumLean.Tensor.Internal.countOffsets` (`NumLean.Tensor.Internal.CountOffsetsDispatch`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointersArray` → `NumLean.Tensor.Internal.countOffsetsArray` (`NumLean.Tensor.Internal.CountOffsets`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointersArray_eq` → `NumLean.Tensor.Internal.countOffsetsArray_eq` (`NumLean.Tensor.Internal.CountOffsetsDispatch`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointersFormula` → `NumLean.Tensor.Internal.countOffsetsFormula` (`NumLean.Tensor.Internal.CountOffsets`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointersKernel` → `NumLean.Tensor.Internal.countOffsetsKernel` (`NumLean.Tensor.Internal.CountOffsets`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointersKernel_eq` → `NumLean.Tensor.Internal.countOffsetsKernel_eq` (`NumLean.Tensor.Internal.CountOffsetsSpec`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointersKernel_selectionTable` → `NumLean.CompressedPattern.Internal.countOffsetsKernel_selectionTable` (`NumLean.Sparse.Internal.Submatrix.KernelsSpec`; Phase 2)
- `NumLean.CompressedPattern.Internal.countPointers_eq` → `NumLean.Tensor.Internal.countOffsets_eq` (`NumLean.Tensor.Internal.CountOffsetsDispatch`; Phase 2)
- `NumLean.CompressedPattern.Internal.foldl_append_of_step` → `Fin.foldl_append_of_step` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.CompressedPattern.Internal.foldl_ite_eq` → `Fin.foldl_ite_eq` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.CompressedPattern.Internal.getElem_countPointers` → `NumLean.Tensor.Internal.getElem_countOffsets` (`NumLean.Tensor.Internal.CountOffsetsDispatch`; Phase 2)
- `NumLean.CompressedPattern.Internal.get_uset_eq_ite` → `NumLean.Buffer.Lemmas.get_uset_eq_ite` (`NumLean.Storage.Buffer.OpsLemmas`; Phase 2; `Lemmas`; was for `Buffer UInt64`, now for every `Buffer K`)
- `NumLean.CompressedPattern.Internal.map_filter_congr` → `List.map_filter_congr` (`NumLean.Mathlib.Data.List.Filter`; Phase 2)
- `NumLean.CompressedPattern.Internal.obs_foldl_eq_foldl` → `Fin.obs_foldl_eq_foldl` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.CompressedPattern.Internal.prefixLoop` → `NumLean.Tensor.Internal.prefixLoop` (`NumLean.Tensor.Internal.CountOffsets`; Phase 2)
- `NumLean.CompressedPattern.Internal.rangeLoop_eq_foldl` → `NumLean.rangeLoop_eq_foldl` (`NumLean.Loop.Internal.RcoNative`; Phase 2)
- `NumLean.CompressedPattern.Internal.size_positionsLoop` → deleted; use `NumLean.CompressedPattern.Internal.toList_positionsLoop` (Phase 5 s6)
- `NumLean.CompressedPattern.Internal.size_positionsSegment` → deleted; use `NumLean.CompressedPattern.Internal.toList_positionsSegment` (Phase 5 s6)
- `NumLean.CompressedPattern.Internal.size_prefixLoop` → deleted; use `NumLean.Tensor.Internal.toList_prefixLoop` (Phase 5 s5: the size is the length of the list)
- `NumLean.CompressedPattern.Internal.storeHolds_emptyWithCapacity` → deleted; use `NumLean.IndexInteger.toList_emptyWithCapacity` (Phase 5)
- `NumLean.CompressedPattern.Internal.storeHolds_foldl_ite_push` → deleted; use `NumLean.IndexInteger.toList_foldl_ite_push` (Phase 5)
- `NumLean.CompressedPattern.Internal.storeHolds_foldl_ite_push_of_eq` → deleted; use `NumLean.IndexInteger.toList_foldl_ite_push_of_eq` (Phase 5)
- `NumLean.CompressedPattern.Internal.storeHolds_submatrixFill` → `NumLean.CompressedPattern.Internal.toList_submatrixFill` (`NumLean.Sparse.Internal.Submatrix.KernelsSpec`; Phase 5: stated with `toList`)
- `NumLean.CompressedPattern.Internal.storeHolds_submatrixSegmentFill` → `NumLean.CompressedPattern.Internal.toList_submatrixSegmentFill` (`NumLean.Sparse.Internal.Submatrix.KernelsSpec`; Phase 5: stated with `toList`)
- `NumLean.CompressedPattern.Internal.sum_card_filter_eq_card_filter_lt` → `NumLean.Tensor.Internal.sum_card_filter_eq_card_filter_lt` (`NumLean.Tensor.Internal.CountOffsetsSpec`; Phase 2)
- `NumLean.CompressedPattern.Internal.sum_filter_castSucc_lt` → `Fin.sum_filter_castSucc_lt` (`NumLean.Mathlib.Data.Fintype.BigOperators`; Phase 2)
- `NumLean.CompressedPattern.Internal.toNat_add_one_le` → `USize.toNat_add_one_le` (`NumLean.Mathlib.Data.UInt`; Phase 4)
- `NumLean.CompressedPattern.Internal.toNat_foldl_ite_add_one` → `UInt64.toNat_foldl_ite_add_one` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.CompressedPattern.Internal.toNat_get_countLoop` → `NumLean.Tensor.Internal.toNat_get_countLoop` (`NumLean.Tensor.Internal.CountOffsetsSpec`; Phase 2)
- `NumLean.CompressedPattern.Internal.toNat_get_countLoop_aux` → deleted; use `NumLean.Tensor.Internal.toNat_get_countLoop` (Phase 5 s5: the induction is gone)
- `NumLean.CompressedPattern.Internal.toNat_pickSegment` → `NumLean.IndexArray.Internal.toNat_pickSorted` (`NumLean.Storage.Internal.IndexArray.KernelsSpec`; Phase 5 s29: stated on any store linked to an array)
- `NumLean.CompressedPattern.Internal.toNat_toUSize_uget_pointers_succ` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalk_eq_foldl` (Phase 5 s13: now a private helper of the segment walk's proofs)
- `NumLean.CompressedPattern.Internal.toNat_uget_prefixLoop_of_le` → deleted; use `NumLean.Tensor.Internal.toList_prefixLoop_of_le` (Phase 5 s5)
- `NumLean.CompressedPattern.Internal.toUSize_add_lt` → `NumLean.toUSize_add_lt` (`NumLean.Loop.Internal.RcoNative`; Phase 2)
- `NumLean.CompressedPattern.Internal.toUSize_uget_pointers_zero` → deleted; use `NumLean.CompressedPattern.Internal.segmentWalk_eq_foldl` (Phase 5 s13: now a private helper of the segment walk's proofs)
- `NumLean.CompressedPattern.Internal.uget_positionsLoop_of_le` → deleted; use `NumLean.CompressedPattern.Internal.toList_positionsLoop` (Phase 5 s6)
- `NumLean.CompressedPattern.Internal.uget_positionsLoop_of_lt` → deleted; use `NumLean.CompressedPattern.Internal.toList_positionsLoop` (Phase 5 s6)
- `NumLean.CompressedPattern.Internal.uget_positionsSegment_of_le` → deleted; use `NumLean.CompressedPattern.Internal.toList_positionsSegment` (Phase 5 s6)
- `NumLean.CompressedPattern.Internal.uget_positionsSegment_of_lt` → deleted; use `NumLean.CompressedPattern.Internal.toList_positionsSegment` (Phase 5 s6)
- `NumLean.CompressedPattern.Internal.uget_prefixLoop_of_lt` → deleted; use `NumLean.Tensor.Internal.toList_prefixLoop` (Phase 5 s5)
- `NumLean.CompressedPattern.bounded_outerOfLinear` → `NumLean.CompressedPattern.Internal.bounded_outerOfLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.bounded_positions` → `NumLean.CompressedPattern.Internal.bounded_positionsCompiled` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.bounded_toLinear` → deleted; use `NumLean.CompressedPattern.Lemmas.bounded_linear` (Phase 4 s13: `toLinear` is now `IndexArray.ofFn`)
- `NumLean.CompressedPattern.columnMajor_lt` → `NumLean.CompressedPattern.Lemmas.columnMajor_lt` (`NumLean.Sparse.Internal.CscMatrix.Dispatch`; `Lemmas`)
- `NumLean.CompressedPattern.countPointers` → `NumLean.Tensor.countOffsets` (`NumLean.Tensor.Indirect`; Phase 2; parameter `nSeg` is now `nBuckets`)
- `NumLean.CompressedPattern.countPointers_le_and_lt_iff` → `NumLean.Tensor.Lemmas.countOffsets_le_and_lt_iff` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.div_lt_of_linear` → `NumLean.CompressedPattern.Lemmas.div_lt_of_linear` (`NumLean.Sparse.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.eq_of_add_mul_eq` → deleted; use `Nat.div_mod_unique` (Phase 4)
- `NumLean.CompressedPattern.eq_of_columnMajor_eq` → `NumLean.CompressedPattern.Lemmas.eq_of_columnMajor_eq` (`NumLean.Sparse.Internal.CscMatrix.Dispatch`; `Lemmas`)
- `NumLean.CompressedPattern.exists_lt_stop` → `NumLean.CompressedPattern.Lemmas.exists_lt_stop` (`NumLean.Tensor.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.findSorted_toLinear` → `NumLean.CompressedPattern.Lemmas.findSorted_toLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.find_eq_none_iff` → `NumLean.CompressedPattern.Lemmas.find_eq_none_iff` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.find_eq_some_iff` → `NumLean.CompressedPattern.Lemmas.find_eq_some_iff` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.getElem_columnMajor_eq_swap` → deleted; use `NumLean.CscMatrix.Lemmas.toCoo_eq_transpose` (Phase 4 s14: its one use is gone, `toCoo_eq_transpose` is `rfl`)
- `NumLean.CompressedPattern.getElem_countPointers` → `NumLean.Tensor.Lemmas.getElem_countOffsets` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.getElem_countPointers_last` → `NumLean.Tensor.Lemmas.getElem_countOffsets_last` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.getElem_indices_ofLinear` → `NumLean.CompressedPattern.Lemmas.getElem_indices_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.getElem_positions` → `NumLean.CompressedPattern.Internal.getElem_positionsCompiled` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.getElem_segmentIndices` → `NumLean.CompressedPattern.Lemmas.getElem_segmentIndices` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.getElem_toLinear` → `NumLean.CompressedPattern.Lemmas.getElem_toLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.getElem_toLinear_ofLinear` → `NumLean.CompressedPattern.Lemmas.getElem_toLinear_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.get_indicesBuffer32` → deleted; use `NumLean.CompressedPattern.Lemmas.get_indicesBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.get_indicesBuffer64` → deleted; use `NumLean.CompressedPattern.Lemmas.get_indicesBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.get_pointersBuffer32` → deleted; use `NumLean.CompressedPattern.Lemmas.get_pointersBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.get_pointersBuffer64` → deleted; use `NumLean.CompressedPattern.Lemmas.get_pointersBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.indicesBuffer32` → deleted; use `NumLean.CompressedPattern.indicesBuffer` (Phase 5 s3: `indicesBuffer UInt32 h`)
- `NumLean.CompressedPattern.indicesBuffer64` → deleted; use `NumLean.CompressedPattern.indicesBuffer` (Phase 5 s3: `indicesBuffer UInt64 h`)
- `NumLean.CompressedPattern.indicesOfLinear` → `NumLean.CompressedPattern.Internal.indicesOfLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.indices_bounded` → `NumLean.CompressedPattern.Lemmas.indices_bounded` (`NumLean.Tensor.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.indices_toLinear_ofLinear` → `NumLean.CompressedPattern.Lemmas.indices_toLinear_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.linear_lt` → `NumLean.CompressedPattern.Lemmas.linear_lt` (`NumLean.Sparse.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.lt_countPointers_iff` → `NumLean.Tensor.Lemmas.lt_countOffsets_iff` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.lt_stop_outer` → `NumLean.CompressedPattern.Lemmas.lt_stop_outer` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.mem_segment_ofLinear` → `NumLean.CompressedPattern.Internal.mem_segment_ofLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.mod_lt_of_linear` → `NumLean.CompressedPattern.Lemmas.mod_lt_of_linear` (`NumLean.Sparse.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.monotone_outerOfLinear` → `NumLean.CompressedPattern.Internal.monotone_outerOfLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.nnz_ofLinear` → `NumLean.CompressedPattern.Lemmas.nnz_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.nnz_toLinear` → `NumLean.CompressedPattern.Lemmas.nnz_toLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.ofBuffers32` → deleted; use `NumLean.CompressedPattern.ofBuffers` (Phase 5 s3)
- `NumLean.CompressedPattern.ofBuffers64` → deleted; use `NumLean.CompressedPattern.ofBuffers` (Phase 5 s3)
- `NumLean.CompressedPattern.ofLinear` → `NumLean.CompressedPattern.ofLinear` (`NumLean.Sparse.Compressed`; Phase 4 s13: same name, another file)
- `NumLean.CompressedPattern.offsetsValid_countPointers` → `NumLean.Tensor.Lemmas.offsetsValid_countOffsets` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.outerOfLinear` → `NumLean.CompressedPattern.Internal.outerOfLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.outer_eq_of_mem` → `NumLean.CompressedPattern.Lemmas.outer_eq_of_mem` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.outer_mono` → `NumLean.CompressedPattern.Lemmas.outer_mono` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.outer_ofLinear` → `NumLean.CompressedPattern.Lemmas.outer_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.pointersBuffer32` → deleted; use `NumLean.CompressedPattern.pointersBuffer` (Phase 5 s3: `pointersBuffer UInt32 h`)
- `NumLean.CompressedPattern.pointersBuffer64` → deleted; use `NumLean.CompressedPattern.pointersBuffer` (Phase 5 s3: `pointersBuffer UInt64 h`)
- `NumLean.CompressedPattern.pointersOfLinear` → `NumLean.CompressedPattern.Internal.pointersOfLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.pointers_bounded` → `NumLean.CompressedPattern.Lemmas.pointers_bounded` (`NumLean.Tensor.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.pointers_ofLinear` → `NumLean.CompressedPattern.Internal.pointers_ofLinear` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.positions` → `NumLean.CompressedPattern.Internal.positionsCompiled` (`NumLean.Sparse.Internal.Compressed.Linear`; Phase 4 s13)
- `NumLean.CompressedPattern.segmentIndices` → `NumLean.CompressedPattern.Internal.segmentIndices` (`NumLean.Sparse.Internal.Compressed.Segment`; Phase 4 s13)
- `NumLean.CompressedPattern.segmentLength` → `NumLean.CompressedPattern.segmentLength` (`NumLean.Tensor.Compressed`; Phase 2: same name, another file)
- `NumLean.CompressedPattern.segmentPattern` → `NumLean.CompressedPattern.segmentPattern` (`NumLean.Sparse.Compressed`; Phase 4 s13: same name, another file)
- `NumLean.CompressedPattern.size_indicesBuffer32` → deleted; use `NumLean.CompressedPattern.Lemmas.size_indicesBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.size_indicesBuffer64` → deleted; use `NumLean.CompressedPattern.Lemmas.size_indicesBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.size_pointersBuffer32` → deleted; use `NumLean.CompressedPattern.Lemmas.size_pointersBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.size_pointersBuffer64` → deleted; use `NumLean.CompressedPattern.Lemmas.size_pointersBuffer` (Phase 5 s3)
- `NumLean.CompressedPattern.sorted_toLinear` → deleted; use `NumLean.CompressedPattern.Lemmas.sorted_linear` (Phase 4 s13: `toLinear` is now `IndexArray.ofFn`)
- `NumLean.CompressedPattern.start_add_segmentLength` → `NumLean.CompressedPattern.Lemmas.start_add_segmentLength` (`NumLean.Tensor.CompressedLemmas`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.start_add_segmentLength_le` → `NumLean.CompressedPattern.Lemmas.start_add_segmentLength_le` (`NumLean.Tensor.Compressed`; Phase 2; `Lemmas`)
- `NumLean.CompressedPattern.start_eq` → `NumLean.CompressedPattern.Lemmas.start_eq` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.start_le_nnz` → `NumLean.CompressedPattern.Lemmas.start_le_nnz` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.start_le_stop` → `NumLean.CompressedPattern.Lemmas.start_le_stop` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.start_mono` → `NumLean.CompressedPattern.Lemmas.start_mono` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.start_outer_le` → `NumLean.CompressedPattern.Lemmas.start_outer_le` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.stop_eq` → `NumLean.CompressedPattern.Lemmas.stop_eq` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.stop_le_nnz` → `NumLean.CompressedPattern.Lemmas.stop_le_nnz` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.stop_le_start` → `NumLean.CompressedPattern.Lemmas.stop_le_start` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.stop_mono` → `NumLean.CompressedPattern.Lemmas.stop_mono` (`NumLean.Tensor.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.toLinear` → `NumLean.CompressedPattern.toLinear` (`NumLean.Sparse.Compressed`; Phase 4 s13: same name, another file)
- `NumLean.CompressedPattern.toLinear_ofLinear` → `NumLean.CompressedPattern.Lemmas.toLinear_ofLinear` (`NumLean.Sparse.CompressedLemmas`; `Lemmas`)
- `NumLean.CompressedPattern.valid_ofLinear` → `NumLean.CompressedPattern.Lemmas.valid_ofLinear` (`NumLean.Sparse.Compressed`; `Lemmas`)
- `NumLean.CompressedPattern.valid_of_entries` → `NumLean.CompressedPattern.Lemmas.valid_of_entries` (`NumLean.Sparse.Internal.Submatrix.Assembly`; `Lemmas`)
- `NumLean.CooTensor.Internal.RunsOf.exists_key` → deleted; use `NumLean.CooTensor.Internal.RunsOf.mem_key` (Phase 5 s17: the field on `toList idx`)
- `NumLean.CooTensor.Internal.RunsOf.lt_of_lt` → deleted; use `NumLean.CooTensor.Internal.RunsOf.sorted` (Phase 5 s17: the field on `toList idx`)
- `NumLean.CooTensor.Internal.StableSortOf` → `NumLean.Tensor.StableSortOf` (`NumLean.Tensor.Indirect`; Phase 2)
- `NumLean.CooTensor.Internal.StableSortOf.bijective` → `NumLean.Tensor.Lemmas.StableSortOf.bijective` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.StableSortOf.comp` → `NumLean.Tensor.Lemmas.StableSortOf.comp` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.StableSortOf.congr` → `NumLean.Tensor.Lemmas.StableSortOf.congr` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.StableSortOf.eq_sort` → `NumLean.Tensor.Lemmas.StableSortOf.eq_sort` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.StableSortOf.injective` → `NumLean.Tensor.StableSortOf.injective` (`NumLean.Tensor.Indirect`; Phase 2: the field of `Tensor.StableSortOf`)
- `NumLean.CooTensor.Internal.StableSortOf.monotone` → `NumLean.Tensor.StableSortOf.monotone` (`NumLean.Tensor.Indirect`; Phase 2: the field of `Tensor.StableSortOf`)
- `NumLean.CooTensor.Internal.StableSortOf.stable` → `NumLean.Tensor.StableSortOf.stable` (`NumLean.Tensor.Indirect`; Phase 2: the field of `Tensor.StableSortOf`)
- `NumLean.CooTensor.Internal.StableSortOf.surjective` → `NumLean.Tensor.Lemmas.StableSortOf.surjective` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.boundBits` → `NumLean.Tensor.Internal.boundBits` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.boundBits_le` → `NumLean.Tensor.Internal.boundBits_le` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.bucket?_keys` → `NumLean.Tensor.Internal.bucket?_keys` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.bucketPass` → `NumLean.Tensor.Internal.bucketPass` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.foldl_cond_start` → `Fin.foldl_cond_start` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 4)
- `NumLean.CooTensor.Internal.foldl_const_acc` → deleted; use `Fin.foldl_eq_finRange_foldl`, `List.foldl_fixed` (Phase 4)
- `NumLean.CooTensor.Internal.foldl_single` → deleted; use `Fin.foldl_update_of_eq` (Phase 4)
- `NumLean.CooTensor.Internal.fromFin_eq_of_val` → `NumLean.IndexType.fromFin_eq_of_val` (`NumLean.Index.IndexType`; Phase 4)
- `NumLean.CooTensor.Internal.getNat!_data_eq` → `NumLean.Tensor.Lemmas.getNat!_data_eq` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.getNat!_gather_data` → `NumLean.Tensor.Internal.getNat!_gather_data` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.getNat!_lookupComp` → deleted, no replacement (Phase 2: no use)
- `NumLean.CooTensor.Internal.getNat!_map_uint64` → `NumLean.Tensor.Internal.getNat!_map_uint64` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.getNat!_passDigits` → `NumLean.Tensor.Internal.getNat!_passDigits` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.get_lookupComp` → `NumLean.Tensor.Lemmas.LookupMap.get_comp` (`NumLean.Tensor.LookupLemmas`; Phase 2; `Lemmas`)
- `NumLean.CooTensor.Internal.le_two_pow_boundBits` → `NumLean.Tensor.Internal.le_two_pow_boundBits` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.lookupComp` → `NumLean.Tensor.LookupMap.comp` (`NumLean.Tensor.Lookup`; Phase 2)
- `NumLean.CooTensor.Internal.lookupTensor` → deleted, no replacement (Phase 2 made it `Tensor.LookupMap.toTensor`, Phase 4 deleted it: no use)
- `NumLean.CooTensor.Internal.natDigits` → `NumLean.Tensor.Internal.natDigits` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.passBuckets` → `NumLean.Tensor.Internal.passBuckets` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.passDigits` → `NumLean.Tensor.Internal.passDigits` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.passDigits_sortPlan` → `NumLean.Tensor.Internal.passDigits_sortPlan` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.radixLoop` → `NumLean.Tensor.Internal.radixLoop` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.radixLoop_spec` → `NumLean.Tensor.Internal.radixLoop_spec` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.scatterAddLoop` → deleted; use `NumLean.ArrayType.Internal.blocksLoop`, `NumLean.CooTensor.Internal.addElem` (Phase 5 s15: `blocksLoop` with the block operation `addElem`)
- `NumLean.CooTensor.Internal.sortPasses_spec` → `NumLean.Tensor.Internal.sortPasses_spec` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.sortPermutation` → deleted; use `NumLean.Tensor.Internal.radixSortAt?` (Phase 2 made it `Tensor.radixSortAt?`, Phase 6 s5 deleted that wrapper)
- `NumLean.CooTensor.Internal.sortPermutationStorage` → `NumLean.Tensor.Internal.radixSortStorage` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.sortPermutation_spec` → deleted; use `NumLean.Tensor.Internal.radixSortAt?_spec` (Phase 2 made it `Tensor.radixSortAt?_spec`, Phase 6 s5 deleted it)
- `NumLean.CooTensor.Internal.sortPlan` → `NumLean.Tensor.Internal.sortPlan` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.Internal.sortPlan_spec` → `NumLean.Tensor.Internal.sortPlan_spec` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.sourceAt` → `NumLean.Tensor.LookupMap.Internal.sourceAt` (`NumLean.Tensor.Internal.LookupMapRead`; Phase 2; now for `LookupMap m n`)
- `NumLean.CooTensor.Internal.stableSortOf_bucketPass` → `NumLean.Tensor.Internal.stableSortOf_bucketPass` (`NumLean.Tensor.Internal.RadixSortSpec`; Phase 2)
- `NumLean.CooTensor.Internal.toNat_sourceAt` → `NumLean.Tensor.LookupMap.Internal.toNat_sourceAt` (`NumLean.Tensor.Internal.LookupMapRead`; Phase 2; now for `LookupMap m n`)
- `NumLean.CooTensor.Internal.uget_table_lt` → `NumLean.Tensor.LookupMap.Internal.uget_table_lt` (`NumLean.Tensor.Internal.LookupMapRead`; Phase 2; now for `LookupMap m n`)
- `NumLean.CooTensor.Internal.wordDigits` → `NumLean.Tensor.Internal.wordDigits` (`NumLean.Tensor.Internal.RadixSort`; Phase 2)
- `NumLean.CooTensor.exists_indices_compress_iff` → `NumLean.CooTensor.Lemmas.exists_indices_compress_iff` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_indices_append_castAdd` → `NumLean.CooTensor.Lemmas.getElem_indices_append_castAdd` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_indices_append_natAdd` → `NumLean.CooTensor.Lemmas.getElem_indices_append_natAdd` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_indices_ofFn` → `NumLean.CooTensor.Lemmas.getElem_indices_ofFn` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_indices_push_castSucc` → `NumLean.CooTensor.Lemmas.getElem_indices_push_castSucc` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_indices_push_last` → `NumLean.CooTensor.Lemmas.getElem_indices_push_last` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_toDense` → `NumLean.CooTensor.Lemmas.getElem_toDense` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_toDense_eq_sum` → `NumLean.CooTensor.Lemmas.getElem_toDense_eq_sum` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_toDense_ofFn` → `NumLean.CooTensor.Lemmas.getElem_toDense_ofFn` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_toDense_of_forall_ne` → `NumLean.CooTensor.Lemmas.getElem_toDense_of_forall_ne` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_toDense_push` → `NumLean.CooTensor.Lemmas.getElem_toDense_push` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_toSparseVector` → `NumLean.CooTensor.Lemmas.getElem_toSparseVector` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_values_append_castAdd` → `NumLean.CooTensor.Lemmas.getElem_values_append_castAdd` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_values_append_natAdd` → `NumLean.CooTensor.Lemmas.getElem_values_append_natAdd` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_values_compress` → `NumLean.CooTensor.Lemmas.getElem_values_compress` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_values_ofFn` → `NumLean.CooTensor.Lemmas.getElem_values_ofFn` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_values_push_castSucc` → `NumLean.CooTensor.Lemmas.getElem_values_push_castSucc` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.getElem_values_push_last` → `NumLean.CooTensor.Lemmas.getElem_values_push_last` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.mk?_eq_none` → `NumLean.CooTensor.Lemmas.mk?_eq_none` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.mk?_eq_some` → `NumLean.CooTensor.Lemmas.mk?_eq_some` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.nnz_append` → `NumLean.CooTensor.Lemmas.nnz_append` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.nnz_empty` → `NumLean.CooTensor.Lemmas.nnz_empty` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.nnz_ofFn` → `NumLean.CooTensor.Lemmas.nnz_ofFn` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.nnz_push` → `NumLean.CooTensor.Lemmas.nnz_push` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.sorted_compress` → `NumLean.CooTensor.Lemmas.sorted_compress` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.toDense_append` → `NumLean.CooTensor.Lemmas.toDense_append` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.toDense_compress` → `NumLean.CooTensor.Lemmas.toDense_compress` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.toDense_empty` → `NumLean.CooTensor.Lemmas.toDense_empty` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CooTensor.toDense_toSparseVector` → `NumLean.CooTensor.Lemmas.toDense_toSparseVector` (`NumLean.Sparse.CooTensorLemmas`; `Lemmas`)
- `NumLean.CscMatrix.Internal.add_mul_div_mod` → deleted; use `Nat.div_mod_unique` (Phase 4)
- `NumLean.CscMatrix.Internal.diagonal` → deleted; use `NumLean.CscMatrix.diagonalImpl` (Phase 4 s22: its body)
- `NumLean.CscMatrix.Internal.getElem_diagonal` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_diagonal` (Phase 4 s22)
- `NumLean.CscMatrix.Internal.getElem_indices_transposeCoo` → deleted; use `NumLean.CooTensor.Lemmas.getElem_indices_transpose` (Phase 6 s11)
- `NumLean.CscMatrix.Internal.getElem_matMul` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_matMul_eq_foldInner` (Phase 6 s18: the law of the tier-1 product)
- `NumLean.CscMatrix.Internal.getElem_matVecMul` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_matVecMul_eq_foldInner` (Phase 6 s18: the law of the tier-1 product)
- `NumLean.CscMatrix.Internal.getElem_submatrix` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_submatrix` (Phase 4 s23)
- `NumLean.CscMatrix.Internal.getElem_toDense` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_toDense` (Phase 4 s14)
- `NumLean.CscMatrix.Internal.getElem_toDense_transposeCoo` → deleted; use `NumLean.CooTensor.Lemmas.getElem_toDense_transpose` (Phase 6 s11)
- `NumLean.CscMatrix.Internal.getElem_vecMatMul` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_vecMatMul_eq_foldSegment` (Phase 6 s18: the law of the tier-1 product)
- `NumLean.CscMatrix.Internal.isSymmetric` → deleted; use `NumLean.CscMatrix.isSymmetricImpl` (Phase 4 s24: its body)
- `NumLean.CscMatrix.Internal.isSymmetric_eq_foldStored` → deleted; use `NumLean.CscMatrix.Lemmas.isSymmetric_eq_foldStored` (Phase 4 s24)
- `NumLean.CscMatrix.Internal.matMul` → deleted; use `NumLean.CscMatrix.matMulImpl` (Phase 6 s18: its body)
- `NumLean.CscMatrix.Internal.matVecMul` → deleted; use `NumLean.CscMatrix.matVecMulImpl` (Phase 6 s18: its body)
- `NumLean.CscMatrix.Internal.nnz_transposeCoo` → deleted; use `NumLean.CooTensor.Lemmas.nnz_transpose` (Phase 6 s11)
- `NumLean.CscMatrix.Internal.submatrix` → deleted; use `NumLean.CscMatrix.submatrixImpl` (Phase 4 s23: its body)
- `NumLean.CscMatrix.Internal.swapPosition` → `NumLean.Internal.swapPosition` (`NumLean.Index.Internal.FlatPosition`; Phase 4)
- `NumLean.CscMatrix.Internal.swapPosition_eq_iff` → `NumLean.Internal.swapPosition_eq_iff` (`NumLean.Index.Internal.FlatPosition`; Phase 4)
- `NumLean.CscMatrix.Internal.swapPosition_lt` → `NumLean.Internal.swapPosition_lt` (`NumLean.Index.Internal.FlatPosition`; Phase 4)
- `NumLean.CscMatrix.Internal.swap_lt` → deleted; use `NumLean.CooTensor.Lemmas.transpose_lt` (Phase 6 s11)
- `NumLean.CscMatrix.Internal.symmetryDefect` → deleted; use `NumLean.CscMatrix.symmetryDefectImpl` (Phase 4 s24: its body)
- `NumLean.CscMatrix.Internal.symmetryDefect_eq` → deleted; use `NumLean.CscMatrix.Lemmas.symmetryDefect_eq_foldStored` (Phase 4 s24)
- `NumLean.CscMatrix.Internal.toDense_eq` → deleted; use `NumLean.CscMatrix.Lemmas.toDense_eq_toDenseImpl` (Phase 4 s14)
- `NumLean.CscMatrix.Internal.transposeCoo` → deleted; use `NumLean.CooTensor.transpose` (Phase 6 s11)
- `NumLean.CscMatrix.Internal.transpose_submatrix` → deleted; use `NumLean.CscMatrix.Lemmas.transpose_submatrix` (Phase 4 s23)
- `NumLean.CscMatrix.Internal.vecMatMul` → deleted; use `NumLean.CscMatrix.vecMatMulImpl` (Phase 6 s18: its body)
- `NumLean.CscMatrix.coe_matVecMulLinearMap` → `NumLean.CscMatrix.Lemmas.coe_matVecMulLinearMap` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.diagonal_pos` → `NumLean.CscMatrix.Lemmas.diagonal_pos` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CscMatrix.dotProduct_matVecMul_comm` → `NumLean.CscMatrix.Lemmas.dotProduct_matVecMul_comm` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CscMatrix.dotProduct_matVecMul_eq_sum` → `NumLean.CscMatrix.Lemmas.dotProduct_matVecMul_eq_sum` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CscMatrix.dotProduct_matVecMul_pos` → `NumLean.CscMatrix.Lemmas.dotProduct_matVecMul_pos` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CscMatrix.getElem_col` → `NumLean.CscMatrix.Lemmas.getElem_col` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_diagonal` → `NumLean.CscMatrix.Lemmas.getElem_diagonal` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_diagonal_eq_toDense` → `NumLean.CscMatrix.Lemmas.getElem_diagonal_eq_toDense` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_eq_get` → `NumLean.CscMatrix.Lemmas.getElem_eq_get` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_matMul` → `NumLean.CscMatrix.Lemmas.getElem_matMul_eq_foldInner` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s19: the old name is now the sum law)
- `NumLean.CscMatrix.getElem_matVecMul` → `NumLean.CscMatrix.Lemmas.getElem_matVecMul_eq_foldInner` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s19: the old name is now the sum law)
- `NumLean.CscMatrix.getElem_matVecMul_eq_sum` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_matVecMul` (Phase 4 s19: the sum law took the name)
- `NumLean.CscMatrix.getElem_ofCoo` → `NumLean.CscMatrix.Lemmas.getElem_ofCoo` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_pointers_last` → `NumLean.CscMatrix.Lemmas.getElem_pointers_last` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_submatrix` → `NumLean.CscMatrix.Lemmas.getElem_submatrix` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toCsr` → `NumLean.CscMatrix.Lemmas.getElem_toCsr` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toDense` → `NumLean.CscMatrix.Lemmas.getElem_toDense` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toDense_col` → `NumLean.CscMatrix.Lemmas.getElem_toDense_col` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toDense_index` → `NumLean.CscMatrix.Lemmas.getElem_toDense_index` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toDense_of_forall_ne` → `NumLean.CscMatrix.Lemmas.getElem_toDense_of_forall_ne` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toDense_submatrix` → `NumLean.CscMatrix.Lemmas.getElem_toDense_submatrix` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_toDense_transpose` → `NumLean.CscMatrix.Lemmas.getElem_toDense_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_transpose` → `NumLean.CscMatrix.Lemmas.getElem_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.getElem_vecMatMul` → `NumLean.CscMatrix.Lemmas.getElem_vecMatMul_eq_foldSegment` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s19: the old name is now the sum law)
- `NumLean.CscMatrix.getElem_vecMatMul_eq_sum` → deleted; use `NumLean.CscMatrix.Lemmas.getElem_vecMatMul` (Phase 4 s19: the sum law took the name)
- `NumLean.CscMatrix.indicesBuffer32` → deleted; use `NumLean.CscMatrix.indicesBuffer` (Phase 5 s3: `indicesBuffer UInt32 h`)
- `NumLean.CscMatrix.indicesBuffer64` → deleted; use `NumLean.CscMatrix.indicesBuffer` (Phase 5 s3: `indicesBuffer UInt64 h`)
- `NumLean.CscMatrix.isHermitian_of_isSymmetric` → `NumLean.CscMatrix.Lemmas.isHermitian_of_isSymmetric` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CscMatrix.isSymmetric_eq_foldStored` → `NumLean.CscMatrix.Lemmas.isSymmetric_eq_foldStored` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.isSymmetric_eq_true_iff` → `NumLean.CscMatrix.Lemmas.isSymmetric_eq_true_iff` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.isSymmetric_iff_isSymm` → `NumLean.CscMatrix.Lemmas.isSymmetric_iff_isSymm` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.isSymmetric_iff_toDense` → `NumLean.CscMatrix.Lemmas.isSymmetric_iff_toDense` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.isSymmetric_transpose` → `NumLean.CscMatrix.Lemmas.isSymmetric_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.layout_toCsr` → `NumLean.CscMatrix.Lemmas.layout_toCsr` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.linearEquivFun_diagonal` → `NumLean.CscMatrix.Lemmas.linearEquivFun_diagonal` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.matrixEquiv_mul` → `NumLean.CscMatrix.Lemmas.matrixEquiv_mul` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.matrixEquiv_mulVec` → `NumLean.CscMatrix.Lemmas.matrixEquiv_mulVec` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.matrixEquiv_submatrix` → `NumLean.CscMatrix.Lemmas.matrixEquiv_submatrix` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.matrixEquiv_toDense_apply` → `NumLean.CscMatrix.Lemmas.matrixEquiv_toDense_apply` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.matrixEquiv_transpose` → `NumLean.CscMatrix.Lemmas.matrixEquiv_transpose` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.matrixEquiv_vecMul` → `NumLean.CscMatrix.Lemmas.matrixEquiv_vecMul` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CscMatrix.mk?_eq_none` → `NumLean.CscMatrix.Lemmas.mk?_eq_none` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.mk?_eq_some` → `NumLean.CscMatrix.Lemmas.mk?_eq_some` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.mk?_isSome_iff` → `NumLean.CscMatrix.Lemmas.mk?_isSome_iff` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.nnz_le` → `NumLean.CscMatrix.Lemmas.nnz_le` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.nnz_ofCoo` → `NumLean.CscMatrix.Lemmas.nnz_ofCoo` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.nnz_ofValid` → `NumLean.CscMatrix.Lemmas.nnz_ofValid` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.nnz_of_mk?_eq_some` → `NumLean.CscMatrix.Lemmas.nnz_of_mk?_eq_some` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.nnz_toCoo` → `NumLean.CscMatrix.Lemmas.nnz_toCoo` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.nnz_transpose` → `NumLean.CscMatrix.Lemmas.nnz_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.ofBuffers32` → deleted; use `NumLean.CscMatrix.ofBuffers` (Phase 5 s3)
- `NumLean.CscMatrix.ofBuffers64` → deleted; use `NumLean.CscMatrix.ofBuffers` (Phase 5 s3)
- `NumLean.CscMatrix.ofCoo_eq_transpose` → `NumLean.CscMatrix.Lemmas.ofCoo_eq_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.ofDense_eq_toCsc` → `NumLean.CscMatrix.Lemmas.ofDense_eq_toCsc` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.pointersBuffer32` → deleted; use `NumLean.CscMatrix.pointersBuffer` (Phase 5 s3: `pointersBuffer UInt32 h`)
- `NumLean.CscMatrix.pointersBuffer64` → deleted; use `NumLean.CscMatrix.pointersBuffer` (Phase 5 s3: `pointersBuffer UInt64 h`)
- `NumLean.CscMatrix.size_valuesData` → `NumLean.CscMatrix.Lemmas.size_valuesData` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.symmetryDefect_eq` → `NumLean.CscMatrix.Lemmas.symmetryDefect_eq_foldStored` (`NumLean.Sparse.OperationsLemmas`; Phase 6 s25)
- `NumLean.CscMatrix.toCoo_eq_transposeCoo` → `NumLean.CscMatrix.Lemmas.toCoo_eq_transpose` (`NumLean.Sparse.OperationsLemmas`; Phase 6 s11)
- `NumLean.CscMatrix.toDense_addSamePattern` → `NumLean.CscMatrix.Lemmas.toDense_addSamePattern` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_matMul` → `NumLean.CscMatrix.Lemmas.toDense_matMul` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_matVecMul` → `NumLean.CscMatrix.Lemmas.toDense_matVecMul` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_neg` → `NumLean.CscMatrix.Lemmas.toDense_neg` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_ofCoo` → `NumLean.CscMatrix.Lemmas.toDense_ofCoo` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_ofDense` → `NumLean.CscMatrix.Lemmas.toDense_ofDense` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_smul` → `NumLean.CscMatrix.Lemmas.toDense_smul` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_toCoo` → `NumLean.CscMatrix.Lemmas.toDense_toCoo` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_toCsr` → `NumLean.CscMatrix.Lemmas.toDense_toCsr` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_transpose` → `NumLean.CscMatrix.Lemmas.toDense_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.toDense_zero` → `NumLean.CscMatrix.Lemmas.toDense_zero` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.transpose_layout` → `NumLean.CscMatrix.Lemmas.transpose_layout` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.transpose_submatrix` → `NumLean.CscMatrix.Lemmas.transpose_submatrix` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.transpose_transpose` → `NumLean.CscMatrix.Lemmas.transpose_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CscMatrix.values_toCoo` → `NumLean.CscMatrix.Lemmas.values_toCoo` (`NumLean.Sparse.CscMatrixLemmas`; `Lemmas`)
- `NumLean.CscMatrix.vecMatMul_toDense` → `NumLean.CscMatrix.Lemmas.vecMatMul_toDense` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.Internal.blockMatVecMul` → deleted; use `NumLean.CsrMatrix.blockMatVecMulImpl` (Phase 6 s20: its body)
- `NumLean.CsrMatrix.Internal.blockVecMatMul` → deleted; use `NumLean.CsrMatrix.blockVecMatMulImpl` (Phase 6 s20: its body)
- `NumLean.CsrMatrix.Internal.diagonal` → deleted; use `NumLean.CsrMatrix.diagonalImpl` (Phase 4 s22: its body)
- `NumLean.CsrMatrix.Internal.getElem_blockMatVecMul` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_blockMatVecMul_eq_foldSegment` (Phase 6 s20: the law of the tier-1 product)
- `NumLean.CsrMatrix.Internal.getElem_blockVecMatMul` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_blockVecMatMul_eq_foldInner` (Phase 6 s20: the law of the tier-1 product)
- `NumLean.CsrMatrix.Internal.getElem_diagonal` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_diagonal` (Phase 4 s22)
- `NumLean.CsrMatrix.Internal.getElem_matMul` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_matMul_eq_foldSegment` (Phase 6 s18: the law of the tier-1 product)
- `NumLean.CsrMatrix.Internal.getElem_matVecMul` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_matVecMul_eq_foldSegment` (Phase 6 s18: the law of the tier-1 product)
- `NumLean.CsrMatrix.Internal.getElem_submatrix` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_submatrix` (Phase 4 s23)
- `NumLean.CsrMatrix.Internal.getElem_vecMatMul` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_vecMatMul_eq_foldInner` (Phase 6 s18: the law of the tier-1 product)
- `NumLean.CsrMatrix.Internal.isSymmetric` → deleted; use `NumLean.CsrMatrix.isSymmetricImpl` (Phase 4 s24: its body)
- `NumLean.CsrMatrix.Internal.isSymmetric_eq_foldStored` → deleted; use `NumLean.CsrMatrix.Lemmas.isSymmetric_eq_foldStored` (Phase 4 s24)
- `NumLean.CsrMatrix.Internal.matMul` → deleted; use `NumLean.CsrMatrix.matMulImpl` (Phase 6 s18: its body)
- `NumLean.CsrMatrix.Internal.matVecMul` → deleted; use `NumLean.CsrMatrix.matVecMulImpl` (Phase 6 s18: its body)
- `NumLean.CsrMatrix.Internal.submatrix` → deleted; use `NumLean.CsrMatrix.submatrixImpl` (Phase 4 s23: its body)
- `NumLean.CsrMatrix.Internal.symmetryDefect` → deleted; use `NumLean.CsrMatrix.symmetryDefectImpl` (Phase 4 s24: its body)
- `NumLean.CsrMatrix.Internal.symmetryDefect_eq` → deleted; use `NumLean.CsrMatrix.Lemmas.symmetryDefect_eq_foldStored` (Phase 4 s24)
- `NumLean.CsrMatrix.Internal.transpose_submatrix` → deleted; use `NumLean.CsrMatrix.Lemmas.transpose_submatrix` (Phase 4 s23)
- `NumLean.CsrMatrix.Internal.vecMatMul` → deleted; use `NumLean.CsrMatrix.vecMatMulImpl` (Phase 6 s18: its body)
- `NumLean.CsrMatrix.blockVecMatMul_expandBlocks` → `NumLean.CsrMatrix.Lemmas.blockVecMatMul_expandBlocks` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.blockVecMatMul_toDense_expandBlocks` → `NumLean.CsrMatrix.Lemmas.blockVecMatMul_toDense_expandBlocks` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.coe_matVecMulLinearMap` → `NumLean.CsrMatrix.Lemmas.coe_matVecMulLinearMap` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.diagonal_pos` → `NumLean.CsrMatrix.Lemmas.diagonal_pos` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CsrMatrix.dotProduct_matVecMul_comm` → `NumLean.CsrMatrix.Lemmas.dotProduct_matVecMul_comm` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CsrMatrix.dotProduct_matVecMul_eq_sum` → `NumLean.CsrMatrix.Lemmas.dotProduct_matVecMul_eq_sum` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CsrMatrix.dotProduct_matVecMul_pos` → `NumLean.CsrMatrix.Lemmas.dotProduct_matVecMul_pos` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CsrMatrix.expandBlocks_blockMatVecMul` → `NumLean.CsrMatrix.Lemmas.expandBlocks_blockMatVecMul` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_blockMatVecMul` → `NumLean.CsrMatrix.Lemmas.getElem_blockMatVecMul_eq_foldSegment` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s21: the old name is now the sum law)
- `NumLean.CsrMatrix.getElem_blockVecMatMul` → `NumLean.CsrMatrix.Lemmas.getElem_blockVecMatMul_eq_foldInner` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s21: the old name is now the sum law)
- `NumLean.CsrMatrix.getElem_diagonal` → `NumLean.CsrMatrix.Lemmas.getElem_diagonal` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_diagonal_eq_toDense` → `NumLean.CsrMatrix.Lemmas.getElem_diagonal_eq_toDense` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_eq_get` → `NumLean.CsrMatrix.Lemmas.getElem_eq_get` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_expandBlocks` → `NumLean.CsrMatrix.Lemmas.getElem_expandBlocks` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_indices_toCoo` → `NumLean.CsrMatrix.Lemmas.getElem_indices_toCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_matMul` → `NumLean.CsrMatrix.Lemmas.getElem_matMul_eq_foldSegment` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s19: the old name is now the sum law)
- `NumLean.CsrMatrix.getElem_matVecMul` → `NumLean.CsrMatrix.Lemmas.getElem_matVecMul_eq_foldSegment` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s19: the old name is now the sum law)
- `NumLean.CsrMatrix.getElem_matVecMul_eq_sum` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_matVecMul` (Phase 4 s19: the sum law took the name)
- `NumLean.CsrMatrix.getElem_ofCoo` → `NumLean.CsrMatrix.Lemmas.getElem_ofCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_ofSparseVector` → `NumLean.CsrMatrix.Lemmas.getElem_ofSparseVector` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_pointers_last` → `NumLean.CsrMatrix.Lemmas.getElem_pointers_last` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_row` → `NumLean.CsrMatrix.Lemmas.getElem_row` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_submatrix` → `NumLean.CsrMatrix.Lemmas.getElem_submatrix` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toCsc` → `NumLean.CsrMatrix.Lemmas.getElem_toCsc` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense` → `NumLean.CsrMatrix.Lemmas.getElem_toDense` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense_expandBlocks` → `NumLean.CsrMatrix.Lemmas.getElem_toDense_expandBlocks` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense_index` → `NumLean.CsrMatrix.Lemmas.getElem_toDense_index` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense_of_forall_ne` → `NumLean.CsrMatrix.Lemmas.getElem_toDense_of_forall_ne` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense_row` → `NumLean.CsrMatrix.Lemmas.getElem_toDense_row` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense_submatrix` → `NumLean.CsrMatrix.Lemmas.getElem_toDense_submatrix` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toDense_transpose` → `NumLean.CsrMatrix.Lemmas.getElem_toDense_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_toSparseVector` → `NumLean.CsrMatrix.Lemmas.getElem_toSparseVector` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_transpose` → `NumLean.CsrMatrix.Lemmas.getElem_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.getElem_vecMatMul` → `NumLean.CsrMatrix.Lemmas.getElem_vecMatMul_eq_foldInner` (`NumLean.Sparse.LinAlgLemmas`; Phase 4 s19: the old name is now the sum law)
- `NumLean.CsrMatrix.getElem_vecMatMul_eq_sum` → deleted; use `NumLean.CsrMatrix.Lemmas.getElem_vecMatMul` (Phase 4 s19: the sum law took the name)
- `NumLean.CsrMatrix.indicesBuffer32` → deleted; use `NumLean.CsrMatrix.indicesBuffer` (Phase 5 s3: `indicesBuffer UInt32 h`)
- `NumLean.CsrMatrix.indicesBuffer64` → deleted; use `NumLean.CsrMatrix.indicesBuffer` (Phase 5 s3: `indicesBuffer UInt64 h`)
- `NumLean.CsrMatrix.isHermitian_of_isSymmetric` → `NumLean.CsrMatrix.Lemmas.isHermitian_of_isSymmetric` (`NumLean.Sparse.Bridge.PosDef`; `Lemmas`)
- `NumLean.CsrMatrix.isSymmetric_eq_foldStored` → `NumLean.CsrMatrix.Lemmas.isSymmetric_eq_foldStored` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.isSymmetric_eq_true_iff` → `NumLean.CsrMatrix.Lemmas.isSymmetric_eq_true_iff` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.isSymmetric_iff_isSymm` → `NumLean.CsrMatrix.Lemmas.isSymmetric_iff_isSymm` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.isSymmetric_iff_toDense` → `NumLean.CsrMatrix.Lemmas.isSymmetric_iff_toDense` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.isSymmetric_transpose` → `NumLean.CsrMatrix.Lemmas.isSymmetric_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.layout_toCsc` → `NumLean.CsrMatrix.Lemmas.layout_toCsc` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.linearEquivFun_diagonal` → `NumLean.CsrMatrix.Lemmas.linearEquivFun_diagonal` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.matrixEquiv_mul` → `NumLean.CsrMatrix.Lemmas.matrixEquiv_mul` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.matrixEquiv_mulVec` → `NumLean.CsrMatrix.Lemmas.matrixEquiv_mulVec` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.matrixEquiv_submatrix` → `NumLean.CsrMatrix.Lemmas.matrixEquiv_submatrix` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.matrixEquiv_toDense_apply` → `NumLean.CsrMatrix.Lemmas.matrixEquiv_toDense_apply` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.matrixEquiv_transpose` → `NumLean.CsrMatrix.Lemmas.matrixEquiv_transpose` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.matrixEquiv_vecMul` → `NumLean.CsrMatrix.Lemmas.matrixEquiv_vecMul` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.CsrMatrix.mk?_eq_none` → `NumLean.CsrMatrix.Lemmas.mk?_eq_none` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.mk?_eq_some` → `NumLean.CsrMatrix.Lemmas.mk?_eq_some` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.mk?_isSome_iff` → `NumLean.CsrMatrix.Lemmas.mk?_isSome_iff` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_le` → `NumLean.CsrMatrix.Lemmas.nnz_le` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_ofCoo` → `NumLean.CsrMatrix.Lemmas.nnz_ofCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_ofDense` → `NumLean.CsrMatrix.Lemmas.nnz_ofDense` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_ofSparseVector` → `NumLean.CsrMatrix.Lemmas.nnz_ofSparseVector` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_ofValid` → `NumLean.CsrMatrix.Lemmas.nnz_ofValid` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_of_mk?_eq_some` → `NumLean.CsrMatrix.Lemmas.nnz_of_mk?_eq_some` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_toCoo` → `NumLean.CsrMatrix.Lemmas.nnz_toCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.nnz_transpose` → `NumLean.CsrMatrix.Lemmas.nnz_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.ofBuffers32` → deleted; use `NumLean.CsrMatrix.ofBuffers` (Phase 5 s3)
- `NumLean.CsrMatrix.ofBuffers64` → deleted; use `NumLean.CsrMatrix.ofBuffers` (Phase 5 s3)
- `NumLean.CsrMatrix.pattern_transpose` → `NumLean.CsrMatrix.Lemmas.pattern_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.pointersBuffer32` → deleted; use `NumLean.CsrMatrix.pointersBuffer` (Phase 5 s3: `pointersBuffer UInt32 h`)
- `NumLean.CsrMatrix.pointersBuffer64` → deleted; use `NumLean.CsrMatrix.pointersBuffer` (Phase 5 s3: `pointersBuffer UInt64 h`)
- `NumLean.CsrMatrix.size_valuesData` → `NumLean.CsrMatrix.Lemmas.size_valuesData` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.symmetryDefect_eq` → `NumLean.CsrMatrix.Lemmas.symmetryDefect_eq_foldStored` (`NumLean.Sparse.OperationsLemmas`; Phase 6 s25)
- `NumLean.CsrMatrix.toDense_addSamePattern` → `NumLean.CsrMatrix.Lemmas.toDense_addSamePattern` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_expandBlocks_blockMatVecMul` → `NumLean.CsrMatrix.Lemmas.toDense_expandBlocks_blockMatVecMul` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_matMul` → `NumLean.CsrMatrix.Lemmas.toDense_matMul` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_matVecMul` → `NumLean.CsrMatrix.Lemmas.toDense_matVecMul` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_neg` → `NumLean.CsrMatrix.Lemmas.toDense_neg` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_ofCoo` → `NumLean.CsrMatrix.Lemmas.toDense_ofCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_ofDense` → `NumLean.CsrMatrix.Lemmas.toDense_ofDense` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_ofSparseVector` → `NumLean.CsrMatrix.Lemmas.toDense_ofSparseVector` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_smul` → `NumLean.CsrMatrix.Lemmas.toDense_smul` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_toCoo` → `NumLean.CsrMatrix.Lemmas.toDense_toCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_toCsc` → `NumLean.CsrMatrix.Lemmas.toDense_toCsc` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_toSparseVector` → `NumLean.CsrMatrix.Lemmas.toDense_toSparseVector` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_transpose` → `NumLean.CsrMatrix.Lemmas.toDense_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toDense_zero` → `NumLean.CsrMatrix.Lemmas.toDense_zero` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.toLinear_ofSparseVector` → `NumLean.CsrMatrix.Lemmas.toLinear_ofSparseVector` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.transpose_layout` → `NumLean.CsrMatrix.Lemmas.transpose_layout` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.transpose_submatrix` → `NumLean.CsrMatrix.Lemmas.transpose_submatrix` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.transpose_transpose` → `NumLean.CsrMatrix.Lemmas.transpose_transpose` (`NumLean.Sparse.OperationsLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.values_toCoo` → `NumLean.CsrMatrix.Lemmas.values_toCoo` (`NumLean.Sparse.CsrMatrixLemmas`; `Lemmas`)
- `NumLean.CsrMatrix.vecMatMul_toDense` → `NumLean.CsrMatrix.Lemmas.vecMatMul_toDense` (`NumLean.Sparse.LinAlgLemmas`; `Lemmas`)
- `NumLean.Fin.foldl_eq_true_iff` → `Fin.foldl_eq_true_iff` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.Gather.Internal.fit_of_gatherKernel_eq_some` → `NumLean.Tensor.Internal.fit_of_gatherAtKernel_eq_some` (`NumLean.Tensor.Internal.GatherAt.KernelsSpec`; Phase 2)
- `NumLean.Gather.Internal.gatherKernel` → `NumLean.Tensor.Internal.gatherAtKernel` (`NumLean.Tensor.Internal.GatherAt.Kernels`; Phase 2)
- `NumLean.Gather.Internal.getElem_gatherKernel` → `NumLean.Tensor.Internal.getElem_gatherAtKernel` (`NumLean.Tensor.Internal.GatherAt.KernelsSpec`; Phase 2)
- `NumLean.IndexArray.Bounded.append` → `NumLean.IndexArray.Lemmas.Bounded.append` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Bounded.extract` → `NumLean.IndexArray.Lemmas.Bounded.extract` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Bounded.mono` → `NumLean.IndexArray.Lemmas.Bounded.mono` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Bounded.push` → `NumLean.IndexArray.Lemmas.Bounded.push` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Bounded.set` → `NumLean.IndexArray.Lemmas.Bounded.set` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Internal.get_wrap_push_lt` → deleted; use `NumLean.IndexInteger.toList_push` (Phase 5 s32)
- `NumLean.IndexArray.Internal.get_wrap_push_size` → deleted; use `NumLean.IndexInteger.toList_push` (Phase 5 s32)
- `NumLean.IndexArray.Internal.pairwise_iff_adjacent` → deleted; use `Nat.rel_of_forall_rel_succ_of_Ico`, `NumLean.IndexArray.Lemmas.sorted_iff_adjacent` (Phase 4)
- `NumLean.IndexArray.Internal.pow31_le_usizeSize` → deleted; use `USize.le_size` (Phase 2 made it `USize.pow31_le_size`, Phase 4 deleted it: core's lemma with `omega`)
- `NumLean.IndexArray.Internal.toNat_add_lt_of_lt` → `USize.toNat_add_lt_of_lt` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_add_of_lt` → deleted; use `USize.toNat_add_of_lt_size` (Phase 2: implicit arguments)
- `NumLean.IndexArray.Internal.toNat_add_toUSize` → `USize.toNat_add_toUSize` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_affine_toUSize` → `USize.toNat_affine_toUSize` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_mul_block` → `USize.toNat_mul_block` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_mul_of_lt` → `USize.toNat_mul_of_lt` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_mul_toUSize_block` → `USize.toNat_mul_toUSize_block` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_succ_of_lt` → deleted; use `USize.toNat_add_one_of_lt`, `USize.toNat_add_of_lt_size` (Phase 2 made it `USize.toNat_succ_of_lt`, Phase 4 deleted it)
- `NumLean.IndexArray.Internal.toNat_toUSize_mul_toUSize` → `USize.toNat_toUSize_mul_toUSize` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.Internal.toNat_toUSize_of_lt` → `USize.toNat_toUSize_of_lt` (`NumLean.Mathlib.Data.UInt`; Phase 2)
- `NumLean.IndexArray.OffsetsValid.le_nValues` → `NumLean.IndexArray.Lemmas.OffsetsValid.le_nValues` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.OffsetsValid.le_of_le` → `NumLean.IndexArray.Lemmas.OffsetsValid.le_of_le` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.OffsetsValid.zero` → `NumLean.IndexArray.Lemmas.OffsetsValid.zero` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Sorted.extract` → `NumLean.IndexArray.Lemmas.Sorted.extract` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Sorted.injective` → `NumLean.IndexArray.Lemmas.Sorted.injective` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Sorted.lt` → `NumLean.IndexArray.Lemmas.Sorted.lt` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Sorted.mono` → `NumLean.IndexArray.Lemmas.Sorted.mono` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.Storage.get_push32` → deleted; use `NumLean.IndexArray.Storage.get_pushWord` (Phase 5)
- `NumLean.IndexArray.Storage.get_push64` → deleted; use `NumLean.IndexArray.Storage.get_pushWord` (Phase 5)
- `NumLean.IndexArray.Storage.get_set32` → deleted; use `NumLean.IndexArray.Storage.get_setWord` (Phase 5)
- `NumLean.IndexArray.Storage.get_set64` → deleted; use `NumLean.IndexArray.Storage.get_setWord` (Phase 5)
- `NumLean.IndexArray.Storage.get_toBuffer32` → deleted; use `NumLean.IndexArray.IndexWord.get_ofStorage` (Phase 5 s3)
- `NumLean.IndexArray.Storage.get_toBuffer64` → deleted; use `NumLean.IndexArray.IndexWord.get_ofStorage` (Phase 5 s3)
- `NumLean.IndexArray.Storage.push32` → deleted; use `NumLean.IndexArray.Storage.pushWord` (Phase 5)
- `NumLean.IndexArray.Storage.push64` → deleted; use `NumLean.IndexArray.Storage.pushWord` (Phase 5)
- `NumLean.IndexArray.Storage.set32` → deleted; use `NumLean.IndexArray.Storage.setWord` (Phase 5)
- `NumLean.IndexArray.Storage.set64` → deleted; use `NumLean.IndexArray.Storage.setWord` (Phase 5)
- `NumLean.IndexArray.Storage.size_toBuffer32` → deleted; use `NumLean.IndexArray.IndexWord.size_ofStorage` (Phase 5 s3)
- `NumLean.IndexArray.Storage.size_toBuffer64` → deleted; use `NumLean.IndexArray.IndexWord.size_ofStorage` (Phase 5 s3)
- `NumLean.IndexArray.Storage.toBuffer32` → deleted; use `NumLean.IndexArray.IndexWord.ofStorage` (Phase 5 s3)
- `NumLean.IndexArray.Storage.toBuffer32_congr` → deleted; use `NumLean.IndexArray.Storage.ofStorage_congr` (Phase 5 s3)
- `NumLean.IndexArray.Storage.toBuffer64` → deleted; use `NumLean.IndexArray.IndexWord.ofStorage` (Phase 5 s3)
- `NumLean.IndexArray.Storage.toBuffer64_congr` → deleted; use `NumLean.IndexArray.Storage.ofStorage_congr` (Phase 5 s3)
- `NumLean.IndexArray.bounded_ofFn` → `NumLean.IndexArray.Lemmas.bounded_ofFn` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.decideBounded` → deleted; use `NumLean.IndexArray.instDecidableBounded` (Phase 4: the `Decidable` instance)
- `NumLean.IndexArray.decideEq` → deleted; use `NumLean.IndexArray.instDecidableEq` (Phase 4: the `Decidable` instance)
- `NumLean.IndexArray.decideOffsetsValid` → deleted; use `NumLean.IndexArray.instDecidableOffsetsValid` (Phase 4: the `Decidable` instance)
- `NumLean.IndexArray.decideSorted` → deleted; use `NumLean.IndexArray.instDecidableSorted` (Phase 4: the `Decidable` instance)
- `NumLean.IndexArray.ext` → `NumLean.IndexArray.Lemmas.ext` (`NumLean.Storage.IndexArray`; `Lemmas`)
- `NumLean.IndexArray.findSorted_eq_none_iff` → `NumLean.IndexArray.Lemmas.findSorted_eq_none_iff` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.findSorted_eq_none_of_forall_ne` → `NumLean.IndexArray.Lemmas.findSorted_eq_none_of_forall_ne` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.findSorted_eq_some_iff` → `NumLean.IndexArray.Lemmas.findSorted_eq_some_iff` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.findSorted_eq_some_spec` → `NumLean.IndexArray.Lemmas.findSorted_eq_some_spec` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.findSorted_getElem` → `NumLean.IndexArray.Lemmas.findSorted_getElem` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.foldl_eq_finFoldl` → `NumLean.IndexArray.Lemmas.foldl_eq_finFoldl` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.foldl_eq_foldl_toList` → `NumLean.IndexArray.Lemmas.foldl_eq_foldl_toList` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.foldl_ofFn` → `NumLean.IndexArray.Lemmas.foldl_ofFn` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_append` → `NumLean.IndexArray.Lemmas.getElem_append` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_append_castAdd` → `NumLean.IndexArray.Lemmas.getElem_append_castAdd` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_append_natAdd` → `NumLean.IndexArray.Lemmas.getElem_append_natAdd` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_extract` → `NumLean.IndexArray.Lemmas.getElem_extract` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_lt_succMax` → `NumLean.IndexArray.Internal.getElem_lt_succMax` (`NumLean.Storage.Internal.IndexArray.Storage`; Phase 6 s3)
- `NumLean.IndexArray.getElem_map` → `NumLean.IndexArray.Lemmas.getElem_map` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_ofArray` → `NumLean.IndexArray.Lemmas.getElem_ofArray` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_ofBuffer32` → deleted; use `NumLean.IndexArray.Lemmas.getElem_ofBuffer` (Phase 5 s3)
- `NumLean.IndexArray.getElem_ofBuffer64` → deleted; use `NumLean.IndexArray.Lemmas.getElem_ofBuffer` (Phase 5 s3)
- `NumLean.IndexArray.getElem_ofFn` → `NumLean.IndexArray.Lemmas.getElem_ofFn` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_push` → `NumLean.IndexArray.Lemmas.getElem_push` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_push_castSucc` → `NumLean.IndexArray.Lemmas.getElem_push_castSucc` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_push_last` → `NumLean.IndexArray.Lemmas.getElem_push_last` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_set` → `NumLean.IndexArray.Lemmas.getElem_set` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_set_of_ne` → `NumLean.IndexArray.Lemmas.getElem_set_of_ne` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_set_self` → `NumLean.IndexArray.Lemmas.getElem_set_self` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getElem_toList` → `NumLean.IndexArray.Lemmas.getElem_toList` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.getNat!_eq_getElem` → `NumLean.IndexArray.Lemmas.getNat!_eq_getElem` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.get_toBuffer32` → deleted; use `NumLean.IndexArray.Lemmas.get_toBuffer` (Phase 5 s3)
- `NumLean.IndexArray.get_toBuffer64` → deleted; use `NumLean.IndexArray.Lemmas.get_toBuffer` (Phase 5 s3)
- `NumLean.IndexArray.isBounded_eq_true_iff` → `NumLean.IndexArray.Lemmas.isBounded_eq_true_iff` (`NumLean.Storage.IndexArray`; `Lemmas`)
- `NumLean.IndexArray.isOffsetsValid_eq_true_iff` → `NumLean.IndexArray.Lemmas.isOffsetsValid_eq_true_iff` (`NumLean.Storage.IndexArray`; `Lemmas`)
- `NumLean.IndexArray.isSorted_eq_true_iff` → `NumLean.IndexArray.Lemmas.isSorted_eq_true_iff` (`NumLean.Storage.IndexArray`; `Lemmas`)
- `NumLean.IndexArray.length_toList` → `NumLean.IndexArray.Lemmas.length_toList` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.lt_foldl_succMax` → `NumLean.IndexArray.Internal.lt_foldl_succMax` (`NumLean.Storage.Internal.IndexArray.Storage`; Phase 6 s3)
- `NumLean.IndexArray.ofBuffer32` → deleted; use `NumLean.IndexArray.ofBuffer` (Phase 5 s3)
- `NumLean.IndexArray.ofBuffer32_toBuffer32` → deleted; use `NumLean.IndexArray.Lemmas.ofBuffer_toBuffer` (Phase 5 s3)
- `NumLean.IndexArray.ofBuffer64` → deleted; use `NumLean.IndexArray.ofBuffer` (Phase 5 s3)
- `NumLean.IndexArray.ofBuffer64_toBuffer64` → deleted; use `NumLean.IndexArray.Lemmas.ofBuffer_toBuffer` (Phase 5 s3)
- `NumLean.IndexArray.ofBuffer64_toBuffer64Wrapping` → `NumLean.IndexArray.Lemmas.ofBuffer_toBuffer64Wrapping` (`NumLean.Storage.IndexArrayLemmas`; Phase 5 s3, Phase 6 s3)
- `NumLean.IndexArray.offsetsValid_ofBuffer64_iff` → `NumLean.IndexArray.Lemmas.offsetsValid_ofBuffer_iff` (`NumLean.Tensor.IndirectLemmas`; Phase 5 s3, Phase 6 s3)
- `NumLean.IndexArray.size_toBuffer32` → deleted; use `NumLean.IndexArray.Lemmas.size_toBuffer` (Phase 5 s3)
- `NumLean.IndexArray.size_toBuffer64` → deleted; use `NumLean.IndexArray.Lemmas.size_toBuffer` (Phase 5 s3)
- `NumLean.IndexArray.size_toBuffer64Wrapping` → `NumLean.IndexArray.Lemmas.size_toBuffer64Wrapping` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.sorted_iff_adjacent` → `NumLean.IndexArray.Lemmas.sorted_iff_adjacent` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toBuffer32` → deleted; use `NumLean.IndexArray.toBuffer` (Phase 5 s3: `x.toBuffer UInt32 h`)
- `NumLean.IndexArray.toBuffer32_ofBuffer32` → deleted; use `NumLean.IndexArray.Lemmas.toBuffer_ofBuffer` (Phase 5 s3)
- `NumLean.IndexArray.toBuffer64` → deleted; use `NumLean.IndexArray.toBuffer` (Phase 5 s3: `x.toBuffer UInt64 h`)
- `NumLean.IndexArray.toBuffer64Wrapping` → `NumLean.IndexArray.toBuffer64Wrapping` (`NumLean.Storage.IndexArray`; Phase 4 s17: same name, another file)
- `NumLean.IndexArray.toBuffer64_ofBuffer64` → deleted; use `NumLean.IndexArray.Lemmas.toBuffer_ofBuffer` (Phase 5 s3)
- `NumLean.IndexArray.toList_append` → `NumLean.IndexArray.Lemmas.toList_append` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toList_extract` → `NumLean.IndexArray.Lemmas.toList_extract` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toList_injective` → `NumLean.IndexArray.Lemmas.toList_injective` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toList_map` → `NumLean.IndexArray.Lemmas.toList_map` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toList_ofFn` → `NumLean.IndexArray.Lemmas.toList_ofFn` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toList_push` → `NumLean.IndexArray.Lemmas.toList_push` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toList_set` → `NumLean.IndexArray.Lemmas.toList_set` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexArray.toNat_get_toBuffer64Wrapping` → `NumLean.IndexArray.Lemmas.toNat_get_toBuffer64Wrapping` (`NumLean.Storage.IndexArrayLemmas`; `Lemmas`)
- `NumLean.IndexInteger.allRange` → deleted; use `NumLean.allRcoNative` (Phase 2: `allRcoNative (start...stop) fun k hk => p (uget s k _)`)
- `NumLean.IndexInteger.allRange.loop` → deleted; use `NumLean.allRcoNative` (Phase 2)
- `NumLean.IndexInteger.allRange.loop_eq_true_iff` → deleted; use `NumLean.allRcoNative_eq_true` (Phase 2)
- `NumLean.IndexInteger.allRange_eq_true_iff` → deleted; use `NumLean.allRcoNative_eq_true` (Phase 2)
- `NumLean.IndexInteger.size_map` → `NumLean.IndexInteger.size_map` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_ofNatUSize_nat` → `NumLean.IndexInteger.toNat_ofNatUSize_nat` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_ofNatUSize_uint32` → `NumLean.IndexInteger.toNat_ofNatUSize_uint32` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_ofNatUSize_uint64` → `NumLean.IndexInteger.toNat_ofNatUSize_uint64` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_ofNatUSize_uint64_of_le` → `NumLean.IndexInteger.toNat_ofNatUSize_uint64_of_le` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_ofNat_nat` → `NumLean.IndexInteger.toNat_ofNat_nat` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_ofNat_uint64` → `NumLean.IndexInteger.toNat_ofNat_uint64` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_toUSize` → `NumLean.IndexInteger.toNat_toUSize` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.IndexInteger.toNat_usize_le` → `NumLean.IndexInteger.toNat_usize_le` (`NumLean.Storage.IndexIntegerLemmas`; Phase 6 s2: same name, another file)
- `NumLean.Internal.blockPosition` → `NumLean.Internal.blockPosition` (`NumLean.Index.Internal.FlatPosition`; Phase 4: same name, another file)
- `NumLean.Internal.blockPosition_eq_finProdFinEquiv` → `NumLean.Internal.blockPosition_eq_finProdFinEquiv` (`NumLean.Index.Internal.FlatPosition`; Phase 4: same name, another file)
- `NumLean.Internal.blockPosition_inj` → `NumLean.Internal.blockPosition_inj` (`NumLean.Index.Internal.FlatPosition`; Phase 4: same name, another file)
- `NumLean.Internal.blockPosition_lt` → `NumLean.Internal.blockPosition_lt` (`NumLean.Index.Internal.FlatPosition`; Phase 4: same name, another file)
- `NumLean.Internal.exists_of_getElem_indices_expandedCoo` → `NumLean.CsrMatrix.Internal.exists_of_getElem_indices_scalarEntries` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.expandedCoo` → deleted; use `NumLean.CsrMatrix.scalarEntries` (Phase 6 fix-1-1: the same term)
- `NumLean.Internal.getElem_indices_expandedCoo` → `NumLean.CsrMatrix.Internal.getElem_indices_scalarEntries` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.getElem_sum_stensor` → `NumLean.SmallTensor.Lemmas.getElem_sum` (`NumLean.SmallTensor.LinAlgLemmas`; Phase 2; `Lemmas`)
- `NumLean.Internal.getElem_toDense_expandedCoo` → `NumLean.CsrMatrix.Internal.getElem_toDense_scalarEntries` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.getElem_toDense_expandedCoo_of_forall_ne` → `NumLean.CsrMatrix.Internal.getElem_toDense_scalarEntries_of_forall_ne` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.getElem_toDense_expandedCoo_of_stored` → `NumLean.CsrMatrix.Internal.getElem_toDense_scalarEntries_of_stored` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.getElem_values_expandedCoo` → `NumLean.CsrMatrix.Internal.getElem_values_scalarEntries` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.matVecMul_zero_left` → `NumLean.SmallTensor.Lemmas.matVecMul_zero_left` (`NumLean.SmallTensor.LinAlgLemmas`; Phase 2; `Lemmas`)
- `NumLean.Internal.nnz_expandedCoo` → `NumLean.CsrMatrix.Internal.nnz_scalarEntries` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.toFin_eq_blockPosition` → `NumLean.CsrMatrix.Internal.toFin_eq_blockPosition` (`NumLean.Sparse.Internal.BlockProduct.Expand`; Phase 6 fix-1-1)
- `NumLean.Internal.transpose_matVecMul_zero_left` → `NumLean.SmallTensor.Lemmas.transpose_matVecMul_zero_left` (`NumLean.SmallTensor.LinAlgLemmas`; Phase 2; `Lemmas`)
- `NumLean.List.card_filter_getElem` → `List.card_filter_getElem` (`NumLean.Mathlib.Data.Fintype.Fin`; Phase 2)
- `NumLean.SmallTensor.blockIndex_lt` → `NumLean.SmallTensor.Lemmas.blockIndex_lt` (`NumLean.SmallTensor.ConvertLemmas`; Phase 2; `Lemmas`)
- `NumLean.SmallTensor.getElem_getElem_eq_getElem_flat` → `NumLean.SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat` (`NumLean.SmallTensor.ConvertLemmas`; Phase 2; `Lemmas`)
- `NumLean.SmallTensor.size_flat_blocks` → `NumLean.SmallTensor.Lemmas.size_flat_blocks` (`NumLean.SmallTensor.ConvertLemmas`; Phase 2; `Lemmas`)
- `NumLean.SmallTensor.unrolledSum_eq_foldl` → `NumLean.SmallTensor.Lemmas.unrolledSum_eq_foldl` (`NumLean.SmallTensor.Internal.Sum`; Phase 2; `Lemmas`)
- `NumLean.SmallTensor.unrolledSum_eq_foldl_of_le` → deleted; use `NumLean.SmallTensor.Lemmas.unrolledSum_eq_foldl` (Phase 2: now a private helper)
- `NumLean.SparseVector.Internal.BlockOp` → deleted; use `NumLean.ArrayType.scatterBlocks`, `NumLean.ArrayType.scatterAddBlocks` (Phase 2)
- `NumLean.SparseVector.Internal.Fits` → `NumLean.SparseVector.Internal.ScatterFit` (`NumLean.Sparse.Internal.SparseVector.Kernels`; Phase 7 s12)
- `NumLean.SparseVector.Internal.MergeFits` → `NumLean.SparseVector.Internal.MergeFit` (`NumLean.Sparse.Internal.SparseVector.MergeKernels`; Phase 7 s12)
- `NumLean.SparseVector.Internal.MergedValue` → `NumLean.SparseVector.Internal.MergedValue` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.MergesTo` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19: its conclusion is the list equation)
- `NumLean.SparseVector.Internal.MergesTo.indices_get` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19)
- `NumLean.SparseVector.Internal.MergesTo.nnz_eq` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19)
- `NumLean.SparseVector.Internal.MergesTo.values_get` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19)
- `NumLean.SparseVector.Internal.add_assoc_of_flat` → `NumLean.HasFlatRepr.add_assoc_of_flat` (`NumLean.Storage.HasFlatRepr.Lawful`; Phase 4: fewer hypotheses)
- `NumLean.SparseVector.Internal.add_zero_of_flat` → `NumLean.HasFlatRepr.add_zero_of_flat` (`NumLean.Storage.HasFlatRepr.Lawful`; Phase 4: fewer hypotheses)
- `NumLean.SparseVector.Internal.add_zero_right_of_flat` → `NumLean.HasFlatRepr.add_zero_right_of_flat` (`NumLean.Storage.HasFlatRepr.Lawful`; Phase 4: fewer hypotheses)
- `NumLean.SparseVector.Internal.axpyBlock` → deleted; use `NumLean.ArrayType.scatterAddBlocks` (Phase 2)
- `NumLean.SparseVector.Internal.axpyBlock.loop` → deleted; use `NumLean.ArrayType.scatterAddBlocks` (Phase 2)
- `NumLean.SparseVector.Internal.copyBlock` → deleted; use `NumLean.ArrayType.scatterBlocks` (Phase 2)
- `NumLean.SparseVector.Internal.copyBlock.loop` → deleted; use `NumLean.ArrayType.scatterBlocks` (Phase 2)
- `NumLean.SparseVector.Internal.decideMem` → `NumLean.SparseVector.Internal.decideMem` (`NumLean.Sparse.Internal.SparseVector.Sorted`; Phase 5 s19, Phase 6 s7: same name, another file)
- `NumLean.SparseVector.Internal.dot_eq_sum_getComp` → `NumLean.Tensor.Lemmas.dot_eq_sum_getComp` (`NumLean.Tensor.Algebra.ModuleLemmas`; Phase 4, decision 11)
- `NumLean.SparseVector.Internal.entry` → `NumLean.Tensor.Internal.entry` (`NumLean.Tensor.Internal.Compressed.Entry`; Phase 2)
- `NumLean.SparseVector.Internal.entrySet` → deleted; use `NumLean.SparseVector.Internal.entries` (Phase 5 s19)
- `NumLean.SparseVector.Internal.entry_add` → `NumLean.Tensor.Internal.entry_add` (`NumLean.Tensor.Internal.Compressed.Entry`; Phase 2)
- `NumLean.SparseVector.Internal.entry_map` → `NumLean.Tensor.Internal.entry_map` (`NumLean.Tensor.Internal.Compressed.Entry`; Phase 2)
- `NumLean.SparseVector.Internal.entry_mergeValues` → deleted; use `NumLean.SparseVector.Internal.entry_addValues` (Phase 5 s19)
- `NumLean.SparseVector.Internal.eq_add_of_cases` → deleted; use `NumLean.SparseVector.Lemmas.toDense_add` (Phase 5 s19: the case split is inline)
- `NumLean.SparseVector.Internal.eq_of_mem` → `NumLean.SparseVector.Internal.eq_of_mem` (`NumLean.Sparse.Internal.SparseVector.Sorted`; Phase 5 s19, Phase 6 s7: same name, another file)
- `NumLean.SparseVector.Internal.exists_unionIndices_iff` → deleted; use `NumLean.SparseVector.Lemmas.Pattern.mem_union` (Phase 5 s19)
- `NumLean.SparseVector.Internal.foldl_update_of_eq` → `Fin.foldl_update_of_eq` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.SparseVector.Internal.foldl_update_of_forall_ne` → `Fin.foldl_update_of_forall_ne` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.SparseVector.Internal.foldl_write_of_eq` → `Fin.foldl_write_of_eq` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.SparseVector.Internal.foldl_write_of_forall_ne` → `Fin.foldl_write_of_forall_ne` (`NumLean.Mathlib.Data.Fin.Foldl`; Phase 2)
- `NumLean.SparseVector.Internal.getElem_of_mergesTo` → deleted; use `NumLean.SparseVector.Internal.eq_addFormula_of_entries` (Phase 5 s19)
- `NumLean.SparseVector.Internal.get_axpyBlock` → deleted; use `NumLean.ArrayType.Internal.get_addBlock` (Phase 2)
- `NumLean.SparseVector.Internal.get_blockLoop` → `NumLean.ArrayType.Internal.get_blockLoop` (`NumLean.Storage.Internal.Scatter`; Phase 2, Phase 6 s5)
- `NumLean.SparseVector.Internal.get_copyBlock` → deleted; use `NumLean.ArrayType.Internal.get_writeBlock` (Phase 2)
- `NumLean.SparseVector.Internal.get_pushBlock` → `NumLean.ArrayType.Internal.get_pushBlock` (`NumLean.Storage.Internal.Scatter`; Phase 5 s3, Phase 6 s5)
- `NumLean.SparseVector.Internal.get_pushBlock_flat_lt` → `NumLean.ArrayType.Internal.get_pushBlock_flat_lt` (`NumLean.Storage.Internal.Scatter`; Phase 5 s3, Phase 6 s5)
- `NumLean.SparseVector.Internal.get_pushBlock_flat_size` → `NumLean.ArrayType.Internal.get_pushBlock_flat_size` (`NumLean.Storage.Internal.Scatter`; Phase 5 s3, Phase 6 s5)
- `NumLean.SparseVector.Internal.get_scatterLoop` → deleted; use `NumLean.ArrayType.Internal.get_blocksLoop`, `NumLean.ArrayType.get_scatterBlocks`, `NumLean.ArrayType.get_scatterAddBlocks` (Phase 2)
- `NumLean.SparseVector.Internal.map_fst_entryList` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19: the bridge is gone)
- `NumLean.SparseVector.Internal.map_fst_mergeList_entryList` → deleted; use `NumLean.SparseVector.Internal.map_fst_mergeList_entries` (Phase 5 s19)
- `NumLean.SparseVector.Internal.mem_block_iff` → `NumLean.ArrayType.Internal.mem_block_iff` (`NumLean.Storage.Internal.Scatter`; Phase 2, Phase 6 s5)
- `NumLean.SparseVector.Internal.mem_entryList_iff` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19: the bridge is gone)
- `NumLean.SparseVector.Internal.mem_entrySet` → deleted; use `NumLean.SparseVector.Internal.mem_entries` (Phase 5 s19)
- `NumLean.SparseVector.Internal.mem_keys_mergeList` → `NumLean.SparseVector.Internal.mem_keys_mergeList` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.mem_toList` → `NumLean.IndexArray.Lemmas.mem_toList` (`NumLean.Storage.IndexArrayLemmas`; Phase 5 s19, Phase 6 s3)
- `NumLean.SparseVector.Internal.mem_unionList` → deleted; use `NumLean.SparseVector.Internal.mem_unionKeys` (Phase 5 s19)
- `NumLean.SparseVector.Internal.mergeEntry` → deleted; use `NumLean.SparseVector.Internal.addValues` (Phase 5 s19)
- `NumLean.SparseVector.Internal.mergeEntry_eq` → deleted; use `NumLean.SparseVector.Internal.getElem_addValues` (Phase 5 s19)
- `NumLean.SparseVector.Internal.mergeList` → `NumLean.SparseVector.Internal.mergeList` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.mergeList_cons_cons` → `NumLean.SparseVector.Internal.mergeList_cons_cons` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.mergeList_nil_left` → `NumLean.SparseVector.Internal.mergeList_nil_left` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.mergeList_nil_right` → `NumLean.SparseVector.Internal.mergeList_nil_right` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.mergeValues` → deleted; use `NumLean.SparseVector.Internal.addValues` (Phase 5 s19)
- `NumLean.SparseVector.Internal.mergedValue_of_mem_mergeList` → `NumLean.SparseVector.Internal.mergedValue_of_mem_mergeList` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.neg_zero_of_flat` → `NumLean.HasFlatRepr.neg_zero_of_flat` (`NumLean.Storage.HasFlatRepr.Lawful`; Phase 4: fewer hypotheses)
- `NumLean.SparseVector.Internal.neg_zero_scalar` → deleted, no replacement (Phase 4: a private helper of `Storage/HasFlatRepr/Lawful.lean`)
- `NumLean.SparseVector.Internal.off_le` → deleted; use `USize.toNat_mul_toUSize_block` (Phase 4)
- `NumLean.SparseVector.Internal.pairwise_entryList` → deleted; use `NumLean.SparseVector.Internal.mergeKernel_spec` (Phase 5 s19: the bridge is gone)
- `NumLean.SparseVector.Internal.pairwise_mergeList` → `NumLean.SparseVector.Internal.pairwise_mergeList` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.pushBlock` → `NumLean.ArrayType.Internal.pushBlock` (`NumLean.Storage.Internal.Scatter`; Phase 5 s3)
- `NumLean.SparseVector.Internal.pushBlock.loop` → `NumLean.ArrayType.Internal.pushBlock.loop` (`NumLean.Storage.Internal.Scatter`; Phase 5 s3)
- `NumLean.SparseVector.Internal.scatterLoop` → deleted; use `NumLean.ArrayType.Internal.blocksLoop` (Phase 2)
- `NumLean.SparseVector.Internal.scatter_obs_eq_foldl` → `NumLean.scatter_obs_eq_foldl` (`NumLean.Loop.Internal.RcoNative`; Phase 2)
- `NumLean.SparseVector.Internal.size_uset` → deleted; use `NumLean.ArrayType.size_uset` (Phase 2: a duplicate)
- `NumLean.SparseVector.Internal.smul_zero_of_flat` → `NumLean.HasFlatRepr.smul_zero_of_flat` (`NumLean.Storage.HasFlatRepr.Lawful`; Phase 4: fewer hypotheses)
- `NumLean.SparseVector.Internal.snd_eq_of_mem_of_mem` → `NumLean.SparseVector.Internal.snd_eq_of_mem_of_mem` (`NumLean.Sparse.Internal.SparseVector.MergeFormula`; Phase 5 s18: same name, another file)
- `NumLean.SparseVector.Internal.snd_mem_mergeList_entryList` → deleted; use `NumLean.SparseVector.Internal.snd_of_mem_mergeList_entries` (Phase 5 s19)
- `NumLean.SparseVector.Internal.sortedLT_toList` → `NumLean.SparseVector.Internal.sortedLT_toList` (`NumLean.Sparse.Internal.SparseVector.Sorted`; Phase 5 s19, Phase 6 s7: same name, another file)
- `NumLean.SparseVector.Internal.sorted_bounded_of_mergesTo` → deleted; use `NumLean.SparseVector.Internal.sorted_bounded_of_entries_eq_mergeList` (Phase 5 s19)
- `NumLean.SparseVector.Internal.sum_ite_eq_length_filter` → deleted; use `List.sum_map_ite` (Phase 4)
- `NumLean.SparseVector.Internal.toNat_cast_of_lt` → `NumLean.IndexInteger.toNat_cast_of_lt` (`NumLean.Storage.IndexIntegerLemmas`; Phase 4)
- `NumLean.SparseVector.Internal.unionList` → deleted; use `NumLean.SparseVector.Internal.unionKeys` (Phase 5 s19)
- `NumLean.SparseVector.Internal.zero_add_of_flat` → `NumLean.HasFlatRepr.zero_add_of_flat` (`NumLean.Storage.HasFlatRepr.Lawful`; Phase 4: fewer hypotheses)
- `NumLean.SparseVector.Pattern.ext_of_mem` → `NumLean.SparseVector.Lemmas.Pattern.ext_of_mem` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.getElem_injective` → `NumLean.SparseVector.Lemmas.Pattern.getElem_injective` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.getElem_lt_getElem_iff` → `NumLean.SparseVector.Lemmas.Pattern.getElem_lt_getElem_iff` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.mem_union` → `NumLean.SparseVector.Lemmas.Pattern.mem_union` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.mem_union_left` → `NumLean.SparseVector.Lemmas.Pattern.mem_union_left` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.mem_union_right` → `NumLean.SparseVector.Lemmas.Pattern.mem_union_right` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.nnz_le` → `NumLean.SparseVector.Lemmas.Pattern.nnz_le` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.orderEmbedding_apply` → `NumLean.SparseVector.Lemmas.Pattern.orderEmbedding_apply` (`NumLean.Sparse.Bridge.Matrix`; `Lemmas`)
- `NumLean.SparseVector.Pattern.union_comm` → `NumLean.SparseVector.Lemmas.Pattern.union_comm` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.union_self` → `NumLean.SparseVector.Lemmas.Pattern.union_self` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.Pattern.val_getElem` → `NumLean.SparseVector.Lemmas.Pattern.val_getElem` (`NumLean.Sparse.SparseVector.PatternLemmas`; `Lemmas`)
- `NumLean.SparseVector.addSamePattern_eq_add` → `NumLean.SparseVector.Lemmas.addSamePattern_eq_add` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.add_def` → `NumLean.SparseVector.Lemmas.add_def` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.add_eq` → deleted; use `NumLean.SparseVector.add` (Phase 6 s9: the body of `add` is the formula (`unfold`))
- `NumLean.SparseVector.axpy_eq` → `NumLean.SparseVector.Lemmas.axpy_eq` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.dot_eq_dot_toDense` → `NumLean.SparseVector.Lemmas.dot_eq_dot_toDense` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.ext_of_toDense` → `NumLean.SparseVector.Lemmas.ext_of_toDense` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.findSorted_eq_some_iff` → `NumLean.SparseVector.Lemmas.findSorted_eq_some_iff` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.getElem_eq_get` → `NumLean.SparseVector.Lemmas.getElem_eq_get` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.getElem_index` → `NumLean.SparseVector.Lemmas.getElem_index` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.getElem_of_forall_ne` → `NumLean.SparseVector.Lemmas.getElem_of_forall_ne` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.getElem_toDense` → `NumLean.SparseVector.Lemmas.getElem_toDense` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.getElem_toDense_index` → `NumLean.SparseVector.Lemmas.getElem_toDense_index` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.getElem_toDense_of_forall_ne` → `NumLean.SparseVector.Lemmas.getElem_toDense_of_forall_ne` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.mk?_eq_none` → `NumLean.SparseVector.Lemmas.mk?_eq_none` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.mk?_eq_some` → `NumLean.SparseVector.Lemmas.mk?_eq_some` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.nnz_ofDense` → `NumLean.SparseVector.Lemmas.nnz_ofDense` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.ofDense_eq` → deleted; use `NumLean.SparseVector.ofDense` (Phase 6 s8: the body of `ofDense` is the formula (`unfold`))
- `NumLean.SparseVector.pattern_add` → `NumLean.SparseVector.Lemmas.pattern_add` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.pattern_addSamePattern` → `NumLean.SparseVector.Lemmas.pattern_addSamePattern` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.pattern_neg` → `NumLean.SparseVector.Lemmas.pattern_neg` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.pattern_smul` → `NumLean.SparseVector.Lemmas.pattern_smul` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.toDense_add` → `NumLean.SparseVector.Lemmas.toDense_add` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.toDense_addSamePattern` → `NumLean.SparseVector.Lemmas.toDense_addSamePattern` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.toDense_neg` → `NumLean.SparseVector.Lemmas.toDense_neg` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.toDense_ofDense` → `NumLean.SparseVector.Lemmas.toDense_ofDense` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.toDense_smul` → `NumLean.SparseVector.Lemmas.toDense_smul` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.SparseVector.toDense_zero` → `NumLean.SparseVector.Lemmas.toDense_zero` (`NumLean.Sparse.SparseVectorLemmas`; `Lemmas`)
- `NumLean.Tensor.getElem_gatherAt` → `NumLean.Tensor.Lemmas.getElem_gatherAt` (`NumLean.Tensor.IndirectLemmas`; Phase 2; `Lemmas`)
- `NumLean.Tensor.getElem_reindex_of_fin'` → deleted; use `NumLean.Tensor.Lemmas.getElem_reindex_of_fin` (Phase 2)
- `NumLean.Tensor.getElem_reindex_to_fin'` → deleted; use `NumLean.Tensor.Lemmas.getElem_reindex_to_fin` (Phase 2)
- `NumLean.Tensor.matrixEquiv_transpose` → `NumLean.Tensor.Lemmas.matrixEquiv_transpose` (`NumLean.Tensor.LinAlgLemmas`; Phase 2; `Lemmas`)
- `NumLean.Tensor.toFin_pair` → `NumLean.IndexType.toFin_pair` (`NumLean.Index.IndexTypeLemmas`; Phase 2)
- `NumLean.Tensor.val_toFin_pair` → `NumLean.IndexType.val_toFin_pair` (`NumLean.Index.IndexTypeLemmas`; Phase 2)
- `NumLean.rcoNativeEntriesFrom_usize_map_toNat` → `NumLean.rcoNativeEntriesFrom_usize_map_toNat` (`NumLean.Loop.Internal.RcoNative`; Phase 2: same name, another file)

##### Check

1427 public declarations at `64d8dbb` (894 theorems, 407 `def`, 28 `abbrev`, 15 structures, 1 class, 1 inductive, 3 named instances, 75 structure and class fields and 3 constructors), read by a namespace-tracking extractor (`/tmp/p7decl/extract.py`, not committed) from `git -C ~/scilean/NumLeanSparse show 64d8dbb:<file>` for the 117 library modules; the same extractor over `NumLean/Sparse/` at `13b3695` gives the same 1427 names. 741 lines: 528 `→` lines (493 to a new name, 35 with the name unchanged in another file) and 213 `deleted` lines (4 with no replacement); 686 declarations with an unchanged name are left out. 1427 = 741 + 686.

How the lines were made (a script outside the repository, `/tmp/p7decl/resolve.py`): 126 from the Phase 2 lines of the earlier version of this section (31 of them followed by the `Lemmas` rule), 298 by the `Lemmas` rule alone, accepted only when the new name exists and is the only candidate, 35 from a dump of the module of every declaration of the environment, and 282 by hand from sections 1 and 2 of the records of Phases 4 to 7, which also override a rule where an old name was reused (the fold laws above). Two names that no record gives were found with `git log -S`: `CompressedPattern.Internal.toUSize_uget_pointers_zero` and `toNat_toUSize_uget_pointers_succ` became private in Phase 5 s13 (`d3cdcc6d`). One old name of the earlier version was wrong and is corrected here: `rcoNativeEntriesFrom_usize_map_toNat` was `NumLean.rcoNativeEntriesFrom_usize_map_toNat` in NumLeanSparse, not `NumLean.IndexInteger.…`.

Checked with `/tmp/p7decl/Check.lean` (not committed): `import NumLean`, then a `run_cmd` with `(← getEnv).contains` over three lists taken from the lines above and from the 1427 old names, run by `lake env lean /tmp/p7decl/Check.lean` from the repository (it reads the built `.olean` files and builds nothing). Results: all 653 distinct targets and replacements resolve (core and Mathlib names included): 0 unresolved; all 686 old names that have no line resolve unchanged: 0 failures; none of the 706 old names of the `→` lines to a new name and of the `deleted` lines resolves: 0 still present. The module of each of the 686 is a module of its old module's line in section 1 (checked against the dump of the environment, `Lean.Environment.getModuleIdxFor?`); the 35 that are not have a line.

#### 3. What SciLeanFEM's bump needs

Checked read-only in `~/scilean/SciLeanFEM` on 2026-11-18, at its commit `6faac9a955504847dd45871654f287f2e9eeb28a` ("Use the cached automorphism list in vertexIdents", 2026-11-09); the working tree has one untracked file, `ai/notes/basis_plan.md`. Looked at again on 2026-11-20 (Phase 7): the same commit and the same untracked file; the names below are those of the final tree.

- Its `lakefile.toml` has `[[require]] name = "NumLean"`, `git = "git@github.com:scilean/NumLean.git"`, `rev = "v4.35.0"` (a tag; `lake-manifest.json` locks it at `68922ed0469ebbf45abba91d05859458dbb8227d`), next to `mathlib` at `v4.35.0` and `SciLean` at `v4.35.0`. It has no `NumLeanSparse` require. `moreLeancArgs = ["-mfma", "-ffp-contract=off"]` is already there.
- `grep -rn NumLeanSparse` over the repository, leaving out `.lake`, `.agentcall` and `.git`, finds no file. SciLeanFEM does not use the sparse package yet: its own `Assembly.CSR` is what `## SciLeanFEM migration` of `ai/notes/sparse_fem_support_plan.md` replaces.

The bump is then:

1. Move the `NumLean` require to a revision that contains this merge (a new tag of NumLean; the tag is the owner's to cut). Nothing else in the `lakefile.toml` changes.
2. Import `NumLean` (everything), or the topic modules the code uses, instead of any `NumLeanSparse.*`: `NumLean.Sparse` (all of `NumLean/Sparse/`), or one file of it: `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix`, `NumLean.Sparse.CooTensor`, `NumLean.Sparse.SparseVector` (and `NumLean.Sparse.SparseVector.Pattern`), `NumLean.Sparse.Compressed`, `NumLean.Sparse.Operations` (the conversions `transpose`, `toCsc`, `toCsr`, and `diagonal`, `submatrix`, `isSymmetric`, `symmetryDefect`), `NumLean.Sparse.LinAlg` (the products `A *ᵥ x`, `x *ᵥ A`, `A *ᵥ B`, and the block products), `NumLean.Sparse.Bridge.Matrix` and `NumLean.Sparse.Bridge.PosDef` (the Mathlib matrix, symmetry, positive definiteness); then `NumLean.Storage.IndexArray`, `NumLean.Tensor.Compressed` and `NumLean.Tensor.Indirect` (`Tensor.gatherAt`, `Tensor.countOffsets`, `Tensor.StableSortOf`). The theorems of each module are in the lemma module next to it (`NumLean.Sparse.CsrMatrixLemmas`, `NumLean.Sparse.OperationsLemmas`, `NumLean.Sparse.LinAlgLemmas`, `NumLean.Tensor.IndirectLemmas`, …), in the namespace `<Type>.Lemmas`. The module of every old name is in section 1. Where the archived migration note names files: the bridge to Mathlib is `NumLean/Sparse/Bridge/Matrix.lean` and `NumLean/Sparse/Bridge/PosDef.lean`; `diagonal`, `submatrix` and the symmetry check are in `NumLean/Sparse/Operations.lean`, the products in `NumLean/Sparse/LinAlg.lean`; the local copy of `Tensor.matrixEquiv_transpose` is gone, the theorem is `Tensor.Lemmas.matrixEquiv_transpose` in `NumLean/Tensor/LinAlgLemmas.lean`; the run-numbering and compress specifications (`RunsOf`, `runNumbers_spec`, `compressKernel_spec`) are in `NumLean/Sparse/Internal/CooTensor/KernelsSpec.lean`; and the example files that the note cites are `Tests/Sparse/Bridge.lean` and `Tests/Sparse/Submatrix.lean`.
3. No new `require`, no Lean option and no link argument (Phase 1 record, section 4: the sparse code needed no option or library of its own).
4. `Mathlib.LinearAlgebra.Matrix.Symmetric` (imported by `NumLean/Sparse/Bridge/Matrix.lean`) and `Mathlib.LinearAlgebra.Matrix.PosDef` (imported by `NumLean/Sparse/Bridge/PosDef.lean`) come with the Mathlib that SciLeanFEM already requires; SciLeanFEM already imports `Mathlib.LinearAlgebra.Matrix.PosDef` itself (`SciLeanFEM/Assembly/Internal/Spec/CSR.lean`).

**The migration table.** `## SciLeanFEM migration` of `ai/notes/sparse_fem_support_plan.md` is the table of what SciLeanFEM's CSR becomes (`CsrMatrix R (Fin n) (Fin n)`, `CooTensor`, `*ᵥ`, `diagonal`, `submatrix`, `symmetryDefect`). It was written against NumLeanSparse and says "every NumLeanSparse name below exists in `NumLeanSparse/`"; its names are NumLean names, and since the port to master's layout the theorems are in `<Type>.Lemmas` (`NumLean.CsrMatrix.Lemmas.getElem_diagonal`, not `NumLean.CsrMatrix.getElem_diagonal`). The archived note is not edited; this section is its table at the final names. The check was made again in Phase 7, on the final tree, with a script outside the repository (`/tmp/p7table/Resolve.lean`, not committed: `import NumLean`, a `run_cmd` that indexes every declaration under `NumLean` by its last component with the module that declares it, `env.getModuleIdxFor?`, run by `lake env lean`). The backticked tokens of `### Counterparts of the SciLeanFEM theorems (Phase 3)` and of `## SciLeanFEM migration` are 1337 occurrences of 403 distinct identifier-like tokens. 88 of them resolve to a declaration of the namespaces `CsrMatrix`, `CscMatrix`, `CooTensor`, `SparseVector`, `CompressedPattern`, `CompressedLayout`, `Tensor` or `IndexArray` (a qualified token such as `CsrMatrix.getElem_submatrix` has to match its qualifier); the others are SciLeanFEM, SciLean or Mathlib names, variables, files or prose (`CSR`, `eliminate`, `cgJacobi`, `keySum`, `A.n`, …). **Of the NumLean names of the tables, five no longer exist under their Phase 3 name:** `getElem_matVecMul_eq_sum` and `getElem_vecMatMul_eq_sum` (Phase 4: the sum law has the plain name, `getElem_matVecMul`; the fold over the stored entries, which was `getElem_matVecMul`, is now `getElem_matVecMul_eq_foldSegment` for `CsrMatrix` and `getElem_matVecMul_eq_foldInner` for `CscMatrix`), `symmetryDefect_eq` (Phase 6: `symmetryDefect_eq_foldStored`, with the new `symmetryDefect_eq_norm`), `CompressedPattern.countPointers` (Phase 2: `Tensor.countOffsets`) and `SparseVector.ofDense_eq` (Phase 6: deleted, `unfold SparseVector.ofDense` gives the formula). Every other name resolves at the namespace and module of the table. The columns: the name as the migration table writes it; its final name or names (`CsrMatrix` and `CscMatrix` have the same API, so both are listed); the module that declares it.

| name in the migration table | final name | module | change |
|---|---|---|---|
| `CsrMatrix` | `NumLean.CsrMatrix` | `NumLean.Sparse.CsrMatrix` |  |
| `CscMatrix` | `NumLean.CscMatrix` | `NumLean.Sparse.CscMatrix` |  |
| `CooTensor` | `NumLean.CooTensor` | `NumLean.Sparse.CooTensor` |  |
| `SparseVector` | `NumLean.SparseVector` | `NumLean.Sparse.SparseVector` |  |
| `SparseVector.Pattern` | `NumLean.SparseVector.Pattern` | `NumLean.Sparse.SparseVector.Pattern` |  |
| `CompressedPattern` | `NumLean.CompressedPattern` | `NumLean.Tensor.Compressed` |  |
| `CompressedLayout` | `NumLean.CompressedLayout` | `NumLean.Tensor.Compressed` |  |
| `IndexArray` | `NumLean.IndexArray` | `NumLean.Storage.IndexArray` |  |
| `A.nnz` | `NumLean.CsrMatrix.nnz`, `NumLean.CscMatrix.nnz` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` |  |
| `A.pointers` | `NumLean.CsrMatrix.pointers`, `NumLean.CscMatrix.pointers` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` |  |
| `A.indices` | `NumLean.CsrMatrix.indices`, `NumLean.CscMatrix.indices` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` |  |
| `A.values` | `NumLean.CsrMatrix.values`, `NumLean.CscMatrix.values` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` |  |
| `CsrMatrix.mk?` | `NumLean.CsrMatrix.mk?` | `NumLean.Sparse.CsrMatrix` |  |
| `CsrMatrix.ofValid` | `NumLean.CsrMatrix.ofValid` | `NumLean.Sparse.CsrMatrix` |  |
| `CompressedPattern.Valid` | `NumLean.CompressedPattern.Valid` | `NumLean.Tensor.Compressed` |  |
| `CsrMatrix.ofCoo` | `NumLean.CsrMatrix.ofCoo`, `NumLean.CscMatrix.ofCoo` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` |  |
| `CsrMatrix.ofSparseVector` | `NumLean.CsrMatrix.ofSparseVector` | `NumLean.Sparse.CsrMatrix` |  |
| `CooTensor.empty`, `CooTensor.push`, `CooTensor.ofFn`, `CooTensor.compress` | `NumLean.CooTensor.empty`, `NumLean.CooTensor.push`, `NumLean.CooTensor.ofFn`, `NumLean.CooTensor.compress` | `NumLean.Sparse.CooTensor` |  |
| `toDense`, `CsrMatrix.toDense` | `NumLean.CsrMatrix.toDense`, `NumLean.CscMatrix.toDense`, `NumLean.CooTensor.toDense`, `NumLean.SparseVector.toDense` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix`, `NumLean.Sparse.CooTensor`, `NumLean.Sparse.SparseVector` |  |
| `toCoo` | `NumLean.CsrMatrix.toCoo`, `NumLean.CscMatrix.toCoo` | `NumLean.Sparse.CsrMatrix`, `NumLean.Sparse.CscMatrix` |  |
| `A.diagonal` | `NumLean.CsrMatrix.diagonal`, `NumLean.CscMatrix.diagonal` | `NumLean.Sparse.Operations` |  |
| `A.submatrix` | `NumLean.CsrMatrix.submatrix`, `NumLean.CscMatrix.submatrix` | `NumLean.Sparse.Operations` |  |
| `isSymmetric`, `IsSymmetric`, `symmetryDefect` | `NumLean.CsrMatrix.isSymmetric`, `NumLean.CsrMatrix.IsSymmetric`, `NumLean.CsrMatrix.symmetryDefect`, `NumLean.CscMatrix.isSymmetric`, `NumLean.CscMatrix.IsSymmetric`, `NumLean.CscMatrix.symmetryDefect` | `NumLean.Sparse.Operations` |  |
| `A *ᵥ x` (`matVecMul`) | `NumLean.CsrMatrix.matVecMul`, `NumLean.CscMatrix.matVecMul` | `NumLean.Sparse.LinAlg` |  |
| `SparseVector.ofDense` | `NumLean.SparseVector.ofDense` | `NumLean.Sparse.SparseVector` |  |
| `CompressedLayout.foldSegment` | `NumLean.CompressedLayout.foldSegment` | `NumLean.Tensor.Compressed` |  |
| `Tensor.matrixEquiv`, `Tensor.linearEquivFun` | `NumLean.Tensor.matrixEquiv`, `NumLean.Tensor.linearEquivFun` | `NumLean.Tensor.Algebra.Equiv` |  |
| `Tensor.gatherAt` | `NumLean.Tensor.gatherAt` | `NumLean.Tensor.Indirect` |  |
| `Tensor.getElem_gatherAt` | `NumLean.Tensor.Lemmas.getElem_gatherAt` | `NumLean.Tensor.IndirectLemmas` |  |
| `Tensor.countOffsets` | `NumLean.Tensor.countOffsets` | `NumLean.Tensor.Indirect` |  |
| `StableSortOf` | `NumLean.Tensor.StableSortOf` | `NumLean.Tensor.Indirect` |  |
| `SparseVector.Pattern.orderEmbedding` | `NumLean.SparseVector.Pattern.orderEmbedding` | `NumLean.Sparse.Bridge.Matrix` |  |
| `getElem_toDense` | `NumLean.CsrMatrix.Lemmas.getElem_toDense`, `NumLean.CscMatrix.Lemmas.getElem_toDense`, `NumLean.CooTensor.Lemmas.getElem_toDense`, `NumLean.SparseVector.Lemmas.getElem_toDense` | `NumLean.Sparse.CsrMatrixLemmas`, `NumLean.Sparse.CscMatrixLemmas`, `NumLean.Sparse.CooTensorLemmas`, `NumLean.Sparse.SparseVectorLemmas` |  |
| `getElem_toDense_index` | `NumLean.CsrMatrix.Lemmas.getElem_toDense_index`, `NumLean.CscMatrix.Lemmas.getElem_toDense_index`, `NumLean.SparseVector.Lemmas.getElem_toDense_index` | `NumLean.Sparse.CsrMatrixLemmas`, `NumLean.Sparse.CscMatrixLemmas`, `NumLean.Sparse.SparseVectorLemmas` |  |
| `getElem_toDense_of_forall_ne` | `NumLean.CsrMatrix.Lemmas.getElem_toDense_of_forall_ne`, `NumLean.CscMatrix.Lemmas.getElem_toDense_of_forall_ne`, `NumLean.CooTensor.Lemmas.getElem_toDense_of_forall_ne`, `NumLean.SparseVector.Lemmas.getElem_toDense_of_forall_ne` | `NumLean.Sparse.CsrMatrixLemmas`, `NumLean.Sparse.CscMatrixLemmas`, `NumLean.Sparse.CooTensorLemmas`, `NumLean.Sparse.SparseVectorLemmas` |  |
| `getElem_ofCoo` | `NumLean.CsrMatrix.Lemmas.getElem_ofCoo`, `NumLean.CscMatrix.Lemmas.getElem_ofCoo` | `NumLean.Sparse.CsrMatrixLemmas`, `NumLean.Sparse.CscMatrixLemmas` |  |
| `toDense_ofCoo` | `NumLean.CsrMatrix.Lemmas.toDense_ofCoo`, `NumLean.CscMatrix.Lemmas.toDense_ofCoo` | `NumLean.Sparse.CsrMatrixLemmas`, `NumLean.Sparse.CscMatrixLemmas` |  |
| `getElem_toDense_eq_sum` | `NumLean.CooTensor.Lemmas.getElem_toDense_eq_sum` | `NumLean.Sparse.CooTensorLemmas` |  |
| `getElem_toDense_push` | `NumLean.CooTensor.Lemmas.getElem_toDense_push` | `NumLean.Sparse.CooTensorLemmas` |  |
| `sorted_compress`, `toDense_compress`, `getElem_values_compress`, `exists_indices_compress_iff` | `NumLean.CooTensor.Lemmas.sorted_compress`, `NumLean.CooTensor.Lemmas.toDense_compress`, `NumLean.CooTensor.Lemmas.getElem_values_compress`, `NumLean.CooTensor.Lemmas.exists_indices_compress_iff` | `NumLean.Sparse.CooTensorLemmas` |  |
| `getElem_diagonal` | `NumLean.CsrMatrix.Lemmas.getElem_diagonal`, `NumLean.CscMatrix.Lemmas.getElem_diagonal` | `NumLean.Sparse.OperationsLemmas` |  |
| `getElem_submatrix`, `getElem_toDense_submatrix` | `NumLean.CsrMatrix.Lemmas.getElem_submatrix`, `NumLean.CscMatrix.Lemmas.getElem_submatrix`, `NumLean.CsrMatrix.Lemmas.getElem_toDense_submatrix`, `NumLean.CscMatrix.Lemmas.getElem_toDense_submatrix` | `NumLean.Sparse.OperationsLemmas` |  |
| `getElem_matVecMul_eq_sum` | `NumLean.CsrMatrix.Lemmas.getElem_matVecMul`, `NumLean.CscMatrix.Lemmas.getElem_matVecMul` | `NumLean.Sparse.LinAlgLemmas` | renamed: the sum law has the plain name |
| `getElem_matVecMul` (the fold over the stored entries of the row) | `NumLean.CsrMatrix.Lemmas.getElem_matVecMul_eq_foldSegment`, `NumLean.CscMatrix.Lemmas.getElem_matVecMul_eq_foldInner` | `NumLean.Sparse.LinAlgLemmas` | renamed: the fold form has the suffixed name |
| `toDense_matVecMul` | `NumLean.CsrMatrix.Lemmas.toDense_matVecMul`, `NumLean.CscMatrix.Lemmas.toDense_matVecMul` | `NumLean.Sparse.LinAlgLemmas` |  |
| `isSymmetric_eq_true_iff` | `NumLean.CsrMatrix.Lemmas.isSymmetric_eq_true_iff`, `NumLean.CscMatrix.Lemmas.isSymmetric_eq_true_iff` | `NumLean.Sparse.OperationsLemmas` |  |
| `symmetryDefect_eq` | `NumLean.CsrMatrix.Lemmas.symmetryDefect_eq_foldStored`, `NumLean.CscMatrix.Lemmas.symmetryDefect_eq_foldStored`, `NumLean.CsrMatrix.Lemmas.symmetryDefect_eq_norm`, `NumLean.CscMatrix.Lemmas.symmetryDefect_eq_norm` | `NumLean.Sparse.OperationsLemmas` | renamed: `symmetryDefect_eq_foldStored` is the fold, `symmetryDefect_eq_norm` the sup norm at exact reals |
| `matrixEquiv_toDense_apply` | `NumLean.CsrMatrix.Lemmas.matrixEquiv_toDense_apply`, `NumLean.CscMatrix.Lemmas.matrixEquiv_toDense_apply` | `NumLean.Sparse.Bridge.Matrix` |  |
| `matrixEquiv_mulVec` | `NumLean.CsrMatrix.Lemmas.matrixEquiv_mulVec`, `NumLean.CscMatrix.Lemmas.matrixEquiv_mulVec` | `NumLean.Sparse.Bridge.Matrix` |  |
| `matrixEquiv_vecMul` | `NumLean.CsrMatrix.Lemmas.matrixEquiv_vecMul`, `NumLean.CscMatrix.Lemmas.matrixEquiv_vecMul` | `NumLean.Sparse.Bridge.Matrix` |  |
| `matrixEquiv_mul` | `NumLean.CsrMatrix.Lemmas.matrixEquiv_mul`, `NumLean.CscMatrix.Lemmas.matrixEquiv_mul` | `NumLean.Sparse.Bridge.Matrix` |  |
| `matrixEquiv_transpose` | `NumLean.CsrMatrix.Lemmas.matrixEquiv_transpose`, `NumLean.CscMatrix.Lemmas.matrixEquiv_transpose` | `NumLean.Sparse.Bridge.Matrix` |  |
| `linearEquivFun_diagonal` | `NumLean.CsrMatrix.Lemmas.linearEquivFun_diagonal`, `NumLean.CscMatrix.Lemmas.linearEquivFun_diagonal` | `NumLean.Sparse.Bridge.Matrix` |  |
| `isSymmetric_iff_isSymm` | `NumLean.CsrMatrix.Lemmas.isSymmetric_iff_isSymm`, `NumLean.CscMatrix.Lemmas.isSymmetric_iff_isSymm` | `NumLean.Sparse.Bridge.Matrix` |  |
| `matrixEquiv_submatrix` | `NumLean.CsrMatrix.Lemmas.matrixEquiv_submatrix`, `NumLean.CscMatrix.Lemmas.matrixEquiv_submatrix` | `NumLean.Sparse.Bridge.Matrix` |  |
| `coe_matVecMulLinearMap` | `NumLean.CsrMatrix.Lemmas.coe_matVecMulLinearMap`, `NumLean.CscMatrix.Lemmas.coe_matVecMulLinearMap` | `NumLean.Sparse.Bridge.Matrix` |  |
| `matVecMulLinearMap` | `NumLean.CsrMatrix.matVecMulLinearMap`, `NumLean.CscMatrix.matVecMulLinearMap` | `NumLean.Sparse.Bridge.Matrix` |  |
| `dotProduct_matVecMul_eq_sum` | `NumLean.CsrMatrix.Lemmas.dotProduct_matVecMul_eq_sum`, `NumLean.CscMatrix.Lemmas.dotProduct_matVecMul_eq_sum` | `NumLean.Sparse.Bridge.PosDef` |  |
| `dotProduct_matVecMul_comm` | `NumLean.CsrMatrix.Lemmas.dotProduct_matVecMul_comm`, `NumLean.CscMatrix.Lemmas.dotProduct_matVecMul_comm` | `NumLean.Sparse.Bridge.PosDef` |  |
| `dotProduct_matVecMul_pos` | `NumLean.CsrMatrix.Lemmas.dotProduct_matVecMul_pos`, `NumLean.CscMatrix.Lemmas.dotProduct_matVecMul_pos` | `NumLean.Sparse.Bridge.PosDef` |  |
| `isHermitian_of_isSymmetric` | `NumLean.CsrMatrix.Lemmas.isHermitian_of_isSymmetric`, `NumLean.CscMatrix.Lemmas.isHermitian_of_isSymmetric` | `NumLean.Sparse.Bridge.PosDef` |  |
| `diagonal_pos` | `NumLean.CsrMatrix.Lemmas.diagonal_pos`, `NumLean.CscMatrix.Lemmas.diagonal_pos` | `NumLean.Sparse.Bridge.PosDef` |  |
| `CooTensor.Internal.RunsOf`, `runNumbers_spec` | `NumLean.CooTensor.Internal.RunsOf`, `NumLean.CooTensor.Internal.runNumbers_spec` | `NumLean.Sparse.Internal.CooTensor.KernelsSpec` |  |
| `SparseVector.Pattern.Internal.rank`, `rank_lt_rank_succ_iff`, `getElem_rank_getElem`, `indices_getElem_rank` | `NumLean.SparseVector.Pattern.Internal.rank`, `NumLean.SparseVector.Pattern.Internal.rank_lt_rank_succ_iff`, `NumLean.SparseVector.Pattern.Internal.getElem_rank_getElem`, `NumLean.SparseVector.Pattern.Internal.indices_getElem_rank` | `NumLean.Sparse.Internal.Submatrix.Rank` |  |
| `Tensor.matrixEquiv_transpose` | `NumLean.Tensor.Lemmas.matrixEquiv_transpose` | `NumLean.Tensor.LinAlgLemmas` | the local copy in `Internal/SparseMatrixMathlib/TensorEquiv.lean` was deleted (Phase 2); it is a theorem of `Tensor.Lemmas` now |
| `getElem_vecMatMul_eq_sum` | `NumLean.CsrMatrix.Lemmas.getElem_vecMatMul`, `NumLean.CscMatrix.Lemmas.getElem_vecMatMul` | `NumLean.Sparse.LinAlgLemmas` | renamed, as `getElem_matVecMul_eq_sum` |
| `CompressedPattern.countPointers` | `NumLean.Tensor.countOffsets` | `NumLean.Tensor.Indirect` | deleted (Phase 2 record 2.5); the counting pass of `CsrMatrix.ofCoo` is `Tensor.countOffsets` |
| `SparseVector.ofDense_eq` | none: `unfold SparseVector.ofDense` | `NumLean.Sparse.SparseVector` | deleted (Phase 6 record 2, s8): the body of `ofDense` is its formula, the positions are `SparseVector.Pattern.filter` of the entries that are not `0` |

#### 4. Details settled in the phase

- **Archived notes (s1).** `ai/notes/sparse_first_pass_plan.md`, `sparse_fem_support_plan.md` and `sparse_kernel_definitions_plan.md` are copies of the NumLeanSparse notes at `64d8dbb`, each with the line `Workflow-archived: merged from NumLeanSparse 2026-11-17, kept as a record` and an empty line after the title, so that a workflow does not run them; `diff <source> <(sed '3,4d' copy)` is empty for each. The old note paths in `scripts/bench_select.sh`, `Benchmarks/CBaseline/sparse/select.budget` and `scripts/check_trusted_sparse.py` now use these names, and the four citations "rule N of the plan" name `ai/notes/sparse_first_pass_plan.md`.
- **Docstrings (s2, s3).** Only comments and docstrings changed (checked by comparing the text without comments before and after: identical, except one added blank line in three test files). 37 files of `NumLean/` (s2) and 12 files of `Tests/` and `Benchmarks/` (s3). Counts of lines in `NumLean`, `Tests` and `Benchmarks` between `c5f828a` and now: `NUMLEAN_GAPS` 25 → 1 (the remaining one is the row A6 of SciLeanFMM's own gap file, in `Tests/SmallTensor/FmmMigration.lean`, now written "SciLeanFMM's `NUMLEAN_GAPS.md`"), "at the pin" 3 → 0, "the package" 1 → 0, "NumLean's" 55 → 13 (the 13 left are outside the sparse files or contrast with Mathlib). Every gap-file citation names `ai/notes/sparse_merge_gaps.md` and the entry; each sentence follows the `Status (Phase 2)` line of its entry (Ragged stays `Buffer UInt64`; the Ragged-based kernels stay; `Tensor.transposeBlocks` exists but `toDense_transpose` keeps its scalar statement). About 19 dead or bare `.lean` paths were fixed (every backticked `.lean` path in `Sparse/**` and the moved files resolves). The IR test explanations follow section 2.11 of the Phase 2 record: the positions, prefix and gather loops push with `Buffer.pushAt`, so the unchanged `Nat.shiftRight`/`Nat.mul` allows match nothing in them; `submatrixSegmentFill`, `mergeLoop` and `compactLoop` keep `push` and the allows; no assertion, `allow` list or probe changed (Rule 5).
- **`Sparse` is a tiered topic (s5).** `Sparse` is in `@TOPICS` of `scripts/lint-layout.sh` (after `SmallTensor`, before `Algorithms`): `NumLean/Sparse/` has 12 tier-1 files, and `Sparse/Internal/` is tier 3 (65 files). `NumLean/Sparse.lean` has the umbrella docstring of the other topics (the 12 files, the `…Lemmas.lean` files, `Internal/`, the shared pieces in other topics); `NumLean/Tensor.lean` and `NumLean/Interface.lean` list `Compressed`, `RadixSort`, `ArrayTypeScatter` and their lemma files; `AGENTS.md` is regenerated. Part 1 of the lint reports two tier-1 files over 300 lines, `Sparse/SparseVector.lean` (336) and `Sparse/CsrMatrix.lean` (321). They are not split: the lint only reports them (it exits 0), and a split would move declarations between modules after this record fixed the module mapping (section 1).
- **The `Fin.foldl` move (s4), done.** `Fin.obs_foldl_eq_foldl`, `Fin.foldl_write_of_eq`, `Fin.foldl_write_of_forall_ne`, `Fin.foldl_update_of_eq` and `Fin.foldl_update_of_forall_ne` are in `NumLean/Mathlib/Data/Fin/Foldl.lean` (statements and proofs unchanged, the private helper with them, every use switched); `Fin.foldl_ite_eq` keeps its statement and is the one-line instance `foldl_write_of_eq (fun t => t.1) g q a ⟨q, hq⟩ Fin.val_injective rfl`. `Foldl.lean` imports only Mathlib. `NumLean.scatter_obs_eq_foldl` stays in `Loop/Internal/RcoNative.lean`, which imports `Foldl.lean`. No module was created or moved by this; section 2 lists the renames (from the NumLeanSparse names) and the `Status (Phase 2)` lines of `sparse_merge_gaps.md` give the final names. None of the five names is in Mathlib, Batteries or core (`#check` and a `grep` of the packages).
- **README (s6).** `NumLean/README.md` has the section `# Sparse formats` and the `Sparse/` bullet of `## The folders`, with `IndexArray`, `IndexInteger`, the compressed layout and the radix sort in the `Storage/` and `Tensor/` bullets. It names `NumLeanSparse` once, in its origin sentence. `ofCoo` and `toCoo` are in `CsrMatrix.lean` and `CscMatrix.lean`, not in `CsrCscConversion.lean` (the phase brief said otherwise; the README follows the files).
- **The record (s7 to s9; sections 1, 2 and 3 rewritten at the final names in Phase 7).** Section 1 was generated by a script from the two record sections (117 library and 51 test modules; 84 stay under `NumLean/Sparse/`, 23 moved, 10 deleted); section 2 was the flat list of 234 declaration lines of Phases 2 and 3, checked in Lean (Phase 7 replaced it by the table from the NumLeanSparse names to the final ones); section 3 checked the SciLeanFEM facts and the migration table.
- **Noted by the Phase 3 gate (not blocking).** `Tensor/Ragged.lean:175` still says "NumLean's `Tensor.OffsetsValid`", on a declaration that Phase 2 moved there; it is the one possessive of the package-era wording that the s2 pass did not reach. It is a docstring and is left for the next edit of that file. The gate re-ran `lake build NumLeanAll Tests` on HEAD (4203 jobs, success, only the known info lines); `lake test` and `scripts/lint-layout.sh` rest on the runs of section 5.
- **Not done, left as they are.** The Ragged-based entries of the gap file stay deferred to the index-storage unification (decisions 5 and 8); no declaration was renamed by this phase other than the five `Fin.` lemmas; `Tests.lean`, the lakefile and the benchmarks were not touched.

#### 5. Outputs

Run on this tree after the other steps of the phase (the record sections are the only files changed since):

- `lake build NumLeanAll Tests`: `Build completed successfully (4203 jobs).` The output of the run has no `warning` and no `error` line; the build was incremental, and the modules that this phase changed were compiled by the builds of its earlier steps, with no warning either (s4: 4203 jobs).
- `lake test`: exit 0. The last lines: `Complex64 native kernels: max relative diff 0.000000 (bit-exact: true), tolerance 4 * 2^-52`, `slice range ops tests passed`, `copySlice contiguous tests passed`, `Buffer tests passed`, `BlockLayoutTests: passed`, `BlockMatrixProductTests: passed`, `BlockMatrixProductKernelsTests: passed`, `sparse tests: all passed`, `tests done!`.
- `scripts/lint-layout.sh`: exit 0; no "AGENTS.md is out of date" line and no README line; part 1 lists the two tier-1 files over 300 lines named in section 4; part 5 (modules without a module docstring) is `(none)`.
- `python3 -I scripts/check_trusted_sparse.py`: exit 0; its listing has the one `unsafe` and one `unsafeCast` site of `IndexArray.unsafeStorage` (`NumLean/Storage/Internal/IndexArray/Raw.lean`).
- `grep -rn NUMLEAN_GAPS NumLean Tests Benchmarks`: one line, `Tests/SmallTensor/FmmMigration.lean:13`, "SciLeanFMM's `NUMLEAN_GAPS.md`".
- `git grep -n NumLeanSparse -- NumLean Tests Benchmarks scripts c`: one line, `NumLean/README.md:124`, the origin sentence "Merged from NumLeanSparse".

The exit criterion of Phase 3 holds: `lake build NumLeanAll Tests`, `lake test` and `scripts/lint-layout.sh` pass; the README section and the docstrings are done (the gate checks them); the downstream mapping is complete (sections 1 to 3).

## Phase 4: Removal: plan references, dead code, duplicate lemmas, misplaced tests [done]

Mechanical. No kernel and no public statement changes.

1. **Plan references.** Remove every reference to plans, phases, decisions, sections, gap entries, `ai/notes/` and
   "the sparse package"/NumLeanSparse from `NumLean/`, `Tests/`, `Benchmarks/` and `scripts/` (about 50 lines; e.g.
   `Sparse/CsrMatrix.lean` "decision 1 of the plan", `Tensor/Internal/CountOffsets.lean` "decision 8(2)",
   `Tests/Sparse/CooTensorIR.lean` "since Phase 2, section 2.11", the "Origin" paragraph of `NumLean/README.md`).
   Where the sentence carried a technical reason, keep the reason and drop the citation.
2. **Imports.** The 19 files that import every topic umbrella (`CsrMatrix.lean` and its like) import what they use.
3. **Dead code.** Delete `Buffer.usize`, `usizeCold`, their lemmas, `USize.dvd_size_of_div_mul_eq`,
   `USize.toNat_toUSize_div_toUSize` and `Tests/Storage/BufferUSize.lean` (no user; this takes back that item of
   decision 8(2)); `LookupMap.toTensor` and `Tensor.getNat!_data_eq` if still unused. `decideEq`/`decideBounded`/
   `decideSorted` that exist only to be named by an instance are inlined.
4. **Duplicate lemmas** are deleted and their uses switched:
   `USize.toNat_toUSize_of_lt` (core `USize.toNat_ofNat_of_lt'` with `Nat.toUSize_eq`; if the 207 uses need the
   `toUSize` form, keep one lemma whose proof is that core lemma, and say so), `USize.toNat_succ_of_lt`,
   `USize.pow31_le_size`; the local copies of `USize.toNat_mul_toUSize_block` (`SparseMatrixDiagonal/Kernel.lean`,
   `SparseVector/Merge.lean` `off_le`), of `Buffer.get_uset_eq_ite` and `ArrayType.get_congr` (`CooTensor/RunsSpec.lean`,
   `OfDenseSpec.lean`, `PositionsSpec.lean`), of `Nat.div_mod_unique` (`CscMatrix/ToDense.lean`, `Tensor/Bucket.lean`,
   `BlockMatrixProduct/ExpandSpec.lean`, `CscMatrix/Coo.lean`), `pairwise_iff_adjacent` next to `lt_of_adjacent_lt`,
   `sum_ite_eq_length_filter`, `foldl_single`, `toUSize_toNat`, `toNat_uget_table`/`toNat_uget_uint64`.
   Search Mathlib, Batteries and core before keeping any helper lemma about `Nat`, `USize`, `List` or `Fin.foldl`.
5. **Stranded general lemmas** move to their topic (same statements): the `Fin.foldl` facts of `CooTensor/ToDense.lean`,
   `fromFin_eq_of_val`, the `*_of_flat` laws of `SparseVector/Algebra.lean` (to `HasFlatRepr`), `dot_eq_sum_getComp`,
   `toNat_cast_of_lt`, `toNat_add_one_le`, the flat-index arithmetic (`blockPosition`, `swapPosition` and their
   lemmas) in one place.
6. **Tests.** Test files follow what they test: the tests of `IndexArray`, `IndexInteger`, gather, the segment
   loop, the compressed pattern and `unsafeStorage` move to `Tests/Storage/` and `Tests/Tensor/`; the IR tests
   move to `Tests/IR/`; run-time tests are registered in `Tests.lean` like the other topics' (no
   `Tests/Sparse/Main.lean`); namespaces as on master (`Tests.X`). Assertions unchanged.
7. **Scripts.** `scripts/check_trusted_sparse.py` becomes `scripts/check_trusted.py` over `NumLean/` with the
   allow-list file `scripts/trusted_allowlist.txt` and no commit hashes or phase lists in it, run by `lake test` or the lint; if that does not come
   out simple, delete it and extend the "Trusted run-time code" section of `scripts/lint-layout.sh` instead (say
   which). The three `bench_*.sh` wrappers become one script, `scripts/bench_sparse.sh`, with the benchmark as its
   argument.

**Status: all seven items done and the exit criterion holds** (the outputs are in section 5 of the record). Item 7:
the script stayed (not deleted) and is run by the lint, not by `lake test`; item 3: `Tensor.getNat!_data_eq` stays
(used by `RadixSortSpec.lean`); item 4: `USize.toNat_toUSize_of_lt` is kept in `toUSize` form with core's proof.

**Exit criterion:** `lake build NumLeanAll Tests` with no new warnings, `lake test`, `scripts/lint-layout.sh`;
`git grep -n -i -E "ai/notes|decision [0-9]|phase [0-9]|gap entry|NumLeanSparse|sparse package"` over `NumLean/`,
`Tests/`, `Benchmarks/`, `scripts/` finds nothing except this script's own allow-list if any; the record lists
every deletion with the declaration that replaces it.

### Phase 4 record

#### 1. Deleted declarations and their replacements


- `Buffer.usize`, `Buffer.usizeCold`, `Buffer.usize_ofByteArray`, `Buffer.toNat_usize_le`, `Buffer.toNat_usize`, `Buffer.usize_eq`: none (no use). `IndexInteger.usize` and `ByteArray.usize` stay.
- `USize.dvd_size_of_div_mul_eq`, `USize.toNat_toUSize_div_toUSize`: none (no use after `Buffer.usize`).
- `Tensor.LookupMap.toTensor`: none (no use). `Tensor.getNat!_data_eq` stays: `Tensor/Internal/RadixSortSpec.lean` uses it.
- `USize.toNat_succ_of_lt`: `USize.toNat_add_one_of_lt` where the loop test `k < upper` (`hk'`, `hpu`) is at hand (`Interface/ArrayTypeScatter.lean`, `CooTensor/Kernels.lean`, `RunsSpec.lean`); where only `runs.toNat + 1 < USize.size` is known (`runs + 1` in `RunsSpec.lean`) `USize.toNat_add_of_lt_size` with `USize.toNat_one`. `Kernels.lean`'s `runs + 1` uses `USize.toNat_add_one_of_lt (upper := nu)`.
- `USize.pow31_le_size`: core `USize.le_size : 2 ^ 32 ≤ USize.size` with `omega` (`Storage/IndexInteger.lean`, `Tensor/Internal/Compressed/Positions.lean`).
- `SparseVector.Internal.off_le` (`SparseVector/Merge.lean`): `USize.toNat_mul_toUSize_block`; its uses restate the second conjunct in terms of `i.toNat * nX` with `omega`.
- `SparseMatrixDiagonal.Internal.toNat_mul_toUSize_add_le`: inlined into its one use in `diagonalKernel`. `toNat_mul_toUSize_of_le` (a bound `r ≤ m`, not `r < m`) is moved to `UInt.lean` as `USize.toNat_mul_toUSize_of_le`, because the diagonal kernel and its spec both need it (two uses; the step asked for more than two, kept anyway to avoid two copies).
- `toUSize_toNat` (private, `Tensor/Internal/CountOffsetsSpec.lean`): `Nat.toUSize_eq` and core `USize.ofNat_toNat`.
- `USize.toNat_toUSize_of_lt` is kept in its `toUSize` form (209 uses read `n.toUSize.toNat`; none switched); its proof is core's `USize.toNat_ofNat_of_lt'` and its docstring says so.
- `get_uset_self`, `get_uset_of_ne` (private, `CooTensor/RunsSpec.lean`): `Buffer.get_uset_eq_ite`, closed with `ite_eq_left_of_eq_true`/`ite_eq_right_of_eq_false` (core's `if_pos`/`if_neg` are deprecated in this toolchain).
- `get_congr_index` (private, `CooTensor/RunsSpec.lean`): `simp only [← hQ]` at the two uses (the store entry is a `Buffer.get`; `ArrayType.get_congr` is about `ArrayType`, not `Buffer`).
- `get_congr_offset` (private, `SparseVector/OfDenseSpec.lean`): `simp only [hoffj]` at its one use (it is about `HasFlatRepr.get`, for which there is no congruence lemma).
- `uget_eq_of_eq` (private, `Tensor/Internal/Compressed/PositionsSpec.lean`): `simp only [e]` with the equation of the loop step at its seven uses; `IndexIntegerLemmas.lean` has `uget_congr` for equal positions only, not for equal stores.
- `toNat_uget_uint64` (private, `RunsSpec.lean`) and `toNat_uget_table` (private, `Compressed/CompressByInner.lean`): one public `IndexInteger.toNat_uget_uint64` in `Storage/IndexIntegerLemmas.lean`; the lookup-map form is a local `hread` at the one use in `CompressByInner.lean` (`LookupMap.get_val`, `Buffer.getNat!_eq`, `Buffer.get!_eq_getD`, `Buffer.getD_of_lt`).
- `CscMatrix.Internal.eq_of_add_mul_eq` (`CscMatrix/ToDense.lean`, two uses), `add_mul_div_mod` (`CscMatrix/Coo.lean`, four uses): core `Nat.div_mod_unique`. The `add_mul_div_mod` uses are `(Nat.div_mod_unique (d := y) hn).2 ⟨rfl, hx⟩`. The `eq_of_add_mul_eq` uses state the split of `c + b * n` as a local `key` (or two `have`s) proved by `Nat.div_mod_unique`, then compare two positions.
- `digit_eq_of_key_eq` (private, `Tensor/Bucket.lean`): `Nat.div_mod_unique` at its one use. `key_lt_of_lt` stays: the `monotone` field uses it.
- the hand-made div/mod tail of `blockPosition_inj` (`BlockMatrixProduct/ExpandSpec.lean`): `Nat.ext_div_mod`.
- `IndexArray.Internal.pairwise_iff_adjacent` (`Storage/Internal/IndexArray/Predicates.lean`) and the private `lt_of_adjacent_lt`, `le_of_adjacent_le` (`Tensor/Internal/BucketCertificate.lean`): Mathlib's `Nat.rel_of_forall_rel_succ_of_le_of_lt` asks for the step at every `n ≥ a`, but the steps hold only below the end of the chain (a store of `n` entries), and extending `f` past the bound does not keep a strict step. So one new lemma pair in `NumLean/Mathlib/Data/Nat/Chain.lean`, `Nat.rel_of_forall_rel_succ_of_Ico` and `Nat.rel_of_forall_rel_succ_of_Icc` (the step is needed on `a ≤ n < b` only), used by `adjacentIncreasing_eq_true_iff`, `sorted_iff_adjacent`, `keyAt_le_keyAt`, `sourceAt_lt_sourceAt` and `toCertificate`. `AGENTS.md` regenerated (`Mathlib/Data/Nat/` has 4 files).
- `SparseVector.Internal.sum_ite_eq_length_filter` (`SparseVector/OfDense.lean`): `List.sum_map_ite` in `simp` at its one use in `length_keptPositions`.
- `CooTensor.Internal.foldl_single` (`CooTensor/Compress.lean`): `Fin.foldl_update_of_eq` (`idx := id`, `Function.injective_id`) after `simp only [hj]` in `condFold_of_unique`.
- `CooTensor.Internal.foldl_const_acc` (`CooTensor/ToDense.lean`): `Fin.foldl_eq_finRange_foldl` with core `List.foldl_fixed` in `condFold_of_forall_ne`.
- `IndexArray.decideBounded`, `IndexArray.decideSorted`, `IndexArray.decideOffsetsValid`: inlined, replaced by the `Decidable` instances (`IndexArray.instDecidableBounded`, `instDecidableSorted`, `instDecidableOffsetsValid`), whose bodies are now the `decidable_of_iff _ (isX_eq_true_iff …)`. The IR of the probes `decide (x.Bounded m)`, `decide (x.Sorted a b)` and `decide (x.OffsetsValid m)` is identical to before.
- `IndexArray.decideEq`: inlined, replaced by `IndexArray.instDecidableEq` (body `decidable_of_iff` over `Nat.decideForallFin`). A `@[noinline]` probe `decide (x = y)` still compiles to the loop specialised to the packed reads (`Nat.allTR.loop._at_.pEq.spec_0`, no closure); the specialised copy is now in each caller instead of one shared copy in `decideEq`.


s13: `CompressedPattern.positions` (the one-call wrapper of `Internal.positions` with `Lemmas.getElem_positions` and `Lemmas.bounded_positions`) is renamed `CompressedPattern.Internal.positionsCompiled`, with `Internal.getElem_positionsCompiled` and `Internal.bounded_positionsCompiled`: a compiled function that must stay a call (the IR tests name it), now in an `Internal` namespace. The `Internal` name `positions` was taken by the inline dispatch. Deleted with the Linear/Segment/CompressByInner files' public-named declarations (replaced by the `Internal` ones below): `CompressedPattern.Lemmas.sorted_toLinear`, `bounded_toLinear` (about the old `positions`; replaced by `Internal.sorted_linearIndices`, `bounded_linearIndices`, `sorted_positions`, `bounded_positions_linear`), `CompressedPattern.Lemmas.pointers_ofLinear`, `mem_segment_ofLinear`, `bounded_outerOfLinear`, `monotone_outerOfLinear` (now `CompressedPattern.Internal.…`), `CompressedLayout.Lemmas.entry_segment` (now `CompressedLayout.Internal.entry_segment`), and the tier-3 `CompressedLayout.compressByInner`, which is now the formula in `Sparse/Compressed.lean`.

s14: `CscMatrix.Internal.toDense_eq` and `CscMatrix.Internal.getElem_toDense` (`Sparse/Internal/CscMatrix/ToDense.lean`) are deleted: they restated the law of `CscMatrix.toDense`. `CscMatrix.Internal.toDense` (the scatter kernel) and `toDenseFormula` (its cold branch) stay; `CscMatrix.Lemmas.toDense_eq_toDenseImpl` is proved from `IndexArray.Internal.withStorage_eq` and `Tensor.Lemmas.getElem_ofFn`, and `CscMatrix.getElem_toDense` from `Tensor.Lemmas.getElem_ofFn`.

s19: `CsrMatrix.Lemmas.getElem_matVecMul_eq_sum` and `getElem_vecMatMul_eq_sum`, and the same two of `CscMatrix.Lemmas` (`Sparse/SparseMatrixMathlib.lean`), are deleted: the sum laws `getElem_matVecMul` and `getElem_vecMatMul` of the new `Sparse/SparseMatrixProductLemmas.lean` are those statements, over `[CommRing R]` alone (no `Star`, no `TensorRingOps`).

s22: `CsrMatrix.Internal.diagonal`, `CscMatrix.Internal.diagonal` and their `Internal.getElem_diagonal` (`Sparse/Internal/SparseMatrixDiagonal/Dispatch.lean`) are deleted. The `…Impl`s of tier 1 hold their bodies (`(CompressedLayout.Internal.diagonal A.layout).reindex rfl`), and `Dispatch.lean` imports `Tensor.Compressed` instead of `CsrMatrix`/`CscMatrix`, so nothing under `Internal/SparseMatrixDiagonal/` names the matrix types.

s23: `CsrMatrix.Internal.submatrix`, `CscMatrix.Internal.submatrix`, their `Internal.getElem_submatrix` and `Internal.transpose_submatrix` (`Sparse/Internal/SparseMatrixSubmatrix/Dispatch.lean`) are deleted. The `…Impl`s of tier 1 hold their bodies, and `Dispatch.lean` imports no matrix type any more. The trailing `attribute [irreducible] CsrMatrix.submatrix CscMatrix.submatrix` hack of `SparseMatrixSubmatrix.lean` is deleted: `transpose_submatrix` is `rfl` on the two formulas.

s24: `CsrMatrix.Internal.isSymmetric`, `symmetryDefect` and their `isSymmetric_eq_foldStored`, `symmetryDefect_eq`, and the same four of `CscMatrix.Internal` (`Sparse/Internal/SparseMatrixSymmetry/Dispatch.lean`) are deleted. The `…Impl`s of tier 1 hold their bodies (`mirrorFold` of the layout), and `Dispatch.lean` imports `Tensor.CompressedLemmas` instead of `CsrMatrix`, `CscMatrix` and `CscMatrixLemmas`. `CsrMatrix.Internal.foldStored_mirror_iff` and the CSC one stay in `Internal/SparseMatrixSymmetry/Spec.lean`.

#### 2. Moved and renamed declarations

- `CompressedPattern.Internal.toNat_add_one_le` (`Tensor/Internal/Compressed/SearchSegment.lean`): moved to `USize.toNat_add_one_le` in `NumLean/Mathlib/Data/UInt.lean`, same statement; core, Batteries and Mathlib have no such lemma (searched `USize.toNat_add_one`, `toNat_add_le`, grep of `.lake/packages`). Uses renamed.

- `CooTensor.Internal.foldl_cond_start` (`CooTensor/ToDense.lean`): moved to `Fin.foldl_cond_start` in `NumLean/Mathlib/Data/Fin/Foldl.lean` (same statement, `[Add X] [Zero X]`; the file still imports only Mathlib). The use in `condFold_append` is renamed.

- `CooTensor.Internal.fromFin_eq_of_val` (`CooTensor/Compress.lean`) -> `IndexType.fromFin_eq_of_val` (`Index/IndexType.lean`, after `toFin_fromFin`, same statement); no `IndexType` lemma in `NumLean/Index/` gave it. Uses in `CooTensor.lean` and `BlockMatrixProduct/ExpandSpec.lean` renamed.
- `SparseVector.Internal.toNat_cast_of_lt` (`SparseVector/MergeSpec.lean`) -> `IndexInteger.toNat_cast_of_lt` (`Storage/IndexIntegerLemmas.lean`, same statement). The two uses in `entryList_mergeLoop` renamed.
- `SparseVector.Internal.dot_eq_sum_getComp` (`SparseVector/Dot.lean`) -> `Tensor.dot_eq_sum_getComp` (`Tensor/Algebra/Module.lean`, after `sum_fin_flat`, same statement). The uses in `dot_gatherAt_eq_dot` renamed; no new import.
- `SparseVector.Internal.smul_zero_of_flat`, `neg_zero_of_flat`, `add_zero_of_flat`, `add_zero_right_of_flat`, `zero_add_of_flat`, `add_assoc_of_flat` (`SparseVector/Algebra.lean`) -> `HasFlatRepr.<same name>` in `Storage/HasFlatRepr/Lawful.lean` (section `FlatLaws`), next to the `Lawful*` classes they follow from. The conclusions and the `X`-side hypotheses are unchanged. The proofs are now direct, from `HasFlatRepr.ext` and the `getComp_*` fields, with no `Tensor X Unit`, so Lawful.lean imports no tensor class. Dropped the scalar hypotheses `[Star K] [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] [LawfulTensorRingOps Ks K]`, which only the old tensor proofs used; no use needed them. `[HasDefaultFlatRepr X Ks]` stays, in each law's own signature rather than as a section variable (the proofs do not use it, so the section-variable linter would warn, but its `outParam` `Ks` is what determines `Ks` at a use). The helper `neg_zero_scalar` is a private theorem there; `NumLean/Algebra/` has no `-0 = 0` law. Uses renamed in `SparseVector.lean`, `CooTensor.lean`, `CsrMatrix/Construct.lean` and `Compressed/Algebra.lean`. The same four scalar hypotheses are now unused, and are dropped, from the section variables of `CooTensor.toDense_compress`, `CooTensor.Internal.toDense_ofSparseVector`, `CsrMatrix.toDense_toCoo` and `CscMatrix.toDense_toCoo` (their only use of them was through the old laws; dropping them only weakens the hypotheses). The declarations are deleted from `SparseVector/Algebra.lean`, which is left empty for its deletion.
- The flat-position arithmetic, all moved into the new `NumLean/Index/Internal/FlatPosition.lean`, namespace `NumLean.Internal`, statements unchanged: `blockPosition` and `blockPosition_lt` (from `Sparse/Internal/BlockMatrixProduct/Expand.lean`, same namespace), `blockPosition_eq_finProdFinEquiv` and `blockPosition_inj` (from `BlockMatrixProduct/ExpandSpec.lean`; `nI` is now an explicit implicit binder of the first), and `CscMatrix.Internal.swapPosition`, `swapPosition_lt`, `swapPosition_eq_iff` (from `CscMatrix/Coo.lean`) renamed to `NumLean.Internal.swapPosition` etc. (the `CscMatrix.` prefix is dropped). The file imports only Mathlib's `Logic.Equiv.Fin.Basic`.

s10 (`SparseVector`). `SV.Lemmas` is `NumLean.SparseVector.Lemmas`. Statements are unchanged except where said; a dot call `x.f …` is `SparseVector.Lemmas.f x …`.

- From `Sparse/SparseVector.lean` to `Sparse/SparseVectorLemmas.lean`, `SparseVector.X` → `SV.Lemmas.X`: `getElem_eq_get`, `getElem_toDense`, `getElem_toDense_index`, `getElem_toDense_of_forall_ne`, `toDense_ofDense`, `add_def`, `getElem_add_of_mem`, `toDense_zero`, `toDense_add`, `dot_eq_dot_toDense`. `SparseVector.get_eq_getImpl` → `SV.Lemmas.get_eq_getImpl` (csimp, stays in the proof-obligation block of `SparseVector.lean`).
- Already in `SparseVectorLemmas.lean`, now in `SV.Lemmas`: `getElem_index`, `getElem_of_forall_ne`, `findSorted_eq_some_iff`, `nnz_ofDense`, `mk?_eq_some`, `mk?_eq_none`, `pattern_add`, `ext_of_toDense`, `pattern_smul`, `pattern_neg`, `pattern_addSamePattern`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`, `axpy_eq`, `addSamePattern_eq_add`.
- New, in the membership form: `SV.Lemmas.getElem_of_not_mem (h : (toFin i).1 ∉ x.pattern) : x[i] = 0` and `getElem_toDense_of_not_mem`. The proofs of `getElem_toDense` and `toDense_ofDense` unfold `toDense`/`ofDense` first (`unfold`), since both are irreducible after their csimp lemmas; `toDense_add` rewrites with `pattern_add` for the same reason (`add` is irreducible).
- The narration of `getImpl`/`getCold` moved to the docstring of `Sparse/Internal/SparseVector/Get.lean`; the docstrings of `getImpl`, `toDenseImpl`, `ofDenseImpl`, `addImpl`, `axpyImpl` are one line and point to the internal files.

s13 (`Sparse/Compressed.lean`). `CP.Lemmas` is `NumLean.CompressedPattern.Lemmas`, `CL.Lemmas` is `NumLean.CompressedLayout.Lemmas`; statements are unchanged unless said.

- Declared in the new tier-1 file `Sparse/Compressed.lean` (from `Sparse/Internal/Compressed/{Linear,Segment,CompressByInner}.lean`), same names: `CompressedPattern.toLinear`, `CompressedPattern.ofLinear`, `CompressedPattern.segmentPattern`, `CompressedLayout.ofLinear`, `CompressedLayout.segment`, `CompressedLayout.compressByInner`. Their bodies are public names: `toLinear` is `IndexArray.ofFn` of `outer k * nInner + indices[k]` (the old body called the expansion kernel; the statement `* 1` of its bound is gone), `ofLinear` is `ofValid` of `Tensor.countOffsets` and two `IndexArray.map`, `segmentPattern` and `segment` use `IndexArray.extract` and `Tensor.View.extract`, and `compressByInner` is `ofLinear` of `Pattern.filter (b * a)` of the stored inner-major positions with the values `L.get r.modNat r.divNat`. New: `toLinearImpl` and `compressByInnerImpl` (`@[inline]`), with `@[csimp] CP.Lemmas.toLinear_eq_toLinearImpl` and `CL.Lemmas.compressByInner_eq_compressByInnerImpl` (the second from the new `CL.Lemmas.compressByInner_eq_impl`).
- Proof obligations kept in `Sparse/Compressed.lean`: `CP.Lemmas.linear_lt` (restated without `* 1`), `sorted_linear`, `bounded_linear` (new, about `IndexArray.ofFn`), `div_lt_of_linear`, `mod_lt_of_linear`, `bounded_div_linear` (new), `valid_ofLinear` (restated on the inline arrays), each `:= Internal.…`.
- To the new `Sparse/CompressedLemmas.lean`, `CP.Lemmas.X`: `nnz_toLinear`, `getElem_toLinear`, `findSorted_toLinear`, `nnz_ofLinear`, `getElem_indices_ofLinear`, `outer_ofLinear`, `getElem_toLinear_ofLinear`, `indices_toLinear_ofLinear`, `toLinear_ofLinear`, `getElem_segmentIndices` (now about `(p.segmentPattern o).indices`, at the `Nat` index); `CL.Lemmas.X`: `get_eq_getElem_toLinear`, `get_ofLinear`, `getElem_segmentValues` (now about `(L.segment o).values`, at the `Nat` index), `getElem_segment`, `get_compressByInner`. The long proofs are in `Internal`.
- The proofs moved under `Internal` (new names, same statements except where said): `CompressedPattern.Internal.{linear_lt, linear_lt_mul_one, linearIndices (new), getElem_linearIndices, sorted_linearIndices, bounded_linearIndices, positions_eq_linearIndices, sorted_positions, bounded_positions_linear, findSorted_linearIndices, div_lt_of_linear, mod_lt_of_linear, outerOfLinear, bounded_outerOfLinear, monotone_outerOfLinear, pointersOfLinear, indicesOfLinear, mem_segment_ofLinear, valid_ofLinear, ofLinear, nnz_ofLinear, pointers_ofLinear, getElem_indices_ofLinear, outer_ofLinear, getElem_linearIndices_ofLinear, linearIndices_ofLinear, segmentIndices, sorted_segmentIndices (new), getElem_segmentIndices, positionsCompiled, getElem_positionsCompiled, bounded_positionsCompiled}` and `CompressedLayout.Internal.{ofLinear, get_ofLinear, segmentView, segmentValues, getElem_segmentValues, entry_segment}`. The `Internal` `ofLinear` pair is the same term as the public one, so that the formula and the kernel of `compressByInner` (`Internal.compressByInnerFormula`, `compressByInnerKernel_eq`) do not depend on tier 1; `Internal.compressByInnerFormula` and `Pattern.filter`'s body are the same term as the public formula up to `Pattern.Lemmas.val_getElem_filter`.
- Uses updated: `CscMatrix.toCoo`, `Internal/CscMatrix/{ToDense,Coo}.lean` (`CompressedPattern.Internal.positionsCompiled`, `getElem_positionsCompiled`, `bounded_positionsCompiled`), `Internal/SparseMatrixSubmatrix/{Formula,Segments}.lean` (`CompressedLayout.ofLinear` written in full inside the `Internal` namespace, `Internal.outerOfLinear`), and the tests `Tests/Tensor/Compressed{Kernels,Pattern}Run.lean` and `Tests/IR/SparseVectorIR.lean` (the size call `CompressedPattern.positions._redArg` is now `CompressedPattern.Internal.positionsCompiled._redArg`; the assertions are unchanged).

s14 (item 2 for `Sparse/CsrMatrix.lean` and `Sparse/CscMatrix.lean`, record 4(a)). `get` of both formats already read `A.layout.get` (`getImpl`, `Internal.getCold`, `get_eq_getImpl` unchanged); `row`, `col`, `toSparseVector`, `ofSparseVector` and `ofCoo` already had public bodies (s11, s13). New in this step:

- `CsrMatrix.toDense A := Tensor.ofFn fun ij => A[ij.1, ij.2]` (no longer `@[inline]`; irreducible after its laws, as before); new `CsrMatrix.toDenseImpl A := SparseVector.toDense A.toSparseVector` (`@[inline]`), with `@[csimp] CsrMatrix.Lemmas.toDense_eq_toDenseImpl`. `CsrMatrix.getElem_toDense` is `Tensor.Lemmas.getElem_ofFn`; `toDense_toSparseVector` is proved from `SparseVector.Lemmas.getElem_toDense` and `getElem_toSparseVector` (it was `rfl`).
- `CscMatrix.toDense A := Tensor.ofFn fun ij => A[ij.1, ij.2]`; new `CscMatrix.toDenseImpl A := Internal.toDense A.layout` (`@[inline]`), with `@[csimp] CscMatrix.Lemmas.toDense_eq_toDenseImpl`.
- `CscMatrix.toCoo A := (CsrMatrix.toCoo (⟨A.layout⟩ : CsrMatrix X J I)).transpose`: its body named `CompressedPattern.Internal.positionsCompiled`. It now costs one extra compiled `IndexArray.map` over the positions (the CSR positions, then the swap); no IR test names `CscMatrix.toCoo`. `CscMatrix.toCoo_eq_transpose` is now `rfl`.
- Tests: `Tests/IR/SparseVectorIR.lean`, `cscToDenseProbe` takes a `CscMatrix Float64 (Fin 9) (Fin 7)` and is `CscMatrix.toDense A` (it was `CscMatrix.Internal.toDense L`); the assertions are unchanged. `Tests/Sparse/CsrMatrix.lean` and `CscMatrix.lean` have examples of the formula, the csimp lemma and (CSC) the `toCoo` body.

s15 (check 14 for `CsrMatrix` and `CscMatrix`, decision 11 item 7). Every theorem that was directly under `NumLean.CsrMatrix` or `NumLean.CscMatrix` is now in `CsrMatrix.Lemmas` or `CscMatrix.Lemmas`, in the file where it was declared unless said below. The names are unchanged apart from the `Lemmas.` segment, and every use in `NumLean/` and `Tests/` is rewritten (qualified `CsrMatrix.X` → `CsrMatrix.Lemmas.X`, short names in the `CsrMatrix`/`CscMatrix` namespaces → `Lemmas.X`, `open CsrMatrix` of `Tests/Sparse/SparseMatrixMathlib.lean` gains `CsrMatrix.Lemmas`).

- `CsrMatrix.Lemmas` (84 theorems): `blockVecMatMul_expandBlocks`, `blockVecMatMul_toDense_expandBlocks`, `coe_matVecMulLinearMap`, `diagonal_pos`, `dotProduct_matVecMul_comm`, `dotProduct_matVecMul_eq_sum`, `dotProduct_matVecMul_pos`, `expandBlocks_blockMatVecMul`, `getElem_blockMatVecMul`, `getElem_blockVecMatMul`, `getElem_diagonal`, `getElem_diagonal_eq_toDense`, `getElem_eq_get`, `getElem_expandBlocks`, `getElem_indices_toCoo`, `getElem_matMul`, `getElem_matVecMul`, `getElem_matVecMul_eq_sum`, `getElem_ofCoo`, `getElem_ofSparseVector`, `getElem_pointers_last`, `getElem_row`, `getElem_submatrix`, `getElem_toCsc`, `getElem_toDense`, `getElem_toDense_expandBlocks`, `getElem_toDense_index`, `getElem_toDense_of_forall_ne`, `getElem_toDense_row`, `getElem_toDense_submatrix`, `getElem_toDense_transpose`, `getElem_toSparseVector`, `getElem_transpose`, `getElem_vecMatMul`, `getElem_vecMatMul_eq_sum`, `get_eq_getImpl`, `isHermitian_of_isSymmetric`, `isSymmetric_eq_foldStored`, `isSymmetric_eq_true_iff`, `isSymmetric_iff_isSymm`, `isSymmetric_iff_toDense`, `isSymmetric_transpose`, `layout_toCsc`, `linearEquivFun_diagonal`, `matrixEquiv_mul`, `matrixEquiv_mulVec`, `matrixEquiv_submatrix`, `matrixEquiv_toDense_apply`, `matrixEquiv_transpose`, `matrixEquiv_vecMul`, `mk?_eq_none`, `mk?_eq_some`, `mk?_isSome_iff`, `nnz_le`, `nnz_ofCoo`, `nnz_ofDense`, `nnz_ofSparseVector`, `nnz_ofValid`, `nnz_of_mk?_eq_some`, `nnz_toCoo`, `nnz_transpose`, `pattern_transpose`, `size_valuesData`, `symmetryDefect_eq`, `toDense_addSamePattern`, `toDense_expandBlocks_blockMatVecMul`, `toDense_matMul`, `toDense_matVecMul`, `toDense_neg`, `toDense_ofCoo`, `toDense_ofDense`, `toDense_ofSparseVector`, `toDense_smul`, `toDense_toCoo`, `toDense_toCsc`, `toDense_toSparseVector`, `toDense_transpose`, `toDense_zero`, `toLinear_ofSparseVector`, `transpose_layout`, `transpose_submatrix`, `transpose_transpose`, `values_toCoo`, `vecMatMul_toDense`.
- `CscMatrix.Lemmas` (70 theorems): `coe_matVecMulLinearMap`, `diagonal_pos`, `dotProduct_matVecMul_comm`, `dotProduct_matVecMul_eq_sum`, `dotProduct_matVecMul_pos`, `getElem_col`, `getElem_diagonal`, `getElem_diagonal_eq_toDense`, `getElem_eq_get`, `getElem_matMul`, `getElem_matVecMul`, `getElem_matVecMul_eq_sum`, `getElem_ofCoo`, `getElem_pointers_last`, `getElem_submatrix`, `getElem_toCsr`, `getElem_toDense`, `getElem_toDense_col`, `getElem_toDense_index`, `getElem_toDense_of_forall_ne`, `getElem_toDense_submatrix`, `getElem_toDense_transpose`, `getElem_transpose`, `getElem_vecMatMul`, `getElem_vecMatMul_eq_sum`, `get_eq_getImpl`, `isHermitian_of_isSymmetric`, `isSymmetric_eq_foldStored`, `isSymmetric_eq_true_iff`, `isSymmetric_iff_isSymm`, `isSymmetric_iff_toDense`, `isSymmetric_transpose`, `layout_toCsr`, `linearEquivFun_diagonal`, `matrixEquiv_mul`, `matrixEquiv_mulVec`, `matrixEquiv_submatrix`, `matrixEquiv_toDense_apply`, `matrixEquiv_transpose`, `matrixEquiv_vecMul`, `mk?_eq_none`, `mk?_eq_some`, `mk?_isSome_iff`, `nnz_le`, `nnz_ofCoo`, `nnz_ofValid`, `nnz_of_mk?_eq_some`, `nnz_toCoo`, `nnz_transpose`, `ofCoo_eq_transpose`, `ofDense_eq_toCsc`, `size_valuesData`, `symmetryDefect_eq`, `toCoo_eq_transpose`, `toDense_addSamePattern`, `toDense_matMul`, `toDense_matVecMul`, `toDense_neg`, `toDense_ofCoo`, `toDense_ofDense`, `toDense_smul`, `toDense_toCoo`, `toDense_toCsr`, `toDense_transpose`, `toDense_zero`, `transpose_layout`, `transpose_submatrix`, `transpose_transpose`, `values_toCoo`, `vecMatMul_toDense`.
- `Sparse/CsrMatrix.lean` and `Sparse/CscMatrix.lean` keep only `Lemmas.get_eq_getImpl` and `Lemmas.toDense_eq_toDenseImpl`, in proof-obligation blocks. `Lemmas.get_eq_getImpl` was `CsrMatrix.get_eq_getImpl`/`CscMatrix.get_eq_getImpl`. The module docstrings are about 25 lines and say where the laws are; the `getImpl` narration is in the docstring of `Tensor/Internal/Compressed/Get.lean` (a new section "Who calls it").
- `CsrMatrixLemmas.lean` and `CscMatrixLemmas.lean` are `namespace CsrMatrix.Lemmas` / `namespace CscMatrix.Lemmas` as a whole (`CscMatrixLemmas.lean` also has the four conversion lemmas about `CsrMatrix`, in `CsrMatrix.Lemmas`). They receive the theorems of the API files: `getElem_eq_get`, `getElem_toDense`, `getElem_toDense_index`, `getElem_toDense_of_forall_ne`, `toDense_zero`, `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`, `toDense_ofCoo` (both formats), `getElem_row`, `getElem_toDense_row`, `getElem_toSparseVector`, `toDense_toSparseVector`, `getElem_ofSparseVector`, `toLinear_ofSparseVector`, `toDense_ofSparseVector`, `toDense_ofDense`, `toDense_toCoo` (CSR); `getElem_col`, `getElem_toDense_col` (CSC). Their statements write `A[i, j]`; the `-0.0` paragraph is the docstring of `toDense_toCoo`.
- `CsrMatrix.toCoo` is no longer in `section Get`, so it no longer takes `[Zero X]` (it was unused); `CscMatrix.toCoo` is likewise outside it. The proof of `Lemmas.toDense_eq_toDenseImpl` (CSR) does the step of `getElem_toSparseVector` inline, with `CompressedLayout.Internal.get_toFin_eq_getElem_toLinear`, because tier 1 cannot import the lemma file.
- Theorems of other files, renamed in place into `Lemmas` (those files still hold them, a later step moves them): `Sparse/BlockMatrixProduct.lean`, `SparseMatrixProduct.lean`, `SparseMatrixDiagonal.lean`, `SparseMatrixSubmatrix.lean`, `SparseMatrixSymmetry.lean`, `SparseMatrixSymmetryLemmas.lean`, `SparseMatrixMathlib.lean`, `SparseMatrixMathlibLemmas.lean`, `Internal/Compressed/Raw.lean` (`size_valuesData`), and the theorems of `CsrCscConversion.lean`.
- `CsrCscConversion.lean` keeps `transpose` (both formats), `toCsc`, `toCsr` and `CscMatrix.ofDense`; its theorems (`getElem_transpose`, `transpose_layout`, `transpose_transpose`, `getElem_toDense_transpose`, `toDense_toCsc`, `toDense_toCsr`, `toDense_transpose`, `ofCoo_eq_transpose`, `toCoo_eq_transpose`, `toDense_toCoo`, `CscMatrix.Lemmas.toDense_ofDense`) are in the new `CsrCscConversionLemmas.lean`.

s17 (item 4, the foreign-code interface in tier-1 files). No name changes, except that theorems moved:
- `IndexArray.ofBuffer`, `toBuffer`, `toBuffer64Wrapping` (`Storage/IndexArray.lean`, section "Foreign code"; from `Storage/Internal/IndexArray/Raw.lean`). `IndexArray.Storage.ofStorage_congr` is now in `Storage/Internal/IndexArray/Storage.lean`. `IndexArray.Lemmas.toNat_uint32`, `toNat_uint64`, `getElem_ofBuffer`, `size_toBuffer`, `get_toBuffer`, `size_toBuffer64Wrapping`, `toNat_get_toBuffer64Wrapping`, `ofBuffer_toBuffer64Wrapping`, `ofBuffer_toBuffer`, `toBuffer_ofBuffer`, `getNat!_eq_getElem` are in `Storage/IndexArrayLemmas.lean`. `IndexArray.unsafeStorage` and `IndexArray.Internal.uentry_eq_getElem` stay in `Storage/Internal/IndexArray/Raw.lean`.
- `CompressedPattern.pointersBuffer`, `indicesBuffer`, `ofBuffers` and the proof obligations `CompressedPattern.Lemmas.pointers_bounded`, `indices_bounded` (`Tensor/Compressed.lean`, section "Foreign code"; from `Sparse/Internal/Compressed/Raw.lean`). `CompressedPattern.Lemmas.size_pointersBuffer`, `size_indicesBuffer`, `get_pointersBuffer`, `get_indicesBuffer` are in `Tensor/CompressedLemmas.lean`.
- `CsrMatrix.pointersBuffer`, `indicesBuffer`, `valuesData`, `ofBuffers` (`Sparse/CsrMatrix.lean`) and the same four of `CscMatrix` (`Sparse/CscMatrix.lean`); `CsrMatrix.Lemmas.size_valuesData` and `CscMatrix.Lemmas.size_valuesData` are in the lemma files.

s19 (products, item 3), for `CsrMatrix.Lemmas` and `CscMatrix.Lemmas` alike, in the new `Sparse/SparseMatrixProductLemmas.lean` (from `Sparse/SparseMatrixProduct.lean`):
- Renamed, the fold forms (statements unchanged, written `A[i, j]`; docstrings say that they hold for every `R`, floats included): `getElem_matVecMul` → `getElem_matVecMul_eq_foldSegment`, `getElem_vecMatMul` → `getElem_vecMatMul_eq_foldInner`, `getElem_matMul` → `getElem_matMul_eq_foldSegment` (CSR); `getElem_matVecMul` → `getElem_matVecMul_eq_foldInner`, `getElem_vecMatMul` → `getElem_vecMatMul_eq_foldSegment`, `getElem_matMul` → `getElem_matMul_eq_foldInner` (CSC).
- New, the names `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul` are now the sum laws over `[CommRing R]`: `(A *ᵥ x)[i] = ∑ j, A[i, j] * x[j]`, `(x *ᵥ A)[j] = ∑ i, x[i] * A[i, j]`, `(A *ᵥ B)[i, l] = ∑ j, A[i, j] * B[j, l]`. They are the first theorems of the file, proved from the folds (`CompressedLayout.Internal.foldSegment_mul_eq_sum`, `foldInner_mul_eq_sum`, and `mul_comm` for `vecMatMul`), without the dense product. The `matMul` sums are new; the other two are the former bridge laws (section 1).
- Moved with names unchanged, now after the folds: `toDense_matVecMul`, `vecMatMul_toDense`, `toDense_matMul` (binders `[CommRing R] [Star R] [TensorRingOps Rs R] [LawfulTensorRingOps Rs R]`; proved from the sum laws instead of the folds).
- `Sparse/SparseMatrixProduct.lean` keeps the definitions, the `…Impl`s, the six csimp lemmas, the `VMul` instances and `attribute [irreducible]`; its module docstring is 33 lines (table of the three products with the sum lemmas, the summation order, where the folds are). Each product docstring names its sum lemma and its fold lemma. The paragraph "The order of a product" moved to the docstring of `Internal/SparseMatrixProduct/RowDispatch.lean`.
- Users: `Tests/Sparse/SparseMatrixProduct.lean`, `SparseMatrixSubmatrix.lean` (fold forms, renamed), `Tests/Sparse/SparseMatrixMathlib.lean` (`getElem_matVecMul_eq_sum` → `getElem_matVecMul`, and the fold form renamed). New examples of the six sums and the six folds in `Tests/Sparse/SparseMatrixProduct.lean`.

s21 (block products, item 3), in the new `Sparse/BlockMatrixProductLemmas.lean`, namespace `CsrMatrix.Lemmas` (from `Sparse/BlockMatrixProduct.lean`):
- Renamed, the fold forms (statements unchanged, `A[i, j]` style; docstrings say they hold for every `R`): `getElem_blockMatVecMul` → `getElem_blockMatVecMul_eq_foldSegment`, `getElem_blockVecMatMul` → `getElem_blockVecMatMul_eq_foldInner`.
- New, the names `getElem_blockMatVecMul` and `getElem_blockVecMatMul` are now the sum laws over `[CommRing R]`: `(A *ᵥ x)[i] = ∑ j : J, (A[i, j]).matVecMul x[j]` and `(x *ᵥ A)[j] = ∑ i : I, (SmallTensor.transpose (A[i, j])).matVecMul x[i]`. They are the first two theorems of the file. Their proofs use the new `NumLean.Internal.foldSegment_matVecMul_eq_sum` and `foldInner_transpose_matVecMul_eq_sum` (`Internal/BlockMatrixProduct/Spec.lean`, from `foldSegment_add_eq_sum`/`foldInner_add_eq_sum` at `M = SmallTensor`, `matVecMul 0 v = 0`).
- Moved with names unchanged, after the folds: `getElem_toDense_expandBlocks`, `getElem_expandBlocks` (statement `A[i, j][a, b]`), `toDense_expandBlocks_blockMatVecMul`, `blockVecMatMul_toDense_expandBlocks`, `expandBlocks_blockMatVecMul`, `blockVecMatMul_expandBlocks`. The two dense proofs now read the fold forms.
- `Sparse/BlockMatrixProduct.lean` keeps the definitions, `scalarEntries`, `expandBlocks`, the two `…Impl`s, the two csimp lemmas and the side condition `Lemmas.scalarEntries_lt` (a proof obligation of `scalarEntries`, kept in tier 1 by the phase rule); its module docstring is 40 lines (table with the sum lemmas, the order, the kernels, `expandBlocks`), and the docstrings of `blockMatVecMul`/`blockVecMatMul` name their sum and fold lemmas.
- Tests: `Tests/Sparse/BlockMatrixProduct.lean` uses the renamed fold forms and has examples of the two sums.

s22 (item 2 for `Sparse/SparseMatrixDiagonal.lean`, record 4(a)):
- `CsrMatrix.diagonal A := Tensor.ofFn fun i => A[i, i]` and the same for `CscMatrix` (no longer `@[inline]`; irreducible after its csimp lemma). New `CsrMatrix.diagonalImpl`/`CscMatrix.diagonalImpl` (`@[inline]`, `(CompressedLayout.Internal.diagonal A.layout).reindex rfl`) with `@[csimp] CsrMatrix.Lemmas.diagonal_eq_diagonalImpl` and `CscMatrix.Lemmas.diagonal_eq_diagonalImpl`, proved from `Tensor.Lemmas.getElem_ofFn`, `getElem_reindex_of_fin` and `CompressedLayout.Internal.getElem_diagonal`.
- `getElem_diagonal : A.diagonal[i] = A[i, i]` and `getElem_diagonal_eq_toDense` (both formats) moved to the new `Sparse/SparseMatrixDiagonalLemmas.lean`, names unchanged, the first now from `Tensor.Lemmas.getElem_ofFn` (it was `Internal.getElem_diagonal`).
- The module docstring is 14 lines; the cost paragraph moved to the docstring of `Internal/SparseMatrixDiagonal/Dispatch.lean`.
- Tests: `Tests/IR/SparseMatrixDiagonalIR.lean` has a new tier-1 probe `diagonalCscTier1Probe` (same assertions as `diagonalTier1Probe`); `Tests/Sparse/SparseMatrixDiagonalRun.lean` has examples of the two csimp lemmas and two laws. The bridge needs no change but its import: `SparseMatrixMathlib.lean` imports `SparseMatrixDiagonalLemmas`.

s23 (item 2 for `Sparse/SparseMatrixSubmatrix.lean`, item 6, record 4(a)):
- `CsrMatrix.submatrix A rows cols` is `let kept := SparseVector.Pattern.filter (rows.nnz * cols.nnz) fun r => (A.pattern.find rows[r.divNat] (cols[r.modNat]).1).isSome; ⟨CompressedLayout.ofLinear kept (Tensor.ofFn fun j => let r := kept[j]; A.layout.get rows[r.divNat] cols[r.modNat])⟩` (no longer `@[inline]`); `CscMatrix.submatrix` is the same with the segments being the columns (`filter (cols.nnz * rows.nnz)`, `find cols[r.divNat] rows[r.modNat]`). New `submatrixImpl` of both formats (`@[inline]`, `⟨CompressedLayout.Internal.submatrix A.layout rows cols⟩`, resp. `cols rows`) with `@[csimp] CsrMatrix.Lemmas.submatrix_eq_submatrixImpl` and `CscMatrix.Lemmas.submatrix_eq_submatrixImpl`, proved from `CompressedLayout.Internal.submatrix_eq` and the new `CompressedLayout.Internal.submatrixFormula_eq` (`Internal/SparseMatrixSubmatrix/Formula.lean`: `submatrixFormula` is the public formula; the kept position is read through the filtered pattern, `SparseVector.Lemmas.Pattern.val_getElem_filter`).
- New (item 6) `CsrMatrix.submatrix?`, `CscMatrix.submatrix? A (rows : IndexArray k) (cols : IndexArray l) : Option (… (Fin k) (Fin l))`, through `SparseVector.Pattern.mk?` on both (the casts `r.nnz = k`, `c.nnz = l` are tested, and always hold); new `Lemmas.submatrix?_eq_some` (the submatrix of `⟨k, rows, hr, hrb⟩ ⟨l, cols, hc, hcb⟩`) and `Lemmas.submatrix?_eq_none`.
- Moved to the new `Sparse/SparseMatrixSubmatrixLemmas.lean`, names unchanged, statements in `A[i, j]` style: `getElem_submatrix` (first; proved from `Internal.get_submatrixFormula` and `submatrixFormula_eq`, it was `Internal.getElem_submatrix`), `getElem_toDense_submatrix`, `transpose_submatrix` (now `rfl`, it was `Internal.transpose_submatrix`).
- The module docstring is 22 lines; the cost paragraph moved to the docstring of `Internal/SparseMatrixSubmatrix/Dispatch.lean`. The bridge needs no change but its import (`SparseMatrixMathlib.lean` imports `SparseMatrixSubmatrixLemmas`): `matrixEquiv_submatrix` still builds.
- Tests: `Tests/IR/SparseMatrixSubmatrixIR.lean` has a new tier-1 probe `submatrixCscTier1Probe` (no closure); `Tests/Sparse/SparseMatrixSubmatrix.lean` has examples of the two csimp lemmas, `submatrix?_eq_some` and `transpose_submatrix`; `Tests/Sparse/SparseMatrixSubmatrixRun.lean` has `checkChecked`, a run-time test of `submatrix?` at both formats (a `some` case, whose entries are compared bit for bit, and two `none` cases: unsorted rows, a column out of range).

s24 (item 2 for `Sparse/SparseMatrixSymmetry.lean`, record 4(a)), for both formats:
- `isSymmetric A := A.layout.foldStored true fun acc i j v => acc && v == A[(fromFin j : I), (fromFin i : I)]` and `symmetryDefect A := A.layout.foldStored 0 fun acc i j v => ROps.max acc (ROps.abs (v - A[(fromFin j : I), (fromFin i : I)]))` (CSC: `fun acc o n v … A[(fromFin o : I), (fromFin n : I)]`); no longer `@[inline]`, irreducible after their csimp lemma as before. New `isSymmetricImpl`, `symmetryDefectImpl` (`@[inline]`, `CompressedLayout.Internal.mirrorFold A.layout …`) with `@[csimp] Lemmas.isSymmetric_eq_isSymmetricImpl` and `Lemmas.symmetryDefect_eq_symmetryDefectImpl`, proved from `Internal.mirrorFold_eq`, `mirrorFoldFormula` and `Lemmas.getElem_eq_get`.
- `Lemmas.isSymmetric_eq_foldStored` and `Lemmas.symmetryDefect_eq` stay in the file (the theorems stay where they are in this step) and are now `rfl`; `Lemmas.isSymmetric_eq_true_iff` and the `Decidable A.IsSymmetric` instance are unchanged (the instance calls `Lemmas.isSymmetric_eq_true_iff`, not an `Internal` theorem, because a theorem about `IsSymmetric` cannot be internal: `IsSymmetric` is tier 1). `IsSymmetric` is written `A[i, j] = A[j, i]`.
- The module docstring is 24 lines; the cost narration moved to the docstring of `Internal/SparseMatrixSymmetry/Dispatch.lean`. The tier-1 file imports `CscMatrixLemmas` (for `getElem_eq_get` in the csimp proofs).
- Tests: `Tests/IR/SparseMatrixSymmetryIR.lean` docstring names the csimp route (assertions unchanged); `Tests/Sparse/SparseMatrixSymmetryRun.lean` has examples of the four csimp lemmas.

#### 3. Moved, renamed and deleted files


- `Tests/Storage/BufferUSize.lean` is deleted; its `pushAt` guards, `copyByPush.loop` and `copyByPush` are in `Tests/Storage/BufferPushAt.lean` (`NumLean.Tests.BufferPushAt`), imported by `Tests.lean` in its place. `copyByPush` is bounded by `src.size.toUSize`. The `usize` guards, `usizeProbe` and the `usizeCold` assertions are gone. `assertHotPath ``copyByPush` is dropped: the cold size read `src.size` is a `Nat.shiftRight`; `assertHotPath ``copyByPush.loop` and the `assertIRHas` on it stay.
- `NumLean/Sparse/Internal/SparseVector/Algebra.lean` is deleted: its laws are now `HasFlatRepr.smul_zero_of_flat`, `neg_zero_of_flat`, `add_zero_of_flat`, `add_zero_right_of_flat`, `zero_add_of_flat` and `add_assoc_of_flat` (`Storage/HasFlatRepr/Lawful.lean`), and it held nothing else. Its importers took instead: `Sparse/CooTensor.lean`, `Sparse/SparseVector.lean` and `Sparse/Internal/Compressed/Algebra.lean` import `NumLean.Storage.HasFlatRepr.Lawful`; `Sparse/Internal/SparseVector/Add.lean` imports `NumLean.Tensor.Algebra.Module` (`Tensor.getElem_add`) and `NumLean.Tensor.Internal.Compressed.Entry` (`Tensor.Internal.entry`); `Sparse/Internal/CooTensor/Compress.lean` and `Sparse/Internal/SparseVector/ToDense.lean` use nothing of it and import nothing in its place. `NumLean/Sparse.lean` is regenerated by `scripts/fix-imports.sh`, `AGENTS.md` by `scripts/lint-layout.sh --agents`.
- Test files moved with `scripts/mv` (module names `Tests.Sparse.X` -> new; `Tests.lean` and the importers updated; namespaces and assertions unchanged):
  - to `Tests/Storage/`: `IndexArray`, `IndexArrayRun`, `IndexArrayKernelsRun`, `IndexArrayPredicatesRun`, `IndexArraySearchRun`, `IndexIntegerRun`, `UnsafeStorage`;
  - to `Tests/Tensor/`: `GatherRun`, `CompressedPatternRun`, `CompressedKernelsRun`, `SegmentLoop` -> `CompressedSegmentLoop`, `CooTensorSortRun` -> `RadixSortRun`;
  - to `Tests/SmallTensor/`: `BlockLayout`, `BlockLayoutRun`;
  - to `Tests/IR/`: `BlockMatrixProductIR`, `CompressedIR`, `CooTensorIR`, `GatherIR`, `IndexArrayIR`, `SparseMatrixDiagonalIR`, `SparseMatrixProductIR`, `SparseMatrixSubmatrixIR`, `SparseMatrixSymmetryIR`, `SparseVectorIR`, `DispatchCheck`.
- `scripts/bench_spmv.sh`, `bench_bsrmv.sh` and `bench_select.sh` are deleted (with the untracked `scripts/__pycache__`); `scripts/bench_sparse.sh <spmv|bsrmv|select> [c_baseline.sh options]` replaces them, with the same help text, gate and exit codes, and exit 2 for a missing or unknown benchmark. The three `.budget` files, `Benchmarks/SparseBenchmark.lean` and `NumLean/README.md` name the new script.

s14: deleted `NumLean/Sparse/Internal/CscMatrix/Coo.lean` (its only theorem, `CompressedPattern.Lemmas.getElem_columnMajor_eq_swap`, was used by the proof of `toCoo_eq_transpose`, which is `rfl` now); `Sparse.lean` and `Sparse/CscMatrix.lean` drop the import.

s15: new `NumLean/Sparse/CsrCscConversionLemmas.lean` (the theorems of `CsrCscConversion.lean`; imports `CsrCscConversion` and `CscMatrixLemmas`), listed in `NumLean/Sparse.lean`. It was needed because the conversion lemmas use the lemmas of both formats, and `CscMatrixLemmas.lean` imports `CsrCscConversion.lean`. New imports of lemma files: `Internal/SparseMatrixSymmetry/{Dispatch,Spec}.lean`, `SparseMatrixDiagonal.lean`, `SparseMatrixProduct.lean` import `Sparse.CscMatrixLemmas`; `Internal/BlockMatrixProduct/ExpandSpec.lean` imports `Sparse.CsrMatrixLemmas`; `Internal/SparseMatrixSubmatrix/Dispatch.lean`, `SparseMatrixSymmetryLemmas.lean` and `SparseMatrixMathlib.lean` import `Sparse.CsrCscConversionLemmas` instead of `Sparse.CsrCscConversion`.

s17: deleted `NumLean/Sparse/Internal/Compressed/Raw.lean` (its declarations are in `Tensor/Compressed.lean`, `Sparse/CsrMatrix.lean` and `Sparse/CscMatrix.lean`, its theorems in the lemma files); `Sparse.lean` drops the import. `Storage/Internal/IndexArray/Raw.lean` holds `unsafeStorage` and `uentry_eq_getElem` only, so the line of `scripts/trusted_allowlist.txt` is unchanged. For Phase 7 (rubric check 10): the class `IndexArray.IndexWord` and its two instances stay in `Storage/Internal/IndexArray/Storage.lean`, because `IndexArray.Storage.set` needs them below the type; the public `ofBuffer`/`toBuffer` use them from tier 1 (a data class declared in an internal file). `Sparse/Internal/Compressed/` has no public-named `def` or `abbrev` left.

s19: new `NumLean/Sparse/SparseMatrixProductLemmas.lean` (imports `SparseMatrixProduct`, `CsrMatrixLemmas`, `CscMatrixLemmas`), listed in `NumLean/Sparse.lean`. `Sparse/SparseMatrixProduct.lean` no longer imports `CscMatrixLemmas`; `SparseMatrixMathlib.lean` and `BlockMatrixProduct.lean` import `SparseMatrixProductLemmas` instead of `SparseMatrixProduct`.

s21: new `NumLean/Sparse/BlockMatrixProductLemmas.lean` (imports `BlockMatrixProduct` and `SparseMatrixProductLemmas`), listed in `NumLean/Sparse.lean`. `Sparse/BlockMatrixProduct.lean` no longer imports `SparseMatrixProductLemmas` (s19 added it for the dense laws, which now live in the lemma file).

s22: new `NumLean/Sparse/SparseMatrixDiagonalLemmas.lean` (imports `SparseMatrixDiagonal` and `CscMatrixLemmas`), listed in `NumLean/Sparse.lean`. `Sparse/SparseMatrixDiagonal.lean` no longer imports `CscMatrixLemmas`.

s23: new `NumLean/Sparse/SparseMatrixSubmatrixLemmas.lean` (imports `SparseMatrixSubmatrix` and `CsrCscConversionLemmas`), listed in `NumLean/Sparse.lean`. `Sparse/SparseMatrixSubmatrix.lean` imports `SparseVectorPatternLemmas` and `Internal.SparseMatrixSubmatrix.Formula`; `Internal/SparseMatrixSubmatrix/Dispatch.lean` no longer imports `CsrMatrix`, `CscMatrix`, `CsrCscConversion` or `CsrCscConversionLemmas`.

s24: no file is created or deleted. `Sparse/SparseMatrixSymmetry.lean` imports `CscMatrixLemmas`; `Internal/SparseMatrixSymmetry/Dispatch.lean` no longer imports `CsrMatrix`, `CscMatrix` or `CscMatrixLemmas`.

#### 4. Details settled in the phase

- Plan references in `Tests/`, `Benchmarks/` and `scripts/c_baseline.sh` are removed. The reason column of the `.budget` files lost its `rule 3:`/`rule 5:` prefix (`scripts/c_baseline.sh` takes it as free text); `Tests/IR/IdxIR.lean` said "a finding for Phase 4" and now says the offset path "is left as it is".
- Decision procedures kept as `def`s, checked against the IR (a scratch file of `@[noinline]` probes `decide (…)` with `trace.compiler.ir.result`; the compiled body of an `instance` is not specialised, so the loop is a closure there):
  - `CompressedPattern.decideValid` is kept: with the body in the instance, the loop over the segments is a `pap …instDecidableValid._lam_0._boxed` and a call of the generic `Nat.allTR.loop`; in the `def` it is `Nat.allTR.loop._at_.…decideValid.spec_0`, no closure, with the segment check `isSorted` called on the packed reads. Its three leaf checks are now found by instance search (`isOffsetsValid`, `isBounded`); the IR of the callers `CompressedPattern.mk?`, `CsrMatrix.mk?` and `CscMatrix.mk?` is identical to before.
  - `CompressedPattern.decideEq` is kept: in the instance body the two loops over the pointers and the indices are `pap …instDecidableEq._redArg._lam_0/_lam_1` and the generic `Nat.allTR.loop`; in the `def` they are specialised.
  - `SparseVector.Pattern.decideEq` is kept for the same reason: one `pap …_lam_0` and the generic `Nat.allTR.loop` in the instance body, one specialised loop in the `def`. In the probe `decide (p = q)` the specialised copy now sits in `SparseVector.Pattern.decideEq` instead of `IndexArray.decideEq`.
  - The IR of `SparseVector.mk?` changed shape only: the two `none` branches are one join point (`block_5`) after the test `isSorted` then `isBounded`; no closure, no box, no instance object, same calls.
- Imports: 8 files under `Sparse/Internal/` imported all 14 topic umbrellas (`SparseVector/OfDense`, `SparseVector/Kernels`, `SparseVector/Dot`, `CooTensor/ToDense`, `Compressed/Segment`, `BlockMatrixProduct/Spec`, `BlockMatrixProduct/ScatterKernels`, `BlockMatrixProduct/Kernels`; `SparseVector/Algebra.lean` was already deleted). The umbrella lines are removed from all 8; `ScatterKernels`, `Segment` and `BlockMatrixProduct/Kernels` need nothing in their place (their one neighbouring import brings it), the others import the modules they use (`Tensor.Basic`, `Tensor.Append`, `Tensor.Algebra.Module`, `SmallTensor.LinAlgLemmas`, …). `lake shake --keep-public` over them reports no removable import; the IR tests build unchanged. Three downstream modules relied on the transitive umbrellas and got their own imports: `CooTensor/Compress.lean` (`Tensor.Internal.Compressed.Entry`), `SparseVector/AxpySpec.lean` (`Tensor.Algebra.Module`) and `SparseMatrixProduct/KernelsSpec.lean` (`Tensor.Internal.Flat`). Count: 11 files changed.
- Imports, tier 1: the 10 tier-1 files (`SparseVector`, `CooTensor`, `CsrMatrix`, `CsrCscConversion`, `SparseMatrixProduct`, `SparseMatrixDiagonal`, `SparseMatrixSubmatrix`, `SparseMatrixSymmetry`, `SparseMatrixMathlib`, `BlockMatrixProduct`) lost their 14 umbrella imports and need no replacement: the modules they already imported bring what they use. With the 8 Internal files of the step before, all 19 files now import what they use (the `grep` of the step for umbrella imports over `NumLean/Sparse` prints nothing). Nine modules had relied on the transitive umbrellas and got direct imports: `Internal/Compressed/Segment.lean` (`Tensor.ViewLemmas`), `Internal/SparseMatrixSubmatrix/Segments.lean` (`Mathlib.Data.Fintype.Fin`), `Internal/SparseMatrixSubmatrix/KernelSpec.lean` (`Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.List.Filter`), `Internal/BlockMatrixProduct/Expand.lean` (`SmallTensor.Convert`), `Kernels.lean` (`SmallTensor.Internal.HasFlatReprLemmas`, `SmallTensor.LinAlg`), `ExpandSpec.lean` (`SmallTensor.Ops`), `KernelsSpec.lean` (`SmallTensor.Convert`), `CsrCscConversion.lean` (`Tensor.Transpose`) and `SparseMatrixProduct.lean` (`Tensor.Algebra.ProductsLemmas`). `lake shake --keep-public` still lists imports of the tier-1 files that other imports imply (for example `Sparse.CsrMatrix` in `SparseMatrixProduct`); they are kept, since the file uses them directly. No test or benchmark needed a new import.
- Test namespaces and registration: every moved or sparse test file has the namespace `NumLean.Tests.<FileStem>`, with the `Run` suffix dropped (`CooTensorCompressRun.lean` is `NumLean.Tests.CooTensorCompress`, `RadixSortRun.lean` `NumLean.Tests.RadixSort`, `CompressedSegmentLoop.lean` `NumLean.Tests.CompressedSegmentLoop`, the IR files `NumLean.Tests.<X>IR`, `DispatchCheck` `NumLean.Tests.DispatchCheck`, `UnsafeStorage` `NumLean.Tests.UnsafeStorage`), and a `<X>Run.lean` shares the namespace of `<X>.lean`. Master's runners have no `Run` in their names either (`NumLean.Tests.Lookup`, `NumLean.Tests.Bucket`). The namespace `NumLean.Tests.SparseVector` etc. is also the name of a library namespace, so one `open SparseVector in` (in `Tests/Sparse/SparseVector.lean`) became `open _root_.NumLean.SparseVector in`; Lean warned about it, and no other file is affected. No assertion matches a namespace by string (`checkDispatch`, `assertIRHas`, the `allow` lists were read), and the IR assertions are unchanged. `Tests/Sparse/Main.lean` is deleted: `main` of `Tests.lean` calls the 28 runners in the order and with the `unsafe` prefixes of the old `Main.lean`, and 'sparse tests: all passed' is gone. `lake test` prints the messages of the runners that print one (`BlockLayoutTests`, `BlockMatrixProductTests`, `BlockMatrixProductKernelsTests`: passed).
- Trusted-code check: the script stays (`scripts/check_trusted_sparse.py` became `scripts/check_trusted.py`, the old file is deleted). It keeps the scanner and scans all of `NumLean/` and `NumLean.lean`; the allow-list is `scripts/trusted_allowlist.txt`, one line `<path> <kind> <count>` for each of the 38 files with sites (generated from the tree; no hashes, phase lists or moved-file lists). It is run by `scripts/lint-layout.sh` as report part 6 (its error lines, or `(none)`; the lint still exits 0), not by `lake test`: a new trusted site is a review item, not a test failure. A stray `unsafe def` in a scratch copy of `NumLean/` makes it exit 1. The `Trusted run-time code` bullet of `AGENTS.md` names the script.
- Plan citations went with their sentence where they carried no reason; where they did, the reason stays (for example the 1.5× budget in `SparseMatrixProduct/Kernels.lean` now points to `Benchmarks/CBaseline/sparse/spmv.budget`).
- `pushAt` tests: `Tests/Storage/BufferUSize.lean` is replaced by `Tests/Storage/BufferPushAt.lean`, which keeps the `pushAt` guards and `copyByPush.loop`; `assertHotPath ``copyByPush` is dropped because the cold size read is a `Nat.shiftRight`.
- `USize.toNat_toUSize_of_lt` is kept in `toUSize` form with core's `USize.toNat_ofNat_of_lt'` as its proof; the other details of the `decide*` defs, the namespace convention, the trusted-code script and the 19 import lists are the lines above.

#### 5. Outputs

- `lake build NumLeanAll Tests`: `Build completed successfully (4203 jobs).` No warning or error line; the output has only `info:` lines of the diamond tests.
- `lake test`: last lines `BlockMatrixProductKernelsTests: passed`, `tests done!`, exit 0.
- `scripts/lint-layout.sh`: exit 0, no 'out of date' line; part 5 `(none)`, part 6 `(none)`. `diff <(scripts/lint-layout.sh --agents) AGENTS.md` is empty.
- `python3 -I scripts/check_trusted.py`: exit 0 (it lists the 38 files with trusted sites and has no error line).
- `git grep -n -i -E "ai/notes|decision [0-9]|phase [0-9]|gap entry|NumLeanSparse|sparse package" -- NumLean Tests Benchmarks scripts`: prints nothing.
- `git grep -n -w <old name> -- NumLean Tests Benchmarks` for each deleted or moved name of sections 1 and 2: no declaration or use of an old name. The hits are the new names (`IndexType.fromFin_eq_of_val`, `IndexInteger.toNat_cast_of_lt`, `Tensor.dot_eq_sum_getComp`, `Fin.foldl_cond_start`, `HasFlatRepr.*_of_flat`, `NumLean.Internal.swapPosition`), `IndexInteger.usize`/`toNat_usize`/`toNat_usize_le` (they stay) and `Tensor.Ragged.decideOffsetsValid` (another declaration).

## Phase 5: One segment walk, one dispatch, one store invariant [done]

The repeated kernels and proofs. Kernels change, so the IR tests and Rule 6 apply.

Workflow-step-build: changed

1. **Segment walk.** `segmentProductLoop`, `scatterProductLoop`, `rowMatrixLoop`, `scatterMatrixLoop`,
   `blockProductLoop`, `blockScatterLoop` and `mirrorFoldLoop` repeat one outer loop, and their seven specs repeat one
   proof skeleton (the preamble, the kernel wrapper of about 50 lines, `fit_of_*Kernel_eq_some`). The block loops
   already take `step` and `load`. Write the walk once in `Tensor/Internal/Compressed/SegmentLoop.lean`
   (`@[specialize]`, `step` and `load` as arguments) with one theorem: a step that updates the slot of the segment
   gives `foldSegment` (row form) and `foldInner` (scatter form). Each product supplies its step and a short step
   lemma. The scalar row kernel keeps its accumulator in a register today: it joins the generic walk only if its
   IR test and the `spmv` benchmark hold; otherwise it stays the one exception and the record says why.
2. **Dispatch.** The about 13 `*Dispatch.lean` files share one ladder (cold formula, kernel-or-formula on the
   arrays, on the inner storage, on the pattern, each with its `_eq`). One combinator on `CompressedPattern` (and
   one on a pair of `IndexArray`s where a pattern is not involved) does the storage matches and the `Option`
   fallback with one proof; each operation gives its formula, its kernel and the kernel's spec. It must keep
   `checkNestedDispatch` and the "one call per branch" rule of `Storage/Internal/IndexArray/Dispatch.lean`; if the
   specialiser defeats the combinator, stop with a `decision` showing the IR, do not work around it with copies.
   The template is explained once, in the combinator's docstring.
   **Closed, not unified** (the owner's decision of 2026-11-19 on step s21, option B): the specialiser defeats a
   combinator that takes the kernel as a function, so the per-operation ladders stay as they are; no class-based
   combinator, no generated ladders. The cause and the count of the ladders that stay are in the record, section 4.
3. **Store invariant.** "Pushing onto a store gives this list" is proved five ways (`StoreHolds`, `Inv` of
   `OfDenseSpec`, `entryList_push`, `RunsOf`, the `uget_positionsSegment_*`/`uget_prefixLoop_*` families). One
   `toList` view of `IndexInteger.Store` with `toList_push` and the filter-push fold lemma in
   `Storage/IndexIntegerLemmas.lean`; the specs use it.
4. **Loop proofs.** The specs with private `loop_of_lt`/`loop_of_not_lt` and an induction of their own
   (`CountOffsetsSpec`, `PositionsSpec`, `OfDenseSpec`, `MergeSpec`, `RunsSpec`, `IndexArrayGather`) use
   `rangeLoop_eq_foldl`/`Fin.obs_foldl_eq_foldl` like the newer ones, or the loop itself becomes `foldRcoNative`/
   `allRcoNative` of `Loop/` where the IR is unchanged (master `132b211` changed the run-time body of these loops;
   read `ai/notes/index_offset_findings.md` first).
5. **Scatter.** `CooTensor`'s `scatterAddLoop` is `ArrayType.scatterAddBlocks` at `a = 1`: use it. `pushBlock` of
   `SparseVector/Merge.lean` moves next to `ArrayType.Internal.writeBlock` or is replaced by it.
6. **Sparse vector merge.** One model: the formula of `add` is defined through `mergeList`, `Union.lean` and the
   bridge in `MergeSpec.lean` go, and `sorted_bounded_of_mergesTo` is not proved twice. The public statements about
   `add` (`toDense_add` and the like) keep their meaning.
7. **Width pairs.** The `set32/set64`, `push32/push64` pairs and the 32/64 raw accessors (pattern, CSR, CSC) are
   written once over the width where that costs nothing at run time.

8. **Element access** (decision 10). Reading one entry, `A[i, j]` of a `CsrMatrix`/`CscMatrix`, `v[i]` of a
   `SparseVector`, the entry access of `CooTensor`, the stored-entry accessors (`values`, positions, segment
   bounds), and the dense reads and writes inside the sparse kernels (`x[j]`, `out[i]`, block reads), must compile
   to machine-word code: the index goes through `IndexType.toUSize` (not `toFin` and boxed `Nat` arithmetic), the
   segment search runs on `USize` with unboxed index entries for the 32- and 64-bit storage, and the loop of a
   caller that indexes in a `for_all` has no allocation, no `Nat` big-number branch and no reference counting of
   the matrix inside the loop. Read `ai/notes/index_offset_findings.md` and do what it did for `Tensor`: look at
   the IR and the C of each access first and record what is there after the merge of `132b211`, then fix what is
   not machine-word.
   Evidence: IR tests in `Tests/IR/` for each access (scalar entries `Float64`, index types `Fin n` and a product
   index, storage 32 and 64, and `Idx32`/`Idx64` indices where the instances exist), in the style of
   `Tests/IR/IdxIR.lean`; and a benchmark next to `Benchmarks/FinIndexBench.lean` with a C baseline and a budget
   (`Benchmarks/CBaseline/sparse/`): random `A[i, j]` reads on CSR (binary search in the row), `v[i]` on a sparse
   vector, and a loop summing `A[i, j] * x[j]` by element access against the `matVecMul` kernel (the element loop
   is expected to be slower by the search; the number is recorded so a user sees the cost). Budget 1.5 times C
   like the other sparse benchmarks; an access that cannot meet it is a `decision` with the IR attached, not a
   silent exception.

**Status: all eight items done and the exit criterion holds** (the outputs are in section 7 of the record, the lines per item in
section 6). Item 1: the seven loops are `segmentWalk` with a step each, except the scalar row kernel, which keeps `segmentProductLoop`
(10 to 25 % slower on the walk, step s10); item 2: closed as not unified by the owner's decision of 2026-11-19, the ladders stay
per operation; item 3: one `toList` view; item 4: the loop proofs use the range theorems, except `positionsLoop` (early exit) and
`mergeLoop_sim` (two pointers); item 5: `scatterAddLoop` is `blocksLoop` with an element operation, not `scatterAddBlocks` at `a = 1`
(`X`'s `+` against `K`'s `*` and `+`), and `pushBlock` moved next to `writeBlock`; item 6: one model, `mergeList`; item 7: written once
over `IndexWord`, but for `mapKernel32/64`, `toBuffer64Wrapping` and `Ragged.offsets`; item 8: `A[i, j]` and `v[i]` on machine words with one
`Nat.decLe` per read, no `Idx32`/`Idx64` probes (no sparse type has an `UntypedIndex` instance). Gated runs, all 8 of 8 rounds gated:
`spmv` and `bsrmv` within 1.5, `select` over 1.5 as before with no regression, `access` with `csr_get_random_i32` at 1.556 (budget 1.6),
`csr_get_random_i64` at 1.499 and `csr_elem_matvec` held by a regression check (decisions of 2026-11-19 on s31). After the port onto
master's layout (decision 11) the build was repaired (`c43f03a`): one dimension test per read through `fitsWord` on the index stores, the
`fitsUSize` of the inner dimension being the one comparison that remains; the assertion of `SparseAccessIR` is unchanged (record, section 4,
step s29).

**Exit criterion:** build, `lake test`, IR tests (properties unchanged), `lint-layout.sh`; `spmv`, `bsrmv` within
budget and `select` by Rule 6, gated runs appended to `perf/kernels/`; the record gives, per item, the lines before
and after and what was not unified and why. The seven loops of item 1 exist once (plus recorded exceptions); the
ladders of item 2 stay per operation (decision of 2026-11-19, record section 4). The element-access IR tests of
item 8 pass and its benchmark holds its budgets: `spvec_get_random` and `csr_matvec` 1.5, `csr_get_random` 1.5 (i64) and
1.6 (i32, the measured ratio rounded up), `csr_elem_matvec` by a regression check (decision of 2026-11-19 on s31, record
section 4, step s31).

### Phase 5 record

The names in sections 1 to 4 are those of the step that wrote them, before the port onto master's layout (decision 11); the repair of the
build after the port is in section 4, step s29 (the size tests), and in section 7.

Every later step of the phase appends its entries to sections 1 to 4; the last step fills the column "lines after" of section 6 and
the closing part of section 7. Sections 5 and 6 were written at the start of the phase, on `1416f08`.

#### 1. Deleted declarations and their replacements

- `IndexArray.Storage.set32`, `set64`, `push32`, `push64` (`Storage/Internal/IndexArray/Storage.lean`): `Storage.setWord` and `Storage.pushWord`, written once over the new class `IndexArray.IndexWord` (instances `UInt32`, `UInt64`, both `@[inline]`; fields `bound` = `2 ^ 31`, `2 ^ 63`, `toStorage` = `.u32`/`.u64`, `ofNat`, `toNat`, laws `toNat_ofNat` and `get_toStorage`). `setWord data h i v wider` is `if v < bound then toStorage (data.set i (ofNat v) _) _ else wider ()`, `pushWord` the same for `push`; `Storage.set` and `Storage.push` call them with the fallbacks u32 → u64 → `Nat` and u64 → `Nat`, as nested thunks (`fun _ => …`, inlined, no closure).
- `get_set32`, `get_set64`, `get_push32`, `get_push64`: `get_setWord` and `get_pushWord`, one law each; the hypothesis of each is the law of the fallback `wider ()` (the entries of the storage with `v` written or pushed). `get_set` and `get_push` keep their statements; their proofs apply the word law once per width and the laws of `setNat`/`pushNat`, `get_nat_natsOfU32/U64` and `get_u64_map` for the fallbacks. `setNat`, `pushNat`, `natsOfU32`, `natsOfU64`, `get_setNat`, `get_pushNat`, `get_nat_natsOfU32`, `get_nat_natsOfU64` and `get_u64_map` stay.
- `CompressedPattern.Internal.StoreHolds`, `StoreHolds.push`, `storeHolds_emptyWithCapacity`, `storeHolds_foldl_ite_push`, `storeHolds_foldl_ite_push_of_eq` (`Sparse/Internal/SparseMatrixSubmatrix/KernelSpec.lean`): `IndexInteger.toList` (`Storage/IndexIntegerLemmas.lean`) and its lemmas `length_toList`, `getElem_toList_wrap`, `getElem_toList` (a `USize` position: `(toList s)[k.toNat] = toNat (uget s k _)`), `toList_emptyWithCapacity`, `toList_push`, `toList_pushAt`, `toList_foldl_ite_push` (`Q` a decidable `Prop`, as the old lemma), `toList_foldl_ite_push_of_eq` and `toList_foldl_push` (the `Q := True` form). `StoreHolds s l` was `size s = l.length` and the reading of every position; it is now `toList s = l`. `StoreHolds.push` needed `l.length + 1 < USize.size`; `toList_push` needs no bound.
- `storeHolds_submatrixSegmentFill`, `storeHolds_submatrixFill` (same file): renamed `toList_submatrixSegmentFill`, `toList_submatrixFill`, stated as `toList (…) = lb ++ (keptInSegment …).map Fin.val` and `= (submatrixSources …).map Fin.val`; the hypothesis `hnb : lb.length + … < USize.size` of the first is gone (nothing needs it). `submatrixFill_eq_formula`, `submatrixIndices_eq_formula` and the other submatrix theorems keep their statements. `Fin.foldl_append_of_step` stays (its length bound `B := p.nnz` is still asked by the lemma, and the step ignores it).

- Step s5. `Tensor.Internal.countLoop_of_lt`, `countLoop_of_not_lt`, `prefixLoop_of_lt`, `prefixLoop_of_not_lt` (private step lemmas) and the induction `toNat_get_countLoop_aux` (`Tensor/Internal/CountOffsetsSpec.lean`): gone; `toNat_get_countLoop` keeps its statement and is `rangeLoop_eq_foldl`, `Fin.obs_foldl_eq_foldl` with the slot the key, and `UInt64.toNat_foldl_ite_add_one` on the `UInt64` counter.
- `Tensor.Internal.size_prefixLoop`, `uget_prefixLoop_of_lt`, `toNat_uget_prefixLoop_of_le` (same file): `toList_prefixLoop` (from the total `total` and a store `out` of one entry, `toList` of the output is `toList out` and, for each counter `t < m`, the entry of the running total `(total.toNat + ∑ i ∈ range (t + 1), (counts.getD i 0).toNat) % USize.size`, with no hypothesis) and `toList_prefixLoop_of_le` (from the total `0` and `toList out = [0]`, where the totals are at most `B < USize.size` and `μ` holds them: `(List.range (m.toNat + 1)).map fun t => ∑ i ∈ range t, C i`, the running totals). The size of the output is the length of `toList_prefixLoop` (`rankTable` in `SparseMatrixSubmatrix/Kernel.lean`, `size_submatrixPointers`); `countOffsetsKernel_eq` and `toNat_uget_submatrixPointers` read their entry with `getElem_toList` from `toList_prefixLoop_of_le`; both keep their statements.
- New general lemmas: `rangeLoop_eq_foldl_dep` (`Loop/Internal/RcoNative.lean`, next to `rangeLoop_eq_foldl`, which is now its case with no proof in the state) and `Fin.foldl_induction` (`Mathlib/Data/Fin/Foldl.lean`, the `Fin.foldl` form of core's `Array.foldl_induction`; neither core, Batteries nor Mathlib has one for `Fin.foldl`).

- Step s6. `CompressedPattern.Internal.positionsSegment_of_lt`, `positionsSegment_of_not_lt`, `positionsLoop_of_lt`, `positionsLoop_of_not_le`, `positionsLoop_of_not_lt`, `next_facts` (private, `Tensor/Internal/Compressed/PositionsSpec.lean`): gone (the one remaining unfolding of `positionsLoop` is inline in its theorem). `uget_positionsSegment_of_lt`, `uget_positionsSegment_of_le` (same file) and `size_positionsSegment` (`Compressed/Kernels.lean`): `toList_positionsSegment` (`Compressed/Kernels.lean`, right after the loop, since the proof term of `positionsLoop` takes the size of a segment from its length): `toList (positionsSegment … k out hout) = toList out ++ (List.finRange (stop.toNat - k.toNat)).map fun t => toNat (entry b (uget sx (k.toNat + t).toUSize _))`, proved by `rangeLoop_eq_foldl_dep` (state `out`, `P k out := size out = k.toNat`, `done := id`) and `toList_foldl_push` (`toList_foldl_ite_push` at `Q := True`). `size_positionsLoop`, `uget_positionsLoop_of_lt`, `uget_positionsLoop_of_le`: `toList_positionsLoop`: from the segment `o` on, under the same hypotheses on the pointers `P` (`hP`, `hmono`, `hnxP`) and a function `f` that gives the base of the segment of a stored position (`hf`), `toList` of the output is `toList out ++ List.ofFn fun j : Fin (P no - P o) => toNat (entry (f (P o + j)) (uget sx (P o + j).toUSize _))`. `positionsRun_get` reads its entry from it with `getElem_toList` (`f k` is the base of `p.outer k`, by `outer_eq_of_mem`); `positionsRun_get`, `positionsKernel_eq` and `positionsKernelNat_eq` keep their statements.
- `IndexArray.Internal.gatherLoop_inv` (`Tensor/Internal/IndexArrayGather.lean`, an induction on the fuel `m - p.toNat` with its own invariant on the entries pushed so far): `IndexArray.Internal.toList_gatherLoop`, `toList (gatherLoop … 0 (emptyWithCapacity c) _) = List.ofFn fun j : Fin m => entry x (perm.get j)` (the link `hx` of the store to `x`, `m < USize.size`; written with `IndexInteger.toList`). It is `rangeLoop_eq_foldl_dep` (state: the store, invariant `size out = p.toNat`, step: `push` of the entry read at `sourceAt`, `pushAt_eq`) and `IndexInteger.toList_foldl_push`, then the read of each source entry by `toNat_uget_eq_entry` and `toNat_sourceAt`. `getElem_gatherKernel` keeps its statement; its proof reads the entry of the result through `entry_wrap_eq`, `getElem_toList_wrap` and `List.getElem_ofFn`. `gatherLoop`, `gatherKernel`, `IndexArray.gather` and their lemmas are unchanged; `get_wrap_push_lt`/`get_wrap_push_size` of `Dispatch.lean` are still used by `OfDenseSpec` and `MergeSpec`.
- `CompressedLayout.Internal.scatterSegmentLoop`, `scatterProductLoop` (`Sparse/Internal/SparseMatrixProduct/ScatterKernels.lean`): `CompressedPattern.Internal.segmentWalk`/`segmentWalkSegment` (via `segmentWalkStart`) with `load o := ArrayType.uget x.data o` and the new step `CompressedLayout.Internal.scatterProductStep` (`out[j] := out[j] + vals[k] * xo`, in place, the stored value on the left; the state is `{ y : Rs // ArrayType.size y = nInner }`). `scatterProductKernel` keeps its signature (`Tests/Sparse/SparseMatrixProductKernelsRun.lean` still builds); it imports `Tensor.Internal.Compressed.SegmentLoop` for the walk.
- `get_scatterSegmentLoop`, `fit_of_scatterProductKernel_eq_some`, and the hand-made loop/body/`hloop` wrapper of `getElem_scatterProductKernel` (`ScatterKernelsSpec.lean`): `getElem_scatterProductKernel` (same statement) is proved by `obs_segmentWalk_eq_foldInner` with one step lemma (`hstep`: the step at the stored position `k` of the segment `o` changes only the slot `innerIndex k`, by adding `L.values[k] * x[o]`); that a result `some y` has passed the size test is `Option.dite_none_right_eq_some`. `ScatterDispatch.lean` needed no change.
- `Tests/Tensor/CompressedSegmentLoop.lean`: the examples of `scatterSegmentLoop` and `scatterProductLoop` are dropped (the walk's examples, added in s8, cover the shared loops).
- `Tests/IR/SparseMatrixProductIR.lean`: the scatter probes (`scatterProductProbe`, `scatterTier1Probe`) look for the copies of `segmentWalk` and `segmentWalkSegment` instead of `scatterProductLoop`/`scatterSegmentLoop`; the assertions are the same (inner loop per packed width and outer loop per width on the hot path preset with no `box`/`unbox`/`Nat.`, `checkNestedDispatch` against `scatterProductFormula`).

- Step s10. `CompressedLayout.Internal.fit_of_segmentProductKernel_eq_some` (`SparseMatrixProduct/KernelsSpec.lean`): `Option.dite_none_right_eq_some` (core) in `getElem_segmentProductKernel`, whose statement is unchanged. `segmentDotLoop` and `segmentProductLoop` stay (the recorded exception of item 1, section 4).

- Step s11. `CompressedLayout.Internal.rowAxpyLoop`, `scatterAxpyLoop`, `rowMatrixLoop`, `scatterMatrixLoop` (`SparseMatrixProduct/MatrixKernels.lean`): `segmentWalkStart` with the new steps `rowMatrixStep` (`addScaledBlock vals[k] bs (j * nL) dst`, `load o := o * nL` the output block of the segment, as `{ d : USize // d.toNat + nL.toNat ≤ nO }`) and `scatterMatrixStep` (`addScaledBlock vals[k] bs src (j * nL)`, `load o := o * nL` the block of `B`, as `{ d : USize // d.toNat + nL.toNat ≤ size bs }`); `addScaledBlock`, `addScaledBlock.loop` and `get_addScaledBlock` stay. `get_rowAxpyLoop`, `get_scatterAxpyLoop`, `fit_of_rowMatrixKernel_eq_some`, `fit_of_scatterMatrixKernel_eq_some` and the hand-made loop/body/`hloop` wrappers of the two kernel theorems (`MatrixKernelsSpec.lean`): `obs_segmentWalk_eq_foldSegment` and `obs_segmentWalk_eq_foldInner` with one step lemma each from `get_addScaledBlock` and `ArrayType.mem_block_iff`, and `Option.dite_none_right_eq_some`. `getElem_rowMatrixKernel` and `getElem_scatterMatrixKernel` keep their statements; the kernels keep their signatures. `MatrixDispatch.lean` needed no change (it names none of the deleted loops).

- Step s12. `CompressedLayout.Internal.blockSegmentLoop`, `blockProductLoop` (`BlockMatrixProduct/Kernels.lean`), `blockScatterSegmentLoop`, `blockScatterLoop` (`ScatterKernels.lean`): `segmentWalkStart`. `blockProductKernel` runs it with `load o := ⟨o, ho⟩ : { o : USize // o.toNat < nOuter }` and the step `fun k j hk hj o s => step hfit k j o.1 hk hj o.2 s.1 s.2`; `blockScatterKernel` with `load hfit` and `fun k j hk hj xo s => step hfit k j hk hj xo s.1 s.2`. The kernels keep their signatures, and `blockStep`, `blockScatterStep`, `blockScatterLoad` (and so `StepSpec.lean`) are unchanged: the adaptation to the walk's `load`/`step` is the lambda in the kernel, which the specialiser inlines. `getElem_blockSegmentLoop` (`KernelsSpec.lean`), `getElem_blockScatterSegmentLoop` (`ScatterKernelsSpec.lean`), `fit_of_blockProductKernel_eq_some`, `fit_of_blockScatterKernel_eq_some` and the loop/body/`hloop` wrappers: `obs_segmentWalk_eq_foldSegment` with `getElem_blockStep` as the step lemma, `obs_segmentWalk_eq_foldInner` with `getElem_blockScatterStep` and `blockScatterLoad_eq_getElem`, and `Option.dite_none_right_eq_some`. `getElem_blockProductKernel` and `getElem_blockScatterKernel` keep their statements. `RowDispatch.lean`, `ScatterDispatch.lean` and `Tests/Sparse/BlockMatrixProductKernelsRun.lean` needed no change.
- `CompressedLayout.Internal.mirrorSegmentLoop`, `mirrorFoldLoop` (`Sparse/Internal/SparseMatrixSymmetry/Kernels.lean`): `CompressedPattern.Internal.segmentWalk`/`segmentWalkSegment` (via `segmentWalkStart`) with `load o := o` and the new step `CompressedLayout.Internal.mirrorFoldStep` (`f acc vals[k] w`, `w` read at `searchSegment sp sx nx _ j _ o`, `0` at the sentinel `nnz`; the state is the accumulator `Y`). `mirrorFoldKernel` keeps its signature.
- `mirrorSegmentLoop_eq_foldSegment`, `fit_of_mirrorFoldKernel_eq_some` (`SparseMatrixSymmetry/KernelsSpec.lean`): `mirrorFoldKernel_eq` (same statement) is proved by `segmentWalk_eq_foldl` (the `foldStored` order), the step read at one stored position with `toNat_searchSegment` and `mirrorRead_eq`; the fit is `Option.dite_none_right_eq_some`. `Dispatch.lean` needed no change. `Tests/IR/SparseMatrixSymmetryIR.lean` looks for the `segmentWalk`, `segmentWalkSegment` and `lowerBoundLoop` copies with the same assertions (hot path, no `box`/`unbox`/`Nat.`/`app`/`pap`, a loop and a bisection per packed width, `checkNestedDispatch`).
- **The seven loops of item 1, after the phase.** `scatterProductLoop` (s9), `rowMatrixLoop`, `scatterMatrixLoop` (s11), `blockProductLoop`, `blockScatterLoop` (s12) and `mirrorFoldLoop` (s13) no longer exist: they are the one `segmentWalk` (and its inner loop `segmentWalkSegment`), with a step each. `segmentProductLoop` is the one exception (s10: the walk was 10 to 25 % slower on `spmv`); it keeps `segmentDotLoop` and its spec uses `segmentLoop_eq_foldl`. So the loop exists once, plus the exception; `git grep` finds a definition of none of the six others.

- Step s15. `CooTensor.Internal.scatterAddLoop` (`Sparse/Internal/CooTensor/Kernels.lean`): `ArrayType.Internal.blocksLoop` of width `nX` with the new block operation `CooTensor.Internal.addElem` (same file, `@[inline]`). `addElem` reads the stored `X` at `src` and the output `X` at `dst` with `HasFlatRepr.uget` at the `USize` offsets that `blocksLoop` forms (`k * nX.toUSize`, `toUSize indices[k] * nX.toUSize`) and writes `o + e` with `HasFlatRepr.uset`: `X`'s own `+`, the accumulator on the left, as before. `scatterAddKernel` keeps its signature. It is **not** `ArrayType.scatterAddBlocks` at `a = 1`: that adds the components with `K`'s `*` and `+`, `1 * v + o`, the accumulator on the right, which is not `X`'s `+` (no law of `X` says they agree, so `getElem_toDense` would need one it does not have today, and at `Float64` `1 * v + o` and `o + v` differ in the bits where a zero's sign is involved). The plan's item 5 ("`scatterAddLoop` is `scatterAddBlocks` at `a = 1`") is therefore not met as worded; `sparse_merge_gaps.md` made the same point in Phase 2.
- `ArrayType.Internal.blocksLoop` (and `get_blocksLoop`, `scatterBlocks`, `scatterAddBlocks`, `size_scatterBlocks`, `size_scatterAddBlocks`, `get_scatterBlocks`, `get_scatterAddBlocks`): the block operation `blk` takes one more argument, `w.toNat = width`, after `w`. `writeBlock` and `addBlock` ignore it (`fun vals src dst w _ => writeBlock vals src dst w`, inlined by the specialiser); `addElem` needs it for the proof that its block of `w` scalars is one `X` of `nX`. The statements of the laws are unchanged except that `hblk` of `get_blocksLoop` passes the proof. New: `HasFlatRepr.get_congr` (`Storage/HasFlatReprLemmas.lean`, `get` at equal storages and offsets), `CooTensor.Internal.get_addElem` (`ToDenseSpec.lean`: read at the block `q * nX`, the result is `out[q] + vals[src]` if the destination is the block `q`, `out[q]` otherwise).
- `getElem_scatterAddKernel` (`ToDenseSpec.lean`, statement unchanged, so `toDenseArray_eq` and `getElem_toDense` are untouched): proved from the unfolding of `blocksLoop` with `scatter_obs_eq_foldl` as before, with the step `blocksLoop` forms (`addElem` at the `USize` offsets) and `get_addElem` as the step lemma; the two offset facts (`(k * nX.toUSize).toNat = k.toNat * nX` and the one of the entry) are proved in the theorem, like those of `get_blocksLoop`.
- `Tests/IR/CooTensorIR.lean`: `compressProbe` asserts `NumLean.ArrayType.Internal.blocksLoop` instead of `scatterAddLoop`. The `Nat.mul` exemption of `toDenseProbe` is dropped (the scatter-add loop has no `Nat.mul` any more; `checkDispatch` passes with `coldSize` alone). The `Nat.mul` exemption of `compressProbe` stays: the three `Nat.mul` that the hot-path check found are in `runNumbers` (once per call, outside its loop), not in the scatter-add. The stale docstrings (no `USize`-offset `get`/`set`) are fixed there and in `Tests/IR/SparseVectorIR.lean`, which now says that `mergeLoop` still reads at `Nat` offsets and so keeps its `Nat.mul` exemption.
- `CooTensor/CompressKernel.lean` (about line 79): no change. The read there, `HasFlatRepr.get c.values (j * nX)`, is in the statement of `CompressesTo` (and the one at line 90 in `get_data_eq_getElem`), not in run-time code (section 5 says so); the run-time scatter-add of `compressKernel` is `scatterAddKernel`, now on `USize` offsets.

- Step s16. `SparseVector.Internal.compactLoop_inv` (an induction on fuel), the private `Inv` structure, `length_filter_range_le` and `compactsTo_of_inv` (`Sparse/Internal/SparseVector/OfDenseSpec.lean`): `compactKernel_spec` is now `rangeLoop_eq_foldl` on the subtype state, then the store through `Fin.obs_foldl_eq_foldl` (one slot) and `toList_foldl_ite_push` at `Q := kept` (its `toList` is the kept positions), and the value blocks through `Fin.foldl_induction` with `HasFlatRepr.get_push_lt`/`get_push_eq` (after `j` steps, block `i` is the entry at the `i`-th kept position below `j`); a private `compactsTo_of_toList` turns the two into `CompactsTo`. `keptNat`, `entryNat`, `getElem_fromFin_eq_get` and `map_keptOfDense` stay (the new proof uses them). The import `Mathlib.Data.List.GetD` went (no `getD` is left).

- Step s17. The fuel induction of `CooTensor.Internal.runLoop_inv` (`Sparse/Internal/CooTensor/RunsSpec.lean`): the theorem stays, without the fuel `d` and its hypothesis `n - p.toNat = d`, proved by `rangeLoop_eq_foldl_dep` (state: the previous entry, the number of runs, the store and the slots; the invariant tied to the counter is `size idx = runs ∧ runs ≤ p`, the `hidx`/`hrp` of the kernel; `done` returns the store and the slots) and `Fin.foldl_induction` along the steps; `runNumbers_inv` calls it. `RunsOf`'s fields on the store, `lt_of_lt` (pointwise `uget`), `key_slot` (pointwise `uget idx r`) and `exists_key`, became `sorted : (toList idx).Pairwise (· < ·)`, `key_slot : (toList idx)[slot[k]] = key k` and `mem_key : ∀ v ∈ toList idx, ∃ k, v = key k`; `size_slot`, `size_le` and `slot_lt` (on the slots) stay. `RunsOf.slot_eq_iff` is now `slot[k] = r ↔ key k = (toList idx)[r]` (for `r : Nat`, no `hn`), from `List.Nodup.getElem_inj_iff`. The private `RunState` is stated through `toList idx` too (`last_eq : (toList idx).getLast? = some (toNat prev)`, `sorted`, `slot_key` with `getElem?`, `mem_key`); `runState_eq`, `runState_ne` (with `toList_push` for the new run) and `runState_init` stay as the step lemmas of the two branches and the start, shorter, and a private `source_ne` holds the injectivity fact they share. `compressesTo_of_runs` (`CompressKernel.lean`) reads the kept positions as `toList idx` directly (no list rebuilt from `uget`). `runNumbers_slot_lt`, `runNumbers_spec`, `compressesTo_of_runs` and `compressKernel_spec` keep their statements; `runLoop` is unchanged.

- Step s19 (item 6, one model for `add`; namespace `SparseVector.Internal` unless said otherwise):
  - `Add.lean`: `mergeEntry`, `mergeValues`, `mergeEntry_eq`, `entry_mergeValues` and `eq_add_of_cases` are deleted. The values of the formula are now `addValues` (`MergeDispatch.lean`): the values of `mergeList` of the entries of the two vectors, in order. They come with `getElem_addValues` and `entry_addValues` (from the new `snd_of_mem_mergeList_entries`, which uses `mergedValue_of_mem_mergeList`). `toDense_add` now makes its case split inline, which is why `eq_add_of_cases` is gone.
  - `Union.lean` (deleted file): `entrySet`, `mem_entrySet`, `unionList`, `mem_unionList`, `unionIndices`, `getElem_unionIndices`, `sorted_unionIndices`, `bounded_unionIndices` and `exists_unionIndices_iff` are deleted. They are replaced by these, in `Add.lean`:
    - `entries a v`, the (key, value) list of an `IndexArray`, with `entries_eq_ofFn`, `length_entries`, `getElem_entries`, `map_fst_entries`, `mem_entries` and `pairwise_entries`;
    - `unionKeys a b`, the keys of `mergeList` of the two position lists, with `Unit` values, plus `mem_unionKeys`, `pairwise_unionKeys`, `lt_of_mem_unionKeys` and `map_fst_mergeList_entries`.

    `SparseVector.Pattern.getElem_indices_union` is also new.
  - `MergeSpec.lean`: the bridge is deleted: `map_fst_entryList`, `mem_entryList_iff`, `pairwise_entryList`, `map_fst_mergeList_entryList`, `snd_mem_mergeList_entryList`, `MergesTo`, `getElem_of_mergesTo`, `sorted_bounded_of_mergesTo` and `mergesTo_of_entryList`. What remains of a link between a store and its array is two private lemmas, `entryList_eq_entries` and `entries_eq_entryList`. The sortedness and bound of the kernel's pattern are proved once, by `sorted_bounded_of_entries_eq_mergeList` (`Add.lean`). The equality with the formula is `eq_addFormula_of_entries` (`MergeDispatch.lean`), so `addArray_eq` is one application of it.
  - Restated:
    - `mergeKernel_spec` now concludes `entries (Quot.mk _ c.indices) (z[·]) = mergeList (entries a (x[·])) (entries b (y[·]))`, with `x`, `y`, `z` the tensors of the flat data. Its hypotheses `hsa`, `hsb` (sortedness) are dropped.
    - `SparseVector.add_eq` is now `x.add y = ⟨x.pattern.union y.pattern, Internal.addValues x.pattern y.pattern x.values y.values⟩`; it named `Internal.mergeValues` before.
    - `Pattern.union` is defined through `unionKeys`. `mem_union`, `union_comm`, `union_self`, `mem_union_left`, `mem_union_right`, `ext_of_mem`, `toDense_add`, `pattern_add` and `addSamePattern_eq_add` keep their statements.
  - `SparseVector.add`, its `Add` instance, `Internal.add`, `addFormula`, `add_def`, `add_eq` and `pattern_add` no longer take `[Zero X]`. Only `mergeEntry` used it, so `add_def`, `add_eq` and `pattern_add` have `omit [Zero X] in`.

- Step s20. `SparseVector.Internal.entryList` (`Sparse/Internal/SparseVector/MergeSpec.lean`) is `(IndexInteger.toList s).zip (valueList v (size s) hv)`: the key half is `toList` (`Storage/IndexIntegerLemmas.lean`), no longer an `ofFn` over `(wrap s rfl).get`. New: `valueList` (the blocks of the flat values as a list of `X`), `length_valueList`, `valueList_push` (pushing a block that keeps the old blocks and has `e` as the new block appends `e`; the value half, from `HasFlatRepr` block reads only), `entryList_eq_ofFn` (the old definition as a lemma, for `drop_entryList` and `entryList_eq_entries`). `entryList_push` is `toList_push`, `valueList_push` and `List.zip_append`; it no longer proves the keys by hand with `get_wrap_push_lt`/`get_wrap_push_size`, and its hypothesis `hU : size idx < USize.size` is gone (the five call sites in `mergeLoop_sim` lose their argument). `entryList_mergeLoop`, `mergeKernel_spec` and the other statements are unchanged.
- `SparseVector.Internal.mergeLoop` (`Merge.lean`): the two entries of a two-sided position are read with `HasFlatRepr.uget xv (i * nX.toUSize)` and `HasFlatRepr.uget yv (j * nX.toUSize)` instead of `HasFlatRepr.get xv (i.toNat * nX)`; `mergeLoop` has no `Nat` offset (the offsets `ox.1`/`oy.1` the loop already had for `pushBlock` are reused). In `mergeLoop_sim` the equal-key case rewrites the two reads to `get` with `uget_eq` and `HasFlatRepr.get_congr`.

- Step s29 (element access on machine words). `CompressedPattern.Internal.toNat_pickSegment` (`Tensor/Internal/Compressed/SearchSegment.lean`)
  -> `IndexArray.Internal.toNat_pickSorted` (`Storage/Internal/IndexArray/Kernels.lean`): the same last step of the search, stated on any
  store linked to an array whose entries are below `USize.size` instead of on the indices of a pattern. `searchSegment` is now
  `IndexArray.Internal.searchSorted` (new: the bisection `lowerBoundLoop` and the equality test with the sentinel, on a range `lo ≤ k < hi`
  of one store) on the clamped segment, so its search is written once with the sparse-vector read; `toNat_searchSegment_of_lt` keeps its
  statement and is proved by the new `toNat_searchSorted`. `withStorage` (statement and IR unchanged) is its size test followed by the new
  `IndexArray.Internal.matchStorage`, the match alone. Nothing public was deleted; `CsrMatrix.get`, `CscMatrix.get`, `SparseVector.get`
  and their statements are unchanged and get a run-time body each (`getImpl`, `@[csimp] get_eq_getImpl`).

- Step s32. `IndexArray.Internal.get_wrap_push_lt` and `get_wrap_push_size` (`Storage/Internal/IndexArray/Dispatch.lean`): deleted. They were the read of a pushed store that `OfDenseSpec` and `MergeSpec` used before steps s16 and s20; nothing used them any more (`git grep -w` over `NumLean Tests Benchmarks`), and `IndexInteger.toList` with `toList_push` is the one statement of the same fact. The docstring of `Dispatch.lean` names `toList_push` and `toList_foldl_push` instead.

#### 2. Moved and renamed declarations

Step s3 (raw accessors written once over `IndexWord`; the 32/64 pairs are deleted, not kept as aliases):

- `IndexArray.ofBuffer32`, `ofBuffer64` (`Storage/Internal/IndexArray/Raw.lean`) -> `IndexArray.ofBuffer [IndexWord W] (b : Buffer W) (h : b.size = n)`.
- `IndexArray.toBuffer32`, `toBuffer64` -> `IndexArray.toBuffer (W) [IndexWord W] (x) (h : x.Bounded (IndexWord.bound W)) : Buffer W`; the use is `x.toBuffer UInt32 h` and `x.toBuffer UInt64 h`.
- `IndexArray.Storage.toBuffer32`, `toBuffer64` and their lemmas `size_toBuffer32/64`, `get_toBuffer32/64`, `toBuffer32_congr`, `toBuffer64_congr` -> the class field `IndexWord.ofStorage` (its bodies are the old bodies: the stored buffer when the width matches, `Buffer.map UInt32.toUInt64` for 32 to 64, `Buffer.ofFn` otherwise), `IndexWord.size_ofStorage`, `IndexWord.get_ofStorage` (`(ofStorage a).get i = ofNat (a.get i)`), `IndexWord.ofStorage_toStorage` (the no-copy law `ofStorage (toStorage data h) = data`), and `IndexArray.Storage.ofStorage_congr`.
- `IndexArray.getElem_ofBuffer32/64` -> `getElem_ofBuffer` (the entry is `IndexWord.toNat (b.get i _)`; `toNat_uint32`/`toNat_uint64`, `@[simp]`, reduce it to `UInt32.toNat`/`UInt64.toNat`); `size_toBuffer32/64` -> `size_toBuffer`; `get_toBuffer32/64` -> `get_toBuffer`; `ofBuffer32_toBuffer32`, `ofBuffer64_toBuffer64` -> `ofBuffer_toBuffer`; `toBuffer32_ofBuffer32`, `toBuffer64_ofBuffer64` -> `toBuffer_ofBuffer`; `ofBuffer64_toBuffer64Wrapping` -> `ofBuffer_toBuffer64Wrapping` (users: `SparseMatrixSubmatrix/KernelSpec.lean`). `toBuffer64Wrapping`, `size_toBuffer64Wrapping` and `toNat_get_toBuffer64Wrapping` stay: one width only (`UInt64`, no bound).
- `IndexArray.getNat!_eq_getElem` keeps its name; it is stated for `ofBuffer`. `IndexArray.offsetsValid_ofBuffer64_iff` (`Tensor/Ragged.lean`) -> `offsetsValid_ofBuffer_iff` (still about a `Buffer UInt64`).
- `CompressedPattern.pointersBuffer32/64`, `indicesBuffer32/64` (`Sparse/Internal/Compressed/Raw.lean`) -> `CompressedPattern.pointersBuffer (W) (h : p.nnz < IndexWord.bound W)` and `indicesBuffer (W) (h : nInner ≤ IndexWord.bound W)`; `size_pointersBuffer32/64`, `size_indicesBuffer32/64` -> `size_pointersBuffer`, `size_indicesBuffer`; `get_pointersBuffer32/64`, `get_indicesBuffer32/64` -> `get_pointersBuffer`, `get_indicesBuffer` (stated with `IndexWord.toNat`); `ofBuffers32/64` -> `ofBuffers`.
- The same for `CsrMatrix` and `CscMatrix`: `pointersBuffer32/64`, `indicesBuffer32/64` -> `pointersBuffer (W)`, `indicesBuffer (W)` (abbrevs of the pattern's); `ofBuffers32/64` -> `ofBuffers`.
- `IndexWord` is in the namespace `IndexArray` (not `IndexArray.Storage`, as s2 wrote it): the file's `Storage` namespace is closed around the class, because `NumLean.Sparse.Internal.Compressed.Raw` and the tests use it as `IndexArray.IndexWord` (`open IndexArray (IndexWord)`).
- The inline-C externs (`csGaxpyDi`, `csGaxpyDl` in the test and benchmark) keep their `Buffer UInt32`/`Buffer UInt64` types; `Buffer W` is that type at `W := UInt32`/`UInt64`, so they take `pointersBuffer UInt32 h` unchanged.
- `SparseVector.Internal.pushBlock`, `pushBlock.loop` (`Sparse/Internal/SparseVector/Merge.lean`) -> `ArrayType.Internal.pushBlock`, `ArrayType.Internal.pushBlock.loop` (`Interface/ArrayTypeScatter.lean`, next to `ArrayType.Internal.writeBlock`), same definitions, so the IR is the same; `mergeLoop` calls `ArrayType.Internal.pushBlock`. Moved, not replaced by `writeBlock`: `pushBlock` appends and grows its output, `writeBlock` writes into a destination of fixed size, and `mergeLoop` does not know its count in advance, so `writeBlock` would need a preallocated output of `(p + q) * nX` entries and a truncation.
- `SparseVector.Internal.get_pushBlock`, `get_pushBlock_flat_lt`, `get_pushBlock_flat_size` (`MergeSpec.lean`) -> `ArrayType.get_pushBlock`, `ArrayType.get_pushBlock_flat_lt`, `ArrayType.get_pushBlock_flat_size` (`Interface/ArrayTypeScatterLemmas.lean`, which now imports `Storage.HasFlatReprLemmas` for the two flat statements; no cycle). The private `get_pushBlock_loop` (an induction on the fuel `w - c`) and the `PushBlock` section of `MergeSpec.lean` are deleted: `get_pushBlock` is `rangeLoop_eq_foldl_dep` (state: the output, invariant `size out = m + c`) and `Fin.foldl_induction` (a fold that pushes keeps what it has pushed). `mergeLoop_sim` uses the moved flat lemmas.

Step s18 (the list model of the merge moved to the formula file, unchanged): `mergeList`, `mergeList_nil_left`, `mergeList_nil_right`, `mergeList_cons_cons`, `mem_keys_mergeList`, `snd_eq_of_mem_of_mem` (and its private helpers), `pairwise_mergeList`, `MergedValue`, `mergedValue_of_mem_mergeList` (namespace `SparseVector.Internal`) from `Sparse/Internal/SparseVector/MergeSpec.lean` to `Sparse/Internal/SparseVector/Add.lean`; `MergeSpec.lean` imports `Add.lean`. New: `map_fst_mergeList` (the keys of `mergeList A B` depend only on the keys of `A` and `B`).

Step s16 (`compactLoop` on a `USize` counter):

- New `SparseVector.Internal.CompactFit nI nX := nI < USize.size ∧ nX < USize.size ∧ nI * nX < USize.size` (with its `Decidable` instance), in `Sparse/Internal/SparseVector/Kernels.lean`.
- `compactLoop` takes `(n : USize) (hn : n.toNat = nI) (w : USize) (hw : w.toNat = nX) (hfit : CompactFit nI nX)` and a `USize` counter `k` (it took a `Nat` `k`); `compactKernel` and `compactStorage` take `(hfit : CompactFit nI nX)`. `SparseVector.Internal.ofDense`'s size test is `CompactFit nI nX` (it was `nI < USize.size`); `ofDense_eq` and the public `SparseVector.ofDense` statements are unchanged.
- `compactKernel_spec` and `compactStorage_spec` take `hfit : CompactFit nI nX` instead of `hI : nI < USize.size`, and `compactKernel_spec`'s `hκ` is `∀ m < nI, toNat (ofNatUSize m m.toUSize : κ) = m` (it was on `ofNat`), because the loop writes the position with `ofNatUSize k.toNat k`; `compactStorage_spec` gives it from `toNat_ofNatUSize_uint32`, `toNat_ofNatUSize_uint64_of_le` and `toNat_ofNatUSize_nat`. Their conclusion (`CompactsTo (compactKernel κ x hfit) x`) is the same. `Tests/Sparse/SparseVectorRun.lean` (`checkKernel`) runs the kernel under the size test.

Step s19: `decideMem`, `sortedLT_toList` and `eq_of_mem` (namespace `SparseVector.Internal`, unchanged) moved from `Sparse/Internal/SparseVector/Union.lean` to `Sparse/SparseVectorPattern.lean`, before `Pattern`, as its internals. `mem_toList` moved to `Storage/IndexArrayLemmas.lean` as `IndexArray.mem_toList`, a general fact on `IndexArray` that `Add.lean` needs below the pattern.

#### 3. Moved, renamed and deleted files

- Step s19: `Sparse/Internal/SparseVector/Union.lean` is deleted (`NumLean/Sparse.lean` regenerated by `scripts/fix-imports.sh`). `Sparse/Internal/SparseVector/Add.lean` is now the list model of the merge only. It imports `Storage/IndexArrayLemmas` and `Mathlib.Algebra.Group.PUnit` (for `Add Unit`, the values of the position lists), and `SparseVectorPattern.lean` imports it.

#### 4. Details settled in the phase

- `IndexWord` is `class IndexWord (W : Type) {nW : outParam Nat} [ByteRepr W nW] [NeZero nW]`: `Buffer W` needs the byte size and `NeZero`, and `nW` is an `outParam` so that `[IndexWord UInt32]` is found without naming it. It is in `Storage.lean` after `Storage.get`, because the law `get_toStorage` speaks of it. The statements of `Storage.set`, `Storage.push`, `get_set`, `get_push`, `IndexArray.set`, `IndexArray.push` and the lemmas of `IndexArrayLemmas.lean` are unchanged.
- `mapKernel32`/`mapKernel64` (`Kernels.lean`) are not written over `IndexWord`: they are not three copies that the IR test sees. `Tests/IR/IndexArrayIR.lean` checks `map` through `mapCaller`, whose bound is the literal `5`, so the output type is fixed (32-bit) and there is one `withStorage` and one kernel copy (`checkDispatch ``mapCaller … true`); no assertion names or counts `mapKernel32`/`mapKernel64`/`mapKernelNat`. The three are already one definition, `mapKernel κ` over `IndexInteger κ`, wrapped three times only so that the function given to `withStorage` is one call (the specialisation rule of `Dispatch.lean`); `Nat` is the third output type and has no `IndexWord`. Merging the wrappers would need a different change (one `@[specialize]` wrapper over `IndexInteger κ`, not `IndexWord`) and the test would not tell whether the specialiser kept three copies, so they are left.
- `IndexInteger` has one more Prop law, `get_wrap_push (s) (x) (i : Fin (size (push s x))) : (wrap (push s x) rfl).get i = if h : i.1 < size s then (wrap s rfl).get ⟨i.1, h⟩ else toNat x` (the read of a pushed store at a `Nat` position, `uget_push` without a `USize`). It is proved in the three instances (`UInt32`, `UInt64`) from `Buffer.get_push_lt` and the size of the pushed buffer, and (`Nat`) from `Array.getElem_push`. With it `toList_push` and the fold lemma hold with no bound on the size; no instance needed the bound. No instance of `IndexInteger` outside `Storage/IndexInteger.lean` exists.
- `IndexArrayGather.lean` writes `IndexInteger.toList` in full: inside `namespace IndexArray.Internal` the bare name `toList` is `IndexArray.toList`. It imports `Loop.Internal.RcoNative` for the range theorem.
- `SegmentLoop.lean` cleanup (s13): `segmentLoop_eq_foldl` and the lemmas of its statement (`toUSize_lt_of_lt`, `toNat_toUSize_stop_le`, `succ_lt_size_pointers`) stay public, because the scalar row kernel, the recorded exception, still uses them in `getElem_segmentProductKernel` (and `Tests/Tensor/CompressedSegmentLoop.lean` in its examples); so `segmentLoop_eq_foldl` is used outside `SegmentLoop.lean` by that one spec only. The two helpers that only the walk theorem used, `toUSize_uget_pointers_zero` and `toNat_toUSize_uget_pointers_succ`, are `private`. The module docstring lists the users of the walk and the two exceptions (`segmentProductKernel`, `positionsLoop`); `Tests/Tensor/CompressedSegmentLoop.lean` has the walk's examples and those of the exception loops.
- Run time: `Tests/IR/IndexArrayIR.lean` and `Tests/Storage/IndexArrayRun.lean` are unchanged and build; the IR test has no assertion on `set`/`push`, and the run test (`checkSets`, `checkWidths`) passes in the full test binary (section 7). The IR of an `IndexArray.set`/`push` probe has the three nested thresholds with direct `ctor_` of the storage in each branch and no closure for `wider`; the only `pap`s are those of `Buffer.toArray` in the cold re-pack to `Nat`s, as before.

- Step s5: `rangeLoop_eq_foldl_dep stop P done loop step hP hloop start hn s h : loop start s h = done (Fin.foldl n (fun s t => step (start.toNat + t.1).toUSize _ s) s)`, for a loop `loop : (k : USize) → (s : σ) → P k s → β` whose unfolding equation passes `hP k hk s h : P (k + 1) (step k hk s)` and returns `done s` at `stop`. `prefixLoop` is it at `σ := USize × Store μ` (the total and the store), `P k st := size st.2 = k.toNat + 1`, `done := Prod.snd`; the step pushes with `push` (`pushAt_eq` in the unfolding equation), so it needs no proof. The kernels in `CountOffsets.lean` are unchanged (`Tests/IR/CompressedIR.lean`, `Tests/IR/SparseMatrixSubmatrixIR.lean` build unchanged). The running totals of the prefix fold are proved with `Fin.foldl_induction` (the motive: after `j` counters the total is `R j` and the store holds the first `j` entries); `Fin.foldl_append_of_step` does not fit, since its invariant does not see the counter, which the total depends on.

- Step s6: `positionsLoop` keeps a recursion of its own (one well-founded recursion, in `toList_positionsLoop`). It is not a range loop: it stops early where the test of a segment end, `cur ≤ next ∧ next ≤ nx`, fails (the test keeps every read in range whatever the pointers, with no `lcProof`), and its state `cur` is the end read from the pointers at each step, the count that `pushAt` takes, not a position of a range, so neither `rangeLoop_eq_foldl` nor `rangeLoop_eq_foldl_dep` describes it, and `allRcoNative`/`foldRcoNative` would change the kernel. Its inner loop `positionsSegment` is a range loop and is proved by `rangeLoop_eq_foldl_dep`. The docstring of `positionsSegment` no longer says that `foldRange` allocates its range (not true since `132b211`); the reason it is a loop of its own is the size proof of `pushAt` carried in its state. No kernel changed (`Tests/IR/CompressedIR.lean`, `Tests/Tensor/CompressedKernelsRun.lean` unchanged).

- Step s8 (item 1, the walk written once; no kernel uses it yet): `CompressedPattern.Internal.segmentWalk` (`Tensor/Internal/Compressed/SegmentLoop.lean`, `@[specialize]`) is the outer loop over the segments `o < no` with the pointers in `sp`: `next := toUSize sp[o + 1]`, `stop := if next ≤ nx then next else nx`, `x := load o` once per segment, the inner loop, and on from `next`. Its inner loop is `segmentWalkSegment` (`@[specialize]`), over `cur ≤ k < stop`, applying `step k j hk hj x s` with `j := toUSize sx[k]` bounded by `hb : ∀ k hk, (toUSize (uget sx k hk)).toNat < nInner`. The arguments are `load : (o : USize) → o.toNat < nOuter → X` and `step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ`; the state `σ` is any type (the ports pass the subtype of the output with its size). The kernels share the start (`blockProductLoop … 0 (toUSize (uget sp 0 h0))` and the like), so it is `segmentWalkStart` (`@[inline]`, `h0` from `hno`). Theorems, on a layout `L` whose pattern is linked to `sp`/`sx` by `hlp`/`hlx`, with `no = nOuter`, `nx = nnz` and `nInner < USize.size` (`hnInner`: the inner index of the kernel is `toUSize` of the stored one, exact only below `USize.size`): `segmentWalk_eq_foldl` (the walk from the start is `Fin.foldl nOuter` of `Fin.foldl (L.pattern.segmentLength o)` of `step` at `(L.segmentPosition o t).1.toUSize`, the inner index `(L.innerIndex _).1.toUSize` and `load o.1.toUSize`: the order of `foldStored`; from `segmentLoop_eq_foldl` and `rangeLoop_eq_foldl`), `obs_segmentWalk_eq_foldSegment` (row form: a step lemma `obs q (step k … (load o) s) = if o = q then f (obs q s) (L.innerIndex k) L.values[k] else obs q s` gives `obs q (walk) = L.foldSegment q (obs q s) f`) and `obs_segmentWalk_eq_foldInner` (scatter form: `if L.innerIndex k = q then f (obs q s) o L.values[k] else …` gives `L.foldInner q (obs q s) f`). The size proofs of the walk's arguments are written in the statements from `hno`, `hnx` and `hp`, so a kernel's own proofs match by proof irrelevance. The row form takes the segment through `load o` (the generic `step` has no segment argument, as `blockScatterLoop`'s; a row kernel's `load o` carries `o` or its output offset). The fit of a kernel `if h : fit then some … else none` is core's `Option.dite_none_right_eq_some` (module docstring). New general lemma: `USize.toNat_toUSize_lt_of_lt` (`Mathlib/Data/UInt.lean`: `i < n < USize.size → i.toUSize.toNat < n`; searched `UInt.lean`, `IndexIntegerLemmas.lean` and core for it, found only the equality `toNat_toUSize_of_lt` and the store-sized `toNat_toUSize_lt_size`). `segmentLoop_eq_foldl` stays. `Tests/Tensor/CompressedSegmentLoop.lean` has the unfolding equations of `segmentWalk` and `segmentWalkSegment`.

- Step s10 (item 1, the scalar row kernel): **the exception.** `segmentProductKernel` was ported to `segmentWalkStart` in the row form (`load o := ⟨o, ho⟩ : { o : USize // o.toNat < nOuter }`, step `out[o] := out[o] + vals[k] * x[j]` in place, state `{ y : Rs // size y = nOuter }`, `getElem_segmentProductKernel` proved by `obs_segmentWalk_eq_foldSegment` with one step lemma). `Tests/IR/SparseMatrixProductIR.lean`, with its row probes pointed at the `segmentWalk`/`segmentWalkSegment` copies, passed with the same assertions (an inner loop per packed width and the outer loop per width on the hot path, no `box`/`unbox`/`Nat.`, `checkNestedDispatch`). The benchmark did not hold. Two gated runs of `scripts/bench_sparse.sh spmv --rounds 8` in one session (8/8 rounds gated each, load max 3.12 and 3.23, both on `ccae16e` with the uncommitted step, so `dirty: true`), the walk first, then the dedicated loops (the kernel reverted), Lean time per `A *ᵥ x`: Laplacian i32 5 480 280 ns against 4 441 250 ns (+23 %), Laplacian i64 6 324 076 against 5 068 409 (+25 %), random10 i32 28 245 391 against 25 675 974 (+10 %), random10 i64 30 859 484 against 27 614 101 (+12 %); ratios to C on the walk 1.382, 1.383, 1.148, 1.163, with the dedicated loops 1.293, 1.301, 1.016, 1.001 (the last gated record before the phase, `d3e691a`: 1.085, 1.147, 1.027, 1.039, Lean 4 569 862, 5 339 996, 27 298 348, 31 022 739 ns; the C side of this session was faster, the Lean side of the dedicated loops is where it was). The walk is within the budget of 1.5 but 10 to 25 % slower, beyond the run-to-run noise. The cause is in the C of the inner loop copy: the walk's state is the output, so every stored entry reads `out[o]`, runs `lean_sarray_ensure_exclusive` and writes it back, and the sum is carried through memory from one entry to the next (a store/load chain on the critical path); `segmentDotLoop` keeps the sum in a register and writes `out[o]` once per segment. The walk has no per-segment state or end-of-segment hook that would let a step keep the sum in a register, and adding one would be a change of the walk. So the kernel was reverted to `segmentProductLoop`/`segmentDotLoop`, the one exception of item 1, said in the docstrings of `SparseMatrixProduct/Kernels.lean`, `KernelsSpec.lean` and `SegmentLoop.lean`; only the fit lemma of the spec changed (section 1). `RowDispatch.lean`, `Tests/IR/SparseMatrixProductIR.lean` and `Tests/Tensor/CompressedSegmentLoop.lean` are as at `ccae16e` (they match the kept loops). In the same two runs the scatter kernel `x *ᵥ A` (on the walk since s9) was within budget: 1.242, 1.227, 1.070, 1.104 and 1.403, 1.395, 1.100, 1.074 (the second run's Laplacian ratios are high from a faster C side: Lean 5 769 058 and 6 401 681 ns, below `d3e691a`'s 6 298 617 and 6 967 566).

- Step s11 (item 1, the kernels with a dense matrix on the walk): the segment of a stored position reaches the step only through `load`, so `load o` carries the block offset `o * nL` with its bound as a subtype of `USize` (erased at run time to the `USize`), the bound the step's `addScaledBlock` takes; the other bound (`j * nL` of the stored index) comes from `hj` and `toNat_mul_block` inside the step. `Tests/IR/SparseMatrixProductIR.lean` (`checkMatrixKernel`) now probes the `segmentWalkSegment` and `segmentWalk` copies of each probe with the same assertions (an inner loop per packed width of the indices, the loop over the segments per packed width of the pointers, both on the hot path with no `box`/`unbox`/`Nat.`, `checkNestedDispatch`, and `checkBlockLoop` on `addScaledBlock.loop`), and passes. No benchmark covers these kernels (`spmv`, `bsrmv` and `select` do not run them), so none was run. `MatrixKernels.lean` 286 → 204 lines, `MatrixKernelsSpec.lean` 455 → 233.

- Step s12 (item 1, the block kernels on the walk): the walk's `step` has no segment argument, and `blockStep` takes `o` with its bound, so the row kernel's `load o` is `⟨o, ho⟩` and the kernel passes `o.1`, `o.2` to `blockStep` in a lambda; the scatter kernel's load is `blockScatterLoad` as before. `Tests/IR/BlockMatrixProductIR.lean` now probes the `segmentWalkSegment` and `segmentWalk` copies with the same assertions, and passes: `assertNoInstancesOutsideFallback`, `checkNestedDispatch` with `coldInstances` (and `allow := [T3.mk]` for the scatter), an inner loop per packed width on the hot path with no `box`/`unbox`/`Nat.` and the same operation counts per block at `h(3, 3)` (row: 1 `case`, 15 `ureadFloat`, 9 `Float.mul`, 9 `Float.add`, 3 `uwriteFloat`; scatter: 1 `case`, 12 `ureadFloat`, 3 `sproj`, 9, 9, 3), the loop over the rows per packed width on the hot path, and for the scatter one constructor (`T3.mk`, the block `x[o]`) per row. The inner loops are the same straight-line code as before the port. **`bsrmv` was not settled in this step:** one run on the walk is appended to `perf/kernels/bsrmv.jsonl` (2026-11-19T05:37:36Z, `ffe2d12` with the uncommitted step, `dirty: true`, **`gated: false`**, 7 of 8 rounds gated, load max 4.05): ratios 1.474, 1.379, 1.223, 1.467, all within the budget of 1.5, Lean 35 186 242, 38 181 340, 32 919 212, 37 615 668 ns against C 24 697 850, 25 848 933, 27 833 931, 28 111 540 ns (both sides slower than the gated `d3e691a` record, 31 976 806 / 21 244 448 ns for the first kernel: the machine was busy). A second run was stopped before it wrote a line: rounds 1, 2, 6 and 7 were ungated by other work on the machine. The gated `bsrmv` run of the phase's exit criterion is still to be made, on an idle machine.

- Step s15 (item 5, the COO scatter-add): the element block operation passes through `blocksLoop`'s block interface at no cost in the IR, so `scatterAddLoop` is gone and the fallback of the goal (keeping it on `USize` offsets) is not taken. The cost the goal feared, an extra branch, is avoided by giving `blk` the proof `w.toNat = width` (a Prop, erased) instead of testing `w = nX` in `addElem`; the `Nat` offsets and the `Nat.mul` are gone from the loop because `blocksLoop` forms `k * width.toUSize` and `toUSize map[k] * width.toUSize` itself. `Tests/IR/CooTensorIR.lean`: `toDenseProbe` passes the hot-path preset with no exemption beyond `coldSize`; `compressProbe` keeps `Nat.mul` for `runNumbers` only. `scatterAddBlocks` at `a = 1` is not used, for the reason in section 1.

- Step s16 (item 4, `compactLoop`): the loop runs on a `USize` counter `k < n`, `n = nI.toUSize` computed once by `compactKernel`, and reads the entry with `HasFlatRepr.uget data (k * w)` at a `USize` offset, `w = nX.toUSize` also computed once (passing `nX` itself left a `lean_usize_of_nat(nX)` in every iteration of the specialised copy, `nX` not being folded there). The fit comes from the size test of the caller, `CompactFit`: `nX < USize.size` is part of it because `nI * nX < USize.size` does not bound `nX` when `nI = 0`. The position is pushed as `ofNatUSize k.toNat k` (at `UInt32`/`UInt64` the `Nat` argument is erased). The loop still pushes with `push` onto both outputs: its output count is not the counter, and `HasFlatRepr` has no `pushAt` (the `Nat.shiftRight`/`Nat.mul` of `Buffer.push`'s byte size stay, as in `mergeLoop`); a counted `pushAt` on the store alone would leave the one on the values. `Tests/IR/SparseVectorIR.lean` keeps its `ofDenseProbe` assertions (no `app`/`pap`/`IndexInteger.mk` outside the closed constants, `compactLoop` and `ofDenseFormula` in the family) and gains one (no exemption was there to drop): the specialised `compactLoop` copy passes the hot-path preset with only `Nat.shiftRight`, `Nat.mul` (the pushes) and the `Prod.mk` of its exit allowed, and has no `box`, `unbox`, `Nat.decLt`, `Nat.add`, `USize.ofNat`, `UInt32.ofNat`. `OfDenseSpec.lean` 289 → 323 lines (the fold proof spells out the step and its two observations), `Kernels.lean` 128 → 147.

- Step s19 (item 6): one model, `mergeList`. `Pattern.union` is the keys of `mergeList` of the position lists. `addFormula` is the union with the values of `mergeList` of the entries; the two have the same keys by `map_fst_mergeList`. `mergeKernel_spec` is `entryList_mergeLoop_zero` read on arrays. The pattern of the kernel's result and its equality with the formula follow from the lemmas of `mergeList` (`pairwise_mergeList`, `mem_keys_mergeList`, `mergedValue_of_mem_mergeList`), so no sortedness argument is written twice. Run time:
  - `entries` is `List.ofFn` written as its body `Fin.foldr` (`entries_eq_ofFn` is `rfl`) and `@[inline]`. A call of core's `List.ofFn` in the specialised `addFormula` copy was passed closures, and `Tests/IR/SparseVectorIR.lean` asserts that the `addProbe` family, closed constants included, has no `pap`. I did not make `addFormula` `nospecialize`: that leaves `pap`s of instance objects in the closed constants, which the unchanged assertion rejects.
  - `addValues` and `Pattern.union` compute the merge once, into an `Array`, outside `Tensor.ofFn`/`IndexArray.ofFn`. The closure of the old `Pattern.union` recomputed `unionList`, a `Finset.sort`, at every entry; the closure of a first version of `addValues` recomputed `mergeList` at every entry.

- Step s20 (item 4, the merge spec): `mergeLoop_sim` keeps its own induction on the number of entries left (`d`). `mergeLoop` has two pointers `i`, `j` and one of them moves at each step, with a three-way branch on the keys; its work is not a range of one counter, so `rangeLoop_eq_foldl`/`rangeLoop_eq_foldl_dep` do not describe it, and it is not a `Fin.foldl` or a native fold of `Loop/`. The induction is the simulation of `mergeList` (one `mergeList_cons_cons` per step); what changed is that the store half of each push is `toList_push` through `entryList_push`. The `Nat.mul` of the loop: `Tests/IR/SparseVectorIR.lean` (`addProbe`) still needs its `Nat.mul` exemption. With it removed, the specialised copy of `mergeLoop` reports six `Nat.mul`, all the byte-size arithmetic of `Buffer.push` and `HasFlatRepr.push` on the output buffers (section 5 counted eight before the step, the two reads of the equal case included); the reads are now `HasFlatRepr.uget` at `USize` offsets. The exemption therefore stays, for the pushes only; no assertion is weakened, and the docstring and comment of the test say so.

- Step s21 (item 2, the dispatch): **closed as not unified, by the owner's decision of 2026-11-19 (option B).** No code
  of the s21 prototype is kept (`c07b38d`, reverted), and the steps that only ported operations to a combinator are
  dropped. The cause: the base-phase pass `eagerLambdaLifting` (`Lean/Compiler/LCNF/Passes.lean`) runs before
  `specialize` and lifts a local lambda with instance binders out of a declaration that is not inlined. A combinator
  that takes the kernel as `{ι κ} → [IndexInteger ι] → [IndexInteger κ] → … → Option α` and calls it from named
  `@[specialize]` levels therefore receives the kernel as a lifted `_elam_n`, passed as a `pap` with the
  `IndexInteger` instances as closed constants; the kernel is compiled once, generic, and its loop reads entries
  through `app` (`Tests/IR/SparseMatrixDiagonalIR.lean` failed: `app` in the family of `diagonalProbe`, `pap` in that
  of `diagonalTier1Probe`). Making the levels `@[inline]` gives one shared kernel copy with the instance objects as
  closed constants, and a width tag `(w : W) → Store w.Elem → …` instead of the instance binder gives one copy and 14
  `app`/`pap` (the specialiser does not specialise on a data argument). The ladders avoid this because `withStorage`
  is `@[inline]` and its function is beta-reduced at a fixed `ι` before the pass. Whether the width is dispatched at
  run time inside `IndexArray` or is a type parameter of the structures is left to the later index-storage plan
  (decision 5). The ladders that stay, each with its formula and its `_eq` per level:
  - eleven two-level ladders (outer `withStorage`, a named `@[specialize]` inner level, a named fallback wrapper
    around the kernel): on the pattern `diagonal` (`SparseMatrixDiagonal/Dispatch.lean`), `segmentProduct`
    (`SparseMatrixProduct/RowDispatch.lean`), `scatterProduct` (`ScatterDispatch.lean`), `rowMatrix` and
    `scatterMatrix` (`MatrixDispatch.lean`), `blockProduct` and `blockScatter` (`BlockMatrixProduct/RowDispatch.lean`,
    `ScatterDispatch.lean`), `mirrorFold` (`SparseMatrixSymmetry/Dispatch.lean`), `submatrixAt`
    (`SparseMatrixSubmatrix/Dispatch.lean`, at three output types) and `positions` (`Tensor/Internal/Compressed/Positions.lean`,
    at three output types and `Nat`); on two `IndexArray`s `SparseVector.add` (`SparseVector/MergeDispatch.lean`);
  - fifteen one-level ladders (one `withStorage` whose function is one call): `compress` (`CooTensor/CompressDispatch.lean`)
    and `countOffsets` (`Tensor/Internal/CountOffsetsDispatch.lean`), each once per output type; `gather`
    (`IndexArrayGather.lean`), `gatherAt` (`GatherAt/GatherAt.lean`), `compressByInner`, COO `toDense`
    (`CooTensor/ToDenseSpec.lean`), CSC `toDense`, `SparseVector.axpy` and `SparseVector.toDense`; and the six
    operations of `IndexArray` itself (`foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid`, `findSorted`,
    `Storage/Internal/IndexArray/Kernels.lean`).
  The template stays explained once, in `Storage/Internal/IndexArray/Dispatch.lean`. The files of section 6, item 2
  have the same lines as at `1416f08` except `MergeDispatch.lean` (138 → 251, step s19, the formula of `add`); no
  combinator file was created.

- Step s28 (machine-word reads of stored entries, item 8; the owner's decision of 2026-11-19 on s28, option B). The
  `Nat`-valued read `x[i]` (`IndexArray.get` → `Internal.entry` → `Storage.get`) is unchanged: its offset is already a
  `USize` (`Bytes.unboxIndex` of the `Fin`, one shift, `ureadUInt32`/`ureadUInt64`), and it keeps `UInt32.toNat`/
  `UInt64.toNat`; no top bit is masked, in the code or in the logic, and no bound on the stored words is added. New,
  all internal: `IndexArray.Storage.ugetUSize` (entry `i` at a `USize` position, to a `USize`: the word read and
  `UInt32.toUSize`/`UInt64.toUSize`, `USize.ofNat` at the `Nat` storage) with `ugetUSize_eq` (it is
  `(a.get ⟨i.toNat, _⟩).toUSize`, every entry, no bound); `IndexArray.Internal.uentry` (its lift through the quotient)
  with `uentry_eq` and, on `IndexArray`, `uentry_eq_getElem` (`= x[i.toNat].toUSize`); `CompressedPattern.Internal.ustart`
  and `ustop` (`pointers[o]`, `pointers[o + 1]` by `uentry`, the `o + 1` a `USize.add`) with `ustart_eq`, `ustop_eq`
  (`= (p.start ⟨o.toNat, _⟩).toUSize`, `ustop_eq` where `o.toNat + 1 < USize.size`) and `toNat_add_one_lt` (the
  position `o + 1` is a position of the pointers, wrapped or not). No public statement changed, nothing was deleted,
  no `@[csimp]` was needed (the new reads are new definitions; the logical definitions are untouched). The `start`
  and `stop` that return a `Nat` keep their definitions; `ustart`/`ustop` are for the search of `A[i, j]` (s29),
  which still calls `find` on the `Nat` bounds.
  The kernels that use a stored entry as a position in a dense tensor (`gatherAt`, the scalar, dense-matrix and
  block products in both forms, the diagonal, the symmetry fold, COO and sparse-vector `toDense`, `axpy`) already
  read the store word and convert it with `IndexInteger.toUSize` (`UInt32.toUSize`/`UInt64.toUSize`): in their IR
  families `UInt32.toNat`/`UInt64.toNat` occur only in the cold formulas (`gatherAtFormula`, `segmentProductFormula`,
  `CooTensor.Internal.toDenseFormula`), so no kernel changed. Seen in the IR and not changed (not a read of a stored
  entry): the per-entry loop of `gatherAtKernel` (`Buffer.ofFnBlocks.loop`) turns its `USize` counter into the
  `Fin` of `ofFnBlocks` and back (`USize.toNat`, then `USize.ofNat` of `i.val.toUSize`) and converts `nX` by
  `USize.ofNat` at every entry; this is the counter of `ArrayType.ofFnBlocks`, for a later step of item 8.
  `Tests/IR/SparseAccessIR.lean` pins all of this (its docstring lists what each family may contain).

- Step s29 (`A[i, j]` and `v[i]` on machine words, decision of 2026-11-19 on s29, option (B), exact).
  - **The bodies.** `CsrMatrix.getImpl`, `CscMatrix.getImpl` and `SparseVector.getImpl` (`@[inline]`, attached by `@[csimp]` theorems placed
    before the `GetElem` instances, so that the instances compile to them; no `implemented_by`) take the indices through
    `IndexType.toUSize` and branch on `getFit`. In the hot branch, `CompressedLayout.Internal.getUSize` (`Tensor/Internal/Compressed/Get.lean`)
    matches on the storage of the pointers and calls `getInner`, which matches on the storage of the indices and calls `getKernel`:
    `searchSegment` (the bisection on `USize` positions over the unboxed words, the sentinel `nnz`, no `Option`) and
    `Tensor.Internal.entryAt` (new, `Tensor/Internal/Compressed/Entry.lean`: `HasFlatRepr.uget` at `r * nX`, `0` at the sentinel; `entryAt_eq`
    relates it to `entry`). `SparseVector.Internal.getUSize` (`Sparse/Internal/SparseVector/Get.lean`) is one match and a kernel on
    `searchSorted` over `0 ≤ k < nnz`. Proofs: `getKernel_eq` from `toNat_searchSorted` and `entryAt_eq`; the cold branch is `rfl`.
  - **The size tests** (as repaired on master's layout, `c43f03a`; the version of this step tested the numbers of pointers, entries and scalars with `fitsWord` on a `Nat`; the port onto master
    replaced that by `fitsWord` on the values and three `fitsUSize` comparisons (outer dimension, number of stored entries, inner dimension),
    which gave three dimension tests, because master's `e1b941f` made `fitsWord` a test on a storage and not on a number). `getFit` of a layout
    (`CompressedLayout.Internal.getFit`, `Tensor/Internal/Compressed/Get.lean`) is `fitsUSize nInner && fitsWord L.values.data &&
    fits L.pattern.pointers && fits L.pattern.indices`; that of a sparse vector (`SparseVector.Internal.getFit`,
    `Sparse/Internal/SparseVector/Get.lean`) is `fitsUSize nI && fitsWord vals.data && fits p.indices`. The sizes of the stores that exist in
    memory (the `nOuter + 1` pointers, the `nnz` indices, the `nnz * nX` scalars of the values) are tested by `fitsWord` on the stores
    themselves, through `IndexArray.Internal.fits` for the two index arrays (the constant `true` at run time, like `fitsWord`; no new
    assumption, no new trusted site, `check_trusted.py` unchanged). `nOuter`, `nnz` and `nnz * nX` follow from those sizes:
    `GetFit` asks `nOuter < USize.size / 2`, `nnz < USize.size`, `nnz * nX < USize.size` and `nInner < USize.size / 2`, and
    `getFit_spec` derives the first three from `lt_usize_size_half_of_fits` and `lt_usize_size_half_of_fitsWord`. **The one comparison that
    remains is `fitsUSize` of the inner dimension** (`nJ` of CSR, `nI` of CSC, the length `n` of a sparse vector), because that dimension is the
    size of no store: a matrix with `2 ^ 64 + 8` columns and one entry is a small object. So a read has one dimension test, and
    `SparseAccessIR` still asserts one. `fitsUSize n` (new, `Storage/HasFlatRepr.lean`, next to `fitsWord`) is `decide (n ≤ USize.size / 2 - 1)`:
    the bound is the largest scalar `Nat` (`LEAN_MAX_SMALL_NAT`, right on 32 and 64 bits), a closed constant computed once, so for a dimension
    below `2 ^ 63` the test is one comparison of two scalars (`lean_nat_dec_le`, whose big-number branch is not reached);
    `lt_usize_size_half_of_fitsUSize` is the sufficiency proof. It does not reuse the shift test of `RcoNatFast.hi64` (`n >>> 63 = 0`): the shift
    forms a `Nat` that is released after the test (a `dec` in a caller's loop) and `63` is right on 64 bits only. A dimension from `2 ^ 63` on takes
    the `Nat` search; `Tests/Sparse/CsrMatrixRun.lean` (`checkWideInner`) checks it on the counterexample of the decision (`2 ^ 64 + 8` columns,
    one entry at `5`: `A[0, 5] = 7`, `A[0, 2 ^ 64 + 5] = 0`, and the same for `v[i]`). New in the repair, in the new file
    `Storage/Internal/IndexArray/Fits.lean`: `IndexArray.Storage.fits` (`fitsWord` of the store of a representation), `IndexArray.Storage.fits_eq`
    (it is `decide (n < USize.size / 2)` on a storage of `n` entries), `IndexArray.Internal.fits` (its lift through the quotient) and
    `IndexArray.Internal.lt_usize_size_half_of_fits`. `fitsWord`'s docstring and the trusted section of `AGENTS.md` name only
    `Tensor.getImpl`/`setImpl` and are left so: the assumption is about a storage that exists in memory, whoever tests it, so the sparse callers
    need no mention for soundness.
  - **The recorded exception of item 8.** The test `fitsUSize` is the one `Nat` operation of `A[i, j]` and `v[i]`: one `Nat.decLe`
    per read. It depends on the dimension only, but the compiler moves no code out of a loop, so in a `for_all` loop it is evaluated per
    element; it is a scalar comparison and reaches no big-number call for a dimension below `2 ^ 63`.
  - **`matchStorage` has no value argument.** Its well-definedness is stated pairwise (`k s = k s'` on any two storages,
    `matchStorage_wd` builds it from a value). A value argument (`L.get …`) is dead code that the compiler removes only after it has fixed
    the parameters of the specialised `getInner`, so the dimensions of the matrix stayed parameters, and for a product row index
    `Fin a × Fin b` the caller computed `a * b` (`Nat.mul`) at every read.
  - **Three shapes the specialiser needs** (each found in the IR): the function of each match is one call, so `getUSize` passes the layout
    whole to `getInner`, `getInner` binds `L.values` before its match and passes arrays to `getKernel` (a projection inside the function
    made the three branches share one copy with the instance as an object, and a kernel that took the layout made `getInner` keep the
    dimensions); the cold branches `CsrMatrix.Internal.getCold`, `CscMatrix.Internal.getCold`, `SparseVector.Internal.getCold` take their
    arguments borrowed and are written as the body of `get` (more than one call): a specialisation of a one-call function is inlined, and
    `CompressedLayout.get` takes the layout owned, which put an `inc` of the matrix into the caller's loop. The conversions `toFin` are in
    them, so the product index costs no `Nat` arithmetic in the caller.
  - **IR test (`Tests/IR/SparseAccessIR.lean` (e)).** The code each probe reaches (its call graph: specialised kernels are shared between
    probes with the same instances) passes the hot-path preset with `Nat.decLe` exempted, has no `UInt32.toNat`/`UInt64.toNat`/`USize.toNat`,
    `Option.some`, closure or `findSorted`, reads both word widths, and has 9 kernels (CSR, CSC, CSR at a product row) or 3 (the vector);
    the probes have no `inc`/`dec`. The loop `for_all i, j, s := s + A[i, j] * x[j]`: the inner loop on the machine counter has the same
    preset and one dimension test, and no reference counting but the `dec` of the loop counter made a `Fin` (`UInt64.toNat`, a scalar), which
    a loop over `x[j]` alone has too, so the step's "no `inc x_`/`dec x_` lines" cannot hold literally for a `Fin` loop; every loop copy (the
    outer loop and the `Nat` tails included) has no `inc`/`dec` on the matrix (an `obj` parameter or a projection) and takes the matrix
    borrowed. The outer loop keeps the per-row set-up of the inner `for_all` (`Nat.shiftRight` of the bound by 63), which is `for_all`'s
    own and not of the matrix. No `Idx32`/`Idx64` probes: no sparse type has an `UntypedIndex` instance. The assertions bite: a wrong kernel
    count and a cold branch taking the matrix owned each fail the test.
  - Not in this step: the benchmark of item 8 (random `A[i, j]`, `v[i]`, the element loop against `matVecMul`, with a C baseline) and the
    entry access of `CooTensor`.

- Step s31 (the gated runs, and the one bounded step on `csr_get_random`; the owner's decision of 2026-11-19 on s31).
  Four gated runs on `c43f03a` (clean tree), one benchmark at a time, `--rounds 8`, all 8 of 8 rounds gated, the harness waiting for its gate
  (the pinned core idle, load below 6) before each round. The ratio is lean/C, the median over the rounds. The earlier gated records are those
  of `perf/kernels/`: the package's own (`3c45859` for `spmv`, `e721d06` for `bsrmv`, `4ff31fe` for `select`, 4 or 2 rounds gated), Phase 1 (`fe0191d`, 8 rounds) and
  `d3e691a` (the last gated records before this phase; for `spmv` also the walk and the dedicated loops of `ccae16e`, section 4, step s10).

  | benchmark | run | `gated` | rounds gated | `load_max` |
  |---|---|---|---|---|
  | `spmv` | 2026-11-19T22:00:14Z | true | 8 of 8 | 6.43 (the first gate check, right after the build; every round passed at load 1.2 to 3.7) |
  | `bsrmv` | 2026-11-19T22:08:57Z | true | 8 of 8 | 3.21 |
  | `select` | 2026-11-19T22:10:53Z | true | 8 of 8 | 2.74 |
  | `access` (1) | 2026-11-19T22:17:50Z | true | 8 of 8 | 4.20 |
  | `access` (2), after the step below | 2026-11-19T22:42:18Z | true | 8 of 8 | 16.5 (the first gate check, right after the library build; every round passed at load 3.0 to 4.4); `dirty: true` (the step is uncommitted) |

  **`spmv`: within 1.5.** Ratios (now; `d3e691a` gated; package record `3c45859`): `csr_matvec_laplace5` i32 1.063 (1.085; 1.049), i64 1.158 (1.147; 1.114);
  `csr_vecmat_laplace5` i32 1.199 (1.218; 1.173), i64 1.228 (1.244; 1.220); `csr_matvec_random10` i32 1.227 (1.027; 1.012), i64 1.137 (1.039; 1.023);
  `csr_vecmat_random10` i32 1.183 (0.963; 1.075), i64 1.177 (1.086; 1.162). The largest is 1.228. Lean times: 4.20, 4.99, 5.74, 6.60, 29.6, 32.5, 35.7,
  38.8 ms (`d3e691a`: 4.57, 5.34, 6.30, 6.97, 27.3, 31.0, 32.3, 35.9 ms). The random10 products are 5 to 11 % above the earlier gated Lean time while the C side of this run is
  faster (`csr_matvec_random10_i32` C 21.2 ms against 26.2 ms at `d3e691a`), so the ratio rose from the C side; the largest random10 ratio, 1.227, is
  well inside the budget, so no rerun and no IR comparison with `1416f08` was needed.

  **`bsrmv`: within 1.5.** `bsr3_matvec_laplace5` i32 1.375 (`d3e691a` 1.432; package record 1.399), i64 1.328 (1.377; 1.448); `bsr3_vecmat_laplace5` i32 1.149 (1.169; 1.285),
  i64 1.267 (1.337; 1.423). Lean times 28.6, 32.5, 29.1, 33.2 ms (`d3e691a`: 32.0, 33.3, 30.4, 35.1 ms). This is the gated run that
  step s12 asked for: the block kernels on the walk are at or below the earlier gated ratios in all four kernels.

  **`select`: over budget as before (decision 6), no regression found.** All six kernels are over 1.5 as in every earlier record: `csr_diagonal_laplace5` i32 1.858, i64
  1.594; `csr_submatrix_ff_laplace5` i32 1.785, i64 1.833; `csr_submatrix_fc_laplace5` i32 1.673, i64 1.568. The package record (`4ff31fe`, 2 gated rounds) has 2.095, 1.526, 1.646, 1.781, 1.626,
  1.552 and the 8-round record of Phase 1 (`fe0191d`) 1.950, 1.616, 1.803, 1.820, 1.709, 1.631; `d3e691a` has 1.993/2.159, 1.698/1.841, 2.105/2.161, 1.990/1.924, 1.797/1.584, 1.637/1.498. Every ratio is inside
  the range of those records. The Lean times are not above them either: 6.21, 6.28, 40.9, 43.0, 13.4, 13.8 ms now against 6.65, 6.76, 43.9, 47.8, 14.4, 15.3 ms at Phase 1
  (and 5.91 to 6.38, 37.8 to 43.7, 11.9 to 14.5 ms at `d3e691a`).

  **`access`: the first run (before the step).** `csr_get_random` i32 1.850 (Lean 70.8 ns, C 40.5 ns), i64 1.699 (86.5 ns, 50.0 ns); `spvec_get_random` i32 1.017, i64 0.983;
  `csr_elem_matvec` i32 2.876, i64 2.813; `csr_matvec` i32 1.229, i64 1.243.
  - `csr_get_random` is over 1.5. As decided, **one step**, no API change. Library (`Tensor/Internal/Compressed/Get.lean`): the number of stored entries is
    a `USize` argument of `getInner` and `getKernel` (`nx`, `hnx : nx.toNat = nnz`), formed once in `getUSize`, so `getKernel` has no `lean_usize_of_nat` and handles no `Nat`
    (it did one per read); `getKernel_eq`, `getKernel_eq_get`, `getInner_eq` carry it. The dimension test of s29 is unchanged and stays in `getImpl`, where it can be hoisted. Benchmark (`SparseIndexBench.lean`):
    the queries are made before the timing as `Vector (Fin m) q` and `Vector (Fin n) q` (`finQueries`), so the timed loop no longer does the `UInt32`-to-`Nat`-to-`Fin`
    conversions (`lean_uint32_to_nat`, the bound tests `i < m`, `j < n`); the C baseline is unchanged (its queries are already the index type). **What was tried and not kept:** fusing `getKernel`
    into `getInner` (`@[inline]`): the IR then has the three branches of `getInner` share one copy with the instance as an object, `lean_apply_3` for the read of the entry, which is the
    failure that s29 recorded (the function of a match must be one call). So the three storage-specific copies of `getInner`, the nine of `getKernel` and the loops `lowerBoundLoop` remain, and
    `SparseAccessIR` is unchanged (it passes). No further variant was tried.
  - **Correction (2026-11-20, Phase 6 step s27):** the numbers of the second run below (1.556, 1.499, and 2.4 to 2.9 for `csr_elem_matvec`) came from a run at load 16.5 and were not reproduced at the Phase 5 head `84b99ea` or at the Phase 6 head (1.73 to 1.86, 1.50 to 1.71, 3.0 to 3.18); the limits of `access.budget` are re-baselined to those ranges.
  - **The second run.** `csr_get_random` i32 **1.556** (Lean 57.5 ns, C 33.9 ns), i64 **1.499** (66.0 ns, 44.9 ns); the Lean times fell by 19 % and 24 % against the first run, the C
    times fell in this run too (40.5 and 50.0 ns before): between the two runs the C side moved by 16 and 10 %, so the part of the fall that the step made is smaller than the ratio shows. As decided, the budget of
    `csr_get_random_i32` is the measured ratio rounded up, **1.6**, and `csr_get_random_i64` (1.499, at the edge) keeps 1.5; both are held by the regression check, a rise of the ratio beyond
    run-to-run noise being a finding (`access.budget` says so). What remains of the cost, from the C of the loop: per read the dimension test, two switches on the storage (pointers,
    indices) and the calls `getInner` to `getKernel` to the bisection `lowerBoundLoop`, which the C compiler inlines in its loop.
  - `spvec_get_random` i32 1.060, i64 0.972 and `csr_matvec` i32 1.327, i64 1.355 keep the budget 1.5 and are within it (the Lean time of `csr_matvec` is 3.9 and 3.8 ns per row, as in the first run, 4.2 and 4.2).
  - **`csr_elem_matvec`: no budget of 1.5** (decision A). Ratios to the C loop in the two gated runs: i32 2.876 and 2.425, i64 2.813 and 2.769 (Lean 26.8 and 20.8 µs, 22.9 and 19.5 µs per row of
    `m = 4096` reads; the C loop 8.8 and 9.0 µs, 8.2 and 7.2 µs). Ratio to `csr_matvec` (the Lean time of a row by element access against by the product, run 2): **5320** (i32) and **5179** (i64), since the element loop reads all `m = 4096` positions of a
    row, about 5.1 and 4.8 ns per read (20 830 / 4096), and the product only the `4.9` stored entries of a row (3.9 ns, 0.8 ns per stored entry). So the cost of the search is about 5 ns per read, six times
    the cost of a stored entry in the product; the C loop spends 2.2 ns per read. The cause of the gap to C: the C compiler inlines the read and hoists the row bounds and the width out of the
    inner loop; the Lean read pays the dimension test, the storage switches and the calls per element. The element loop is held from now on by a regression check like `select` (Rule 6): its limit in `access.budget` is 3.0, above both
    measured ratios, and a rise of the ratio beyond run-to-run noise is a finding. A row reader (`getRow`, hoisting the dimension test, the storage dispatch and the row bounds out of a loop over `j`) is a possible later addition; this plan does not add it.

#### 5. Element access before the changes

State of the library: `1416f08` (`lake build NumLean --no-build` reports the build up to date). Nothing of this section is in the
repository: the probes are scratch modules outside it (`/tmp/s1probe/*.lean`, `import NumLean`), compiled with
`lake env lean --root=/tmp/s1probe -c out.c Probes.lean` and `set_option trace.compiler.ir.result true`, the method of
`ai/notes/index_offset_findings.md`. Three more views were needed because the cost is mostly in library functions that a probe only calls:

- the IR of a library function is read from the built `.olean` with `Lean.IR.findEnvDecl` (`run_meta`, `IO.println (Lean.format decl)`);
  the C of the library is `.lake/build/ir/NumLean/**.c`;
- "the C" below means the generated C compiled to assembly, `leanc -S -O3 -DNDEBUG -mfma -ffp-contract=off`, and the calls that
  remain in a function (`lean_*_big_*` are the big-number branches of `lean_nat_*`, `lean_usize_of_nat`, `lean_uint64_to_nat`, …; the
  C compiler folds a branch that a range fact excludes, such as `lean_uint32_to_nat`, and keeps the others);
- the two widths: the same 3 × 4 matrix (pointers `#[0, 2, 2, 4]`, indices `#[1, 3, 0, 2]`, four values) is built with
  `CsrMatrix.ofBuffers32` and `CsrMatrix.ofBuffers64` in a scratch executable linked against the built objects (the link line of
  `sparseBenchmark` with its own main). `IndexArray.unsafeStorage` reports `32/32` and `64/64` (pointers, indices), and the twelve entries
  `A[i, j]` agree.

**Both widths are one IR.** `IndexArray` is a quotient of three storages (`u32`, `u64`, `nat`), so a probe has one body for every width
and the width is a run-time tag; a probe takes its matrix as a borrowed (`@&`) argument at `Float64`, in `Fin` indices. The entries
below say what the 32- and the 64-bit branch do where they differ. The third storage (`nat`) is not a width of the request: it reads with
`Array.getInternalBorrowed` and `inc`, and searches with `instIndexIntegerNat._lam_10`.

**The segment search.** `A[i, j]` of a `CsrMatrix` and of a `CscMatrix` is `CompressedLayout.get`: `CompressedPattern.find o n`, then
`Tensor.Internal.entry values`. `find` and everything under it is library code that the probe calls (IR of the library, `find._redArg`):

- `find._redArg (pattern : obj) (o n : @& tobj)` is not inlined. It takes `nnz` and the indices out of the pattern (`proj[0]`, `proj[2]`,
  `inc` both), then `start o`, `stop o`, `dec pattern`, then `IndexArray.findSorted nnz indices start stop n`.
- `start o` (`CompressedPattern.start._redArg`) is a `case` on the storage of the pointers, then `Bytes.unboxIndex o` (the `Fin` as a
  `Nat` to a `USize`), `USize.shiftLeft`, `Bytes.ureadUInt32`/`ureadUInt64`, and `UInt32.toNat`/`UInt64.toNat`: the pointer is answered as
  a boxed `Nat`. `stop o` is the same on `Fin.succ._redArg o` (an out-of-line call: `Nat.add o 1`, then `dec`).
- `findSorted` is not inlined. It tests `Nat.decLt nnz (USize.size)` (the size rule, a closed constant), does a `case` on the storage of
  the indices and calls `findSortedKernel` specialised to the storage: `spec_0` (`u32`), `spec_1` (`u64`), `spec_2` (`nat`). The kernel
  takes `start`, `stop` and `n` as boxed `Nat`s and spends `ByteArray.size`, `Nat.shiftRight`, `Nat.decLe`, `Nat.decLt`,
  `UInt32.ofNat n`/`UInt64.ofNat n` and back with `UInt32.toNat`/`UInt64.toNat` and `Nat.decEq` (the test that `n` fits the entry type),
  `USize.ofNat` twice (the bounds), and `USize.toNat` for the position it answers, in `ctor_1[Option.some]` (one allocation on a hit,
  the scalar `Option.none` on a miss).
- The bisection `lowerBoundLoop` is machine-word: `usize` positions, an unboxed `u32`/`u64` entry read per step. The comparison of each
  step is a call, `NumLean.instIndexIntegerUInt32._lam_7` (`UInt64` likewise): the IR is `UInt32.toBitVec x`, `Nat.add · 1`,
  `UInt32.toBitVec y`, `Nat.ble`. That is `x < y` of `IndexInteger.decLt`, computed in `Nat` and not inlined (a function of another
  module). At `-O3` the 32-bit one is a handful of instructions (`leaq`, `cmpq`, `setbe`) behind a call; the 64-bit one keeps
  `lean_big_uint64_to_nat`, `lean_nat_big_add`, `lean_nat_big_le`, with four callee-saved registers pushed on entry. `CompressedPattern.Internal.searchSegment`
  (the diagonal and the symmetry kernels) compares `USize`s instead and has none of this.
- Reference counts and the 32/64 difference are in each entry; `entry` of the values is: `case` on the `Option`, `none` the closed
  constant `0.0` (`floatOfNatFast 0`, built once), `some k` `USize.ofNat k`, `USize.shiftLeft`, `Bytes.ureadFloat`.

Per storage width, in the `-O3` assembly of the kernel `findSortedKernel`: 32-bit (`spec_0`) keeps `lean_uint32_of_big_nat`,
`lean_nat_big_eq`, `lean_usize_of_big_nat` (twice), `lean_nat_big_lt`, `lean_nat_big_le`, `lean_big_usize_to_nat`, `lean_alloc_small_object_core`;
64-bit (`spec_1`) has these and a second `lean_nat_big_eq`, `lean_uint64_of_big_nat` and `lean_big_uint64_to_nat`. In `stop`, in `find` (with
`start` inlined) and in the accessors of the probes the 64-bit branch keeps `lean_big_uint64_to_nat`; the 32-bit branch has no big-number call
(`lean_uint32_to_nat` is folded).

**Entries.** In every entry the index path is `toFin`, never `IndexType.toUSize`: no sparse module calls `IndexType.toUSize` or `sizeUSize`
(`grep` of `NumLean/Sparse`, `Tensor/Compressed.lean`, `Tensor/Internal/Compressed/` and `IndexArray`: nothing). For `Fin n` `toFin` is the identity, so the index is the boxed `Nat` it already is.

- **`csrGetFin`: `A[i, j]`, `CsrMatrix Float64 (Fin m) (Fin n)`, `Fin` indices.** IR (`@& tobj` for `i`, `j`, `@& obj` for `A`):
  `inc A; CompressedLayout.get._at_…spec_0.spec_0._redArg 1 A i j; ret`. `get` takes the layout owned: `proj[0]`, `proj[1]`, `inc` both,
  `dec A`, `find._redArg pattern i j`, `entry values opt`, `dec opt`, `dec values`.
  - Index path: `toFin` of a `Fin`, the identity; `i` and `j` are boxed `Nat`s all the way (`i` to `start`/`stop` and `unboxIndex`, `j` as
    `n` of the kernel).
  - `Nat` calls in the probe family: none. In the library, per read: `Nat.add` (`Fin.succ`), `UInt32.toNat`/`UInt64.toNat` twice
    (start and stop), then the kernel's list above, and per bisection step the `_lam_7` pair `Nat.add`, `Nat.ble`; at the end `USize.ofNat`
    of the position in `entry`.
  - Allocations: one `Option.some` on a hit (freed by `dec opt` in `get`), none on a miss; no closure, no `pap`, no `app`.
  - Dispatch per call: three storage matches: `start` (pointers), `stop` (pointers), `findSorted` (indices, behind the size rule).
  - Big-number branches in the C of the probe family: `lean_usize_of_big_nat` (the `USize.ofNat` of `entry`), `lean_dec_ref_cold`; in the
    library as listed above.
  - Reference counting per read: `inc A` and the `dec` of the layout in `get`, `inc`/`dec` of the pattern, of the values, of the indices
    (inside `find`/`findSorted`) and of the storage data (`inc data; dec indices; …; dec data`): five objects incremented and decremented.
  - 32: `ureadUInt32`, `UInt32.toNat`, kernel `spec_0`, `UInt32.decEq`. 64: `ureadUInt64`, `UInt64.toNat`, kernel `spec_1`,
    `UInt64.decEq`, and the 64-bit `_lam_7`.
- **`csrGetProd`: the same at the row `Fin a × Fin b`.** The index is a borrowed pair (`@& obj`, built by the caller); the IR does
  `proj[0]`, `proj[1]`, `Nat.mul b i₁`, `Nat.add i₂ ·`, `dec` of the product, and passes it as `o` to the search of `csrGetFin`
  (`toFin (i₁, i₂) = toFin i₂ + b * toFin i₁` of the product `IndexType`, in `Nat`). Everything else is as above. Extra big-number
  branches in the C of the probe: `lean_nat_overflow_mul`, `lean_nat_big_mul`, `lean_nat_big_add` (twice), `lean_big_usize_to_nat`. The
  `toUSize` of the product (`toUSize j + sizeUSize J * toUSize i`, in `USize`) that `Tensor` reads use is not on this path.
  Widths: as `csrGetFin`.
- **`cscGetFin`: `A[i, j]`, `CscMatrix`.** `CscMatrix.get` is `layout.get (toFin j) (toFin i)`: the IR is the call of
  `csrGetFin`'s `CompressedLayout.get` with the arguments swapped (`x_5 x_4`); the entry is identical in every item above, also
  per width.
- **`svGetFin`: `v[i]`, `SparseVector Float64 (Fin n)`.** `inc v; SparseVector.get._at_…spec_0._redArg v i`: `proj[0]` (pattern) and
  `proj[1]` (values), `inc` both, `inc[2]` of `nnz`, then `IndexArray.findSorted nnz indices 0 nnz i` (one search, no `start`/`stop`),
  `entry values opt`. Index path: `toFin` (identity). Dispatch: one match (indices). `Nat` calls, allocation (`Option.some` on a hit),
  big-number branches, 32/64 differences: those of `findSorted` above. No loop, no `Fin.succ`.
- **`cooIndex`: `x.indices[k]`, `CooTensor Float64 (Fin n)`, `k : Fin x.nnz`.** `IndexArray.get` is `Internal.entry`: `case` on the storage
  of the indices; `u32`: `Bytes.unboxIndex k`, `USize.shiftLeft 2`, `ureadUInt32`, `UInt32.toNat`; `u64`: the same with shift 3,
  `ureadUInt64`, `UInt64.toNat`; `nat`: `Array.getInternalBorrowed`, `inc`. The answer is a boxed `Nat`. One dispatch, no allocation, no
  `inc`/`dec` of anything but the `Nat` storage. Big-number branch in the C: `lean_big_uint64_to_nat` (the 64-bit branch only). No
  `Nat` arithmetic.
- **`cooValue`: `x.values[k]`.** `proj[2] x` (the value data), `USize.ofNat k`, `USize.shiftLeft 3`, `Bytes.ureadFloat`. This is
  `Tensor.getImpl` at the index type `Fin`: `IndexType.toUSize` of `Fin` is `k.1.toUSize`, so it is machine-word (the one call is
  `USize.ofNat` of the boxed `Nat`, the branch `lean_usize_of_big_nat` in the C). No dispatch, no allocation, no `inc`/`dec`, no `Nat`
  arithmetic. The width of the indices plays no part.
- **`csrValue`: `A.values[k]`, `k : Fin A.nnz`.** The same as `cooValue` (`proj[1]` of the layout).
- **`csrPointer`: `A.pointers[o]`, `o : Fin (m + 1)`; `csrIndex`: `A.indices[k]`.** As `cooIndex`: one three-way `case`,
  `unboxIndex`, `ureadUInt32`/`ureadUInt64`, `UInt32.toNat`/`UInt64.toNat`; `lean_big_uint64_to_nat` in the 64-bit branch of the C.
- **`csrStart`, `csrStop`: `A.pattern.start o`, `A.pattern.stop o`, `o : Fin m`.** Calls of the library functions `start._redArg` and
  `stop._redArg` (not inlined): the entry of `csrPointer` at `o`, and at `Fin.succ o` for `stop` (an extra call and `Nat.add`, `dec`).
  One dispatch each. 32: `UInt32.toNat`; 64: `UInt64.toNat` and `lean_big_uint64_to_nat`.
- **`csrLoop`: `for_all_fast (i : Fin m) in 0...m do for_all_fast (j : Fin n) in 0...n do s := s + A[i, j] * x[j]`**, `x : @& Float64^[n]`.
  The innermost loop that runs (`foldRcoNativeCore._at_.…csrLoop.spec_0.spec_0`) has a `u64` counter, `UInt64.land` with `2^63 - 1`,
  `UInt64.toNat`, and per element: `inc A; CompressedLayout.get … A i j` (the call of `csrGetFin`, not inlined, so `get`, `find`,
  `findSorted`, the kernel, `Fin.succ`, a `_lam_7` per bisection step), `USize.ofNat j`, `USize.shiftLeft 3`, `ureadFloat x`, `Float.mul`,
  `Float.add`, and a tail call (a `goto` in the C). So:
  - Index path: `i`, `j` are masked `UInt64` counters made `Nat`s; the C compiler folds the `lean_uint64_to_nat` (the innermost
    function has no `lean_big_*` call; its only calls are `get` and the assert hook of a build without `NDEBUG`). `x[j]` is machine-word.
    The entry `A[i, j]` is not (the search above).
  - `Nat` calls in the loop family: `UInt64.toNat` per element, `USize.ofNat` for `x[j]`; the `Nat` tail loops (`spec_1`, `spec_3`) hold
    `Nat.decLt`, `Nat.add` and `lean_nat_big_*` but run only for a bound of at least `2^63`.
  - Allocations: none in the IR of the loop (no `ctor_`, `pap`, `app`, closure); one `Option.some` per stored entry inside `findSorted`.
  - Dispatch: three storage matches per element (as `csrGetFin`).
  - `inc`/`dec` of the matrix in the loop: yes, per element and in the innermost loop only. `A` is borrowed by every loop function (`@& obj`);
    the call of `get` needs it owned, so `inc A` is emitted before it and the `dec_ref` of the layout is in `get` (the pattern, the values and the
    index array are `inc`/`dec` again below it). `x` is borrowed and has no `inc`/`dec`.
  - 32/64: as `csrGetFin`; the loop itself is the same.

**Kernel loops whose dense reads and writes use `Nat` offsets.** Checked on the IR of `toDense`/`compress`/`add`/`ofDense` at
`Float64` and of the product, block, diagonal, submatrix and symmetry probes of `Tests/IR/` (scratch copies):

- `CooTensor.Internal.scatterAddLoop` (also under `compress`): `HasFlatRepr.get vals (k.toNat * nX)` and `HasFlatRepr.get`/`set out
  (toNat (uget s k) * nX)`. The loop counter and the entry read are machine words, but each entry costs `USize.toNat k`, `Nat.mul · nX`,
  `UInt32.toNat`/`UInt64.toNat` of the index, a second `Nat.mul · nX`, and two `Bytes.unboxIndex` (the offsets go back to `USize`).
  `nX` is a boxed argument of the loop, not folded to 1. Two `ureadFloat`, one `uwriteFloat` (in place), no allocation. The
  unspecialised copy `scatterAddLoop._redArg` has `app` closures; it is not on the `Float64` path.
- `CooTensor/CompressKernel.lean`: no value read in run-time code. `compressKernel` calls `scatterAddKernel` and so `scatterAddLoop`
  above; the two `HasFlatRepr.get … (j * nX)` of the file are in the statement of `CompressesTo` and in `get_data_eq_getElem`.
- `SparseVector.Internal.mergeLoop` (in `addInner`, ten specialisations for the width pairs): the position reads are `USize`; the
  value reads of the equal case, `HasFlatRepr.get xv (i.toNat * nX)` and `HasFlatRepr.get yv (j.toNat * nX)`, are `USize.toNat`,
  `Nat.mul · nX`, `Bytes.unboxIndex`, `ureadFloat`, twice. The unequal cases use `pushBlock` on `USize` offsets (`uget`), but
  every push (`push idx a`, `HasFlatRepr.push vals e`) is `ByteArray.size`, `Nat.shiftRight`, `Nat.mul`, `Bytes.shrink`, `Bytes.pushZeros`,
  `Bytes.write…`: `Nat` arithmetic on the size per pushed entry (eight `Nat.mul` in a specialisation).
- `SparseVector.Internal.compactLoop` (in `ofDense`): the counter `k` is a boxed `Nat` (`Nat.decLt`, `Nat.add`), the read is
  `Nat.mul k nX`, `Bytes.unboxIndex`, `ureadFloat`, and each kept entry is two pushes with the same `Nat` size arithmetic
  (`Nat.shiftRight`, `Nat.mul`, `shrink`, `pushZeros`, `writeUInt32`/`writeFloat`); one `Prod.mk` at the exit.

The loops of item 1 (`segmentProductLoop`, `scatterProductLoop`, `rowMatrixLoop`, `scatterMatrixLoop`, `blockProductLoop`,
`blockScatterLoop`, `mirrorFoldLoop`) have `USize.ofNat` (the bounds) and `ureadFloat`/`uwriteFloat` on `USize` offsets and no `Nat`
arithmetic in the loop; the `Nat.mul` of their kernel wrappers (`nX` products) run once per call. `submatrixKernel` and
`Buffer.ofFnBlocks` have `Nat.mul`, `Nat.shiftRight` and `Bytes.shrink`/`pushZeros` for the sizes of the pushed output; they are not dense reads.

**No `Idx32`/`Idx64` probes.** No sparse type has an `UntypedIndex` instance, and none of the entries above accepts a raw index:
`git grep UntypedIndex NumLean/Sparse` prints nothing, and the only entry access is the `GetElem` at the typed index (`I × J`, `I`).
A scratch `A[i, j]` at `Idx64 0 m`, `v[i]` at `Idx64 0 n` and `A[i, j]` at raw `Int64` with bound hypotheses each fail with
`failed to synthesize GetElem (CsrMatrix Float64 (Fin m) (Fin n)) (Idx64 0 ↑m × Idx64 0 ↑n) …` (for `Tensor` the low-priority
`GetElem (Tensor X I) I' X` through `UntypedIndex I I' dom` is what accepts them; `Idx64 0 m` is not an index type of a sparse matrix).
So the `Idx32`/`Idx64` IR tests of item 8 exist only if the phase adds such instances (a design change, not a probe).

#### 6. Lines per item

The files are those named in the Phase 5 text and the files that hold the named declarations at `1416f08` (`git show 1416f08:<path> |
wc -l`); a file that two items touch is listed under each, so the totals do not add up. Files that a step creates (the combinator, new
tests, the benchmark) are added by that step with their lines. The column "lines after" is `wc -l` on the tree at step s32. The lines before are those of `1416f08`, before the port to master's layout; the port added `module`/`public import` headers and `Lemmas` namespaces to most files, a few lines each, which are in the lines after.

**1. Segment walk.** The seven loops, their seven specs, the walk module, and the tests that pin them.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Sparse/Internal/SparseMatrixProduct/Kernels.lean` | 143 | 151 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/KernelsSpec.lean` | 168 | 162 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/ScatterKernels.lean` | 135 | 90 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/ScatterKernelsSpec.lean` | 200 | 106 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/MatrixKernels.lean` | 286 | 204 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/MatrixKernelsSpec.lean` | 455 | 233 |
| `NumLean/Sparse/Internal/BlockMatrixProduct/Kernels.lean` | 213 | 164 |
| `NumLean/Sparse/Internal/BlockMatrixProduct/KernelsSpec.lean` | 264 | 177 |
| `NumLean/Sparse/Internal/BlockMatrixProduct/ScatterKernels.lean` | 188 | 135 |
| `NumLean/Sparse/Internal/BlockMatrixProduct/ScatterKernelsSpec.lean` | 229 | 140 |
| `NumLean/Sparse/Internal/SparseMatrixSymmetry/Kernels.lean` | 122 | 88 |
| `NumLean/Sparse/Internal/SparseMatrixSymmetry/KernelsSpec.lean` | 178 | 106 |
| `NumLean/Tensor/Internal/Compressed/SegmentLoop.lean` | 218 | 478 |
| `Tests/IR/SparseMatrixProductIR.lean` | 257 | 260 |
| `Tests/IR/BlockMatrixProductIR.lean` | 160 | 162 |
| `Tests/IR/SparseMatrixSymmetryIR.lean` | 108 | 111 |
| `Tests/Tensor/CompressedSegmentLoop.lean` | 282 | 134 |
| total | 3606 | 2901 |

New files: none (the walk is in `SegmentLoop.lean`, 218 → 478 lines: the walk, its start and its three theorems). The six spec files of the table (two loops share `MatrixKernelsSpec.lean`) went from 1 494 lines to 924 and the six kernel files from 1 087 to 832 (a step each). **The seven loops exist once**: `scatterProductLoop`, `rowMatrixLoop`, `scatterMatrixLoop`, `blockProductLoop`, `blockScatterLoop` and `mirrorFoldLoop` are `segmentWalk` with a step; `git grep -w` finds a definition of none of them. **Not unified:** (a) `segmentProductLoop`/`segmentDotLoop`, the scalar row kernel `A *ᵥ x`: on the walk it is 10 to 25 % slower on `spmv`, because the walk's state is the output and the sum of a row goes through memory from one entry to the next, while `segmentDotLoop` keeps it in a register (step s10, section 4); the walk has no end-of-segment hook, and adding one is a change of the walk; (b) `positionsLoop` (not one of the seven, listed in the docstring of `SegmentLoop.lean`): it stops early where the test of a segment end fails, and its state is an end read from the pointers, not a position of a range (step s6).

**2. Dispatch.** The twelve `*Dispatch.lean` files (the `IndexArray` one is the template), the pattern the combinator goes on, and the dispatch check.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Storage/Internal/IndexArray/Dispatch.lean` | 247 | 296 |
| `NumLean/Tensor/Internal/CountOffsetsDispatch.lean` | 148 | 149 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/RowDispatch.lean` | 156 | 156 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/ScatterDispatch.lean` | 148 | 148 |
| `NumLean/Sparse/Internal/SparseMatrixProduct/MatrixDispatch.lean` | 312 | 312 |
| `NumLean/Sparse/Internal/BlockMatrixProduct/RowDispatch.lean` | 170 | 171 |
| `NumLean/Sparse/Internal/BlockMatrixProduct/ScatterDispatch.lean` | 179 | 180 |
| `NumLean/Sparse/Internal/CooTensor/CompressDispatch.lean` | 182 | 182 |
| `NumLean/Sparse/Internal/SparseMatrixDiagonal/Dispatch.lean` | 122 | 122 |
| `NumLean/Sparse/Internal/SparseMatrixSubmatrix/Dispatch.lean` | 228 | 228 |
| `NumLean/Sparse/Internal/SparseMatrixSymmetry/Dispatch.lean` | 179 | 179 |
| `NumLean/Sparse/Internal/SparseVector/MergeDispatch.lean` | 138 | 251 |
| `NumLean/Tensor/Compressed.lean` | 286 | 317 |
| `Tests/IR/DispatchCheck.lean` | 326 | 335 |
| total | 2821 | 3026 |

New files: none (no combinator was written). **Not unified, by the owner's decision of 2026-11-19 (option B):** the eleven two-level and fifteen one-level ladders of section 4, step s21, stay per operation, each with its formula and its `_eq`; the specialiser defeats a combinator that takes the kernel as a function (`eagerLambdaLifting` runs before `specialize`). The template stays explained once, in `Storage/Internal/IndexArray/Dispatch.lean` (247 → 296 lines: it grew by `matchStorage` and the `ugetUSize`/`uentry` reads of s28 and s29, and then lost the two unused lemmas `get_wrap_push_lt` and `get_wrap_push_size`, step s32). The dispatches without an `Option` fallback (`axpy`, the `Bool` decisions of `IndexArray` and `findSorted`) are `withStorage` ladders of one level and were never candidates for the `Option` fallback. The growth of the table is `MergeDispatch.lean` (138 → 251, the formula of `add` through `mergeList`, step s19), `Compressed.lean` (286 → 317) and `DispatchCheck.lean` (326 → 335), which the port to master's layout and s29 changed.

**3. Store invariant.** The five proofs of "push gives this list" and the file that gets the one `toList` view.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Storage/IndexInteger.lean` | 377 | 409 |
| `NumLean/Storage/IndexIntegerLemmas.lean` | 278 | 358 |
| `NumLean/Sparse/Internal/SparseMatrixSubmatrix/KernelSpec.lean` | 680 | 626 |
| `NumLean/Sparse/Internal/SparseVector/OfDenseSpec.lean` | 289 | 324 |
| `NumLean/Sparse/Internal/SparseVector/MergeSpec.lean` | 823 | 405 |
| `NumLean/Sparse/Internal/CooTensor/RunsSpec.lean` | 446 | 463 |
| `NumLean/Tensor/Internal/Compressed/PositionsSpec.lean` | 379 | 239 |
| `NumLean/Tensor/Internal/CountOffsetsSpec.lean` | 407 | 293 |
| total | 3679 | 3117 |

New files: none (`IndexInteger.toList` and its lemmas are in the existing `IndexInteger.lean` and `IndexIntegerLemmas.lean`: 377 → 409 and 278 → 358). **The five proofs are one**: `StoreHolds`, `Inv` of `OfDenseSpec`, `entryList_push`, `RunsOf` and the `uget_positionsSegment_*`/`uget_prefixLoop_*` families are stated through `IndexInteger.toList` with `toList_push` and the filter-push fold; `get_wrap_push_lt` and `get_wrap_push_size` of `Dispatch.lean`, which nothing used any more, are deleted (step s32). **Not unified:** nothing is left of the five; `RunsOf` keeps its slot fields (`size_slot`, `size_le`, `slot_lt`), which are about the slots and not about a pushed store.

**4. Loop proofs.** The six specs with a loop induction of their own, and the loop lemmas they should use.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Tensor/Internal/CountOffsetsSpec.lean` | 407 | 293 |
| `NumLean/Tensor/Internal/Compressed/PositionsSpec.lean` | 379 | 239 |
| `NumLean/Sparse/Internal/SparseVector/OfDenseSpec.lean` | 289 | 324 |
| `NumLean/Sparse/Internal/SparseVector/MergeSpec.lean` | 823 | 405 |
| `NumLean/Sparse/Internal/CooTensor/RunsSpec.lean` | 446 | 463 |
| `NumLean/Tensor/Internal/IndexArrayGather.lean` | 199 | 189 |
| `NumLean/Loop/Internal/RcoNative.lean` | 851 | 902 |
| `NumLean/Mathlib/Data/Fin/Foldl.lean` | 227 | 240 |
| total | 3621 | 3055 |

New files: none. `CountOffsetsSpec`, `OfDenseSpec`, `RunsSpec`, `IndexArrayGather` and the segment of `PositionsSpec` use `rangeLoop_eq_foldl`/`rangeLoop_eq_foldl_dep`/`Fin.foldl_induction` (new, `RcoNative.lean` 851 → 902, `Foldl.lean` 227 → 240); the private `loop_of_lt`/`loop_of_not_lt` families and the fuel inductions are gone. **Not unified:** (a) `positionsLoop` keeps one well-founded recursion (early exit, state an end read from the pointers; step s6); (b) `mergeLoop_sim` keeps its induction on the entries left (two pointers, one moves per step, a three-way branch on the keys; it is the simulation of `mergeList`, step s20); (c) no loop became a `foldRcoNative`/`allRcoNative` of `Loop/`: each would have changed the kernel and its IR, and the specs were reached without that. `RunsSpec.lean` did not get shorter (446 → 463): the new invariants state the store through `toList`.

**5. Scatter.** `scatterAddLoop`, `ArrayType.scatterAddBlocks` and `writeBlock`, `pushBlock`.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Sparse/Internal/CooTensor/Kernels.lean` | 155 | 149 |
| `NumLean/Sparse/Internal/CooTensor/CompressKernel.lean` | 201 | 182 |
| `NumLean/Interface/ArrayTypeScatter.lean` | 179 | 216 |
| `NumLean/Interface/ArrayTypeScatterLemmas.lean` | 369 | 477 |
| `NumLean/Sparse/Internal/SparseVector/Merge.lean` | 156 | 131 |
| `Tests/IR/CooTensorIR.lean` | 103 | 99 |
| total | 1163 | 1254 |

New files: none. **Not unified:** (a) `scatterAddLoop` is `ArrayType.Internal.blocksLoop` with the element operation `addElem`, **not** `scatterAddBlocks` at `a = 1`: that adds the components with `K`'s `*` and `+` and the accumulator on the right (`1 * v + o`), which is not `X`'s `+` (`o + v`), and no law says they agree; at `Float64` they differ in the sign of a zero (step s15); (b) `pushBlock` moved next to `writeBlock` and was not replaced by it: it appends and grows its output, `writeBlock` writes into a destination of fixed size, and `mergeLoop` does not know its count in advance (step s14). `ArrayTypeScatterLemmas.lean` grew (369 → 477) by the moved laws of `pushBlock` and the flat lemmas.

**6. Sparse vector merge.** The formula of `add`, `Union.lean`, the bridge, and the public statements about `add`.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Sparse/Internal/SparseVector/Union.lean` | 109 | deleted |
| `NumLean/Sparse/Internal/SparseVector/MergeSpec.lean` | 823 | 405 |
| `NumLean/Sparse/Internal/SparseVector/Merge.lean` | 156 | 131 |
| `NumLean/Sparse/Internal/SparseVector/MergeDispatch.lean` | 138 | 251 |
| `NumLean/Sparse/Internal/SparseVector/Add.lean` | 96 | 386 |
| `NumLean/Sparse/SparseVector.lean` | 323 | 353 |
| `NumLean/Sparse/SparseVectorLemmas.lean` | 149 | 150 |
| `Tests/IR/SparseVectorIR.lean` | 89 | 102 |
| total | 1883 | 1778 (without `Union.lean`) |

New files: none; `Union.lean` is deleted (109 lines), `Add.lean` is the list model only (96 → 386, with `entries`, `unionKeys` and the lemmas of `mergeList` that were in `MergeSpec.lean`), `MergeSpec.lean` 823 → 405. One model, `mergeList`: `Pattern.union`, `addFormula` and `mergeKernel_spec` are defined through it, `sorted_bounded_of_mergesTo` and the bridge are gone, `sorted_bounded_of_entries_eq_mergeList` is the one proof of sortedness and bound. **Not unified:** the run-time form of the formula computes the merge once into an `Array` (outside `Tensor.ofFn`/`IndexArray.ofFn`, whose closure recomputed it per entry), which the IR test `addProbe` requires; `mergeLoop` keeps `Nat.mul` in the pushes (six per copy, the byte-size arithmetic of `Buffer.push`).

**7. Width pairs.** The `set32/set64`, `push32/push64` pairs and the 32/64 raw accessors.

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Storage/Internal/IndexArray/Storage.lean` | 333 | 418 |
| `NumLean/Storage/Internal/IndexArray/Raw.lean` | 193 | 122 |
| `NumLean/Storage/IndexArray.lean` | 261 | 275 |
| `NumLean/Sparse/Internal/Compressed/Raw.lean` | 194 | 148 |
| `NumLean/Sparse/Internal/SparseMatrixSubmatrix/Assembly.lean` | 314 | 315 |
| `NumLean/Sparse/Internal/SparseMatrixSubmatrix/Kernel.lean` | 265 | 267 |
| `NumLean/Sparse/Internal/SparseMatrixSubmatrix/KernelSpec.lean` | 680 | 626 |
| `NumLean/Tensor/Ragged.lean` | 198 | moved (see below) |
| total | 2438 | 2171 (without `Ragged.lean`) |

New files: none. `set32/set64`, `push32/push64` are `setWord`/`pushWord` over `IndexWord` (`Storage.lean` 333 → 418, with the class and its laws); the raw accessors `ofBuffer`, `toBuffer W`, `pointersBuffer W`, `indicesBuffer W`, `ofBuffers` of `IndexArray`, `CompressedPattern`, `CsrMatrix` and `CscMatrix` are written once (`Raw.lean` 193 → 122, `Compressed/Raw.lean` 194 → 148). `Tensor/Ragged.lean` is not in the tree any more: master's layout moved it into `Tensor/Indirect.lean` (396 lines) and `IndirectLemmas.lean` (357); the table's total leaves it out. **Not written over the width:** (a) `mapKernel32`/`mapKernel64`/`mapKernelNat` (`IndexArray/Kernels.lean`): one definition `mapKernel κ` over `IndexInteger κ`, wrapped three times so that the function given to `withStorage` is one call, and `Nat` has no `IndexWord`; (b) `toBuffer64Wrapping` and its lemmas: one width (`UInt64`), no bound; (c) the inline-C externs of the tests and benchmarks keep their `Buffer UInt32`/`Buffer UInt64` types; (d) `Ragged.offsets` stays `Buffer UInt64` (decision 8(1)(b)).

**8. Element access.** The accessors, the segment search, the dense reads and writes of the kernels, the IR tests and the benchmark that exist before the phase (new test and benchmark files are not counted).

| file | lines at `1416f08` | lines after |
|---|---:|---:|
| `NumLean/Sparse/CsrMatrix.lean` | 306 | 345 |
| `NumLean/Sparse/CscMatrix.lean` | 250 | 288 |
| `NumLean/Sparse/SparseVector.lean` | 323 | 353 |
| `NumLean/Sparse/CooTensor.lean` | 277 | 277 |
| `NumLean/Tensor/Compressed.lean` | 286 | 317 |
| `NumLean/Storage/Internal/IndexArray/Search.lean` | 159 | 159 |
| `NumLean/Storage/Internal/IndexArray/Kernels.lean` | 605 | 675 |
| `NumLean/Storage/IndexInteger.lean` | 377 | 409 |
| `NumLean/Tensor/Internal/Compressed/SearchSegment.lean` | 179 | 130 |
| `NumLean/Sparse/Internal/CooTensor/Kernels.lean` | 155 | 149 |
| `NumLean/Sparse/Internal/SparseVector/Merge.lean` | 156 | 131 |
| `NumLean/Sparse/Internal/SparseVector/Kernels.lean` | 128 | 148 |
| `Tests/IR/IdxIR.lean` | 323 | 323 |
| `Tests/IR/CompressedIR.lean` | 216 | 216 |
| `Tests/IR/SparseVectorIR.lean` | 89 | 102 |
| `Tests/IR/CooTensorIR.lean` | 103 | 99 |
| `Benchmarks/FinIndexBench.lean` | 330 | 330 |
| `Benchmarks/CBaseline/sparse/spmv.c` | 216 | 216 |
| `Benchmarks/CBaseline/sparse/spmv.budget` | 14 | 14 |
| total | 4492 | 4681 |

New files: `Tensor/Internal/Compressed/Get.lean` (193), `Sparse/Internal/SparseVector/Get.lean` (105), `Storage/Internal/IndexArray/Fits.lean` (64), `Tests/IR/SparseAccessIR.lean` (454), `Benchmarks/SparseIndexBench.lean` (374), `Benchmarks/CBaseline/sparse/access.c` (281) and `access.budget` (19). `CsrMatrix.lean`, `CscMatrix.lean` and `SparseVector.lean` grew by `getImpl`, its `@[csimp]` theorem and the cold branch; `Kernels.lean` of `IndexArray` (605 → 675) by `searchSorted` and `toNat_pickSorted`; `SearchSegment.lean` shrank (179 → 130: `searchSegment` is `searchSorted` on the clamped segment). **Done:** `A[i, j]`, `v[i]`, the stored-entry reads (`uentry`, `ustart`, `ustop`) and the dense reads of the kernels compile to machine-word code, pinned by `SparseAccessIR`; the gated benchmark is in section 4, step s31. **Not done, with the reason:** (a) no `Idx32`/`Idx64` probes: no sparse type has an `UntypedIndex` instance (a design change, not a probe); (b) one `Nat.decLe` per read, the dimension test `fitsUSize`, the recorded exception; (c) the `Nat`-valued `x[i]` keeps `UInt64.toNat` (decision of s28: no bound on the stored words, no masking; the bound belongs to the later index-storage plan); (d) the entry access of `CooTensor` is `IndexArray.get` (a `Nat`) and `values[k]`, both unchanged and measured in section 5; (e) `Buffer.push` in `compactLoop` and `mergeLoop` does its byte-size arithmetic in `Nat` (`HasFlatRepr` has no `pushAt`); (f) the per-entry counter of `Buffer.ofFnBlocks.loop`, under `gatherAt`, round-trips through `USize.toNat`/`USize.ofNat` (it is not a stored-entry read); (g) `csr_get_random_i32` is at 1.556 (budget 1.6) and `csr_elem_matvec` is held by a regression check (decisions of 2026-11-19 on s31), and the fusion of `getInner`, `getKernel` and `lowerBoundLoop` into one copy per storage was tried and fails in the IR (the three branches share one copy with the instance as an object).

#### 7. Outputs

- Step s1 (the record, no code): `lake build NumLeanAll Tests`: `Build completed successfully (4203 jobs).` The only changed file is
  `ai/notes/sparse_merge_plan.md` (`git status`).
- Probes of section 5, all compiled and run outside the repository (`/tmp/s1probe`): 12 `@[noinline]` probes with `@&` borrowed
  arguments at `Float64` (`csrGetFin`, `csrGetProd`, `cscGetFin`, `svGetFin`, `cooIndex`, `cooValue`, `csrValue`, `csrPointer`,
  `csrIndex`, `csrStart`, `csrStop`, `csrLoop`); the kernel probes `toDenseProbe`, `compressProbe`, `ofDenseProbe`, `addProbe` (copies of
  the probes of `Tests/IR/`), and scratch copies of the probes of the product, block, diagonal, submatrix, symmetry, gather and compressed IR tests.
  The IR of the probes has no `ctor_`, `pap`, `app` or closure; the library IR was read with `Lean.IR.findEnvDecl`.
- The two widths: the executable that builds the matrix with `CsrMatrix.ofBuffers32` and `ofBuffers64` prints `A32: storage 32/32`,
  `A64: storage 64/64` and the same twelve entries (`0 1.5 0 2.5 0 0 0 0 3.5 0 4.5 0`).
- The three raw-index probes (`A[i, j]` at `Idx64`, at `Int64`, `v[i]` at `Idx64`) are rejected by instance search (`synthInstanceFailed`, one error quoted in section 5).
- Step s2 (`IndexWord`, `setWord`, `pushWord`): `lake build NumLean.Storage.Internal.IndexArray.Storage` (no warning), `NumLean.Storage.IndexArrayLemmas`, `NumLean.Storage.IndexArray`, `Tests.IR.IndexArrayIR` and `Tests.Storage.IndexArrayRun` build; `.lake/build/bin/tests` ends `tests done!`, exit 0.
- Step s3 (raw accessors over `IndexWord`): `lake build NumLeanAll Tests sparseBenchmark tests`: `Build completed successfully (8382 jobs).`, no warning line; `.lake/build/bin/tests` ends `tests done!`, exit 0 (it runs `checkRaw`/`checkWrap` of `Tests/Storage/IndexArrayRun.lean` with the `addr32`/`addr64` no-copy checks and `Tests/Sparse/CompressedRawRun.lean`). `git grep` for `ofBuffer32`, `ofBuffer64`, `toBuffer32`, `toBuffer64\b`, `pointersBuffer32/64`, `indicesBuffer32/64`, `ofBuffers32/64` over `NumLean Tests Benchmarks` prints nothing but the test labels of the width (`ofBuffers (32-bit)`).
- Step s4 (`IndexInteger.toList`, `StoreHolds` ported): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line; `.lake/build/bin/tests` ends `tests done!`, exit 0; `git grep StoreHolds NumLean Tests Benchmarks` prints nothing.
- Step s5 (`rangeLoop_eq_foldl_dep`, `CountOffsetsSpec` on the folds): `lake build NumLeanAll Tests`: `Build completed successfully (4203 jobs).`, no warning line (this builds `Tests/IR/CompressedIR.lean` and `Tests/IR/SparseMatrixSubmatrixIR.lean`, unchanged). `CountOffsetsSpec.lean` 407 → 291 lines, `RcoNative.lean` 851 → 873, `Fin/Foldl.lean` 227 → 240. `git grep` for `uget_prefixLoop`, `size_prefixLoop`, `countLoop_of_`, `prefixLoop_of_`, `toNat_get_countLoop_aux` over `NumLean Tests Benchmarks` prints nothing.
- Step s6 (`PositionsSpec` on `toList`): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds `Tests/IR/CompressedIR.lean` and `Tests/Tensor/CompressedKernelsRun.lean`, unchanged); `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0. `PositionsSpec.lean` 379 → 239 lines, `Compressed/Kernels.lean` 164 → 171. `git grep` for `uget_positionsSegment`, `uget_positionsLoop`, `size_positionsSegment`, `size_positionsLoop`, `next_facts`, `positionsLoop_of`, `positionsSegment_of` over `NumLean Tests Benchmarks` prints nothing.
- Step s7 (`IndexArrayGather`): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds the unchanged `Tests/IR/CompressedIR.lean` and `Tests/Tensor/GatherRun.lean`); `lake exe tests` ends `tests done!`, exit 0. `git grep gatherLoop_inv` over `NumLean Tests Benchmarks` prints nothing.
- Step s8 (the walk): `lake build NumLeanAll Tests`: `Build completed successfully (4203 jobs).`, no warning line (it builds `Tests/Tensor/CompressedSegmentLoop.lean` with the two new unfolding equations). `SegmentLoop.lean` 218 → 462 lines (the walk, its start and the three theorems; the seven kernels and their specs are ported in later steps). No kernel changed.
- Step s9 (`scatterProductKernel` on the walk): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds `Tests/IR/SparseMatrixProductIR.lean` with the probes of the new names and the same assertions, and `Tests/Sparse/SparseMatrixProductKernelsRun.lean`); `lake exe tests` ends `tests done!`, exit 0. `git grep scatterProductLoop scatterSegmentLoop` over `NumLean Tests Benchmarks` finds only the docstring of `SegmentLoop.lean` that lists the loops the walk replaces. No benchmark was run.
- Step s10 (scalar row kernel, kept as the exception): two gated `spmv` runs appended to `perf/kernels/spmv.jsonl` (2026-11-19T04:46:22Z the walk, 2026-11-19T04:53:15Z the dedicated loops, both `gated: true`, 8/8 rounds, `dirty: true` on `ccae16e`), numbers in section 4; `Tests.IR.SparseMatrixProductIR` built and passed on the walk port before the revert; after the revert `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line; `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0.
- Step s11 (the kernels with a dense matrix on the walk): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds `Tests/IR/SparseMatrixProductIR.lean` with the matrix probes on the walk copies, `Tests/Tensor/CompressedSegmentLoop.lean` without the four deleted loops, and `Tests/Sparse/SparseMatrixProductKernelsRun.lean`); `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0. `git grep` for the four loops, `get_rowAxpyLoop`, `get_scatterAxpyLoop` and the two fit lemmas over `NumLean Tests Benchmarks` prints nothing.
- Step s12 (the block kernels on the walk): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds `Tests/IR/BlockMatrixProductIR.lean` on the walk copies, `Tests/Tensor/CompressedSegmentLoop.lean` with the block examples replaced by the two applied examples of the walk, and the unchanged `Tests/Sparse/BlockMatrixProductKernelsRun.lean`); `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0. `Kernels.lean` 213 → 162 lines, `ScatterKernels.lean` 188 → 134, `KernelsSpec.lean` 264 → 175, `ScatterKernelsSpec.lean` 229 → 139. `git grep` for the four loops, the two segment-loop lemmas and the two fit lemmas over `NumLean Tests Benchmarks` prints nothing. One ungated `bsrmv` line appended (section 4).
- Step s13 (`mirrorFoldKernel` on the walk, cleanup): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds `Tests/IR/SparseMatrixSymmetryIR.lean` with the probes of the new names and the same assertions, and the symmetry run tests); `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0 (parts 5 and 6 `(none)`). `git grep` finds a definition of `segmentProductLoop` only (the exception); none of `mirrorFoldLoop`, `mirrorSegmentLoop`, `blockProductLoop`, `blockScatterLoop`, `rowMatrixLoop`, `scatterMatrixLoop`, `scatterProductLoop`. No benchmark was run.
- Step s14 (`pushBlock` moved): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds the unchanged `Tests/IR/SparseVectorIR.lean` with `addProbe`, and `Tests/Sparse/SparseVectorRun`); `lake exe tests` ends `tests done!`, exit 0. `git grep pushBlock` finds the definition and the law only under `Interface/ArrayTypeScatter*.lean`, and the uses in `Merge.lean` and `MergeSpec.lean`. No benchmark was run.
- Step s15 (the COO scatter-add on `blocksLoop`): `lake build NumLeanAll Tests tests`: `Build completed successfully (8379 jobs).`, no warning line (it builds `Tests/IR/CooTensorIR.lean`, `Tests/IR/SparseVectorIR.lean` and the COO run tests with the assertions as in section 1); `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0. `git grep scatterAddLoop` finds only the history of the notes. No benchmark was run (`spmv`, `bsrmv` and `select` do not run the COO scatter-add).
- Step s16 (`compactLoop` on `USize`, `OfDenseSpec` on the folds): `lake build NumLeanAll Tests tests`: `Build completed successfully (8377 jobs).`, no warning line; `lake exe tests` ends `tests done!`, exit 0 (it runs `checkKernel` of `Tests/Sparse/SparseVectorRun.lean` at 32 and 64 bits); `scripts/lint-layout.sh` exits 0; `git grep` for `compactLoop_inv`, `length_filter_range_le`, `compactsTo_of_inv` over `NumLean Tests` prints nothing. No benchmark runs the compaction.
- Step s17 (`RunsSpec` on `toList` and the range theorem): `lake build NumLeanAll Tests tests`: `Build completed successfully (8377 jobs).`, no warning line (it builds the unchanged `Tests/IR/CooTensorIR.lean` and `Tests/Sparse/CooTensorCompressRun.lean`); `lake exe tests` ends `tests done!`, exit 0; `scripts/lint-layout.sh` exits 0. `RunsSpec.lean` 446 → 461 lines, `CompressKernel.lean` 201 → 181.
- Step s18 (the list model moved to `Add.lean`, `map_fst_mergeList`): `lake build NumLean.Sparse.Internal.SparseVector.Add NumLean.Sparse.Internal.SparseVector.MergeSpec` and dependents (see the step summary), no warning line.
- Step s19 (one model for `add`): `lake build NumLeanAll Tests tests`: `Build completed successfully (8375 jobs).`, no warning line. This builds `Tests/IR/SparseVectorIR.lean`, whose assertions are unchanged and which names `addFormula`, and `Tests/Sparse/SparseVectorAddRun.lean`, whose model is now the library's `SparseVector.Internal.mergeList` and whose `kernelRuns` check is unchanged. `lake exe tests` ends with `tests done!`, exit 0. `scripts/lint-layout.sh` exits 0. `AGENTS.md` was regenerated: `Sparse/Internal/` has 63 files and `Sparse/Internal/SparseVector/` 11. `git grep` finds none of `MergesTo`, `mergeValues`, `sorted_bounded_of_mergesTo` or `Union.lean` in `NumLean`, `Tests` or `Benchmarks`. Line counts: `Add.lean` 369 → 386, `MergeSpec.lean` 528 → 367, `MergeDispatch.lean` 138 → 251, `SparseVectorPattern.lean` 102 → 157, and `Union.lean` (109) is deleted. Net: 1246 → 1161 lines.
- Step s20 (merge spec through `toList`, `mergeLoop` reads at `USize` offsets): `lake build NumLeanAll Tests tests`, `lake exe tests` and `scripts/lint-layout.sh`: see the answer of the step; `Tests/IR/SparseVectorIR.lean` builds with the assertions unchanged (the `Nat.mul` exemption of `addProbe` stays, for the pushes, six `Nat.mul` in a `mergeLoop` copy without it). `Tests/Sparse/SparseVectorAddRun.lean` is unchanged and passes in the tests binary.
- Step s21 (item 2 closed as not unified): no code changed; only this note (the text of item 2, the exit criterion, Phase 6 item 2, record section 4). `git status` lists only `ai/notes/sparse_merge_plan.md`; `scripts/lint-layout.sh` exits 0; `AGENTS.md` needs no regeneration (no module added or removed).
- Step s28 (machine-word reads of stored entries): `lake build NumLeanAll Tests`: `Build completed successfully (4202 jobs).`, no
  warning line; `scripts/lint-layout.sh` exits 0 and `--agents` matches `AGENTS.md`. It builds the
  new `Tests/IR/SparseAccessIR.lean` (imported by `Tests.lean`): six `Nat`-valued probes (a), eight `USize`-valued probes
  (b), two value probes (c) and thirteen kernel probes (d), all passing. A temporary assertion that `idxArrayEntry`
  lacks `UInt64.toNat` failed as it should (the error "IR of … mentions UInt64.toNat") and was removed.
- Step s29 (`A[i, j]`, `v[i]` on machine words): `lake build NumLeanAll Tests tests`: `Build completed successfully (8381 jobs).`, no
  warning line; `lake exe tests` ends `tests done!`, exit 0 (it runs `checkWideInner` and the unchanged `A[i, j]`/`v[i]` checks of the
  run tests at the nine pairs of widths); `scripts/lint-layout.sh` and `python3 -I scripts/check_trusted.py` exit 0. The C of `csrGetFin`
  (`.lake/build/ir/Tests/IR/SparseAccessIR.c`): `lean_nat_dec_le(n, c)` with `c` the closed constant read by `lean_obj_once`, then
  `lean_usize_of_nat` of the two indices and the `switch` on the storage of the pointers; `lean_nat_dec_le` is `lean_nat_le`, inline,
  one comparison when both operands are scalars, so no `lean_nat_big_*` call is reached for a dimension below `2 ^ 63`. New files
  `Tensor/Internal/Compressed/Get.lean` and `Sparse/Internal/SparseVector/Get.lean` (`NumLean/Tensor.lean`, `NumLean/Sparse.lean`
  regenerated by `scripts/fix-imports.sh`, `AGENTS.md` by `lint-layout.sh --agents`); `Tests/IR/SparseAccessIR.lean` gains (e),
  `Tests/Sparse/CsrMatrixRun.lean` gains `checkWideInner`.
- Repair `c43f03a` (the build after the port, `Tests/IR/SparseAccessIR.lean` failing with "expected one dimension test, found 3"): the three
  `fitsUSize` comparisons of the port became `fitsWord` on the stores (`IndexArray.Internal.fits`, new `Storage/Internal/IndexArray/Fits.lean`,
  `NumLean/Storage.lean` imports it) and the one `fitsUSize` of the inner dimension, so one read has one dimension test again and the assertion of
  `SparseAccessIR` is unchanged; the comparison that remains and why are in section 4, step s29. `lake build NumLeanAll Tests` green with no new
  warning; the plan references of step s10 were removed from `SparseMatrixProduct/Kernels.lean` and `KernelsSpec.lean`.
- Step s30 (the element-access benchmark): `Benchmarks/SparseIndexBench.lean` (`lean_exe sparseIndexBench` in `lakefile.lean`, with
  `supportInterpreter := true` and `moreLinkLibs := #[libNumLeanNative]`), the C baseline `Benchmarks/CBaseline/sparse/access.c` and
  `access.budget` (1.5 for each of the eight kernels), and the case `access` of `scripts/bench_sparse.sh` (it builds and runs
  `sparseIndexBench` instead of `sparseBenchmark`). Kernels, each `_i32` and `_i64` (the widths forced by `ofBuffers`/`IndexArray.ofBuffer`):
  `csr_get_random` (`10^6` random `A[i, j]` on the 5-point Laplacian of a `1000 × 1000` grid, a bisection in the row; the columns of
  a query are `i + d`, `d` one of five stored and three not stored offsets), `spvec_get_random` (`10^6` random `v[i]` on a vector of
  length `10^7` with about `10^6` entries), `csr_elem_matvec` (a `for_all` loop over `i, j` summing `A[i, j] * x[j]` on the Laplacian
  of a `64 × 64` grid) and `csr_matvec` (`CsrMatrix.matVecMul` on the same matrix, 500 products per run). `ns_per_op` is the time per read for
  the random reads and per row (`m = 4096` reads for the element loop) for the last two, so the ratio of these is the cost of the
  element loop. The generators are the xorshift64 of `SparseBenchmark.lean`, copied (an executable builds only its root module).
  The format was checked with `--quick` only (`--lines --quick`: one line per kernel, eight lines; the guards of the Lean and the C side
  are equal kernel by kernel, and the two widths agree; the row sums of the element loop equal the product bit for bit), and
  `scripts/bench_sparse.sh --help` lists `access`. No timing claim: the gated run of `access` is still to be made on an idle machine.
- Step s31 (gated runs and the step on `csr_get_random`): `lake build NumLeanAll Tests`: `Build completed successfully (8458 jobs).`; the
  `spmv`, `bsrmv`, `select` and `access` lines (two for `access`) are appended to `perf/kernels/*.jsonl`, all `gated: true` with 8 of 8 rounds gated
  (section 4, step s31); `scripts/lint-layout.sh` exits 0. `Tests/IR/SparseAccessIR.lean` is unchanged and passes.
- Step s32 (the record and the exit checks), run on the tree of this step:
  - `lake build NumLeanAll Tests`: `Build completed successfully (8458 jobs).`; the replayed log has 112 `info:` lines and no `warning:` line (the baseline's `info` lines of `Tests/Algebra/VectorSpaceDiamonds.lean` and the like). This builds the twenty IR tests of `Tests/IR/` (all imported by `Tests.lean`), with their assertions as in the steps; none was changed in this step.
  - `lake test`: ends `tests done!`, exit 0.
  - `scripts/lint-layout.sh`: exit 0, no out-of-date line (parts 5 and 6 `(none)`); `diff <(scripts/lint-layout.sh --agents) AGENTS.md` is empty (no module added or removed in this step).
  - `python3 -I scripts/check_trusted.py`: exit 0, the sites are those of the allow-list; no trusted site was added in this phase.
  - `git grep -n -i -E "ai/notes|decision [0-9]|phase [0-9]|gap entry|NumLeanSparse|sparse package|rule [0-9]|section [0-9]" -- NumLean Tests Benchmarks scripts` prints nothing.
  - `git grep -n -w <name>` over `NumLean Tests Benchmarks scripts perf lakefile.lean` for each of the 121 deleted or renamed names of sections 1 and 2 (the `set32`/`set64`/`push32`/`push64` pairs, the `StoreHolds` family, the `loop_of_lt` families and `uget_*` families, the loops of item 1, `scatterAddLoop`, `compactLoop_inv`, the `mergeValues`/`Union`/`MergesTo` family, the 32/64 raw accessors, `get_pushBlock_loop`, `toNat_pickSegment`): no match. `SparseVector.Internal.pushBlock` is not used under its old name either; `get_wrap_push_lt`/`get_wrap_push_size` are deleted (section 1).
  - `NumLean/README.md` (sparse section): the index-array bullet names `IndexWord`, the raw accessors written once and `IndexInteger.toList`, and a new bullet names the segment walk and its exception. The names of the old 32/64 accessors were not in it.
  - Benchmarks: the gated runs of step s31 (section 4).
- The after-values of the IR (and the benchmarks) of this section are the exit criterion of the phase: the element-access IR tests and
  the benchmark of item 8 are what the later steps add; this section is what they are compared with.

## Phase 6: A public tier that defines and states [done]

Workflow-step-build: changed

Layout (decision 11): the sparse API files are tier-1 files in the sense of `ai/skills/code-structure/SKILL.md`: structures, definitions,
notation and the data instances. The theorems go to `XLemmas.lean` next to each file, in the namespace `<Type>.Lemmas` with nested types
below it (`SparseVector.Lemmas`, `CsrMatrix.Lemmas`, `CscMatrix.Lemmas`, `CooTensor.Lemmas`, `IndexArray.Lemmas`,
`CompressedPattern.Lemmas`, …), also for what this plan added under `Storage/` and `Tensor/`. Only proof obligations, `@[csimp]` and
side-condition lemmas stay in tier 1, as `theorem Lemmas.foo` in a block headed `/-! ### Proof obligations … -/`. Where an item below says
"in tier 1" about a theorem, read "in the lemma file".

1. **No pass-through tier.** `CsrMatrix.Internal.op`/`CscMatrix.Internal.op` wrappers with restated theorems are
   deleted; a public operation calls the layout operation. Each theorem exists once per format, not once per tier.
2. **Tier 1 holds the definition a reader checks.** A tier-1 operation is not `:= Internal.op …`: its body is the
   logical definition (the formula), and the kernel is attached under `Internal/` the way the rest of NumLean does
   it without `implemented_by` (decision 4): the dispatch of Phase 5 (the existing per-operation ladder, item 2 of
   Phase 5 being closed as not unified) is the run-time body, proved equal. If that
   costs the kernel its code generation, tier 1 keeps the dispatch call and the *statement* right below it gives the
   formula; either way no tier-1 statement mentions an `Internal.` name (`keptPositions`, `keptIndices`,
   `mergeValues`, `transposeCoo` get public names or the statements are restated without them).
3. **Textbook statements first.** The headline law of a product is the sum: `(A.matVecMul x)[i] = ∑ j, A[i, j] * x[j]`
   over real-like scalars, the first lemma of the operation's lemma file, named in the docstring of the definition and of the module (it is not
a theorem in the API file), and the `foldSegment` form that fixes the evaluation is the
   lemma for floats, stated second and said to be that. The same for `matMul`, `vecMatMul`, `diagonal`,
   `isSymmetric`, `symmetryDefect` (a `let`-named constant and a norm, not a fold of `ROps.max`). Write `A[i, j]`,
   not `A[(i, j)]`; keep `toFin`/`fromFin` out of statements where an index-typed form exists.
4. **Public API out of tier 3.** `CompressedLayout.compressByInner`, `.segment`, `.ofLinear`,
   `CompressedPattern.toLinear`, the `Zero`/`SMul`/`Neg` instances and `addSamePattern`, and the raw-buffer
   accessors of `CsrMatrix`/`CscMatrix` (the foreign-code interface) are declared in tier-1 files, their proofs
   stay internal. `Compressed` lives in one topic: what only sparse code uses moves under `Sparse/`, what is
   generic stays in `Tensor/` and does not depend on `SparseVector.Pattern`.
5. **Loop bodies out of tier 1.** `Interface/ArrayTypeScatter.lean` keeps `scatterBlocks`/`scatterAddBlocks` with
   their statements; `writeBlockLoop`, `addBlockLoop`, `blocksLoop` go to `Internal/`. Is `Interface/` the right
   topic for plain definitions over `ArrayType.uset` that no class provides? If not, move them (record the choice).
   `Tensor/RadixSort.lean`: no `USize` hypothesis and no `IndexInteger.Store` in the tier-1 statement.
6. **Proof arguments.** `IndexArray.ofFn bound f h`, `map bound f x h`, `gatherAt idx h`, `submatrix` over
   `SparseVector.Pattern`: where the argument is a decidable bound, offer the checked form (`?`-suffixed or with
   `by` auto-param, as the neighbouring NumLean API does) and keep the proof-taking form as the primitive.
7. **Size and prose.** `IndexInteger.lean`, `SparseVector.lean`, `CsrMatrix.lean` under the lint's size limit.
   Data instances (`Zero`, `SMul`, `Neg`, `GetElem`, …) are declared in the public file, as a one-line call into `Internal/` when the
   construction is long; instances of `Prop`-valued classes may be in the lemma file. Module docstrings say what the file offers in a screen at most; the
   paragraphs narrating the implementation ("one comparison of `n` with `USize.size`, one match on the storage, …")
   are written once, internally.
8. The Mathlib bridge (`SparseMatrixMathlib*.lean`) moves to `Sparse/Bridge/` like `Algebra/Bridge/`.

**Exit criterion:** build, `lake test`, IR tests, lint; `grep -n "Internal\." NumLean/Sparse/*.lean` finds no
definition body that is a bare `Internal` call and no statement naming an `Internal` declaration (exceptions
listed with the IR evidence of item 2); every product has its sum statement as the first lemma of its lemma file; benchmarks rerun if a
kernel's call path changed.

### Phase 6 record

Every later step of the phase appends its renames, moves and deletions to sections 1 to 3 (Rule 9) and its build output to section 6.
Section 4 was written at the start of the phase and holds the details that the phase text leaves open; a step that settles another
detail appends it there.

#### 1. Deleted declarations and their replacements

(Appended by the steps.)

s5: `Tensor.radixSortAt?` (a one-line call of `Tensor.Internal.radixSortAt?`, with the `IndexInteger.Store` argument and the `USize`-free but store-level law) is deleted from `Tensor/RadixSort.lean`; callers use `Tensor.Internal.radixSortAt?`. `Tensor.radixSortAt?_spec` is deleted; callers use `Tensor.Internal.radixSortAt?_spec` (the same statement, already in `Tensor/Internal/RadixSortSpec.lean`).

s8: `SparseVector.ofDense_eq` (it named `Internal.keptPositions`, `keptIndices`, `sorted_keptIndices`, `bounded_keptIndices`) is deleted: `ofDense`'s body is now its formula on `Pattern.filter`, so `unfold ofDense` gives it. `toDense_ofDense` and `nnz_ofDense` are proved from the body (`Lemmas.Pattern.val_getElem_filter`, `nnz_filter`).

s9: `SparseVector.add_eq` (it named `Internal.addValues`) is deleted: `add`'s body is now its formula, `unfold add` gives it; `pattern_add` is proved by `unfold add` and `toDense_add` from the new `getElem_add_of_mem`. The tier-1 `SparseVector.Internal.get_eq_entry` of s8 is no longer in `SparseVector.lean` (see section 2).

s11: `CscMatrix.Internal.transposeCoo` is deleted, with `CscMatrix.Internal.swap_lt`, `nnz_transposeCoo`, `getElem_indices_transposeCoo` and `getElem_toDense_transposeCoo` (`Sparse/Internal/CscMatrix/Coo.lean`). Replacements: `CooTensor.transpose`, `CooTensor.Lemmas.transpose_lt`, `CooTensor.nnz_transpose`, `CooTensor.getElem_indices_transpose`, `CooTensor.getElem_toDense_transpose`. `CscMatrix.toCoo_eq_transposeCoo` is renamed `CscMatrix.toCoo_eq_transpose : A.toCoo = A.transpose.toCoo.transpose`.

s18 (item 1): the pass-through wrappers of the products are deleted: `CsrMatrix.Internal.matVecMul`, `getElem_matVecMul` (`Internal/SparseMatrixProduct/RowDispatch.lean`), `CscMatrix.Internal.vecMatMul`, `getElem_vecMatMul` (same file), `CscMatrix.Internal.matVecMul`, `getElem_matVecMul`, `CsrMatrix.Internal.vecMatMul`, `getElem_vecMatMul` (`ScatterDispatch.lean`), `CsrMatrix.Internal.matMul`, `getElem_matMul`, `CscMatrix.Internal.matMul`, `getElem_matMul` (`MatrixDispatch.lean`). Their bodies are the new `CsrMatrix.matVecMulImpl`, `vecMatMulImpl`, `matMulImpl` and `CscMatrix.matVecMulImpl`, `vecMatMulImpl`, `matMulImpl`; their entry laws are the tier-1 `Lemmas.getElem_…`, now `Tensor.Lemmas.getElem_ofFn`, and their proofs moved into the csimp lemmas.

s20 (item 1): `CsrMatrix.Internal.blockMatVecMul`, `CsrMatrix.Internal.getElem_blockMatVecMul` (`Internal/BlockMatrixProduct/RowDispatch.lean`), `CsrMatrix.Internal.blockVecMatMul`, `CsrMatrix.Internal.getElem_blockVecMatMul` (`ScatterDispatch.lean`) are deleted. Their bodies are `CsrMatrix.blockMatVecMulImpl`/`blockVecMatMulImpl`, their laws are `CsrMatrix.Lemmas.getElem_blockMatVecMul`/`getElem_blockVecMatMul` (now `Tensor.Lemmas.getElem_ofFn`), their proofs are in the csimp lemmas.
fix-1-1 (duplicate): `CsrMatrix.Internal.expandedCoo` (`Internal/BlockMatrixProduct/Expand.lean`) is deleted; it was the term of the public `CsrMatrix.scalarEntries`. Its laws and the specification in `ExpandSpec.lean` are restated about `scalarEntries` (renames in section 2); `BlockMatrixProduct.lean` no longer imports `Expand`/`ExpandSpec`, `BlockMatrixProductLemmas.lean` imports `ExpandSpec`.

#### 2. Moved and renamed declarations

Old full name → new full name, file. (Appended by the steps.)

s2 (`IndexInteger`), all in namespace `NumLean.IndexInteger`, from `Storage/IndexInteger.lean` to `Storage/IndexIntegerLemmas.lean`, names unchanged: `toNat_toUSize`, `toNat_ofNat_uint64`, `toNat_ofNat_nat`, `toNat_ofNatUSize_uint64`, `toNat_ofNatUSize_nat`, `toNat_ofNatUSize_uint32`, `toNat_ofNatUSize_uint64_of_le`, `toNat_usize_le`, `size_map`. The proofs of `allAdjacent.loop_eq_true_iff` and `allAdjacent_eq_true_iff`, and of the helpers `toNat_toUSize_lt_size` and `uget_congr`, are now `IndexInteger.Internal.allAdjacent_loop_eq_true_iff`, `…allAdjacent_eq_true_iff`, `…toNat_toUSize_lt_size`, `…uget_congr` in `Storage/Internal/IndexArray/Adjacent.lean`; the public statements stay in `IndexIntegerLemmas.lean` with `:= Internal.…`. The narration of the module docstring moved to the docstring of `Storage/Internal/IndexArray/Kernels.lean`.

s3 (`IndexArray`), every theorem about `IndexArray` is now in `NumLean.IndexArray.Lemmas` (nested types below it). Statements are unchanged. Old name → new name; `IndexArray.X` stands for `NumLean.IndexArray.X`:

- `Storage/IndexArray.lean`, now the proof obligations: `IndexArray.ext` → `IndexArray.Lemmas.ext`; `IndexArray.isBounded_eq_true_iff`, `isSorted_eq_true_iff`, `isOffsetsValid_eq_true_iff` → `IndexArray.Lemmas.…` (same file).
- `Storage/IndexArray.lean` → `Storage/IndexArrayLemmas.lean`: `IndexArray.foldl_eq_finFoldl`, `getElem_map`, `findSorted_eq_some_spec`, `findSorted_eq_some_iff`, `findSorted_eq_none_iff` → `IndexArray.Lemmas.…`. They are proved with `with_unfolding_all`, since `foldl`, `map` and `findSorted` are irreducible after the definitions.
- `Storage/IndexArray.lean` → `Storage/Internal/IndexArray/Raw.lean`: `IndexArray.Internal.uentry_eq_getElem` (name unchanged; `Tensor/Compressed.lean` imports `Raw` for it).
- `Storage/IndexArrayLemmas.lean`, namespace `IndexArray` → `IndexArray.Lemmas`: `findSorted_getElem`, `findSorted_eq_none_of_forall_ne`, `getElem_ofFn`, `getElem_set_self`, `getElem_set_of_ne`, `getElem_set`, `getElem_ofArray`, `length_toList`, `getElem_toList`, `toList_ofFn`, `toList_set`, `getElem_push`, `getElem_push_castSucc`, `getElem_push_last`, `getElem_append`, `getElem_append_castAdd`, `getElem_append_natAdd`, `getElem_extract`, `toList_extract`, `toList_push`, `toList_append`, `toList_injective`, `mem_toList`, `foldl_ofFn`, `foldl_eq_foldl_toList`, `toList_map`, `bounded_ofFn`, `sorted_iff_adjacent`; `IndexArray.Bounded.mono`, `Bounded.set`, `Bounded.push`, `Bounded.append`, `Bounded.extract`, `Sorted.mono`, `Sorted.lt`, `Sorted.injective`, `Sorted.extract`, `OffsetsValid.zero`, `OffsetsValid.le_nValues`, `OffsetsValid.le_of_le` → `IndexArray.Lemmas.Bounded.…`, `IndexArray.Lemmas.Sorted.…`, `IndexArray.Lemmas.OffsetsValid.…`. A dot call `h.extract …` is now `IndexArray.Lemmas.Sorted.extract h …`, and likewise for the others.
- `Storage/Internal/IndexArray/Raw.lean`: `IndexArray.toNat_uint32`, `toNat_uint64`, `getElem_ofBuffer`, `size_toBuffer`, `get_toBuffer`, `size_toBuffer64Wrapping`, `toNat_get_toBuffer64Wrapping`, `ofBuffer_toBuffer64Wrapping`, `ofBuffer_toBuffer`, `toBuffer_ofBuffer`, `getNat!_eq_getElem` → `IndexArray.Lemmas.…`.
- `Tensor/IndirectLemmas.lean`: `IndexArray.getElem_gather`, `IndexArray.Bounded.gather`, `IndexArray.offsetsValid_ofBuffer_iff` → `IndexArray.Lemmas.getElem_gather`, `IndexArray.Lemmas.Bounded.gather`, `IndexArray.Lemmas.offsetsValid_ofBuffer_iff`.
- `Storage/Internal/IndexArray/Storage.lean`: `IndexArray.lt_foldl_succMax`, `IndexArray.getElem_lt_succMax` (about `Array Nat`, side condition of `ofArray`) → `IndexArray.Internal.lt_foldl_succMax`, `IndexArray.Internal.getElem_lt_succMax`.
- Docstrings: the narration of the module docstring of `IndexArray.lean` (the quotient, no normal form, how `set`/`push`/`append` re-pack, reading an entry) moved to `Storage/Internal/IndexArray/Storage.lean`; "who sees the storage" and the template to `Storage/Internal/IndexArray/Dispatch.lean`.


s5 (scatter and radix sort). Old full name → new full name, file:

- `Interface/ArrayTypeScatter.lean` → `Storage/Scatter.lean` (`ArrayType.ScatterFit`, `scatterBlocks`, `scatterAddBlocks`, names unchanged); `Interface/ArrayTypeScatterLemmas.lean` → `Storage/ScatterLemmas.lean` (`ArrayType.size_scatterBlocks`, `size_scatterAddBlocks`, `get_scatterBlocks`, `get_scatterAddBlocks`, `get_scatterBlocks_of_injective`, `get_scatterBlocks_of_forall_ne`, names unchanged). Choice (record 4(e)): `Interface/` holds the classes that an implementation provides, and the scatters are plain functions over `ArrayType.uset` and an `IndexInteger` store, so they live in `Storage/`.
- To the new `Storage/Internal/Scatter.lean`, names unchanged in `ArrayType.Internal`: `writeBlockLoop`, `writeBlock`, `addBlockLoop`, `addBlock`, `blocksLoop`, `pushBlock.loop`, `pushBlock`, `get_writeBlock`, `get_addBlock`, `get_blocksLoop`, `get_pushBlock`, `get_pushBlock_flat_lt`, `get_pushBlock_flat_size`. Renamed into `ArrayType.Internal`: `ArrayType.get_blockLoop` → `ArrayType.Internal.get_blockLoop`, `ArrayType.mem_block_iff` → `ArrayType.Internal.mem_block_iff`, `ArrayType.get_pushBlock` → `ArrayType.Internal.get_pushBlock`, `ArrayType.get_pushBlock_flat_lt` → `ArrayType.Internal.get_pushBlock_flat_lt`, `ArrayType.get_pushBlock_flat_size` → `ArrayType.Internal.get_pushBlock_flat_size`.
- `Tensor.radixSort?_spec` → `Tensor.Lemmas.radixSort?_spec`, new file `Tensor/RadixSortLemmas.lean`.
- Deleted: `Tensor.radixSortAt?`, `Tensor.radixSortAt?_spec` (see section 1).

s6 (`CompressedPattern`, `CompressedLayout`). Statements are unchanged. `CP.Lemmas` is `NumLean.CompressedPattern.Lemmas`, `CL.Lemmas` is `NumLean.CompressedLayout.Lemmas`. A dot call `p.f …` is now `CompressedPattern.Lemmas.f p …`, and `L.f …` is `CompressedLayout.Lemmas.f L …`.

- `Tensor/Compressed.lean` → `Tensor/CompressedLemmas.lean`, `CompressedPattern.X` → `CP.Lemmas.X`: `start_eq`, `stop_eq`, `start_le_stop`, `stop_le_nnz`, `start_le_nnz`, `stop_le_start`, `start_mono`, `stop_mono`, `find_eq_some_iff`, `find_eq_none_iff`, `start_add_segmentLength`. `CompressedLayout.get_of_find_eq_some`, `get_of_find_eq_none` → `CL.Lemmas.…`.
- Proof obligations that stay in `Tensor/Compressed.lean`, now in a block: `CompressedPattern.exists_lt_stop` → `CP.Lemmas.exists_lt_stop`, `CompressedPattern.start_add_segmentLength_le` → `CP.Lemmas.start_add_segmentLength_le` (proved directly from `IndexArray.Lemmas.OffsetsValid.le_of_le`/`le_nValues`).
- Already in the lemma file, now in `Lemmas`: `CompressedPattern.lt_stop_outer`, `start_outer_le`, `outer_eq_of_mem`, `outer_mono` → `CP.Lemmas.…`; `CompressedLayout.innerIndex_segmentPosition_injective`, `get_innerIndex_segmentPosition`, `get_eq_zero_of_not_mem`, `foldSegment_add_eq_sum`, `foldInner_add_eq_sum` → `CL.Lemmas.…`.
- From `Sparse/Internal/Compressed/Algebra.lean` to `Tensor/CompressedLemmas.lean`: `CompressedLayout.get_zero`, `get_smul`, `get_neg`, `get_addSamePattern` → `CL.Lemmas.…`. The instances `Zero`, `SMul K`, `Neg` and `addSamePattern` moved to `Tensor/Compressed.lean`, unchanged.
- New: `CompressedLayout.Lemmas.get_eq_entry : L.get o n = Tensor.Internal.entry L.values (L.pattern.find o n.1)`. `get` is now a `match` on `find`, and `Tensor.Internal.entry` is the same match with another matcher, so they are not defeq by `rfl`; the proofs that unfolded `get` to `entry` (`get_smul`, `get_neg`, `get_addSamePattern`, `Internal.segmentEntry_eq`, `getElem_segment`, `get_eq_getElem_toLinear`, `get_ofLinear`, the `get_eq_getImpl` cold branch of `CsrMatrix` and `CscMatrix`, `get_toFin_eq_getElem_toLinear`) rewrite with it.
- `CompressedPattern.Internal.ustart`, `ustop`, `toNat_add_one_lt`, `ustart_eq`, `ustop_eq`: from `Tensor/Compressed.lean` (as `CompressedPattern.Internal.…`, a pattern argument `p`) to `Tensor/Internal/Compressed/Get.lean`, same names.
- The theorems that `Sparse/Internal/` declared under `CompressedPattern`/`CompressedLayout` are renamed into `Lemmas` too (check 14): `CompressedPattern.{getElem_positions, bounded_positions, linear_lt, sorted_toLinear, bounded_toLinear, nnz_toLinear, getElem_toLinear, findSorted_toLinear, div_lt_of_linear, mod_lt_of_linear, bounded_outerOfLinear, monotone_outerOfLinear, mem_segment_ofLinear, valid_ofLinear, nnz_ofLinear, pointers_ofLinear, getElem_indices_ofLinear, outer_ofLinear, getElem_toLinear_ofLinear, indices_toLinear_ofLinear, toLinear_ofLinear}` (`Sparse/Internal/Compressed/Linear.lean`), `getElem_segmentIndices` (`…/Segment.lean`), `pointers_bounded`, `indices_bounded`, `size_pointersBuffer`, `size_indicesBuffer`, `get_pointersBuffer`, `get_indicesBuffer` (`…/Raw.lean`), `columnMajor_lt`, `eq_of_columnMajor_eq` (`Sparse/Internal/CscMatrix/ToDense.lean`), `getElem_columnMajor_eq_swap` (`…/Coo.lean`), `valid_of_entries` (`Sparse/Internal/SparseMatrixSubmatrix/Assembly.lean`) → `CP.Lemmas.…`; `CompressedLayout.{get_eq_getElem_toLinear, get_ofLinear}` (`Linear.lean`), `getElem_segmentValues`, `entry_segment`, `getElem_segment` (`Segment.lean`), `get_compressByInner` (`CompressByInner.lean`) → `CL.Lemmas.…`. `Linear.lean` has `open Lemmas` in its `CompressedPattern` namespace for the short names.

s7 (`SparseVector.Pattern`). `SV.Lemmas.Pattern` is `NumLean.SparseVector.Lemmas.Pattern`; statements are unchanged unless said.

- Tier 1 → `Sparse/SparseVectorPatternLemmas.lean`, `SparseVector.Pattern.X` → `SV.Lemmas.Pattern.X`: `val_getElem` (simp), `mem_union`, `ext_of_mem`. From `Sparse/SparseVectorLemmas.lean`: `Pattern.union_self`, `union_comm`, `mem_union_left`, `mem_union_right`, `getElem_lt_getElem_iff`, `getElem_injective`, `nnz_le` → `SV.Lemmas.Pattern.…`. From `Sparse/SparseMatrixMathlib.lean`: `SparseVector.Pattern.orderEmbedding_apply` → `SV.Lemmas.Pattern.orderEmbedding_apply` (simp). New: `SV.Lemmas.Pattern.{mem_filter, nnz_filter, val_getElem_filter, mk?_eq_some, mk?_eq_none}`. A dot call `p.nnz_le` is now `SparseVector.Lemmas.Pattern.nnz_le p`.
- New definitions in `Sparse/SparseVectorPattern.lean`: `SparseVector.Pattern.filter n keep`, `Pattern.mk? indices`, `Pattern.unionImpl`. `Pattern.union` is now the formula `filter n fun k => decide (k.1 ∈ p) || decide (k.1 ∈ q)`; its old body is `unionImpl` (built from the new `Internal.unionIndices`), and `@[csimp] SV.Lemmas.Pattern.union_eq_unionImpl : @union = @unionImpl` is the one theorem kept in tier 1 (its proof is inline: `ext` on the arrays, `Internal.mem_keptIndices`, `Internal.mem_unionKeys`). `keptPositions`/`keptIndices` stay in `Sparse/Internal/SparseVector/OfDense.lean` (for `ofDense`, `compress` and the submatrix formula, which still use them; `filter`'s body is the same term); the new `Internal.mem_keptIndices` is the membership law behind `mem_filter`.
- Deleted: `SparseVector.Pattern.getElem_indices_union` (it named `Internal.unionKeys`). The merge proofs use `SparseVector.Internal.union_eq`, `nnz_union` and `getElem_indices_union` in `Internal/SparseVector/MergeDispatch.lean` (the same statement as the deleted lemma, through `union_eq_unionImpl`).
- `SparseVector.Internal.decideMem`, `sortedLT_toList`, `eq_of_mem`: from `Sparse/SparseVectorPattern.lean` to the new `Sparse/Internal/SparseVector/Sorted.lean`, names unchanged. New in `Internal/SparseVector/Add.lean`: `unionIndices`, `getElem_unionIndices`, `sorted_unionIndices`, `bounded_unionIndices`.

s4 (additions, item 6; no renames): `IndexArray.ofFn?`, `IndexArray.map?` (`Storage/IndexArray.lean`), `Tensor.gatherAt?` (`Tensor/Indirect.lean`), with `IndexArray.Lemmas.ofFn?_eq_some`, `ofFn?_eq_none`, `map?_eq_some`, `map?_eq_none` (`Storage/IndexArrayLemmas.lean`) and `Tensor.Lemmas.gatherAt?_eq_some`, `gatherAt?_eq_none` (`Tensor/IndirectLemmas.lean`). Tests: `Tests/Storage/IndexArray.lean`, `Tests/Tensor/Gather.lean` (examples), `Tests/Storage/IndexArrayRun.lean` (`checkChecked`), `Tests/Tensor/GatherRun.lean` (`checkChecked`).

s8 (item 2 for `SparseVector.get`, `toDense`, `ofDense`, record 4(a)). No rename. Changed bodies and new declarations, all in `Sparse/SparseVector.lean`:

- `SparseVector.get x i` is `match x.indices.findSorted 0 x.nnz (toFin i).1 with | some k => x.values[k] | none => 0` (no `Tensor.Internal.entry`); `Internal.getCold` is the same match (the body of `get` written out, `@[noinline]`, borrowed). `getImpl` and `get_eq_getImpl` stay. The match is not defeq to `Tensor.Internal.entry` (two matchers, stuck on `findSorted`), so the new `SparseVector.Internal.get_eq_entry : x.get i = Tensor.Internal.entry x.values (x.indices.findSorted 0 x.nnz (toFin i).1)` (right after `getImpl`, used by `get_eq_getImpl` and by the proofs that state kernels with `entry`) bridges it, as `CompressedLayout.Lemmas.get_eq_entry` does since s6. Its statement names `Tensor.Internal.entry`, so it is an `Internal.` theorem; s10 moves it out of tier 1 with the other theorems. The proofs that unfolded `SparseVector.get` to `entry` rewrite with it: `toDense_smul`, `toDense_neg`, `toDense_addSamePattern`, `axpy_eq`, `toDense_add` (`SparseVector.lean`), `CooTensor.getElem_toSparseVector`, `CompressedLayout.Lemmas.getElem_segment`, `get_eq_getElem_toLinear`, `get_ofLinear`, `CompressedLayout.Internal.get_toFin_ofLinear`, `CsrMatrix.Internal.toDense_ofSparseVector`, `CompressedLayout.Internal.get_compressByInnerFormula`, `get_submatrixFormula`, and `CompressedLayout.Internal.get_toFin_eq_getElem_toLinear` (`Sparse/Internal/CsrMatrix/ToDense.lean`).
- `SparseVector.toDense x := Tensor.ofFn fun i => x[i]`; new `SparseVector.toDenseImpl` (`@[inline]`, `Internal.toDense x.pattern x.values`) and `@[csimp] SparseVector.Lemmas.toDense_eq_toDenseImpl : @toDense = @toDenseImpl` (from `Internal.getElem_toDense` and `get_eq_entry`). `getElem_toDense` is now `Tensor.Lemmas.getElem_ofFn`.
- `SparseVector.ofDense x := let p := Pattern.filter nI fun k => !(x[(fromFin k : I)] == 0); ⟨p, Tensor.ofFn fun j => x[(fromFin p[j] : I)]⟩` (no longer `@[inline]`); new `SparseVector.ofDenseImpl` (`@[inline]`, `⟨(Internal.ofDense x).1, (Internal.ofDense x).2⟩`) and `@[csimp] SparseVector.Lemmas.ofDense_eq_ofDenseImpl : @ofDense = @ofDenseImpl` (from `Internal.ofDense_eq`: the patterns agree by definition, the values by `val_getElem_filter`). The dispatches keep `Internal.toDenseFormula`/`ofDenseFormula` as cold branch.
- Tests: `Tests/IR/SparseVectorIR.lean`'s `toDenseProbe`/`ofDenseProbe` call the tier-1 `SparseVector.toDense`/`ofDense` (so the IR is that of the csimp route; `ofDenseProbe` returns a `SparseVector`), assertions unchanged. `Tests/Sparse/SparseVector.lean` has examples of the two formulas and the two csimp lemmas.

s9 (item 2 for `SparseVector.add` and `axpy`, record 4(a)). In `Sparse/SparseVector.lean` unless said:

- `SparseVector.add x y` is `let p := x.pattern.union y.pattern; ⟨p, Tensor.ofFn fun k => let i : I := fromFin p[k]; if p[k].1 ∈ x.pattern then (if p[k].1 ∈ y.pattern then x[i] + y[i] else x[i]) else y[i]⟩` (it now takes `[Zero X]`, for `x[i]`; so does the `Add` instance); new `SparseVector.addImpl` (`@[inline]`, the old body, a call of `Internal.add`; it takes `[Zero X]` unused, for the signature of `add`, and is declared outside `section Get` so that the section variable is not doubled) and `@[csimp] SparseVector.Lemmas.add_eq_addImpl : @add = @addImpl`, proved from `Internal.add_eq` and the new `SparseVector.Internal.getElem_addValues_eq_ite` (`Internal/SparseVector/MergeDispatch.lean`: entry `k` of `addValues` is the two-sided sum or the one-sided entry, for every `X`, from `mergedValue_of_mem_mergeList`; `entry_addValues` needs `w + 0 = w` and `0 + w = w` and is not enough for a bit-for-bit equality). New `SparseVector.getElem_add_of_mem` (the formula at a position of the union, stated with `x[i]`, `y[i]` and membership).
- `SparseVector.axpy a x y` is `⟨ArrayType.ofFn (nI * nX) fun q => match x.indices.findSorted 0 x.nnz (q.1 / nX) with | some k => a * ArrayType.get x.values.data (k.1 * nX + q.1 % nX) _ + ArrayType.get y.data q.1 _ | none => ArrayType.get y.data q.1 _, _⟩` (the `Internal.axpyFormula` term with public names, no longer `@[inline]`), with the side condition `SparseVector.Lemmas.blockComp_lt_size_data` in a proof-obligation block; new `SparseVector.axpyImpl` (`@[inline]`, `Internal.axpy a x.pattern x.values y`) and `@[csimp] SparseVector.Lemmas.axpy_eq_axpyImpl`, proved by `Internal.axpy_eq_formula` and a case split on the search. In `Internal/SparseVector/AxpySpec.lean` the law on the formula is now `Internal.axpyFormula_eq`, and `Internal.axpy_eq` is `axpy_eq_formula.trans axpyFormula_eq`.
- Moved so that no statement of `SparseVector.lean` names an `Internal.` declaration: `SparseVector.Internal.get_eq_entry` → new file `Sparse/Internal/SparseVector/GetEntry.lean` (same name); the csimp proofs of `get`, `toDense`, `add` that used it do the case split inline. `SparseVector.toDense_smul`, `toDense_neg`, `toDense_addSamePattern`, `axpy_eq` (their proofs use `get_eq_entry`) → `Sparse/SparseVectorLemmas.lean`, names and statements unchanged (s10 puts them in `SparseVector.Lemmas`). `axpy_eq` is proved from `Internal.axpyFormula_eq` through `axpy_eq_axpyImpl`.
- Tests: in `Tests/IR/SparseVectorIR.lean`, `axpyProbe` is `x.axpy a y` and `addProbe` is `x + y` (it returns a `SparseVector`), and in `Tests/IR/SparseAccessIR.lean` `svAxpyProbe` is `x.axpy a y`. The assertions are unchanged. `Tests/Sparse/SparseVector.lean` has examples of the two csimp lemmas, `pattern_add` and `getElem_add_of_mem`.

s11 (item 2 for `Sparse/CooTensor.lean`, record 4(a)). In `Sparse/CooTensor.lean` unless said:

- `CooTensor.toDense x := Tensor.ofFn fun i => Fin.foldl x.nnz (fun acc k => if x.indices[k] = (toFin i).1 then acc + x.values[k] else acc) 0` (no longer `@[inline]`); new `CooTensor.toDenseImpl` (`@[inline]`, `Internal.toDense x.indices x.bounded x.values`) and `@[csimp] CooTensor.Lemmas.toDense_eq_toDenseImpl`, proved from `Internal.getElem_toDense`. `getElem_toDense` is `Tensor.Lemmas.getElem_ofFn`.
- `CooTensor.toSparseVector x := let p := SparseVector.Pattern.filter nI fun k => decide (∃ j : Fin x.nnz, x.indices[j] = k.1); ⟨p, Tensor.ofFn fun j => (toDense x)[(fromFin p[j] : I)]⟩`, the logical definition; new `CooTensor.toSparseVectorImpl` (`@[inline]`, the old compress dispatch `Internal.compress`, as a `SparseVector`) and `@[csimp] CooTensor.Lemmas.toSparseVector_eq_toSparseVectorImpl`. Its proof is `Internal.compress_eq`: the pattern of `compressFormula` (`keptIndices nI (hasEntry nI x.indices)`) is that of `filter` by definition, and the values agree by `getElem_toDense` and `Lemmas.Pattern.val_getElem_filter`, so the laws of the kernel (`exists_indices_compress_iff`, sortedness, `getElem_compress`) are not needed. `toSparseVector` is irreducible after its theorems.
- `CooTensor.compress x := let v := toSparseVector x; ⟨v.nnz, v.indices, v.pattern.bounded, v.values⟩` (no longer `@[inline]`, no longer irreducible: `CsrMatrix.nnz_ofCoo` and `CscMatrix.nnz_ofCoo` are `rfl` through it). `sorted_compress` is `(toSparseVector x).pattern.sorted`, `getElem_values_compress` is `Tensor.Lemmas.getElem_ofFn`, `exists_indices_compress_iff` is `Lemmas.Pattern.mem_filter`, and `getElem_toSparseVector` keeps its proof. The order of the section is now `toSparseVector`, `toSparseVectorImpl`, the csimp lemma, `compress` and the theorems.
- New `CooTensor.transpose (x : CooTensor X (I × J)) : CooTensor X (J × I)`: `⟨x.nnz, x.indices.map (nJ * nI) (fun p => p / nJ + nI * (p % nJ)) _, _, x.values⟩`, with the side condition `CooTensor.Lemmas.transpose_lt` (proved by `NumLean.Internal.swapPosition_lt`) in a proof-obligation block. New in `Sparse/CooTensorLemmas.lean`: `CooTensor.nnz_transpose`, `getElem_indices_transpose`, `getElem_toDense_transpose : (toDense x.transpose)[(j, i)] = (toDense x)[(i, j)]` (exact for every `X`).
- `CscMatrix.ofCoo x := ⟨(CsrMatrix.ofCoo x.transpose).layout⟩`; `CscMatrix.toDense_ofCoo`, `CscMatrix.ofCoo_eq_transpose`, `CscMatrix.toCoo_eq_transpose`, `CscMatrix.toDense_toCoo` and `CscMatrix.nnz_ofCoo` (`CscMatrixLemmas.lean`) are stated and proved with `CooTensor.transpose`.
- Tests: in `Tests/IR/CooTensorIR.lean`, `toDenseProbe` is `CooTensor.toDense x` and `compressProbe` is `CooTensor.toSparseVector ⟨n, indices, hb, values⟩` (it returns a `SparseVector`); the assertions are unchanged. `Tests/Sparse/CooTensor.lean` has examples of the two csimp lemmas, the formula of `toSparseVector` and `getElem_toDense_transpose`.

s12 (`CooTensor`): `CooTensor.X` → `CooTensor.Lemmas.X` for every theorem of `Sparse/CooTensorLemmas.lean`: `mk?_eq_some`, `mk?_eq_none`, `nnz_empty`, `nnz_push`, `nnz_append`, `nnz_ofFn`, `getElem_indices_push_castSucc`, `getElem_indices_push_last`, `getElem_values_push_castSucc`, `getElem_values_push_last`, `getElem_indices_append_castAdd`, `getElem_indices_append_natAdd`, `getElem_values_append_castAdd`, `getElem_values_append_natAdd`, `getElem_indices_ofFn`, `getElem_values_ofFn`, `getElem_toDense`, `getElem_toDense_push`, `getElem_toDense_ofFn`, `getElem_toDense_of_forall_ne`, `toDense_empty`, `toDense_append`, `sorted_compress`, `getElem_values_compress`, `exists_indices_compress_iff`, `getElem_toSparseVector`, `toDense_toSparseVector`, `toDense_compress`, `nnz_transpose`, `getElem_indices_transpose`, `getElem_toDense_transpose`, `getElem_toDense_eq_sum`. The theorems from `getElem_toDense` to `toDense_compress` also moved from `Sparse/CooTensor.lean` to `Sparse/CooTensorLemmas.lean`. `CooTensor.getElem_toDense_eq_sum` was already there. The tier-1 file keeps `Lemmas.transpose_lt`, `Lemmas.toDense_eq_toDenseImpl` and `Lemmas.toSparseVector_eq_toSparseVectorImpl`.

s16 (names unchanged, file moves): from `Sparse/CscMatrixLemmas.lean` to `Sparse/CsrCscConversionLemmas.lean`: `CscMatrix.Lemmas.nnz_transpose`, `layout_toCsr`, `getElem_toCsr`, `ofDense_eq_toCsc`, and `CsrMatrix.Lemmas.nnz_transpose`, `pattern_transpose`, `layout_toCsc`, `getElem_toCsc`. `CscMatrix.Lemmas.nnz_le` is reproved from `A.layout.pattern.toLinear` (sorted, bounded, injective), as `CsrMatrix.Lemmas.nnz_le` is, so that it no longer uses `transpose`. The other conversion theorems were already in `CsrCscConversionLemmas.lean` (s15); `CsrCscConversion.lean` has no theorem.

s18 (items 1 and 2 for the six products, record 4(a)), in `Sparse/SparseMatrixProduct.lean`:

- `CsrMatrix.matVecMul A x := Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)]`; `CsrMatrix.vecMatMul` the same with `foldInner (toFin j)` and `x[(fromFin i : I)]`; `CsrMatrix.matMul A B := Tensor.ofFn fun il => A.layout.foldSegment (toFin il.1) 0 fun acc j v => acc + v * B[(fromFin j : J), il.2]`; `CscMatrix.matVecMul`/`matMul` with `foldInner`, `CscMatrix.vecMatMul` with `foldSegment`. None is `@[inline]` any more; all six stay irreducible after their entry law.
- New `@[inline]` run-time bodies, the bodies of the deleted wrappers: `CsrMatrix.matVecMulImpl` (`segmentProduct`), `vecMatMulImpl` (`scatterProduct`), `matMulImpl` (`rowMatrix`), `CscMatrix.matVecMulImpl` (`scatterProduct`), `vecMatMulImpl` (`segmentProduct`), `matMulImpl` (`scatterMatrix`), each over `Tensor.reindex`. New `@[csimp] CsrMatrix.Lemmas.matVecMul_eq_matVecMulImpl`, `vecMatMul_eq_vecMatMulImpl`, `matMul_eq_matMulImpl` and the same three in `CscMatrix.Lemmas`, in proof-obligation blocks, proved from `CompressedLayout.Internal.getElem_segmentProduct`, `getElem_scatterProduct`, `getElem_rowMatrix`, `getElem_scatterMatrix`.
- The `VMul` instances and the fold theorems `Lemmas.getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul` stay in place (now `Tensor.Lemmas.getElem_ofFn`; s19 moves them).
- `Internal/SparseMatrixProduct/RowDispatch.lean` imports `Tensor.Compressed` instead of `Sparse.CsrMatrix` and `Sparse.CscMatrix`: no file under `Internal/SparseMatrixProduct/` declares anything about `CsrMatrix` or `CscMatrix` now. No file is created or deleted.
- Tests: `Tests/IR/SparseMatrixProductIR.lean` keeps its probes and assertions and adds tier-1 probes for the four products that had none (`csrVecMatMulTier1Probe`, `cscVecMatMulTier1Probe`, `csrMatMulTier1Probe`, `cscMatMulTier1Probe`: no `app `, `pap `, `IndexInteger.mk` in the family, and `checkNestedDispatch` against the layout formula). `Tests/Sparse/SparseMatrixProduct.lean` has examples of the six csimp lemmas.

s20 (item 2 for `Sparse/BlockMatrixProduct.lean`, record 4(a)):

- `CsrMatrix.blockMatVecMul A x := Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v.matVecMul x[(fromFin j : J)]` and `CsrMatrix.blockVecMatMul x A := Tensor.ofFn fun j => A.layout.foldInner (toFin j) 0 fun acc i v => acc + (SmallTensor.transpose v).matVecMul x[(fromFin i : I)]` (no longer `@[inline]`; irreducible after their entry laws). New `@[inline]` `CsrMatrix.blockMatVecMulImpl` (`blockProduct` over `Tensor.reindex`) and `blockVecMatMulImpl` (`blockScatter`), whose docstrings keep the advice to call at a literal shape, and `@[csimp] CsrMatrix.Lemmas.blockMatVecMul_eq_blockMatVecMulImpl`, `blockVecMatMul_eq_blockVecMatMulImpl`, proved from `CompressedLayout.Internal.getElem_blockProduct`/`getElem_blockScatter`.
- New `CsrMatrix.scalarEntries A : CooTensor R ((I × Fin m) × (J × Fin n))`: the scalars of the blocks in block order, the position of entry `e` written with public arithmetic (`(b + n * (p % nJ)) + (nJ * n) * (a + m * (p / nJ))` for the linear position `p` of the block, from `CompressedPattern.toLinear`) and the values `Tensor.flat A.values`; its side condition `CsrMatrix.Lemmas.scalarEntries_lt` is in a proof-obligation block. `expandBlocks A := ofCoo A.scalarEntries`. `scalarEntries` was first the same term as `CsrMatrix.Internal.expandedCoo`, kept only because its specification (`ExpandSpec.lean`) sat below tier 1; that copy is deleted in fix-1-1 (see sections 1 and 2 below), so `scalarEntries` is the only definition.
- fix-1-1: renames, all now in `NumLean.CsrMatrix.Internal` (were `NumLean.Internal`) and about `A.scalarEntries`: `nnz_expandedCoo` → `nnz_scalarEntries`, `getElem_indices_expandedCoo` → `getElem_indices_scalarEntries`, `getElem_values_expandedCoo` → `getElem_values_scalarEntries` (`Expand.lean`); `exists_of_getElem_indices_expandedCoo` → `exists_of_getElem_indices_scalarEntries`, `getElem_toDense_expandedCoo_of_stored` → `getElem_toDense_scalarEntries_of_stored`, `getElem_toDense_expandedCoo_of_forall_ne` → `getElem_toDense_scalarEntries_of_forall_ne`, `getElem_toDense_expandedCoo` → `getElem_toDense_scalarEntries`, and `toFin_eq_blockPosition` moved to `CsrMatrix.Internal` (`ExpandSpec.lean`). The test label `expandedCoo nnz` in `Tests/Sparse/BlockMatrixProductRun.lean` is now `scalarEntries nnz`.
- The theorems stay in `BlockMatrixProduct.lean` in this step. The module docstring no longer cites "decisions 6 and 7".
- `Internal/BlockMatrixProduct/RowDispatch.lean` and `ScatterDispatch.lean` import `Tensor.Compressed` instead of `Sparse.CsrMatrix`; their docstrings and that of `Kernels.lean` name the `…Impl`s.
- Tests: `Tests/IR/BlockMatrixProductIR.lean` keeps its probes and assertions and adds `blockMatVecMulTier1Probe`, `blockVecMatMulTier1Probe` (`A *ᵥ x`, `x *ᵥ A` at `h(3, 3)`, `Fin 10`, `Fin 30`: `assertNoInstancesOutsideFallback` and `checkNestedDispatch … (coldInstances := true)` against the layout formulas). `Tests/Sparse/BlockMatrixProductRun.lean` uses `A.scalarEntries.nnz`; `Tests/Sparse/BlockMatrixProduct.lean` has examples of the two csimp lemmas and of `expandBlocks = ofCoo scalarEntries`.

s25 (item 3 for symmetry). `SparseMatrixSymmetry.lean` → `SparseMatrixSymmetryLemmas.lean`, for each format: `CsrMatrix.Lemmas.isSymmetric_eq_true_iff`, `isSymmetric_eq_foldStored` (names unchanged; `CscMatrix.Lemmas.…` the same). Renamed: `CsrMatrix.Lemmas.symmetryDefect_eq` → `CsrMatrix.Lemmas.symmetryDefect_eq_foldStored`, `CscMatrix.Lemmas.symmetryDefect_eq` → `CscMatrix.Lemmas.symmetryDefect_eq_foldStored` (statements unchanged). New: `CsrMatrix.Lemmas.symmetryDefect_eq_norm`, `CscMatrix.Lemmas.symmetryDefect_eq_norm` (`let D : I × I → ℝ := fun ij => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1]); toReal A.symmetryDefect = ‖D‖`, at `[ROps R] [ToReal R] [LawfulROps R]`; the parentheses around `A[ij.1, ij.2]` are needed because the comma-index notation does not parse as a function argument). The lemma file has, per format, `isSymmetric_eq_true_iff`, `symmetryDefect_eq_norm`, `isSymmetric_eq_foldStored`, `symmetryDefect_eq_foldStored`, `isSymmetric_iff_toDense`, `isSymmetric_transpose`. The `Decidable A.IsSymmetric` instances stay in tier 1 as `decidable_of_iff (A.isSymmetric = true) (Internal.foldStored_mirror_iff A)` (the proof inline, the decision still through `isSymmetric` and so through the kernel). New internal lemmas in `Internal/SparseMatrixSymmetry/Spec.lean`: `CompressedLayout.Internal.foldSegment_pred_iff`, `foldStored_pred_iff`, `forall_stored_mirror_iff`, `toReal_foldStored_max_le_iff`, `CsrMatrix.Internal.toReal_symmetryDefectFold`, `CscMatrix.Internal.toReal_symmetryDefectFold`. New general lemma `Fin.foldl_pred_iff` (`NumLean/Mathlib/Data/Fin/Foldl.lean`): a fold satisfies `P` iff its start does and every step passes `Q`, when each step keeps `P` iff `Q` (`foldl_eq_true_iff` is its `Bool` case; nothing in Mathlib states it).

s26 (item 8): the theorems were already in `CsrMatrix.Lemmas`/`CscMatrix.Lemmas`/`SparseVector.Lemmas.Pattern` (s15, s7); no theorem was renamed. Statements now write `A[i, j]`. The sum laws are not restated in the bridge (s19). `SparseVector.Pattern.orderEmbedding` and `CsrMatrix.matVecMulLinearMap`/`CscMatrix.matVecMulLinearMap` keep their names.

#### 3. Moved, renamed and deleted files

(Appended by the steps.)

s2: new `NumLean/Storage/Internal/IndexArray/Adjacent.lean` (the long proofs of the `allAdjacent` laws). `NumLean/Tensor/Internal/LookupMapRead.lean` imports `Storage.IndexIntegerLemmas` instead of `Storage.IndexInteger` (it uses `toNat_toUSize`).

s3: no file is created or deleted. `NumLean/Tensor/Compressed.lean` imports `Storage.Internal.IndexArray.Raw` (for `Internal.uentry_eq_getElem`). `NumLean/Storage.lean` lists `Internal.IndexArray.Adjacent` (missing since s2); `AGENTS.md` is regenerated.

s5: moved with `scripts/mv`: `NumLean/Interface/ArrayTypeScatter.lean` → `NumLean/Storage/Scatter.lean`, `NumLean/Interface/ArrayTypeScatterLemmas.lean` → `NumLean/Storage/ScatterLemmas.lean`. New: `NumLean/Storage/Internal/Scatter.lean` (the loops and their laws), `NumLean/Tensor/RadixSortLemmas.lean`. `NumLean/Interface.lean` no longer imports the two scatter files; `NumLean/Storage.lean` and `NumLean/Tensor.lean` list the new ones. `Sparse/Internal/SparseVector/Merge.lean` imports `Storage.Internal.Scatter`, `Kernels.lean` imports `Storage.ScatterLemmas`.

s6: deleted `NumLean/Sparse/Internal/Compressed/Algebra.lean` (the instances to `Tensor/Compressed.lean`, the four laws to `Tensor/CompressedLemmas.lean`). `Tensor/Compressed.lean` imports `Tensor.Algebra.Ops` and no longer `Storage.Internal.IndexArray.Raw` and `Tensor.Internal.Compressed.Entry`; `Tensor/CompressedLemmas.lean` imports `Tensor.Algebra.ModuleLemmas`, `Storage.HasFlatRepr.Lawful` and `Tensor.Internal.Compressed.Entry`; `Tensor/Internal/Compressed/Get.lean` imports `Storage.Internal.IndexArray.Raw`; `Tensor/Internal/Compressed/SegmentLoop.lean` and `Sparse/CsrMatrix.lean` import `Tensor.CompressedLemmas`. `NumLean/Sparse.lean`, `CsrMatrix.lean` and `CscMatrix.lean` no longer import the deleted file. `AGENTS.md` is regenerated. Nothing in `NumLean/Tensor` imports `NumLean.Sparse`.

s7: new `NumLean/Sparse/SparseVectorPatternLemmas.lean` and `NumLean/Sparse/Internal/SparseVector/Sorted.lean`; `Sparse/SparseVectorPattern.lean` imports `Internal.SparseVector.OfDense` and `Internal.SparseVector.Sorted`; `Sparse/SparseVector.lean` imports `SparseVectorPatternLemmas`. `AGENTS.md` is regenerated.

s10: no file is created or deleted. `Sparse/CooTensor.lean`, `Sparse/Internal/Compressed/Linear.lean` and `Sparse/Internal/Compressed/Segment.lean` import `Sparse.SparseVectorLemmas` instead of `Sparse.SparseVector`.

s8: no file is created, moved or deleted.

s9: new `NumLean/Sparse/Internal/SparseVector/GetEntry.lean` (`get_eq_entry`), imported by `Sparse.lean`, `SparseVectorLemmas.lean`, `CooTensor.lean`, `Internal/Compressed/Linear.lean`, `Internal/Compressed/Segment.lean`, `Internal/CsrMatrix/ToDense.lean`; `Internal/SparseVector/MergeDispatch.lean` imports `SparseVectorPatternLemmas` (for `mem_union`). `AGENTS.md` is regenerated.

s11: no file is created or deleted. `Sparse/CooTensor.lean` imports `Index.Internal.FlatPosition` (for the proof of `Lemmas.transpose_lt`), and `Sparse/CscMatrix.lean` imports `Sparse.CooTensorLemmas` (for `getElem_toDense_transpose`). `Sparse/Internal/CscMatrix/Coo.lean` keeps only `CompressedPattern.Lemmas.getElem_columnMajor_eq_swap`.

s12: `NumLean/Sparse/Internal/CsrMatrix/Construct.lean` imports `Sparse.CooTensorLemmas` instead of `Sparse.CooTensor`.

s16: `CscMatrixLemmas.lean` imports `CscMatrix.lean` instead of `CsrCscConversion.lean`; `CsrCscConversionLemmas.lean` imports `CsrMatrixLemmas` and `CscMatrixLemmas`.

s25: no file is created or deleted. `SparseMatrixSymmetryLemmas.lean` and `Internal/SparseMatrixSymmetry/Spec.lean` import `Scalar.ROpsLemmas`.

s26: `NumLean/Sparse/SparseMatrixMathlib.lean` → `NumLean/Sparse/Bridge/Matrix.lean` and `NumLean/Sparse/SparseMatrixMathlibLemmas.lean` → `NumLean/Sparse/Bridge/PosDef.lean` (with `scripts/mv`); `Sparse.lean`, `NumLean/README.md` and `Tests/Sparse/SparseMatrixMathlib.lean` name the new paths. `lint-layout.sh` lists `Sparse/Bridge/` as tier 2, 2 files.

#### 4. Details settled in the phase

- **(a) Attaching a kernel (item 2)**, the way `Tensor.get`/`getImpl`/`Lemmas.get_eq_getImpl` do it. The tier-1 `def op` has the logical definition as body, in public names only. Example: `def matVecMul (A : CsrMatrix R I J) (x : R^[J]) : R^[I] := Tensor.ofFn fun i => A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : J)]`. Right after it comes `@[inline] def opImpl` with the same binders, a one-line call of the existing dispatch in `Internal/` and a one-line docstring (the run-time body of `op`, `Lemmas.op_eq_opImpl`). In the proof-obligation block comes `@[csimp] theorem Lemmas.op_eq_opImpl : @op = @opImpl`, proved in a few lines from the dispatch's `_eq` theorem (kernel = cold formula, already in `Internal/`). The cold branch of a dispatch keeps calling its `@[noinline]` `Internal.…Formula`, never the tier-1 `op`: csimp rewrites `op` to `opImpl` in compiled code, so a cold branch through `op` would recurse. The IR tests keep their assertions; a probe may call the tier-1 operation or `opImpl` instead of a deleted name. Only where an IR test shows that this route loses the kernel's code generation does tier 1 keep the dispatch call as body, with the formula as the first lemma of the lemma file; the IR output then goes to section 5. The only `Internal.` names the exit grep may find in a definition body are the `…Impl` bodies, `getImpl`/`Internal.getCold` of the element reads, and data instances written as one call into `Internal/` (item 7); section 5 lists each with its IR test.
- **(b) Scope of item 2**: the operations of `NumLean/Sparse/` (the exit grep). The tier-1 operations the plan added under `Storage/` and `Tensor/` keep their kernel call as body: `IndexArray.get`, `foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid`, `findSorted` (its bisection is its definition: on an unsorted range no formula agrees with it), `Tensor.gatherAt`, `IndexArray.gather`, `countOffsets`, `radixSort?`. The layout rules apply to them: theorems in the lemma file, `Lemmas` namespaces, no `Internal.` declaration in a tier-1 file.
- **(c) Namespaces**: the types get `T.Lemmas` with nested types below it: `IndexArray.Lemmas` (with `.OffsetsValid`, `.Sorted`, `.Bounded`), `CompressedPattern.Lemmas`, `CompressedLayout.Lemmas`, `SparseVector.Lemmas` (with `.Pattern`), `CooTensor.Lemmas`, `CsrMatrix.Lemmas`, `CscMatrix.Lemmas`. The classes `IndexInteger` and `ArrayType` keep their own namespace, as master's `ArrayType` and `HasFlatRepr` theorems do.
- **(d) `Compressed` (item 4)**: `SparseVector`'s kernels use the segment walk (`Sparse/Internal/SparseVector/ScatterSpec.lean` imports `Tensor/Internal/Compressed/SegmentLoop.lean`). So the generic part stays in `Tensor/`, below `SparseVector`, and imports nothing of `Sparse/`: `CompressedPattern`, `CompressedLayout`, their folds, `get`, the segment walk, the algebra (`Zero`, `SMul`, `Neg`, `addSamePattern`) and the raw pattern buffers. What needs `SparseVector` (`CompressedPattern.toLinear`, `CompressedPattern.ofLinear`, `CompressedLayout.ofLinear`, `segmentPattern`, `segment`, `compressByInner`) is declared in a new tier-1 file `Sparse/Compressed.lean`, with its lemmas in `Sparse/CompressedLemmas.lean`. The public names under `Sparse/Internal/Compressed/` go.
- **(e) Item 5**: `Interface/` holds the classes that an implementation provides or reads (`NumLean/README.md`, section Layout). `scatterBlocks`/`scatterAddBlocks` are plain functions over an `ArrayType` storage and an `IndexInteger` table, so they move to `Storage/Scatter.lean` (laws in `Storage/ScatterLemmas.lean`, loops in `Storage/Internal/Scatter.lean`). `Tensor/RadixSort.lean` keeps `radixSort?` (64-bit keys) and its law. The store-level `radixSortAt?` and its `USize` law are used only by kernels; they become `Tensor.Internal.radixSortAt?` and `Internal.radixSortAt?_spec`.
- **(f) Checked forms (item 6)**: `?`-suffixed functions returning `Option` that decide the bound at run time with one compiled loop, like `mk?`: `IndexArray.ofFn?`, `IndexArray.map?`, `Tensor.gatherAt?`, `SparseVector.Pattern.mk?`, and `CsrMatrix.submatrix?`/`CscMatrix.submatrix?` over `IndexArray`s. Each has a `…?_eq_some` lemma, and the proof-taking form stays the primitive.
- **(g) Headline lemmas (item 3)**: the textbook law gets the plain name (`getElem_matVecMul : (A *ᵥ x)[i] = ∑ j, A[i, j] * x[j]`), and the evaluation at floats gets a suffixed one (`getElem_matVecMul_eq_foldSegment`, `…_eq_foldInner`, `isSymmetric_eq_foldStored`, `symmetryDefect_eq_foldStored`).
- **(h) Public names for what tier-1 statements took from `Internal/`**: `SparseVector.Pattern.filter n keep` (the positions `k` with `keep k`, in increasing order) replaces `keptPositions`/`keptIndices` in definitions and statements, and `CooTensor.transpose` replaces `CscMatrix.Internal.transposeCoo`. `add`'s values are written with `x[i]`, `y[i]` and pattern membership, not with `mergeValues`/`addValues`.

#### 5. Exceptions of the exit grep, with their IR evidence

(Appended by the steps: each `Internal.` name that stays in a definition body of `NumLean/Sparse/*.lean`, with its IR test and output.)

s8: the `Internal.` names in definition bodies of `Sparse/SparseVector.lean` after this step, for `get`, `toDense`, `ofDense`. The bodies of `get`, `toDense` and `ofDense` have none. The csimp route keeps the code generation: every assertion below is unchanged and passes with the probes calling the tier-1 operation.

- `SparseVector.getImpl` (the run-time body of `get`, `@[csimp] get_eq_getImpl`): `Internal.getFit`, `Internal.getUSize`, `Internal.getFit_spec`, `Internal.getCold`. IR: `Tests/IR/SparseAccessIR.lean` (e), probe `svGetFin (v : @& SparseVector Float64 (Fin n)) (i : Fin n) := v[i]`: the family passes the hot-path preset with the dimension test as the one exemption, has a copy of the cold branch `getCold`, lacks `UInt32.toNat`, `UInt64.toNat`, `USize.toNat`, `Option.some`, `app `, `pap ` outside `getCold`, and has no `inc `/`dec ` (borrowed arguments, no RC).
- `SparseVector.Internal.getCold` (`@[noinline]`, the `Nat` search of `get` where the size test fails; its body is the match of `get`): outside the checks by design (SparseAccessIR (e) excludes it), only its presence is asserted.
- `SparseVector.toDenseImpl` (`@[csimp] Lemmas.toDense_eq_toDenseImpl`): `Internal.toDense`. IR: `Tests/IR/SparseVectorIR.lean`, probe `toDenseProbe x := SparseVector.toDense x`: family without `app `, `pap `, `IndexInteger.mk` (unboxed), with `NumLean.Bytes.ureadUInt32`, `ureadUInt64`, `uwriteFloat`, and `checkDispatch … SparseVector.Internal.toDenseFormula` (one dispatch, the formula once in the cold branch); `Tests/IR/SparseAccessIR.lean` (d), probe `svDenseProbe x := x.toDense`: the scatter reads the stored word and converts it at its width, the 64-bit kernel present.
- `SparseVector.ofDenseImpl` (`@[csimp] Lemmas.ofDense_eq_ofDenseImpl`): `Internal.ofDense`. IR: `Tests/IR/SparseVectorIR.lean`, probe `ofDenseProbe x := SparseVector.ofDense x`: family (closed constants left out) without `app `, `pap `, `IndexInteger.mk`, with `compactLoop` and `ofDenseFormula`; the specialised `compactLoop` copies pass the hot-path preset with `Nat.shiftRight`, `Nat.mul`, `ctor_0[Prod.mk]` allowed and lack `box `, `unbox `, `Nat.decLt`, `Nat.add`, `USize.ofNat`, `UInt32.ofNat`.

s9: the run-time bodies of `add` and `axpy`. The bodies of `add` and `axpy` have no `Internal.` name; the csimp route keeps the code generation (assertions unchanged, probes on the tier-1 operations).

- `SparseVector.addImpl` (`@[csimp] Lemmas.add_eq_addImpl`): `Internal.add`. IR: `Tests/IR/SparseVectorIR.lean`, probe `addProbe x y := x + y` on `Fin 100`: family without `app `, `pap `, `IndexInteger.mk` (unboxed), with `NumLean.Bytes.ureadUInt32`, `ureadUInt64`, `Array.uget`, `Float.add`; `checkNestedDispatch … SparseVector.Internal.addFormula` (one size test per input, `addFormula` once in each cold branch, nine kernel copies; the merge loops pass the hot-path preset with `Nat.shiftRight`, `Nat.mul`, `ctor_0[Prod.mk]` allowed).
- `SparseVector.axpyImpl` (`@[csimp] Lemmas.axpy_eq_axpyImpl`): `Internal.axpy`. IR: `Tests/IR/SparseVectorIR.lean`, probe `axpyProbe a x y := x.axpy a y`: family without `app `, `pap `, `IndexInteger.mk`, with `NumLean.Bytes.uwriteFloat`, `Float.add`, and `checkDispatch … SparseVector.Internal.axpyFormula`; `Tests/IR/SparseAccessIR.lean` (d), probe `svAxpyProbe a x y := x.axpy a y`: the scatter-add reads the stored word and converts it at its width, the 64-bit kernel present.

s11: the run-time bodies of `Sparse/CooTensor.lean`. The bodies of `toDense`, `toSparseVector`, `compress` and `CscMatrix.ofCoo` have no `Internal.` name, and no statement of `CsrCscConversion.lean` names one.

- `CooTensor.toDenseImpl` (`@[csimp] Lemmas.toDense_eq_toDenseImpl`): `Internal.toDense`. IR: `Tests/IR/CooTensorIR.lean`, probe `toDenseProbe x := CooTensor.toDense x` on `Fin 100`: family without `app `, `pap `, `IndexInteger.mk` (unboxed), with `NumLean.Bytes.ureadUInt32`, `ureadUInt64`, `Float.add`, and `checkDispatch … CooTensor.Internal.toDenseFormula coldSize` (one size test, the formula once in the cold branch, one kernel per storage, the 32-bit and 64-bit loops on the hot-path preset). `Tests/IR/SparseAccessIR.lean` (d), `cooDenseProbe x := x.toDense`, holds too.
- `CooTensor.toSparseVectorImpl` (`@[csimp] Lemmas.toSparseVector_eq_toSparseVectorImpl`), the run-time body of `toSparseVector` and so of `compress`: `Internal.compress`. IR: `Tests/IR/CooTensorIR.lean`, probe `compressProbe n indices hb values := CooTensor.toSparseVector ⟨n, indices, hb, values⟩` on `Fin 1000`: the family without its closed constants has no `app `, `pap `, `IndexInteger.mk`; it has `NumLean.Bytes.ureadUInt32`, `ureadUInt64`, `UInt32.decEq`, `UInt64.decEq`, `NumLean.Tensor.Internal.radixSortAt?`, `NumLean.ArrayType.Internal.blocksLoop`; `checkDispatch … CooTensor.Internal.compressFormula` with the recorded exemptions (`Nat.mul`, `ctor_0[Prod.mk]`, `Nat.decLt`, `ByteArray.emptyWithCapacity`, `Nat.land`, `Nat.beq`).

s13: the run-time bodies of `Sparse/Compressed.lean`.

- `CompressedPattern.toLinearImpl` (`@[csimp] Lemmas.toLinear_eq_toLinearImpl`): `Internal.positionsCompiled`, the one-call wrapper of the expansion dispatch. IR: unchanged. `Tests/IR/SparseVectorIR.lean`, probe `cscToDenseProbe`, still checks the size call, now named `CompressedPattern.Internal.positionsCompiled._redArg` (the same compiled function, renamed), and `Tests/IR/CompressedIR.lean`, probe `positionsProbe`, is unchanged.
- `CompressedLayout.compressByInnerImpl` (`@[csimp] Lemmas.compressByInner_eq_compressByInnerImpl`): `Internal.compressByInner`. IR: `Tests/IR/CompressedIR.lean`, probe `compressByInnerProbe := CompressedLayout.Internal.compressByInner L`, is unchanged and passes (no `app `, `pap `, `IndexInteger.mk` in the family without its closed constants; `ureadUInt32`, `ureadUInt64`, `Tensor.Internal.radixSortAt?`, `IndexArray.Internal.gather`, `Tensor.Internal.gatherAtKernel`, `CompressedPattern.Internal.positions`, `Tensor.countOffsets`; `checkDispatch … CompressedLayout.Internal.compressByInnerFormula`). The kernel calls `Internal.positionsCompiled`, as it called the wrapper before.

s14: the run-time bodies of `Sparse/CsrMatrix.lean` and `Sparse/CscMatrix.lean`. The bodies of `toDense`, `get`, `row`, `col`, `toSparseVector`, `ofSparseVector`, `ofCoo`, `toCoo` have no `Internal.` name. What stays: `getImpl`/`Internal.getCold` (unchanged, IR in `Tests/IR/SparseAccessIR.lean` (e)), and

- `CsrMatrix.toDenseImpl` (`@[csimp] Lemmas.toDense_eq_toDenseImpl`): `SparseVector.toDense A.toSparseVector`, no `Internal.` name; its kernel is the one of `toSparseVector`/`SparseVector.toDenseImpl` (IR: `SparseVectorIR.lean`, `toDenseProbe`).
- `CscMatrix.toDenseImpl` (`@[csimp] Lemmas.toDense_eq_toDenseImpl`): `Internal.toDense`. IR: `Tests/IR/SparseVectorIR.lean`, probe `cscToDenseProbe A := CscMatrix.toDense A` on `Fin 9`, `Fin 7`: family without `app `, `pap `, `IndexInteger.mk` (unboxed), the dispatch loops with the cold branch `CscMatrix.Internal.toDenseFormula`, and the size call `CompressedPattern.Internal.positionsCompiled._redArg`. Assertions unchanged and passing through the csimp route.

s15: `CsrMatrix.getImpl`/`CscMatrix.getImpl` and `Internal.getCold` are unchanged, and so are the `…Impl`s of s14; their csimp lemmas are now `CsrMatrix.Lemmas.get_eq_getImpl` and `CscMatrix.Lemmas.get_eq_getImpl`. The IR tests build unchanged (`Tests/IR/SparseAccessIR.lean`, `Tests/IR/SparseVectorIR.lean`).

s18: the run-time bodies of the six products. The six product bodies have no `Internal.` name; the `…Impl` bodies are one call of the layout kernel over `Tensor.reindex`.

- `CsrMatrix.matVecMulImpl` (`@[csimp] Lemmas.matVecMul_eq_matVecMulImpl`): `CompressedLayout.Internal.segmentProduct`. IR: `Tests/IR/SparseMatrixProductIR.lean`, `matVecMulTier1Probe A x := A.matVecMul x` (the family has no `app `, `pap `, `IndexInteger.mk`; `checkNestedDispatch … segmentProductFormula`; the nine kernels reach the specialised `segmentProductLoop`/`segmentDotLoop`, which read packed words and unboxed `Float64`), and the layout probe `segmentProductProbe` (hot-path preset on the inner loops, no `box`, `unbox`, `Nat.`). `Tests/IR/SparseAccessIR.lean` (d), `rowVecProbe`.
- `CscMatrix.matVecMulImpl`: `CompressedLayout.Internal.scatterProduct`. IR: `scatterTier1Probe A x := A.matVecMul x` (no `app `, `pap `, `IndexInteger.mk`; `checkNestedDispatch … scatterProductFormula`; the segment walk loops), the layout probe `scatterProductProbe`, and `SparseAccessIR` (d) `colVecProbe`.
- `CsrMatrix.vecMatMulImpl` (`scatterProduct`), `CscMatrix.vecMatMulImpl` (`segmentProduct`), `CsrMatrix.matMulImpl` (`rowMatrix`), `CscMatrix.matMulImpl` (`scatterMatrix`). IR: the new tier-1 probes `csrVecMatMulTier1Probe`, `cscVecMatMulTier1Probe`, `csrMatMulTier1Probe`, `cscMatMulTier1Probe` (no `app `, `pap `, `IndexInteger.mk`; `checkNestedDispatch` against `scatterProductFormula`, `segmentProductFormula`, `rowMatrixFormula`, `scatterMatrixFormula`), and the layout probes `rowMatrixProbe`, `scatterMatrixProbe` (`checkMatrixKernel`, `checkBlockLoop`: hot-path preset on the loops, no `box`, `unbox`, `Nat.`). `SparseAccessIR` (d) `rowMatProbe`, `colMatProbe` (layout probes of `rowMatrix`, `scatterMatrix`).

s20: the run-time bodies of the block products. The bodies of `blockMatVecMul`, `blockVecMatMul` and `expandBlocks` have no `Internal.` name.

- `CsrMatrix.blockMatVecMulImpl` (`@[csimp] Lemmas.blockMatVecMul_eq_blockMatVecMulImpl`): `CompressedLayout.Internal.blockProduct`. IR: `Tests/IR/BlockMatrixProductIR.lean`, the new `blockMatVecMulTier1Probe A x := A *ᵥ x` (no `app `, `pap `, `IndexInteger.mk` and no `SmallTensorOps` instance outside the cold `blockProductFormula`; `checkNestedDispatch … blockProductFormula (coldInstances := true)`) and the layout probe `blockProductProbe` (the loops `segmentWalk`/`segmentWalkSegment` on the hot-path preset, no `box`, `unbox`, `Nat.`); `SparseAccessIR` (d) `blockRowProbe`.
- `CsrMatrix.blockVecMatMulImpl` (`@[csimp] Lemmas.blockVecMatMul_eq_blockVecMatMulImpl`): `CompressedLayout.Internal.blockScatter`. IR: the new `blockVecMatMulTier1Probe x A := x *ᵥ A` (the same checks against `blockScatterFormula`, with the block constructor `SmallTensor.Float64.T3.mk` allowed as in the layout probe) and the layout probe `blockScatterProbe`; `SparseAccessIR` (d) `blockColProbe`.

s22: the run-time bodies of `Sparse/SparseMatrixDiagonal.lean`. The bodies of `CsrMatrix.diagonal` and `CscMatrix.diagonal` have no `Internal.` name.
- `CsrMatrix.diagonalImpl` and `CscMatrix.diagonalImpl` (`@[csimp] Lemmas.diagonal_eq_diagonalImpl`): `CompressedLayout.Internal.diagonal`. IR: `Tests/IR/SparseMatrixDiagonalIR.lean`, probes `diagonalTier1Probe` (CSR) and `diagonalCscTier1Probe` (CSC): family without `app `, `pap ` or `IndexInteger.mk` (unboxed), `checkNestedDispatch` against `CompressedLayout.Internal.diagonalFormula` and `checkPerRowCode` (hot-path preset, packed word reads). The assertions of `diagonalProbe` and of `diagonalProbe` in `SparseAccessIR.lean` (`diagProbe`) are unchanged and pass.

s23: the run-time bodies of `Sparse/SparseMatrixSubmatrix.lean`. The bodies of `CsrMatrix.submatrix` and `CscMatrix.submatrix` have no `Internal.` name.
- `CsrMatrix.submatrixImpl` and `CscMatrix.submatrixImpl` (`@[csimp] Lemmas.submatrix_eq_submatrixImpl`): `CompressedLayout.Internal.submatrix`. IR: `Tests/IR/SparseMatrixSubmatrixIR.lean`, probe `submatrixTier1Probe := A.submatrix rows cols` (CSR): no closure, with `ureadUInt32`/`ureadUInt64` in its family; and `submatrixCscTier1Probe` (CSC): no closure. The assertions of `submatrixProbe` and of the tier-1 probe are unchanged and pass through the csimp route.

s24: the run-time bodies of `Sparse/SparseMatrixSymmetry.lean`. The bodies of `isSymmetric` and `symmetryDefect` (both formats) have no `Internal.` name; the `Decidable` instance and the theorems name `Internal.foldStored_mirror_iff` in a proof only.
- `CsrMatrix.isSymmetricImpl`, `symmetryDefectImpl` and the CSC ones (`@[csimp] Lemmas.isSymmetric_eq_isSymmetricImpl`, `Lemmas.symmetryDefect_eq_symmetryDefectImpl`): `CompressedLayout.Internal.mirrorFold`. IR: `Tests/IR/SparseMatrixSymmetryIR.lean`, probes `isSymmetricCsrProbe`, `isSymmetricCscProbe`, `symmetryDefectCsrProbe`, `symmetryDefectCscProbe` (`checkProbe`: the families of the layout probes, packed word reads, hot-path preset), and `symProbe := A.isSymmetric` in `SparseAccessIR.lean`. All assertions are unchanged and pass through the csimp route.
Final classification (s28) of `grep -n 'Internal\.' NumLean/Sparse/*.lean` (the glob does not include the umbrella `NumLean/Sparse.lean`): 243 hits in 22 files, each in exactly one of five classes (49 + 137 + 9 + 47 + 1 = 243). None is a definition body that is a bare `Internal` call, and none is in a theorem statement.

- **Imports (49):** `import` / `public import` lines of `Internal/` modules (and the `Tensor.Internal`, `Storage.Internal`, `Index.Internal` modules) in the API and lemma files.
- **Proofs (137):** every hit inside a `theorem` (the lemma files, and the csimp lemmas, proof-obligation lemmas and side conditions of the API files, for example `Compressed.lean` `Lemmas.linear_lt`, `sorted_linear`, `bounded_linear`, `div_lt_of_linear`, `mod_lt_of_linear`, `bounded_div_linear`, `valid_ofLinear`, `compressByInner_eq_impl`; `BlockMatrixProduct.lean` `scalarEntries_lt`, the two csimp proofs), plus the two `decidable_of_iff (A.isSymmetric = true) (Internal.foldStored_mirror_iff A)` instances of `SparseMatrixSymmetry.lean` (lines 67 and 141: the data is the call of `isSymmetric`, the `Internal` name is the proof of the iff).
- **Docstring paths (9):** `Compressed.lean:72`, `CscMatrix.lean:103`, `104`, `141`, `150`, `CsrMatrix.lean:105`, `106`, `SparseVector.lean:252`, `SparseVectorPattern.lean:104`; each names the kernel or path the reader of the compiled code looks for.
- **Allowed exceptions, run-time bodies (47)**, each attached by an `@[csimp]` lemma and named with its IR test:
  - `SparseVector.lean` (88, 95 to 97, 124, 150, 184, 248): `getImpl`, `Internal.getCold`, `toDenseImpl`, `ofDenseImpl`, `addImpl`, `axpyImpl` (`Tests/IR/SparseAccessIR.lean`, `SparseVectorIR.lean`); `getCold` is `@[noinline]`, its body is the match of `get`, outside the checks by design (`SparseAccessIR.lean` (e)).
  - `SparseVectorPattern.lean` (107 to 109): `unionImpl` (`SparseVectorOpsRun` compares the compiled `union` with the formula).
  - `CooTensor.lean` (138, 175): `toDenseImpl`, `toSparseVectorImpl` (`Tests/IR/CooTensorIR.lean`).
  - `CsrMatrix.lean` (101, 102, 108 to 113) and `CscMatrix.lean` (99, 100, 106 to 111, 146): `getImpl`, `Internal.getCold` (`SparseAccessIR.lean`), `CscMatrix.toDenseImpl` (`SparseVectorIR.lean` probe `cscToDenseProbe`).
  - `Compressed.lean` (74, 75, 177): `toLinearImpl`, `compressByInnerImpl` (`Tests/IR/CompressedIR.lean`).
  - `SparseMatrixProduct.lean` (62, 74, 87, 155, 166, 179): the six `matVecMulImpl`, `vecMatMulImpl`, `matMulImpl` (`Tests/IR/SparseMatrixProductIR.lean`).
  - `BlockMatrixProduct.lean` (113, 133): `blockMatVecMulImpl`, `blockVecMatMulImpl` (`BlockMatrixProductIR.lean`).
  - `SparseMatrixDiagonal.lean` (38, 65): `diagonalImpl` (`SparseMatrixDiagonalIR.lean`).
  - `SparseMatrixSubmatrix.lean` (59, 91): `submatrixImpl` (`SparseMatrixSubmatrixIR.lean`).
  - `SparseMatrixSymmetry.lean` (52, 88, 126, 162): `isSymmetricImpl`, `symmetryDefectImpl` (`SparseMatrixSymmetryIR.lean`).
- **One-call data instance (1):** `SparseVectorPattern.lean:80`, `Decidable (v ∈ p)` by `Internal.decideMem` (a one-line call; the membership test is the bisection, covered by the `Pattern` run-time tests).

#### 6. Outputs

(Appended by the steps: the build output of each step.)

s3: `lake build NumLeanAll Tests` succeeds (8460 jobs, no warning in the rebuilt modules). The script of rubric check 14 prints no theorem for `NumLean.IndexArray`, `.Sorted` and `.Bounded`, and only the four fields for `.OffsetsValid`.

s5: `lake build NumLeanAll Tests` succeeds (8464 jobs, no warning). `scripts/lint-layout.sh` section 3 no longer lists `get_blockLoop`, `get_blocksLoop` or `get_pushBlock`; `AGENTS.md` is regenerated.

s6: `lake build NumLeanAll Tests` succeeds (8462 jobs, no warning). The script of check 14 prints, for `NumLean.CompressedPattern`, only the four structure fields (`getElem_pointers_last`, `sorted`, `pointersValid`, `bounded`) and nothing for `NumLean.CompressedLayout`.

s7: `lake build NumLeanAll Tests` succeeds (8466 jobs, no warning) and `lake test` passes, with a new run-time check in `Tests/Sparse/SparseVectorOpsRun.lean` that `union` (compiled as `unionImpl`) equals its `filter` formula. The script of check 14 prints only the fields `bounded` and `sorted` for `NumLean.SparseVector.Pattern`.

s10: `lake build NumLeanAll Tests` succeeds (8468 jobs, no warning) and `lake test` passes. The script of check 14 prints nothing for `NumLean.SparseVector`. `SparseVector.lean` has 6 theorems, all `Lemmas.…` in proof-obligation blocks (five csimp lemmas and `blockComp_lt_size_data`).

s13: `lake build NumLeanAll Tests` succeeds (8472 jobs, no warning), `lake test` passes, and the IR tests of `Tests/IR/CompressedIR.lean` and `SparseVectorIR.lean` build. `Tests/Sparse/CompressedConversionRun.lean` has examples of both csimp lemmas and the laws. The script of check 14 prints only the four structure fields for `NumLean.CompressedPattern` and nothing for `NumLean.CompressedLayout`. I did not rerun the benchmarks; the kernels are the same, reached through csimp.

s4: `lake build NumLean.Storage.IndexArrayLemmas NumLean.Tensor.IndirectLemmas Tests.Storage.IndexArray Tests.Storage.IndexArrayRun Tests.Tensor.Gather Tests.Tensor.GatherRun` succeeds, no new warning.

s8: `lake build NumLean.Sparse Tests.IR.SparseVectorIR Tests.IR.SparseAccessIR Tests.Sparse.SparseVector` succeeds with no warning, the IR assertions unchanged (the `SparseVectorIR` probes call the tier-1 `toDense`/`ofDense`). `lake build NumLeanAll Tests` succeeds (8466 jobs, no warning) and `lake test` passes.

s9: `lake build NumLean.Sparse Tests.IR.SparseVectorIR Tests.IR.SparseAccessIR Tests.Sparse.SparseVectorAddRun Tests.Sparse.SparseVectorOpsRun Tests.Sparse.SparseVector` succeeds with no warning, the IR assertions unchanged. `lake build NumLeanAll Tests` succeeds (8468 jobs, no warning) and `lake test` passes.

s11: `lake build NumLean.Sparse.CooTensorLemmas NumLean.Sparse.CsrCscConversion NumLean.Sparse.CscMatrixLemmas Tests.IR.CooTensorIR Tests.Sparse.CooTensor Tests.Sparse.CooTensorRun Tests.Sparse.CooTensorCompressRun` succeeds with no warning, the IR assertions unchanged. `lake build NumLeanAll Tests` succeeds (8468 jobs, no warning) and `lake test` passes.

s12: `lake build NumLeanAll Tests` succeeds (8468 jobs, no warning).

s14: `lake build NumLean.Sparse.CscMatrix Tests.IR.SparseVectorIR Tests.IR.SparseAccessIR Tests.Sparse.CsrMatrix Tests.Sparse.CscMatrix` succeeds, the IR assertions unchanged (`cscToDenseProbe` now calls the tier-1 `CscMatrix.toDense`). `lake build NumLeanAll Tests` succeeds (8470 jobs, no warning). `grep -n 'Internal\.' NumLean/Sparse/CsrMatrix.lean NumLean/Sparse/CscMatrix.lean` shows imports, proofs, `getImpl`/`Internal.getCold`, `CscMatrix.toDenseImpl` and docstring paths.

s15: `lake build NumLeanAll Tests` succeeds (8472 jobs, no warning line) and `lake test` passes. The script of check 14 prints no theorem for `NumLean.CsrMatrix` and `NumLean.CscMatrix` (it printed 84 and 70 before). `git grep -n 'A\[(i, j)\]' NumLean/Sparse/CsrMatrix*.lean NumLean/Sparse/CscMatrix*.lean` prints nothing. `scripts/fix-imports.sh` changes nothing further and `scripts/lint-layout.sh --agents` reproduces `AGENTS.md`.

s16: `lake build NumLeanAll Tests` succeeds (8472 jobs, no warning lines). `scripts/fix-imports.sh` changed nothing.

s17: `lake build NumLeanAll Tests sparseBenchmark sparseIndexBench` succeeds (12384 jobs, no warning line), `lake test` passes (it runs `CompressedRawRun` and `IndexArrayRun`), and `python3 -I scripts/check_trusted.py` exits 0 (allow-list unchanged). The benchmarks use `CsrMatrix.ofBuffers` and `IndexArray.ofBuffer` by the same names; I did not run them.

s18: `lake build NumLean.Sparse.SparseMatrixProduct Tests.IR.SparseMatrixProductIR Tests.IR.SparseAccessIR Tests.Sparse.SparseMatrixProduct Tests.Sparse.SparseMatrixProductRun Tests.Sparse.SparseMatrixProductKernelsRun` succeeds with no warning, the IR assertions unchanged. `lake build NumLeanAll Tests` succeeds (8470 jobs, no warning) and `lake test` passes. The benchmarks were not rerun: the kernels are the same, now reached through `@[csimp]` from the tier-1 products.

s19: `lake build NumLeanAll Tests` succeeds (8472 jobs, no warning line), `lake test` passes, and `lake build sparseBenchmark sparseIndexBench` succeeds. `AGENTS.md` needed no change. The kernels and the csimp route are unchanged, so I did not rerun the benchmarks.

s20: `lake build NumLean.Sparse.BlockMatrixProduct Tests.IR.BlockMatrixProductIR Tests.IR.SparseAccessIR Tests.Sparse.BlockMatrixProduct Tests.Sparse.BlockMatrixProductRun Tests.Sparse.BlockMatrixProductKernelsRun` succeeds with no warning, the IR assertions unchanged. `lake build NumLeanAll Tests` succeeds (8472 jobs, no warning) and `lake test` passes. The benchmarks were not rerun: the kernels are the same, now reached through `@[csimp]`.

s21: `lake build NumLeanAll Tests` succeeds (8474 jobs, no warning line) and `lake test` passes. `AGENTS.md` needed no change. The kernels and the csimp route are unchanged, so I did not rerun the benchmarks.

s22: `lake build NumLeanAll Tests` succeeds (8476 jobs, no warning line) and `lake test` passes; the IR tests build with their assertions unchanged. `AGENTS.md` needed no change. I did not rerun the benchmarks; the kernel is the same, now reached through csimp.

s23: `lake build NumLeanAll Tests` succeeds (8478 jobs, no warning line) and `lake test` passes (including the new `checkChecked`); the IR tests build with their assertions unchanged. `AGENTS.md` needed no change. I did not rerun the benchmarks; the kernel is the same, now reached through csimp.

s24: `lake build NumLeanAll Tests` succeeds (8478 jobs, no warning line) and `lake test` passes; the IR tests build with their assertions unchanged. `AGENTS.md` needed no change. I did not rerun the benchmarks; the kernel is the same, now reached through csimp.

s25: `lake build NumLean.Sparse.SparseMatrixSymmetryLemmas NumLean.Sparse.SparseMatrixMathlib NumLean.Sparse.SparseMatrixMathlibLemmas Tests.Sparse.SparseMatrixSymmetryRun Tests.Sparse.SparseMatrixMathlib` succeeds with no warning. `SparseMatrixSymmetry.lean` has no theorem but the four csimp lemmas; its module docstring is 16 lines. The bridge needed no change (`isSymmetric_iff_isSymm` builds on `isSymmetric_iff_toDense`, name unchanged). `lake build NumLeanAll Tests` succeeds (8478 jobs, no warning) and `lake test` passes.

s26: `lake build NumLean.Sparse.Bridge.Matrix NumLean.Sparse.Bridge.PosDef Tests.Sparse.SparseMatrixMathlib` succeeds with no warning; `AGENTS.md` regenerated.

s27: gated benchmark runs at commit `2053012` (`scripts/bench_sparse.sh`, cpu 11, 8 rounds, medians lean/C; lines appended to `perf/kernels/{spmv,bsrmv,select,access}.jsonl`, the `access` file also with four lines of the Phase 5 head `84b99ea`, run with the same harness from the checkout `.agentcall/sparse-merge-plan-core`).

- `spmv` (`gated: true`; an earlier line is `gated: false`, 7 of 8 rounds, and is not evidence): matvec laplace5 1.23 (i32) / 1.25 (i64), vecmat laplace5 1.33 / 1.33, matvec random10 1.08 / 1.07, vecmat random10 1.05 / 1.05. Within 1.5.
- `bsrmv`, two gated runs at `2053012` (`gated: true`, 8 of 8 rounds each): run 1 matvec 1.504 (i32) / 1.44 (i64), vecmat 1.21 / 1.42; run 2 (rerun, load 7 at start) matvec 1.577 / 1.507, vecmat 1.255 / 1.429 (Lean 38.9 / 42.0 / 40.0 / 44.9 ms, C 25.1 / 27.4 / 29.7 / 29.7 ms). **Over budget before re-baselining (settled below): `bsr3_matvec_laplace5_i32` is over the budget of 1.5 in both runs (1.504, 1.577) and `bsr3_matvec_laplace5_i64` in the second (1.507); `vecmat` holds in both.** Earlier gated lines of this kernel: 1.37 to 1.54 (Phase 5 `c43f03a`: 1.37), so the rerun is not clearly outside that spread, but it does not hold under Rule 6 and is not described as within budget. IR: `Tests/IR/BlockMatrixProductIR.lean` passes unchanged, with the tier-1 probe `blockMatVecMulTier1Probe` (the csimp route to `blockProduct`) showing no closure and no instance object outside the cold branch; **Phase 5 head `84b99ea` (`.agentcall/sparse-merge-plan-core`, same harness, `--out /tmp/p5_bsrmv.jsonl`, appended to `perf/kernels/bsrmv.jsonl`, two runs, both `gated: true`, 8 of 8 rounds, load 2 to 3):** matvec i32 1.538 / 1.596 (Lean 36.7 / 36.5 ms, C 25.1 / 24.2 ms), i64 1.465 / 1.513 (38.0 / 38.6 ms, 26.4 / 26.8 ms), vecmat i32 1.210 / 1.241, i64 1.403 / 1.368. `2053012`: matvec i32 1.504 / 1.577, i64 1.44 / 1.507, vecmat i32 1.213 / 1.255, i64 1.422 / 1.429. So the Phase 5 head measures the same ratios today (matvec i32 1.54 to 1.60 against 1.50 to 1.58, i64 1.47 to 1.51 against 1.44 to 1.51); the rise over the `c43f03a` lines (1.37 / 1.33, Lean 28.6 / 32.5 ms, C 21.7 / 23.1 ms, i.e. a faster machine state) is not caused by Phase 6. The Lean times of `2053012` are 38.9 to 41.0 ms against 36.5 to 36.7 ms at the Phase 5 head (up to about 10 % in some rounds, with the C times also moving between runs, 24.2 to 27.4 ms), which is run-to-run spread, not a code difference: the IR is identical. **IR:** one probe file (`A *ᵥ x` of a `CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin n) (Fin n)`, `trace.compiler.ir.result`, the probe of the benchmark's `matvecPass`) compiled in both checkouts gives 2384 lines of IR each and `diff` prints nothing: identical declaration by declaration (168 `def`, 23 `pap`, 0 `lean_apply`, 0 `IndexInteger.mk`; the `pap`s are the same in both, so Phase 6 added no closure, instance object or call). So the budget failure of `bsr3_matvec_laplace5_*` is not a Phase 6 regression. Per owner decision of 2026-11-20 (standing benchmark-budget rule) the limits of `bsr3_matvec_laplace5_i32` and `_i64` are re-baselined to 1.6 as regression checks (`bsrmv.budget`); no kernel step on `blockProduct` is scheduled.
- `select` (`gated: true`): diagonal 2.16 / 1.72, submatrix free-free 1.89 / 1.80, free-fixed 1.55 / 1.48 (i32 / i64). Phase 5: 1.86 / 1.59, 1.78 / 1.83, 1.67 / 1.57. No ratio rises beyond the spread of the earlier gated lines; over 1.5 as in every Phase 5 line (decision 6).
- `access` (`gated: true`, two runs at `2053012`): `csr_get_random` i32 1.734 / 1.727, i64 1.538 / 1.497; `spvec_get_random` 1.03 / 0.96 and 1.01 / 0.94; `csr_matvec` 1.21 / 1.37 and 1.19 / 1.33; `csr_elem_matvec` i32 3.03 / 3.00, i64 3.10 / 3.09. Phase 5 head `84b99ea`, same harness: get_random i32 1.79 to 1.86, i64 1.54 to 1.71, elem_matvec 3.0 to 3.18; Lean times of the two commits within 2 %, the IR of `A[i, j]` and of the element loop identical declaration by declaration (no `app`, `pap`, `lean_apply`, instance object or extra `Nat.decLe`).
- Phase 6 did not change these ratios (the two commits compared, identical IR). Per owner decision of 2026-11-20 the limits are re-baselined (`access.budget`): `csr_get_random` i32 1.9, i64 1.7, `csr_elem_matvec` 3.3, all regression checks; `spvec_get_random` and `csr_matvec` keep 1.5 and hold. All hold. The remaining cost per read (the dimension test, the storage switches, the calls per read; about 65 to 73 ns against 37 to 47 ns of C) is an item for the index-storage plan, which opens with the question "index width: run-time dispatch or type parameter"; nothing here prepares for it.

Budgets re-baselined (Phase 6, 2026-11-20; each is a regression check, measured ratio rounded up to one decimal, same harness, identical IR at the Phase 5 head `84b99ea` and Phase 6 `2053012`; no kernel step is scheduled for them, they are later work):

- `access.budget`: `csr_get_random_i32` 1.9 (1.73 to 1.86), `csr_get_random_i64` 1.7 (1.50 to 1.71), `csr_elem_matvec_i32` and `_i64` 3.3 (3.0 to 3.18).
- `bsrmv.budget`: `bsr3_matvec_laplace5_i32` 1.6 (1.50 to 1.60), `bsr3_matvec_laplace5_i64` 1.6 (1.44 to 1.51).

s28 (closing): the exit checks of the phase at the head of this step.

- `lake build NumLeanAll Tests`: succeeds (8478 jobs), no `warning:` line. `lake test`: ends with `tests done!`, exit 0. `scripts/lint-layout.sh`: exit 0, section 6 (trusted code against the allow-list) prints `(none)`, section 5 `(none)`. `scripts/fix-imports.sh`: changes nothing. `scripts/lint-layout.sh --agents > AGENTS.md`: reproduces `AGENTS.md`. The plan-reference grep `git grep -n -i -E "ai/notes|decisions? [0-9]|phase [0-9]|gap entry|NumLeanSparse|sparse package|rule [0-9]|section [0-9]" -- NumLean Tests Benchmarks scripts`: prints nothing (the two budget files of s27 named phases; reworded).
- Lines against the lint limit (tier 1: 1000, `scripts/lint-layout.sh`): `Storage/IndexInteger.lean` 335, `Sparse/SparseVector.lean` 309, `Sparse/CsrMatrix.lean` 251; none is listed in lint section 1.
- First lemma of each lemma file, by product: `CsrMatrix.Lemmas`/`CscMatrix.Lemmas` in `SparseMatrixProductLemmas.lean`: `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul` (the sums, then `…_eq_foldSegment`/`…_eq_foldInner`); `BlockMatrixProductLemmas.lean`: `getElem_blockMatVecMul`, `getElem_blockVecMatMul`; `SparseMatrixDiagonalLemmas.lean`: `getElem_diagonal`; `SparseMatrixSubmatrixLemmas.lean`: `getElem_submatrix`; `SparseMatrixSymmetryLemmas.lean`: `isSymmetric_eq_true_iff`, then `symmetryDefect_eq_norm`.
- Items: 1 done (the `Internal` wrappers are deleted; each theorem once per format). 2 done (bodies are formulas, kernels by `@[csimp]` to `…Impl`, IR tests unchanged and passing; exceptions in section 5). 3 done (sums first, folds second, `A[i, j]`). 4 done (`Sparse/Compressed.lean`, `Tensor/Compressed.lean` with the algebra, raw-buffer accessors in tier 1). 5 done (`Storage/Scatter.lean`, loops in `Storage/Internal/Scatter.lean`; the choice: `Storage/`, not `Interface/`, since no class provides them; `radixSort?` has no `USize` or store). 6 done (`ofFn?`, `map?`, `gatherAt?`, `submatrix?`, `Pattern.mk?`). 7 done (sizes above; docstrings one screen; narration in `Internal/`). 8 done (`Sparse/Bridge/Matrix.lean`, `PosDef.lean`).
- Benchmarks: s27 (record above): `spmv` within 1.5, `select` unchanged within noise, `access` and `bsrmv` regression checks re-baselined as listed.

## Phase 7: Names, layout, records [done]

Workflow-step-build: changed

1. **File names and grouping** (decision 11). There is no type `SparseMatrix`, and there is no file per operation: group by level as
   `Tensor/` does: the type files; a file of operations on the formats (diagonal, submatrix, symmetry, conversions: `transpose` and the
   rest of `CsrCscConversion.lean`); a file of products (including the block products); each with its lemma file. A type whose API
   spans several files gets a folder named after it next to its core file (`Sparse/CsrMatrix.lean`, `Sparse/CsrMatrix/…`), not a run of
   prefixed names. A former topic is a section with a `/-! ## … -/` heading inside the grouped file. The phase plan proposes the
   grouping. Use `scripts/mv`.
2. **Internal families** (`Internal/` is free of the layout rules of decision 11). One vocabulary for the files of an internal folder, used everywhere in `Sparse/Internal/`,
   `Storage/Internal/IndexArray/` and `Tensor/Internal/Compressed/`: `Kernels.lean` (loops), `KernelsSpec.lean`
   (what the loops compute), `Dispatch.lean` (storage dispatch and the public equation), `Formula.lean` (the logical
   definition, if not in tier 1). No `Kernel` next to `Kernels`, no bare `Spec.lean` with a meaning that differs by
   folder, no `StepSpec`. The README's kernel rule describes the family in a few lines.
3. **Names of declarations** against the naming rules of `NumLean/README.md` (dot notation, no history words,
   conventional terms); the record lists every rename.
4. `AGENTS.md` regenerated; `NumLean/README.md` sparse section matches (short); `scripts/lint-layout.sh` knows the
   topic as it is now.
5. **Downstream record.** The Phase 3 record's module mapping and list of renamed or deleted declarations are
   rewritten from the records of Phases 4 to 7, as one flat table from NumLeanSparse `64d8dbb` names to final
   names, and the SciLeanFEM section is checked against it.
6. **Count.** The record ends with the lines of `NumLean/Sparse/`, of what the plan added elsewhere, and of
   `Tests/`, before Phase 4 and now.

**Status: all six items done and the exit criterion holds** (the outputs are in section 6 of the record, the rubric in section 5, the counts in
section 7). Item 1: the sparse topic is eight tier-1 files, each with its lemma file (`SparseVector`, `SparseVector/Pattern`, `CooTensor`,
`Compressed`, `CsrMatrix`, `CscMatrix`, `Operations`, `LinAlg`), and `Bridge/` (tier 2). `Operations` (conversions, diagonal, submatrices, symmetry) and
`LinAlg` (products with scalar entries, block products) hold the former topic files as headed sections, and `SparseVector/Pattern` is the one
type folder; no file or namespace is named after `SparseMatrix`, in the library, the tests or the benchmark. The tests follow
(`Tests/Sparse/Product`, `BlockProduct`, `Submatrix`, `Bridge`, `Tests/IR/Sparse…IR`), with their assertions unchanged. Item 2: the vocabulary
`Kernels`, `KernelsSpec`, `Dispatch`, `Formula`, with family prefixes where a folder has several families (`RowKernels`, `ScatterKernels`,
`MergeFormula`), is used in `Sparse/Internal/`, `Storage/Internal/IndexArray/` and `Tensor/Internal/Compressed/`, and no file named `Kernel`,
`KernelSpec`, `Spec` or `StepSpec` is left. Kept, with the reason in section 3: `compressKernel` stays in `CooTensor/KernelsSpec.lean` (its
definition uses a lemma proved there), the laws of the old `CompressByInnerSpec` are in `Compressed/Formula.lean` (the kernel uses them), the
laws of the folds that tier 1 uses as definitions are `FoldLaws`, and the class `IndexWord` stays in `Storage/Internal/IndexArray/Storage.lean`
(rubric check 10). Item 3: the audit of the declaration names renamed `ScatterFit`, `MergeFit`, the IR probes (`csrMatVecMulProbe`, …,
`gatherAtProbe`) and the module `IndexArray/Fit`; the names kept as they are (`radixSort?`, `countOffsets`, `mapKernel32/64`, `fits`, …) have their reason
in 4(f); no `Tier1`, `Fits` or history word is left. Item 4: the sparse section of `NumLean/README.md` is 34 lines (57 before) and carries the kernel
rule with the internal vocabulary, the umbrellas are current, `scripts/lint-layout.sh` exits 0 and `--agents` reproduces `AGENTS.md`. Item 5: the Phase 3
record is at the final names: section 1 is a flat table of 117 library and 51 test modules from NumLeanSparse `64d8dbb` to modules that all exist at
`HEAD`, section 2 a flat table of 741 lines (528 renamed or moved, 213 deleted; the 686 unchanged names are counted, not listed), and section 3 the
SciLeanFEM bump with the final import modules and a 68-row table of every NumLean name of the migration table, with its module; five names changed since Phase 3
and are marked. **The downstream table is complete** (every target resolves in `NumLean`, checked in s17 and s18). Item 6: `NumLean/Sparse/` is
15754 → 15604 lines (84 → 79 files; tier 1 2672 → 2233, tier 2 697 → 2406, internal 12273 → 10855), what the plan added elsewhere in
`NumLean/` 6901 → 8146 lines (35 → 43 files) with +1237 → +1473 lines in master's files, and `Tests/` 31961 → 33036 lines, the plan's test files
7814 → 8432. The rubric (checks 1 to 15 of `ai/skills/code-structure/SKILL.md`) passes on `NumLean/Sparse/` and the plan's files elsewhere, with a reason
for the exceptions of checks 2, 3, 6 and 10 (section 5); check 14 finds only the `Prop` fields of five structures. Benchmarks (s16, gated, 8 of 8 rounds, at
`991dfbf7`; Phase 7 changed no kernel body): `spmv` within 1.5 (highest 1.47), `bsrmv` within 1.6 for `matvec` and 1.5 for `vecmat` (highest 1.58 and 1.47),
`access` within the limits of Phase 6, `select` over 1.5 as in every earlier line (decision 6) and inside the earlier gated ranges, so no regression (Rule 6);
no limit was exceeded, Rule 10 did not start and no budget was re-baselined. The full checks of the exit criterion at the head are quoted in section 6 (s19):
`lake build NumLeanAll Tests` with no `warning:`, `lake test` ending with `tests done!`, `scripts/lint-layout.sh` exit 0 with no size, tier or long-proof
finding in the plan's files, `scripts/fix-imports.sh` changing nothing, `AGENTS.md` reproduced, `check_trusted.py` exit 0, the Rule 9 grep empty.

**Exit criterion:** build, `lake test`, IR tests, `scripts/lint-layout.sh` (no size or tier finding in the files
this plan added), benchmarks within Rule 6 on a final gated run (a ratio over its limit follows Rule 10, no decision stop); the downstream table is complete. The rubric of
`ai/skills/code-structure/SKILL.md` (checks 1 to 15) holds on `NumLean/Sparse/` and on the files this plan added elsewhere: every check
passes or the record gives the reason; `scripts/fix-imports.sh` changes nothing, `scripts/lint-layout.sh --agents` reproduces `AGENTS.md`,
and the script of check 14 finds no theorem directly under a sparse type's namespace.

### Phase 7 record

Every later step of the phase appends its renames, moves and deletions to sections 1 to 3 (Rule 9) and its build output to section 6.
Section 4 was written at the start of the phase and holds the details that the phase text leaves open.

#### 1. Deleted declarations and their replacements

(Appended by the steps.)

#### 2. Moved and renamed declarations

Old full name → new full name, file. (Appended by the steps.)

s4 (test namespaces, `NumLean.Tests.…`, old stem → new stem; assertions unchanged): `SparseMatrixProduct` → `Product`; `SparseMatrixProductKernels` → `ProductKernels`; `BlockMatrixProduct` → `BlockProduct`; `BlockMatrixProductKernels` → `BlockProductKernels`; `SparseMatrixDiagonal` → `Diagonal`; `SparseMatrixSubmatrix` → `Submatrix`; `SparseMatrixSymmetry` → `Symmetry`; `SparseMatrixMathlib` → `Bridge`; `SparseMatrixProductIR` → `SparseProductIR`; `SparseMatrixDiagonalIR` → `SparseDiagonalIR`; `SparseMatrixSubmatrixIR` → `SparseSubmatrixIR`; `SparseMatrixSymmetryIR` → `SparseSymmetryIR`; `BlockMatrixProductIR` → `BlockProductIR`. The failure messages of the run files carry the new stems.

s5 (same name, new file; all in `NumLean/Storage/Internal/IndexArray/`, namespace `IndexArray.Internal`):
- `Kernels.lean` → `Formula.lean`: `foldlFormula`, `mapFormula`, `boundedFormula`, `sortedFormula`, `offsetsFormula`, `findSortedFormula`.
- `Predicates.lean` → `Formula.lean`: `adjacentIncreasing`, `adjacentIncreasing_eq_true_iff`, `offsetsValidCheck`, `offsetsValidCheck_eq_true_iff`.
- `Search.lean` → `Formula.lean`: `lowerBound`, `lowerBound_bounds`, `lowerBound_eq_of_forall_lt`, `lowerBound_of_le`, `lowerBound_spec`, `pickAt`, `findSortedFn`, `findSortedFn_spec`, `StrictOn`, `findSortedFn_eq_some_iff`, `findSortedFn_eq_none_iff`.
- `Kernels.lean` → `KernelsSpec.lean`: `foldlKernel_eq`, `mapKernel_get`, `mapKernel_eq`, `mapKernel32_eq`, `mapKernel64_eq`, `mapKernelNat_eq`, `boundedKernel_eq`, `sortedKernel_eq`, `offsetsValidKernel_eq`, `toNat_two_usize`, `toNat_midpoint`, `toNat_lowerBoundLoop`, `toNat_pickSorted`, `toNat_searchSorted`, `findSortedKernel_eq`.
- `Kernels.lean` → `Dispatch.lean`: `foldl`, `foldl_eq`, `map`, `entry_map`, `isBounded`, `isBounded_eq_true_iff`, `isSorted`, `isSorted_eq_true_iff`, `isOffsetsValid`, `isOffsetsValid_eq_true_iff`, `findSorted`, `findSorted_eq`, `findSorted_eq_some_spec`, `findSorted_eq_some_iff`, `findSorted_eq_none_iff`.
- `Dispatch.lean` → `WithStorage.lean`: `entry`, `uentry`, `uentry_eq`, `matchStorage`, `matchStorage_eq`, `matchStorage_wd`, `withStorage`, `withStorage_eq`, `get_wrap_eq_entry`, `toNat_uget_eq_entry`, `toNat_uget_lt_of_entry_lt`, `get_wrap_eq_toNat_uget`, `get_wrap_eq_toNat_uget_of_lt`, `entry_eq_toNat_uget`.
- Stay in `Kernels.lean`: `foldlKernel`, `mapKernel`, `mapKernel32`, `mapKernel64`, `mapKernelNat`, `boundedKernel`, `sortedKernel`, `offsetsValidKernel`, `lowerBoundLoop`, `findSortedKernel`, `searchSorted`.

s7 (same name, new file; namespace `SparseVector.Internal`, in `NumLean/Sparse/Internal/SparseVector/`):
- `OfDenseSpec.lean` → `KernelsSpec.lean`: `keptOfDense`, `CompactsTo`, `keptNat`, `entryNat`, `getElem_fromFin_eq_get`, `map_keptOfDense`, `compactsTo_of_toList` (the last four private), `compactKernel_spec`, `compactStorage_spec`.
- `OfDenseSpec.lean` → `OfDenseDispatch.lean` (the file keeps the name's role, the declarations stay): `ofDenseFormula`, `sorted_bounded_of_entries`, `sigma_eq_of_entries`, `ofDense`, `ofDense_eq`.
- The renamed files move all their declarations: `ScatterSpec` → `KernelsSpec` (`fit_of_scatterKernel_eq_some`, `getElem_scatterKernel`, `getElem_scatterKernel_eq_zero`, `get_scatterAddKernel`), `OfDense` → `OfDenseFormula` (`keptPositions`, `keptIndices`, their laws), `ToDense` → `ToDenseDispatch`, `AxpySpec` → `AxpyDispatch`, `Merge` → `MergeKernels` (`MergeFits`, `mergeLoop`, `mergeKernel`), `MergeSpec` → `MergeKernelsSpec`, `Add` → `MergeFormula` (`mergeList` and the list model).

s8 (same name, new file; namespace `CooTensor.Internal`, in `NumLean/Sparse/Internal/CooTensor/`):
- `ToDenseSpec.lean` → `KernelsSpec.lean`: `fit_of_scatterAddKernel_eq_some`, `get_addElem`, `getElem_scatterAddKernel`.
- `CompressKernel.lean` → `KernelsSpec.lean`: `compressKernel` (not `Kernels.lean`, see section 3), `CompressesTo`, `get_data_eq_getElem`, `compressesTo_of_runs`, `compressKernel_spec`.
- `ToDenseSpec.lean` → `ToDenseDispatch.lean` (the rest of the file, the name changes): `toDenseFormula`, `toDenseArray`, `toDenseArray_eq`, `toDense`, `toDense_eq`, `getElem_toDense`.
- `RunsSpec.lean` → `KernelsSpec.lean`, `ToDense.lean` → `ToDenseFormula.lean` (`condFold` and its laws), `Compress.lean` → `CompressFormula.lean` (`hasEntry`, `compressedIndices` and their laws): every declaration of the file.

s9 (same name, new file; namespace `CompressedLayout.Internal`, in `NumLean/Sparse/Internal/`):
- `Compressed/CompressByInnerSpec.lean` → `Compressed/Formula.lean`: `lt_countOffsets_iff_of_sort`, `countOffsets_segment_iff_of_sort`, `eq_of_outer_eq_of_indices_eq`, `outer_lt_of_sort`, `innerMajor`, `storedByInner_iff` (private), `linear_eq_keptPositions_of_sort`, `length_keptPositions_storedByInner`, `eq_of_entries`.
- `Compressed/CompressByInner.lean` → `Compressed/Formula.lean`: `stableSortOf_radixSortAt?`, `sorted_gather_of_sort`; → `Kernels.lean`: `compressByInnerKernel`; → `KernelsSpec.lean`: `compressByInnerKernel_eq` (and the private `eq_of_lt_iff`, `kept_div_mod`); → `Dispatch.lean`: `compressByInnerArray`, `compressByInnerArray_eq`, `compressByInner`, `compressByInner_eq`.
- `Compressed/CompressByInnerFormula.lean` → `Compressed/Formula.lean`: every declaration (`storedByInner`, `patternByInner`, `compressByInnerFormula`, `outer_lt`, `divNat_modNat_toFin`, `get_compressByInnerFormula`).
- `CsrMatrix/Construct.lean` → `CsrMatrix/Linear.lean` (with `ToDense.lean`): `CompressedLayout.Internal.get_toFin_ofLinear`, `CooTensor.Internal.toDense_ofSparseVector`. `CscMatrix/ToDense.lean` → `CscMatrix/Dispatch.lean`: every declaration.

s10 (same name, new file, in `NumLean/Sparse/Internal/BlockProduct/`):
- `StepSpec.lean` → `RowKernelsSpec.lean`: `get_blockStep`, `get_blockScatterStep` and the private helpers of the file.
- `ExpandSpec.lean` → `Expand.lean`: every declaration of `ExpandSpec` (the dense tensor of `scalarEntries`, `getElem_toDense_expandBlocks`, …).
- The renamed files move all their declarations (`Kernels` → `RowKernels`, `KernelsSpec` → `RowKernelsSpec`, `Spec` → `FoldLaws` in both folders); the namespaces `CompressedLayout.Internal`, `CsrMatrix.Internal` and `Internal` are unchanged.

s12 (item 3, renames of declarations; the rule is that of `NumLean/README.md` and the step: one spelling per concept, `…Fit` for the size predicates; no layout word in a name):
- `NumLean.SparseVector.Internal.Fits` → `NumLean.SparseVector.Internal.ScatterFit`, `NumLean/Sparse/Internal/SparseVector/Kernels.lean` (one spelling `…Fit`; it is the size test of the scatter kernels, used by `scatterKernel`, `scatterAddKernel` and in `CooTensor.Internal`); every use in `SparseVector/{Kernels,KernelsSpec,AxpyDispatch}.lean` and `CooTensor/{Kernels,KernelsSpec}.lean`.
- `NumLean.SparseVector.Internal.MergeFits` → `NumLean.SparseVector.Internal.MergeFit`, `…/SparseVector/MergeKernels.lean` (same rule); uses in `MergeKernelsSpec.lean`.
- IR probes (layout word `Tier1` in a name; they are named by format and operation): `matVecMulTier1Probe` → `csrMatVecMulProbe`, `scatterTier1Probe` → `cscMatVecMulProbe`, `csrVecMatMulTier1Probe` → `csrVecMatMulProbe`, `cscVecMatMulTier1Probe` → `cscVecMatMulProbe`, `csrMatMulTier1Probe` → `csrMatMulProbe`, `cscMatMulTier1Probe` → `cscMatMulProbe` (`Tests/IR/SparseProductIR.lean`); `blockMatVecMulTier1Probe` → `blockMatVecMulProbe`, `blockVecMatMulTier1Probe` → `blockVecMatMulProbe` (`BlockProductIR.lean`); `diagonalTier1Probe` → `csrDiagonalProbe`, `diagonalCscTier1Probe` → `cscDiagonalProbe` (`SparseDiagonalIR.lean`); `submatrixTier1Probe` → `csrSubmatrixProbe`, `submatrixCscTier1Probe` → `cscSubmatrixProbe` (`SparseSubmatrixIR.lean`); `gatherTier1Probe` → `gatherAtProbe` (`GatherIR.lean`; it probes `Tensor.gatherAt`, the neighbour `gatherProbe` probes `Tensor.Internal.gatherAt`). All in the namespaces of their files; the quoted names in `assertIRLacks`, `assertIRHas`, `checkDispatch`, `checkNestedDispatch`, `assertNoClosure`, `assertNoInstancesOutsideFallback` and in error strings follow; no assertion changed, and every IR test builds.
- Module `NumLean.Storage.Internal.IndexArray.Fits` → `…IndexArray.Fit` (file rename, section 3 of s12 below; the declarations `IndexArray.Storage.fits`, `fits_eq` and `IndexArray.Internal.fits` are verbs of the test, as `fitsWord`, and keep their names). The step's `git grep '\bFits\b'` covers module paths, which settles the file name against item 4(c) ("`Fits` keeps its name").

#### 3. Moved, renamed and deleted files

(Appended by the steps.)

s1: `NumLean/Sparse/SparseVectorPattern.lean` → `NumLean/Sparse/SparseVector/Pattern.lean` and `NumLean/Sparse/SparseVectorPatternLemmas.lean` → `NumLean/Sparse/SparseVector/PatternLemmas.lean` (`scripts/mv`; namespaces and declarations unchanged). Module names `NumLean.Sparse.SparseVectorPattern{,Lemmas}` → `NumLean.Sparse.SparseVector.Pattern{,Lemmas}`.

s2: the operations on the formats are one module pair. `scripts/mv NumLean/Sparse/CsrCscConversion{,Lemmas}.lean NumLean/Sparse/Operations{,Lemmas}.lean`, then the other three topics were appended as sections and their files deleted. Namespaces, declarations, statements and proofs are unchanged; each section has its own `variable`s, and the `@[csimp]` lemmas stay in `Operations.lean`, in the `### Proof obligations` blocks after their definitions.
- New: `NumLean/Sparse/Operations.lean` (module docstring heading `# Operations on sparse matrices`) and `NumLean/Sparse/OperationsLemmas.lean`, each with four headed sections:
  - 'Conversions between CSR and CSC' ← `CsrCscConversion.lean` / `CsrCscConversionLemmas.lean` (`CsrMatrix.transpose`, `toCsc`, `CscMatrix.transpose`, `toCsr`, `CscMatrix.ofDense`);
  - 'The diagonal' ← `SparseMatrixDiagonal.lean` / `SparseMatrixDiagonalLemmas.lean`;
  - 'Submatrices' ← `SparseMatrixSubmatrix.lean` / `SparseMatrixSubmatrixLemmas.lean`;
  - 'Symmetry' ← `SparseMatrixSymmetry.lean` / `SparseMatrixSymmetryLemmas.lean`.
- Deleted: `NumLean/Sparse/CsrCscConversion{,Lemmas}.lean` (moved to `Operations{,Lemmas}.lean`), `NumLean/Sparse/SparseMatrixDiagonal{,Lemmas}.lean`, `SparseMatrixSubmatrix{,Lemmas}.lean`, `SparseMatrixSymmetry{,Lemmas}.lean`. Module names `NumLean.Sparse.CsrCscConversion{,Lemmas}` and `NumLean.Sparse.SparseMatrix{Diagonal,Submatrix,Symmetry}{,Lemmas}` → `NumLean.Sparse.Operations{,Lemmas}`.
- Importers redirected: `NumLean/Sparse/Bridge/Matrix.lean` (four lemma imports → `OperationsLemmas`) and `NumLean/Sparse.lean` (eight imports → `Operations`, `OperationsLemmas`). Docstrings that named the old files: `Sparse/CscMatrix.lean`, `Sparse/CscMatrixLemmas.lean`, `Sparse/Internal/SparseMatrix{Diagonal,Submatrix,Symmetry}/Dispatch.lean`, `Tests/Sparse/SparseMatrix{Submatrix,Symmetry}Run.lean`, `NumLean/README.md`, the topic summary in `NumLean/Sparse.lean`.
- Also moved, because the check of the step finds `Sparse.SparseMatrixDiagonal` in an import: `Tests/Sparse/SparseMatrixDiagonalRun.lean` → `Tests/Sparse/DiagonalRun.lean` (the item of 4(d); its importers `Tests.lean`, `Tests/Sparse/SparseMatrix{Submatrix,Symmetry}Run.lean` are rewritten; the namespace `NumLean.Tests.SparseMatrixDiagonal` is unchanged). The other renames of 4(d) are left to the step of the tests.

s3: the products are one module pair. `scripts/mv NumLean/Sparse/SparseMatrixProduct{,Lemmas}.lean NumLean/Sparse/LinAlg{,Lemmas}.lean`, then `BlockMatrixProduct{,Lemmas}.lean` were appended as the second section and deleted. Namespaces, declarations, statements and proofs are unchanged; each section has its own `variable`s (the `open Tensor FinHTuple` of the block file is inside its section), and the `@[csimp]` lemmas stay in `LinAlg.lean` in the `### Proof obligations` blocks.
- New: `NumLean/Sparse/LinAlg.lean` (heading `# Products of sparse matrices`) and `NumLean/Sparse/LinAlgLemmas.lean`, each with two headed sections: 'Products with scalar entries' ← `SparseMatrixProduct.lean` / `SparseMatrixProductLemmas.lean`; 'Block products' ← `BlockMatrixProduct.lean` / `BlockMatrixProductLemmas.lean` (`scalarEntries`, `expandBlocks`, `blockMatVecMul`, `blockVecMatMul`). In the lemma sections the sums come first, then the folds, then the dense forms.
- Deleted: `NumLean/Sparse/SparseMatrixProduct{,Lemmas}.lean` (moved to `LinAlg{,Lemmas}.lean`) and `NumLean/Sparse/BlockMatrixProduct{,Lemmas}.lean`. Module names `NumLean.Sparse.SparseMatrixProduct{,Lemmas}` and `NumLean.Sparse.BlockMatrixProduct{,Lemmas}` → `NumLean.Sparse.LinAlg{,Lemmas}`.
- Importers redirected: `NumLean/Sparse/Internal/BlockMatrixProduct/Expand.lean` (→ `NumLean.Sparse.LinAlg`), `NumLean/Sparse/Bridge/Matrix.lean` (→ `LinAlgLemmas`), `NumLean/Sparse.lean`. `Benchmarks/SparseBenchmark.lean` names no module of these (only its own namespaces) and is unchanged. Docstrings updated: `Sparse/Internal/{SparseMatrixProduct,BlockMatrixProduct}/Spec.lean`, `Internal/BlockMatrixProduct/Expand.lean`, `Tests/Sparse/{BlockMatrixProduct,BlockMatrixProductRun,SparseMatrixProductRun}.lean`, `NumLean/README.md`, the topic summary of `NumLean/Sparse.lean`.
s4 (tests): `scripts/mv` in `Tests/Sparse/`: `SparseMatrixProduct{,Run,KernelsRun}` → `Product{,Run,KernelsRun}`; `BlockMatrixProduct{,Run,KernelsRun}` → `BlockProduct{,Run,KernelsRun}`; `SparseMatrixSubmatrix{,Run}` → `Submatrix{,Run}`; `SparseMatrixSymmetryRun` → `SymmetryRun`; `SparseMatrixMathlib` → `Bridge`. (`SparseMatrixDiagonalRun` → `DiagonalRun` was done in s2.) In `Tests/IR/`: `SparseMatrix{Product,Diagonal,Submatrix,Symmetry}IR` → `Sparse{Product,Diagonal,Submatrix,Symmetry}IR`; `BlockMatrixProductIR` → `BlockProductIR`. `Tests.lean` imports and run registrations, and the docstrings of `Tests/` (`SparseAccessIR`, the run files), follow. Mentions of the library's `Internal/SparseMatrix…/` folders are left for the steps that rename them.

s5: `Storage/Internal/IndexArray/` by the vocabulary of 4(b). `scripts/mv NumLean/Storage/Internal/IndexArray/Dispatch.lean NumLean/Storage/Internal/IndexArray/WithStorage.lean` (the importers were rewritten by hand: `scripts/mv` left them). The old `Kernels.lean`, `Predicates.lean` and `Search.lean` are split by role. Module names `NumLean.Storage.Internal.IndexArray.Dispatch` → `…WithStorage`.
- New: `Formula.lean` (the old `Predicates.lean` and `Search.lean`, and the six cold formulas of `Kernels.lean`: `foldlFormula`, `mapFormula`, `boundedFormula`, `sortedFormula`, `offsetsFormula`, `findSortedFormula`); `KernelsSpec.lean` (the `…Kernel_eq` theorems, `mapKernel_get`, `toNat_two_usize`, `toNat_midpoint`, `toNat_lowerBoundLoop`, `toNat_pickSorted`, `toNat_searchSorted`); `Dispatch.lean` (a new file: `foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid`, `findSorted` and their theorems).
- Deleted: `Predicates.lean`, `Search.lean`. `Kernels.lean` keeps the loops only (no theorem, no formula). The folder has `Adjacent`, `Dispatch`, `Fits`, `Formula`, `Kernels`, `KernelsSpec`, `Raw`, `Storage`, `WithStorage`.
- One proof changed: `lowerBoundLoop` (`Kernels.lean`) proved `lo + (hi - lo) / 2 < hi` from `toNat_midpoint`, a theorem that cannot stay in `Kernels.lean` (it must have no theorem and `KernelsSpec.lean` imports it), so the same argument is a local `have hmid` in the body (the statement of `toNat_midpoint`, the same proof). The definition is the same (the proof is erased).
- Importers redirected: `Storage/IndexArray.lean` and `Storage.lean` (→ `Dispatch`; `Storage.lean` drops the three), `Sparse/Internal/SparseVector/Get.lean` (`Kernels` → `Dispatch`: it uses `findSorted_eq` and `toNat_searchSorted`), `Tensor/Internal/Compressed/SearchSegment.lean` (`Kernels` → `KernelsSpec`: `searchSorted` and `toNat_searchSorted`), and the other importers of the old `Dispatch` (in `Sparse/Internal/`, `Tensor/Internal/` and `Fits.lean`) (→ `WithStorage`). Docstrings that cite `Storage/Internal/IndexArray/Dispatch.lean` as the template now cite `WithStorage.lean`.

s6: `scripts/mv` in `Tensor/Internal/Compressed/`: `Positions.lean` → `Dispatch.lean` (`positionsFormula`, `positionsArray`, `positionsArrayNat`, `positionsInner`, `positionsInnerNat`, `positions` with their equations), `PositionsSpec.lean` → `KernelsSpec.lean` (what the expansion loops push). In `Tensor/Internal/GatherAt/`: `GatherAt.lean` → `Dispatch.lean`, `Spec.lean` → `KernelsSpec.lean`. Each file holds only its role, so no declaration moved; namespaces and declarations are unchanged. Module names `NumLean.Tensor.Internal.Compressed.{Positions,PositionsSpec}` → `…Compressed.{Dispatch,KernelsSpec}` and `NumLean.Tensor.Internal.GatherAt.{GatherAt,Spec}` → `…GatherAt.{Dispatch,KernelsSpec}`; importers (`Tensor.lean`, `Tensor/Indirect.lean`, `Sparse/Internal/Compressed/{Linear,CompressByInner}.lean`, `Sparse/Internal/SparseMatrixSubmatrix/Assembly.lean`) and the docstrings that named the old paths follow. `Compressed/{Kernels,Entry,Get,SearchSegment,SegmentLoop}.lean` and `GatherAt/Kernels.lean` keep their names.

s7: `NumLean/Sparse/Internal/SparseVector/` by the vocabulary of 4(b) (`scripts/mv`, then the `public import` lines rewritten by a perl pass of the same rule, because `scripts/mv` rewrites only lines that begin with `import`). Module names `NumLean.Sparse.Internal.SparseVector.X` → `…Y`:
- `ScatterSpec` → `KernelsSpec` (which also takes the compaction-kernel laws of `OfDenseSpec`);
- `OfDenseSpec` → `OfDenseDispatch` (after the split below);
- `OfDense` → `OfDenseFormula`; `ToDense` → `ToDenseDispatch`; `AxpySpec` → `AxpyDispatch`;
- `Merge` → `MergeKernels`; `MergeSpec` → `MergeKernelsSpec`; `Add` → `MergeFormula`.
`Kernels`, `MergeDispatch`, `Get`, `GetEntry`, `Dot`, `Sorted` keep their names. No import cycle: `KernelsSpec` imports `OfDenseFormula` (for `keptPositions`), `OfDenseDispatch` imports `KernelsSpec`. Importers redirected outside the folder: `Sparse/SparseVector.lean`, `Sparse/SparseVector/Pattern.lean`, `Sparse.lean`, `Internal/CooTensor/{Compress,CompressDispatch,ToDenseSpec}.lean`, `Internal/CscMatrix/ToDense.lean`, `Internal/SparseMatrixProduct/KernelsSpec.lean`, `Internal/BlockMatrixProduct/StepSpec.lean`. Docstrings that named the old files: the folder's own files, `Internal/CooTensor/{CompressKernel,ToDenseSpec}.lean`, `Sparse/SparseVector.lean`, `Storage/Internal/Scatter.lean`.

s8: `NumLean/Sparse/Internal/CooTensor/` by the vocabulary of 4(b) (`scripts/mv` and the `public import` rewrite of s7). Module names `NumLean.Sparse.Internal.CooTensor.X` → `…Y`: `RunsSpec` → `KernelsSpec` (which also takes the scatter-add laws of `ToDenseSpec` and the specification of `CompressKernel`); `ToDenseSpec` → `ToDenseDispatch` (after the split); `ToDense` → `ToDenseFormula`; `Compress` → `CompressFormula`. Deleted: `CompressKernel.lean` (its content is in `KernelsSpec.lean`). `Kernels` and `CompressDispatch` keep their names. The folder has `CompressDispatch`, `CompressFormula`, `Kernels`, `KernelsSpec`, `ToDenseDispatch`, `ToDenseFormula`. Importers redirected: `Sparse.lean`, `CompressDispatch.lean` (`CompressKernel` → `KernelsSpec`), and the importers of the renamed modules found by the same rewrite (`Sparse/CooTensor.lean`, `Internal/Compressed/`, `Internal/CsrMatrix/`, `Internal/BlockMatrixProduct/ExpandSpec.lean`); `Kernels.lean`'s docstring names `KernelsSpec.lean`.
- **Deviation: `compressKernel` stays in `KernelsSpec.lean` and does not move to `Kernels.lean`.** Its definition passes `runNumbers_slot_lt` (proved from `runLoop_inv` and `runNumbers_inv`, in the run-numbering section of `KernelsSpec.lean`) as the proof that the run numbers are below the number of runs, the hypothesis of `scatterAddKernel`. Moving it into `Kernels.lean` would make `Kernels.lean` import `KernelsSpec.lean`, which imports `Kernels.lean`. So the kernel is defined in the third section of `KernelsSpec.lean`, before `CompressesTo` and `compressKernel_spec`, and said so in that file's docstring. `Kernels.lean` has no theorem.

s9: `Sparse/Internal/Compressed/`, `CsrMatrix/`, `CscMatrix/` by the vocabulary of 4(b) (`scripts/mv` and the `public import` rewrite of s7). Module names `NumLean.Sparse.Internal.X.Y` → `…Z`:
- `Compressed.CompressByInnerFormula` → `Compressed.Formula`, which also takes `CompressByInnerSpec` (deleted; importers: `SparseMatrixSubmatrix/Assembly.lean` → `Compressed.Formula`);
- `Compressed.CompressByInner` (deleted) is split into `Compressed.Kernels` (`compressByInnerKernel`), `Compressed.KernelsSpec` (`compressByInnerKernel_eq`, with `eq_of_lt_iff` and `kept_div_mod`) and `Compressed.Dispatch` (`compressByInnerArray`, `compressByInnerArray_eq`, `compressByInner`, `compressByInner_eq`); importers `Sparse.lean`, `Sparse/Compressed.lean`, `Sparse/Operations.lean` → `Compressed.Dispatch`;
- `CsrMatrix.ToDense` → `CsrMatrix.Linear`, which also takes `CsrMatrix.Construct` (deleted; headed `CsrMatrix` through its linear pattern, two sections); `CscMatrix.ToDense` → `CscMatrix.Dispatch`. `Compressed.Linear` and `Compressed.Segment` keep their names. The folders now have `Compressed/{Dispatch,Formula,Kernels,KernelsSpec,Linear,Segment}`, `CsrMatrix/Linear`, `CscMatrix/Dispatch`.
- **Deviation: `CompressByInnerSpec` is not `KernelsSpec`; its facts are in `Formula.lean`.** `compressByInnerKernel` builds the pattern it returns from proofs of the facts of the sort (`stableSortOf_radixSortAt?`, `sorted_gather_of_sort`, which use `countOffsets_segment_iff_of_sort` and `outer_lt_of_sort` of the old `CompressByInnerSpec`). With the plan's order (`Kernels` before `KernelsSpec`) the definition could not use them, and with the old `Spec` as `KernelsSpec` before `Kernels` the kernel's own law would not be in it. So `Formula.lean` holds the formula, its laws under a stable sort (the old `CompressByInnerSpec`: `countOffsets_segment_iff_of_sort`, `outer_lt_of_sort`, `linear_eq_keptPositions_of_sort`, `eq_of_entries`) and the two sort facts; `Kernels.lean` imports it and has only the kernel; `KernelsSpec.lean` has the kernel's law. Import order `Formula ← Kernels ← KernelsSpec ← Dispatch`. This is the order of `Storage/Internal/IndexArray/`.

s10: `scripts/mv` on the folders and the `public import` rewrite of s7. Module names `NumLean.Sparse.Internal.SparseMatrixProduct.*` → `…Product.*` and `…BlockMatrixProduct.*` → `…BlockProduct.*`, with these file renames:
- `Product/`: `Kernels` → `RowKernels`, `KernelsSpec` → `RowKernelsSpec`, `Spec` → `FoldLaws` (`foldSegment_mul_eq_sum`, `foldInner_mul_eq_sum`); `RowDispatch`, `ScatterKernels`, `ScatterKernelsSpec`, `ScatterDispatch`, `MatrixKernels`, `MatrixKernelsSpec`, `MatrixDispatch` keep their names.
- `BlockProduct/`: `Kernels` → `RowKernels`, `Spec` → `FoldLaws`, `KernelsSpec` → `RowKernelsSpec` with `StepSpec` merged at its head (two sections, the component laws of the block step and the row kernel; `StepSpec.lean` deleted, its importers import `RowKernelsSpec`); `ExpandSpec` merged into `Expand` (two sections, the scalar entries and their dense tensor; `ExpandSpec.lean` deleted); `RowDispatch`, `ScatterKernels`, `ScatterKernelsSpec`, `ScatterDispatch` keep their names.
- Importers redirected: `Sparse.lean`, `Sparse/LinAlg.lean`, `Sparse/LinAlgLemmas.lean` (`ExpandSpec` → `Expand`). `Internal/SparseMatrixSymmetry/Dispatch.lean`, `Internal/SparseMatrixDiagonal/Dispatch.lean`, `Tensor/Internal/Compressed/SegmentLoop.lean`, `Sparse/LinAlg.lean`, `Tests/Sparse/{Product,BlockProduct}KernelsRun.lean` and the folders' own docstrings name the new folders and files. `Benchmarks/SparseBenchmark.lean`: the namespaces `Benchmarks.SparseBenchmark.SparseMatrixProduct` and `…BlockMatrixProduct` → `…Product` and `…BlockProduct` (the step's `git grep` covers `Benchmarks/`; no declaration of the library changes).

s11: `scripts/mv` of the folders `Sparse/Internal/SparseMatrixDiagonal/` → `Diagonal/`, `SparseMatrixSubmatrix/` → `Submatrix/`, `SparseMatrixSymmetry/` → `Symmetry/`; in `Diagonal/` and `Submatrix/` `Kernel.lean` → `Kernels.lean` and `KernelSpec.lean` → `KernelsSpec.lean`; in `Symmetry/` `Spec.lean` → `FoldLaws.lean` (the laws of the folds of `isSymmetric`/`symmetryDefect`). `Submatrix/Assembly`, `Dispatch`, `Formula`, `Rank`, `Segments` keep their names. Declarations are unchanged. `scripts/mv` does not rewrite `public import` lines, so the module names (`…Internal.SparseMatrix{Diagonal,Submatrix,Symmetry}.…`) and the docstring paths were rewritten by an exact-name substitution. Also, the benchmark namespace `Benchmarks.SparseBenchmark.SparseMatrixSelect` → `…Select` (`Benchmarks/SparseBenchmark.lean`), so that `git grep SparseMatrix` over `NumLean Tests Benchmarks scripts AGENTS.md` finds nothing.

Final file lists (`git ls-files | grep -E '/(Kernel|KernelSpec|Spec|StepSpec)\.lean$'` prints nothing in these folders):

- `Storage/Internal/IndexArray/`: Adjacent, Dispatch, Fit, Formula, Kernels, KernelsSpec, Raw, Storage, WithStorage.
- `Tensor/Internal/Compressed/`: Dispatch, Entry, Get, Kernels, KernelsSpec, SearchSegment, SegmentLoop.
- `Sparse/Internal/BlockProduct/`: Expand, FoldLaws, RowDispatch, RowKernels, RowKernelsSpec, ScatterDispatch, ScatterKernels, ScatterKernelsSpec.
- `Sparse/Internal/Compressed/`: Dispatch, Formula, Kernels, KernelsSpec, Linear, Segment.
- `Sparse/Internal/CooTensor/`: CompressDispatch, CompressFormula, Kernels, KernelsSpec, ToDenseDispatch, ToDenseFormula.
- `Sparse/Internal/CscMatrix/`: Dispatch. `Sparse/Internal/CsrMatrix/`: Linear.
- `Sparse/Internal/Diagonal/`: Dispatch, Kernels, KernelsSpec.
- `Sparse/Internal/Product/`: FoldLaws, MatrixDispatch, MatrixKernels, MatrixKernelsSpec, RowDispatch, RowKernels, RowKernelsSpec, ScatterDispatch, ScatterKernels, ScatterKernelsSpec.
- `Sparse/Internal/SparseVector/`: AxpyDispatch, Dot, Get, GetEntry, Kernels, KernelsSpec, MergeDispatch, MergeFormula, MergeKernels, MergeKernelsSpec, OfDenseDispatch, OfDenseFormula, Sorted, ToDenseDispatch.
- `Sparse/Internal/Submatrix/`: Assembly, Dispatch, Formula, Kernels, KernelsSpec, Rank, Segments.
- `Sparse/Internal/Symmetry/`: Dispatch, FoldLaws, Kernels, KernelsSpec.

s12: `NumLean/Storage/Internal/IndexArray/Fits.lean` → `Fit.lean` (`scripts/mv` and the `public import` rewrite of s7), importers `Storage.lean`, `Sparse/Internal/SparseVector/Get.lean`, `Tensor/Internal/Compressed/Get.lean`; the folder has `Adjacent`, `Dispatch`, `Fit`, `Formula`, `Kernels`, `KernelsSpec`, `Raw`, `Storage`, `WithStorage`. This replaces the `Fits` of 4(c): the name is the one spelling of the size predicates.

#### 4. Details settled in the phase

**(a) The grouping of `NumLean/Sparse/` (item 1).**

- The type files stay: `SparseVector.lean`, `CooTensor.lean`, `CsrMatrix.lean`, `CscMatrix.lean`, each with its `…Lemmas.lean`.
- `Compressed.lean` (+ lemmas) stays. It is the compressed layout read as sparse vectors, and it extends `CompressedPattern`/`CompressedLayout` of `Tensor/Compressed.lean`, so it cannot be a folder next to their core file in another topic.
- `SparseVectorPattern.lean`/`SparseVectorPatternLemmas.lean` become `SparseVector/Pattern.lean`/`SparseVector/PatternLemmas.lean`. This is the folder of the type `SparseVector`; it is a module below `SparseVector.lean` because internal files between the two import it.
- `Operations.lean` + `OperationsLemmas.lean` hold the sections 'Conversions between CSR and CSC' (all of `CsrCscConversion.lean`: `transpose`, `toCsc`, `toCsr`, `CscMatrix.ofDense`), 'The diagonal', 'Submatrices' and 'Symmetry'.
- `LinAlg.lean` + `LinAlgLemmas.lean` (named as `Tensor/LinAlg.lean`) hold the sections 'Products with scalar entries' (`SparseMatrixProduct.lean`) and 'Block products' (`BlockMatrixProduct.lean`).
- `Bridge/` is unchanged.
- There is no tier-1 folder `CsrMatrix/`: the API of CSR/CSC spans `CsrMatrix.lean`, `Operations.lean` and `LinAlg.lean` by level, as `Tensor`'s spans `Basic`, `Operations` and `LinAlg`.

**(b) The vocabulary of internal folders (item 2).**

1. The role names:
   - `Kernels.lean`: the compiled loops and kernels, with their `…Fit` size predicates.
   - `KernelsSpec.lean`: what the loops compute.
   - `Dispatch.lean`: the dispatch on the index storage (`…Array`, `…Inner`, the operation), with its cold `@[noinline]` formula branch and the equation `…_eq`.
   - `Formula.lean`: the logical definition when it is not in tier 1, with its laws.

   A file with a role name holds only that role.
2. In a folder with several kernel families, each family's files carry the family as a prefix (`RowKernels`, `ScatterKernelsSpec`, `MatrixDispatch`, `MergeFormula`). The bare names are for a folder's single family, or for what its families share.
3. An operation whose kernel, law and dispatch fit one short file is that one file, named after the operation, with no role word (`Get.lean`, `Submatrix/Assembly.lean`).
4. Every other file is named by its subject, a noun (`Rank`, `SearchSegment`, `SegmentLoop`, `WithStorage`, `Raw`, `FoldLaws` = the laws of the folds that tier 1 uses as definitions). There is no `Spec.lean`, no `StepSpec.lean`, no `Kernel.lean`, and no role word with another meaning.

**(c) The mapping per folder**, in the order of the steps.

- `Storage/Internal/IndexArray/`:
  - `Dispatch.lean` → `WithStorage.lean`.
  - `Predicates.lean` + `Search.lean` + the six cold `…Formula` definitions of `Kernels.lean` → `Formula.lean`.
  - `Kernels.lean` keeps only the loops.
  - New `KernelsSpec.lean` (the `…Kernel_eq` and loop theorems).
  - New `Dispatch.lean` (`Internal.foldl`, `map`, `isBounded`, `isSorted`, `isOffsetsValid`, `findSorted` with their equations).
  - `Adjacent`, `Fits`, `Raw`, `Storage` keep their names.
- `Tensor/Internal/Compressed/`: `Positions.lean` → `Dispatch.lean`; `PositionsSpec.lean` → `KernelsSpec.lean`; `Kernels`, `Entry`, `Get`, `SearchSegment`, `SegmentLoop` keep their names.
- `Tensor/Internal/GatherAt/`: `GatherAt.lean` → `Dispatch.lean`; `Spec.lean` → `KernelsSpec.lean`.
- `Sparse/Internal/SparseVector/`:
  - `ScatterSpec` → `KernelsSpec`, which also takes the compaction-kernel laws of `OfDenseSpec`.
  - The rest of `OfDenseSpec` → `OfDenseDispatch`.
  - `OfDense` → `OfDenseFormula`; `ToDense` → `ToDenseDispatch`; `AxpySpec` → `AxpyDispatch`.
  - `Merge` → `MergeKernels`; `MergeSpec` → `MergeKernelsSpec`; `Add` → `MergeFormula`.
  - `MergeDispatch`, `Kernels`, `Get`, `GetEntry`, `Dot`, `Sorted` keep their names.
- `Sparse/Internal/CooTensor/`:
  - `CompressKernel` is split: the kernel goes to `Kernels`, its laws to `KernelsSpec`.
  - `RunsSpec` → `KernelsSpec`, which also takes the scatter-add laws of `ToDenseSpec`.
  - The rest of `ToDenseSpec` → `ToDenseDispatch`.
  - `ToDense` → `ToDenseFormula`; `Compress` → `CompressFormula`.
  - `CompressDispatch` and `Kernels` keep their names.
- `Sparse/Internal/Compressed/`:
  - `CompressByInnerFormula` → `Formula`; `CompressByInnerSpec` → `KernelsSpec`.
  - `CompressByInner` is split into `Kernels` and `Dispatch`.
  - `Linear` and `Segment` keep their names.
- `Sparse/Internal/CsrMatrix/`: `Construct` + `ToDense` → `Linear`.
- `Sparse/Internal/CscMatrix/`: `ToDense` → `Dispatch`.
- `Sparse/Internal/SparseMatrixProduct/` → `Product/`: `Kernels` → `RowKernels`; `KernelsSpec` → `RowKernelsSpec`; `Spec` → `FoldLaws`.
- `Sparse/Internal/BlockMatrixProduct/` → `BlockProduct/`:
  - `Kernels` → `RowKernels`.
  - `KernelsSpec` → `RowKernelsSpec`, with `StepSpec` merged in.
  - `Spec` → `FoldLaws`.
  - `Expand` + `ExpandSpec` → `Expand`.
- `Sparse/Internal/SparseMatrixDiagonal/` → `Diagonal/`: `Kernel` → `Kernels`; `KernelSpec` → `KernelsSpec`.
- `Sparse/Internal/SparseMatrixSubmatrix/` → `Submatrix/`: the same two renames.
- `Sparse/Internal/SparseMatrixSymmetry/` → `Symmetry/`: `Spec` → `FoldLaws`.

A step that finds a file whose content does not fit its proposed name applies the rules and records the actual mapping in section 3.

**(d) The tests follow the grouping.**

- `Tests/Sparse/`:
  - `SparseMatrixProduct` → `Product`; `SparseMatrixProductRun` → `ProductRun`; `SparseMatrixProductKernelsRun` → `ProductKernelsRun`.
  - `BlockMatrixProduct{,Run,KernelsRun}` → `BlockProduct{,Run,KernelsRun}`.
  - `SparseMatrixDiagonalRun` → `DiagonalRun`.
  - `SparseMatrixSubmatrix{,Run}` → `Submatrix{,Run}`.
  - `SparseMatrixSymmetryRun` → `SymmetryRun`.
  - `SparseMatrixMathlib` → `Bridge`.
- `Tests/IR/`: `SparseMatrix{Product,Diagonal,Submatrix,Symmetry}IR` → `Sparse{Product,Diagonal,Submatrix,Symmetry}IR`; `BlockMatrixProductIR` → `BlockProductIR`.

**(e) Out of the scope of item 2.** These flat files keep their `<Op>…` names: `Tensor/Internal/CountOffsets*.lean`, `RadixSort*.lean`, `IndexArrayGather.lean`, `Storage/Internal/Scatter.lean`. They are not in an internal folder. `Storage/Internal/IndexArray/Raw.lean` keeps its name: its path is in `scripts/trusted_allowlist.txt`.

**(f) Names audited at s12 (item 3), and kept.** The audit covered every declaration of `NumLean/Sparse/`, the plan's declarations under `Storage/` and `Tensor/`, and the sparse tests: defs are `lowerCamelCase`, Props and structures `UpperCamelCase`, theorems `snake_case`; no theorem or def name has a history or layout word (`Tier`, `New`, `Old`, `Legacy`, `Compat`, `V2`, a phase or step number) after the renames of section 2; the conventional terms are those of `Tensor/LinAlg.lean` (`matVecMul`, `vecMatMul`, `matMul`, `nnz`, `transpose`, `diagonal`, `submatrix`). The size predicates now all end in `Fit` (`GetFit`, `CompactFit`, `DiagonalFit`, `SubmatrixFit`, `SegmentProductFit`, `MatrixProductFit`, `BlockProductFit`, `PositionsFit`, `CountFit`, `ScatterFit` in `SparseVector.Internal` and in `ArrayType`, `MergeFit`); `ArrayType.ScatterFit` and `SparseVector.Internal.ScatterFit` are in different namespaces and neither file opens both. Kept, with the reason:
- `IndexInteger.lt_of_mem_range'`: the prime is that of `List.range'`, as in Mathlib's `List.mem_range'`.
- `CompressedPattern.Internal.positionsCompiled`: it is the dispatch of `positions` compiled once as a function (`@[irreducible]` after its laws), not a second definition; the unprimed `positions` is the formula.
- `Tensor.radixSort?` on a `Buffer UInt64`: like its neighbour `Tensor.bucket?` (both take the keys as a `Buffer UInt64`).
- `Tensor.countOffsets` on an `IndexArray`: its placement is deferred by decision 9.
- `mapKernel32`/`mapKernel64` and `toBuffer64Wrapping`: the Phase 5 record settles them (the width is part of what the kernel is).
- `IndexArray.Internal.fits`, `IndexArray.Storage.fits`: verbs of the size test (the result is a `Bool` that calls `fitsWord`), not size predicates in the sense of the `…Fit` rule.
- `Internal.getCold` and `…Formula` (`@[noinline]` cold branches): `Cold` names the run-time role of the branch (the size rule of `WithStorage.lean`), as in the template.
- The history-narration search (`no longer|formerly|previously|used to|was the|is now|now in`) over the plan's files has two hits that are not narration: `Storage/Internal/IndexArray/Raw.lean:25` (`never used to define a logical value`) and nothing else; `Tests/IR/CompressedIR.lean` and `Tensor/Internal/BucketCertificate.lean` were reworded to say what the code is.

#### 5. The rubric

Checks of `ai/skills/code-structure/SKILL.md` on `NumLean/Sparse/` and on the plan's tier-1/2 files elsewhere (`Storage/IndexArray*`, `IndexInteger*`, `Scatter*`, `Tensor/Compressed*`, `RadixSort*`, and the plan's declarations in `Tensor/Indirect*`, `Operations*`, `Lookup*`). Checks 1 to 11 and 14 are s14; 15 is s13; 12 and 13 are s19, which also ran check 14 again (section 6).

1. **Pass.** The tier-1 files have no theorem except `@[csimp]` lemmas and side conditions, each named `Lemmas.…`, documented and now listed in the module docstring (`Compressed`, `CooTensor`, `LinAlg`, `Operations`, `SparseVector` and `Tensor/Operations` got a closing paragraph that names them; `CsrMatrix`, `CscMatrix`, `SparseVector/Pattern`, `Storage/IndexArray`, `Tensor/Compressed` and `Tensor/Indirect` already did). Docstrings added to `Compressed.Lemmas.{sorted_linear, bounded_linear, bounded_div_linear}`, `Tensor.Compressed.Lemmas.start_add_segmentLength_le`, `IndexArray.Lemmas.{isBounded, isSorted, isOffsetsValid}_eq_true_iff` and `SparseVector.Lemmas.Pattern.union_eq_unionImpl`.
2. **Pass, with three reasons.** `Storage/Scatter.lean` holds two functions (`scatterBlocks`, `scatterAddBlocks`) because it cannot be a section of `Storage/IndexInteger.lean` (its loops in `Storage/Internal/Scatter.lean` import `IndexIntegerLemmas`) nor of `Interface/ArrayType.lean` (the storages import it). `Tensor/RadixSort.lean` holds one function (`radixSort?`) because its kernel imports `Tensor/IndirectLemmas.lean`, so it cannot be a section of `Tensor/Indirect.lean`. Every other tier-1 file of the scope has at least six definitions (`Sparse/SparseVector/Pattern.lean` and `Storage/IndexInteger.lean` six, the others more).
3. **Pass, with one reason.** One level per file: `SparseVector` and its `Pattern`; `CooTensor`; `CsrMatrix`, `CscMatrix`; `Operations` (the operations on the formats, four sections); `LinAlg` (the products, two sections); `Bridge/` (tier 2). `Sparse/Compressed.lean` extends the types `CompressedPattern` and `CompressedLayout` of `Tensor/Compressed.lean` with `SparseVector`, across topics, so it cannot be a folder next to the core file. Several files of one type are in a folder named after it (`Sparse/SparseVector/`), with no run of prefixed names.
4. **Pass.** Every public `def`, `abbrev`, `structure` and `class` of the tier-1 files of the scope has a docstring (a scan of the declarations found none without one). The module docstrings list the functions and say where the theorems are; the scan for definitions that the docstring does not name finds only `getCold` (the cold branch of `getImpl`, named in `getImpl`'s docstring), and `pattern`, `decideEq`, `ofValid` and `transposeBlocks`, which are now named.
5. **Pass.** The largest files are `Sparse/OperationsLemmas.lean` (456 lines), `Tensor/OperationsLemmas.lean` (528) and `Tensor/Operations.lean` (515); none is near 1000 lines; `scripts/lint-layout.sh` lists no file over 1000 lines (sections 1 and 2 print `(none)`).
6. **Pass, with one reason.** Every theorem about a sparse type is in `T.Lemmas` (check 14 below). The theorems about the classes `IndexInteger` and `ArrayType` (`IndexIntegerLemmas.lean`, `Storage/ScatterLemmas.lean`: `IndexInteger.toNat_usize`, `IndexInteger.size_map`, `ArrayType.get_scatterBlocks`, …) are directly under the class namespace, as in `Interface/ArrayTypeLemmas.lean` (not part of the plan): a class has no value `x` whose dot completion they would clutter (the loops `IndexInteger.foldRange` and `ArrayType.scatterBlocks` are in the same namespace), and the rule keeps "lemmas stated about another type in that type's namespace" (`HasFlatRepr.getElem_toVector_tensor`). Moving them into `IndexInteger.Lemmas` and `ArrayType.Lemmas` would rewrite the opens of the kernel proofs of three folders for no gain in completion.
7. **Pass.** Each tier-1 file of the scope has its lemma file (`SparseVectorLemmas`, `SparseVector/PatternLemmas`, `CooTensorLemmas`, `CompressedLemmas`, `CsrMatrixLemmas`, `CscMatrixLemmas`, `OperationsLemmas`, `LinAlgLemmas`, `Storage/IndexArrayLemmas`, `IndexIntegerLemmas`, `ScatterLemmas`, `Tensor/CompressedLemmas`, `RadixSortLemmas`, `IndirectLemmas`, `OperationsLemmas`, `LookupLemmas`), and no theorem is elsewhere except in `Internal/` proofs and the proof obligations of check 1.
8. **Pass.** Each lemma file's docstring names its main lemmas (a scan: every file names between a half and all of its theorems; the files with the fewest, `Storage/IndexIntegerLemmas` and `Sparse/Bridge/PosDef`, name the loop and bridge statements and group the rest by theme). No lemma file is near 2000 lines.
9. **Pass.** Each declaration is in the lowest folder whose concepts it uses: `IndexArray`, `IndexInteger` and the scatter of blocks in `Storage/`; the compressed layout and the gathers in `Tensor/`; the sparse types and their operations in `Sparse/`. `Tensor.countOffsets` takes an `IndexArray`, and its placement in `Tensor/Indirect.lean` is deferred by decision 9; `Tensor.radixSort?` is next to `Tensor.bucket?` (the 4(f) list).
10. **Pass, with two reasons.** Every data instance of the sparse types (`GetElem`, `Zero`, `SMul`, `Neg`, `Add`, `Append`, `VMul`, `Decidable`) is in its public file. The class `IndexArray.IndexWord` and its two instances (`UInt32`, `UInt64`) are in `Storage/Internal/IndexArray/Storage.lean`, because `IndexArray.Storage.set` needs them below the type, which is declared there; the public `ofBuffer`/`toBuffer` of `Storage/IndexArray.lean` use them (a data class declared in an internal file, kept from Phase 6). The remaining instances in `Internal/` are `Decidable` instances of the internal size predicates (`ScatterFit`, `MergeFit`, `CompactFit`, `SegmentProductFit`, `MatrixProductFit`, `BlockProductFit`, `SubmatrixFit`, `DiagonalFit`, `PositionsFit`, `CountFit`) and of the bucket certificates; they decide predicates that are themselves in `Internal/`.
11. **Pass.** The tier-1 files have no `unsafe`, `@[implemented_by]` or `@[extern]`; `getImpl`, `toDenseImpl`, `…Impl` are one call into `Internal/` (with the size test of the dispatch and the cold branch `getCold`). `scripts/lint-layout.sh` section 3 (proofs over 25 lines outside `Internal/`) lists no declaration of the scope; no definition body or proof in a tier-1/2 file of the scope has more than 40 lines apart from the three instances of the class `IndexInteger` (48 to 56 lines of fields and laws, public data instances).
12. **Pass.** `lake build NumLeanAll Tests` at the head of s19 (`7cc70904`): `Build completed successfully (8458 jobs).`; the output has no `warning:` line and no error; its 112 `info:` lines are the baseline's (the instance traces of `Tests/Algebra/VectorSpaceDiamonds.lean` and `Tests/Mathlib/AdjointSpace.lean`). The build includes the twenty IR tests of `Tests/IR/` (all imported by `Tests.lean`). Section 6 quotes the output.
13. **Pass.** `scripts/fix-imports.sh` exits 0 and `git status` shows no change after it; `diff <(scripts/lint-layout.sh --agents) AGENTS.md` is empty. Section 6 quotes the commands.
14. **Pass.** The script of the rubric, run from a file outside the repository (`import NumLean`, `lake env lean` in the repository; run again in s19 with the same output), for the twelve namespaces of the step, printed:
```
NumLean.SparseVector: []
NumLean.SparseVector.Pattern: [NumLean.SparseVector.Pattern.bounded, NumLean.SparseVector.Pattern.sorted]
NumLean.CooTensor: [NumLean.CooTensor.bounded]
NumLean.CsrMatrix: []
NumLean.CscMatrix: []
NumLean.CompressedPattern: [NumLean.CompressedPattern.getElem_pointers_last, NumLean.CompressedPattern.sorted, NumLean.CompressedPattern.pointersValid, NumLean.CompressedPattern.bounded]
NumLean.CompressedLayout: []
NumLean.IndexArray: []
NumLean.IndexArray.Sorted: []
NumLean.IndexArray.Bounded: []
NumLean.IndexArray.OffsetsValid: [NumLean.IndexArray.OffsetsValid.size_pos, NumLean.IndexArray.OffsetsValid.getElem_le_getElem_succ, NumLean.IndexArray.OffsetsValid.getElem_zero, NumLean.IndexArray.OffsetsValid.getElem_le]
NumLean.Tensor.StableSortOf: [NumLean.Tensor.StableSortOf.monotone, NumLean.Tensor.StableSortOf.stable, NumLean.Tensor.StableSortOf.injective]
```
All of them are the `Prop` fields of the structures `SparseVector.Pattern`, `CooTensor`, `CompressedPattern`, `IndexArray.OffsetsValid` and `Tensor.StableSortOf` (`structure … : Prop where` or fields of a data structure); there is no other theorem directly under a sparse type. The same script over every theorem of the scope's modules (not under `Lemmas` or `Internal`) finds besides the fields only the generated lemmas (`mk.inj`, `mk.injEq`, `mk.sizeOf_spec`, `congr_simp`, `eq_def`, `Tensor.offsetsValid_iff`, `LookupMap.valid_iff` of `@[mk_iff]`) and the theorems of the classes `IndexInteger` and `ArrayType` of check 6.
15. See the paragraph below (s13): 174 → 16 hits, the 16 being `CooTensor X (I × J)`.

**Check 15, types written `R^[…]` and `R^⟦…⟧` (s13).** The measure is `grep -nE 'Tensor [^ ]+ \((Fin|[A-Za-z]+ ×)|SmallTensor [A-Za-z]+ h\(|Tensor \(SmallTensor'` over the tier-1 and tier-2 files of `NumLean/Sparse/` (`SparseVector`, `CooTensor`, `Compressed`, `CsrMatrix`, `CscMatrix`, `Operations`, `LinAlg`, `Bridge/Matrix`, with their lemma files) and `Tensor/{Compressed,Indirect,Operations}{,Lemmas}.lean` (the files of the step that contain a hit; `Storage/` and `Tensor/{RadixSort,Lookup}` had none). Before: 174 hits in 20 files. After: 16, all of the form `CooTensor X (I × J)`, which the unanchored pattern matches inside the name `CooTensor` (the step says it is not a hit): the index type of a `CooTensor` is a product of two index types, and `CooTensor` has no notation. 158 lines are rewritten with the library notation, in code and docstrings: `Tensor X (Fin k)` → `X^[k]`, `Tensor X (I × J)` → `X^[I, J]`, `Tensor X (Fin m × J)` → `X^[m, J]`, `SmallTensor R h(m, n)` → `R^⟦m, n⟧`, `Tensor (SmallTensor R h(n)) J` → `R^⟦n⟧^[J]` (no parentheses needed), and `CsrMatrix R^⟦m, n⟧ I J` for a block matrix. The notation elaborates to the same terms; no statement or proof changed. All of it builds (`lake build NumLeanAll Tests sparseBenchmark`, no new warning). Three files needed `public import NumLean.Tensor.Notation`, because the notation is in that module: `Tensor/Compressed.lean`, `Tensor/Indirect.lean`, `Tensor/Operations.lean` (no import cycle: the notation modules do not import them).
Kept, with the reason:
- `Tensor X J` and `Tensor X I` over a bare index variable (as `Tensor/Basic.lean`), and `Tensor (Tensor X J) I` of `Tensor.curry`/`uncurry` (`Tensor/Operations.lean`, `OperationsLemmas.lean`): not hits of the measure, and `X^[J]^[I]` would hide that this is the curried view of `X^[I, J]`.
- The docstring of `LinAlg.lean` that said `Tensor _ (Fin nJ)` for a tensor of blocks now says "a tensor of blocks over `Fin nJ`" (`_^[nJ]` is not a form of the notation).

#### 6. Outputs

(Appended by the steps.)

s15 (item 4: the README, the umbrellas, `AGENTS.md`, the lint script).
- `NumLean/README.md`, `# Sparse formats`: 57 lines before, 34 now (heading and blank lines included): the files with their lemma files and sections, the index arrays, the element access, the shared machinery, the kernel rule, the internal family (`Kernels`, `KernelsSpec`, `Dispatch`, `Formula`, family prefixes, subject names), tests and benchmarks. The details that the module docstrings have (the `IndexWord` class, the segment walk, the lemma namespaces, the benchmark baselines) are not repeated. The `Sparse/` bullet of `## The folders` names `Operations` and `LinAlg`; the `Storage/` and `Tensor/` bullets named no moved file.
- Umbrellas: `Sparse.lean` describes the `Internal/` folders and the role names; `Storage.lean` lists `Scatter.lean` and `ScatterLemmas.lean`; `Tensor.lean` names `transposeBlocks`, `gatherAt`, `countOffsets` and `StableSortOf`. Every backticked `….lean` path of the sparse, storage and tensor files, the README and the lint script resolves to an existing file (a scan), except the paths of the downstream package SciLeanFEM in `Tests/Sparse/{Bridge,Submatrix}.lean` and the example `Foo/Bar.lean`.
- `scripts/lint-layout.sh` names no sparse path; its topic list has `Sparse`, `Bridge/` is a tier-2 folder, and `Sparse/SparseVector/` is now the third example of a type folder next to `Index/HTuple/` and `Storage/HasFlatRepr/`. `scripts/lint-layout.sh` exits 0 with no README or AGENTS line; `scripts/lint-layout.sh --agents` reproduces `AGENTS.md`; `scripts/fix-imports.sh` changes nothing.
- The old names of section 3 (the modules and paths of `SparseVectorPattern`, `CsrCscConversion`, `SparseMatrix{Diagonal,Submatrix,Symmetry,Product}`, `BlockMatrixProduct`, `StepSpec`, `ExpandSpec`, `IndexArray/{Predicates,Search,Fits}`, `Compressed/{Positions,PositionsSpec}`, `GatherAt/{GatherAt,Spec}`, `SparseVector/{ScatterSpec,OfDenseSpec,AxpySpec,MergeSpec,OfDense,ToDense,Merge,Add}`, `CooTensor/{RunsSpec,CompressKernel,ToDenseSpec,ToDense,Compress}`, `CompressByInner{,Spec,Formula}`, `CsrMatrix/{Construct,ToDense}`, `CscMatrix/ToDense`, `Kernel`/`KernelSpec` of `Diagonal` and `Submatrix`, `Symmetry/Spec`) were searched with `git grep` over `NumLean/`, `Tests/`, `Tests.lean`, `Benchmarks/`, `scripts/`, `AGENTS.md` and `ai/skills/`: no hit. In section 3 the final file list of `Storage/Internal/IndexArray/` now says `Fit`, as renamed in s12.
- `lake build NumLeanAll Tests` builds (8458 jobs, no new warning); `python3 -I scripts/check_trusted.py` exits 0.

s16 (final gated benchmark runs; Rules 6 and 10).
- Commit `991dfbf7` (the head of s15, clean worktree; no kernel body changed in Phase 7, only files and names, so the IR is that of the Phase 6 head `49690ba7` / `2053012`). Harness: `scripts/bench_sparse.sh <benchmark> --rounds 8 --cpu 11` with `GATE_TRIES=400`, so that a round waits for the gate (the pinned core idle, load below 6) for up to about an hour instead of 40 tries. A first attempt with the default 40 tries ran `spmv` ungated (rounds 0 and 1 `UNGATED`: other jobs on the machine kept cpu 10 at 17 to 48 %); I stopped it before it wrote a line, so no ungated line is in `perf/kernels/`. One new line per file, each `gated: true`, 8 of 8 rounds, `dirty: false`, load_max 4.63 (`spmv`), 3.56 (`bsrmv`), 2.91 (`select`), 15.65 (`access`: the maximum is a load reading while the gate was waiting; the loads of the 8 passing gates are 2.3 to 4.9, all rounds were gated). Medians lean / C (ms; `access` in ns per read, `csr_elem_matvec` per loop):
- `spmv` (limit 1.5, holds): matvec laplace5 i32 1.288 (5.58 / 4.35), i64 1.325 (6.39 / 4.83); vecmat laplace5 i32 1.467 (7.82 / 5.36), i64 1.474 (8.62 / 5.84); matvec random10 i32 1.089, i64 1.065; vecmat random10 i32 1.023, i64 0.975. The vecmat laplace5 ratios are the highest gated ones so far (earlier gated 1.13 to 1.40, `2053012` 1.33) but under 1.5; the Lean times (7.8 / 8.6 ms) lie inside the earlier range (5.7 to 8.1 ms, the ungated 8.3), the C time (5.4 ms) is in the fast half of its range (4.0 to 6.9), so the rise is the C side; no rerun is needed under Rule 10 because no limit is exceeded.
- `bsrmv` (limits: matvec 1.6, vecmat 1.5; hold): matvec i32 1.580 (36.6 / 24.3), i64 1.500 (38.7 / 25.9); vecmat i32 1.320 (34.5 / 27.7), i64 1.474 (40.5 / 28.2). Phase 5 head `84b99ea`: matvec 1.54 / 1.60 and 1.46 / 1.51, vecmat 1.21 / 1.24 and 1.40 / 1.37; `2053012`: matvec 1.50 / 1.58 and 1.44 / 1.51. The Lean times (36.6 and 38.7 ms) equal those of `84b99ea` (36.5 / 36.7 and 38.0 / 38.6).
- `select` (Rule 6, decision 6: over 1.5 as in every earlier line, no regression): diagonal i32 1.924 (5.64 / 3.15), i64 1.640 (5.85 / 3.87); submatrix free-free i32 1.905 (37.2 / 21.5), i64 1.968 (45.5 / 22.3); free-fixed i32 1.768 (14.4 / 7.73), i64 1.662 (15.1 / 9.00). The gated lines before (Phase 1 `4ff31fe7` to Phase 6 `2053012`) span diagonal 1.53 to 2.16, free-free 1.65 to 2.16 (i32) and 1.78 to 1.99 (i64), free-fixed 1.55 to 1.80 (i32) and 1.50 to 1.64 (i64); every ratio now lies inside its range except `submatrix_fc_i64` at 1.662 against 1.64 (0.02, noise). The Lean times (5.6, 5.9, 37.2, 45.5, 14.4, 15.1 ms) are at or below the earlier ones (5.9 to 7.9, 6.2 to 7.9, 37.8 to 48.7, 39.4 to 47.8, 11.9 to 14.4, 12.9 to 15.8), so the harness exit code 1 is the known over-budget status of decision 6, not a finding.
- `access` (limits as re-baselined in Phase 6, all hold): `csr_get_random` i32 1.730 (70.1 / 42.0 ns), i64 1.443 (79.7 / 53.2 ns) against 1.9 and 1.7; `spvec_get_random` i32 1.000, i64 0.953 against 1.5; `csr_elem_matvec` i32 2.940 (25.5 / 8.82 us), i64 2.857 (24.6 / 8.55 us) against 3.3; `csr_matvec` i32 1.180, i64 1.334 against 1.5. All are at or below the Phase 5 and Phase 6 ranges (1.73 to 1.86, 1.50 to 1.71, 3.0 to 3.18).

Budgets re-baselined (Phase 7): none. No limit was exceeded in the gated runs, so Rule 10 did not start (no rerun, no comparison with `49690ba7`, no new regression-check line); the budget files are unchanged.

s19 (closing: the full checks of the exit criterion, at the head of the step, `7cc70904`; the tree is clean, the only differences of the step are in this note).

- `lake build NumLeanAll Tests`: `Build completed successfully (8458 jobs).` (incremental: the modules were built by s15; the replayed log has 112 `info:` lines of the instance-diamond and `AdjointSpace` tests, 0 `warning:` lines and no error). This builds the twenty IR tests of `Tests/IR/` with their assertions.
- `lake test`: builds the test executable (12668 jobs, which compile the run-time test modules of `Tests/Sparse/`, `Tests/IR/` and the others) and runs it, exit 0. The last lines: `Complex64 native kernels: max relative diff 0.000000 (bit-exact: true), tolerance 4 * 2^-52`, `slice range ops tests passed`, `copySlice contiguous tests passed`, `Buffer tests passed`, `BlockLayoutTests: passed`, `BlockProductTests: passed`, `BlockProductKernelsTests: passed`, `tests done!`.
- `scripts/lint-layout.sh`: exit 0. Part 1 (tier-1 files over 1000 lines) `(none)`, part 2 (tier-2 files over 1000 lines) `(none)`, part 5 (modules without a module docstring) `(none)`, part 6 (trusted run-time code against the allow-list) `(none)`. Part 4 gives `Sparse 8 2233 2406 10855` (tier-1 files, tier-1 lines, tier-2 lines, internal lines), `Storage 13 2152 2087 5222`, `Tensor 17 3615 3716 4793` and, for the library, 132 tier-1 files and 22028 tier-1 lines. Part 3 lists 17 proofs of more than 25 lines outside `Internal/`, all in files of master (`Index/HTuple`, `Interface/Spec`, `Loop`, `Rounding`, `Scalar/AdaptiveFloat`, `SmallTensor/LinAlgLemmas`): none is in `NumLean/Sparse/`, `Storage/` or `Tensor/`, and in the ten files that it names the plan changed only `SmallTensor/LinAlgLemmas.lean` (three lemmas of at most 7 lines each; the listed `cofactorFn_eq` at line 668 is master's). `git diff --name-status a22b96a HEAD -- NumLean ':!NumLean/Sparse' ':!NumLean/Sparse.lean'` lists the 75 files of the plan outside `NumLean/Sparse/`, so no size, tier or long-proof line concerns a file of the plan.
- `scripts/fix-imports.sh`: exit 0, and `git status --short` prints nothing after it. `diff <(scripts/lint-layout.sh --agents) AGENTS.md`: empty (`AGENTS.md` reproduced, no change in this step).
- `python3 -I scripts/check_trusted.py`: exit 0; the trusted sites are those of `scripts/trusted_allowlist.txt` (among them `NumLean/Storage/Internal/IndexArray/Raw.lean: unsafe=1, unsafeCast=1`); the plan added none.
- The plan-reference grep of Rule 9, `git grep -n -i -E "ai/notes|decision [0-9]|phase [0-9]|gap entry|NumLeanSparse|sparse package|rule [0-9]|section [0-9]" -- NumLean Tests Benchmarks scripts`: prints nothing (the allow-list is empty).
- The script of check 14 (`/tmp/p7checks/Check14.lean`, outside the repository: `import NumLean`, a `MetaM` `#eval` over the theorems directly under the twelve namespaces, run by `lake env lean` in the repository). Output, the same as in s14: `NumLean.SparseVector: []`, `NumLean.SparseVector.Pattern: [bounded, sorted]`, `NumLean.CooTensor: [bounded]`, `NumLean.CsrMatrix: []`, `NumLean.CscMatrix: []`, `NumLean.CompressedPattern: [getElem_pointers_last, sorted, pointersValid, bounded]`, `NumLean.CompressedLayout: []`, `NumLean.IndexArray: []`, `NumLean.IndexArray.Sorted: []`, `NumLean.IndexArray.Bounded: []`, `NumLean.IndexArray.OffsetsValid: [size_pos, getElem_le_getElem_succ, getElem_zero, getElem_le]`, `NumLean.Tensor.StableSortOf: [monotone, stable, injective]`: the `Prop` fields of the structures, no theorem under a sparse type. (Started from `/tmp`, `lake env` takes another toolchain and fails with an olean header error; from the repository directory it works.)
- Benchmarks: s16 (above), at `991dfbf7`, the last commit that changed code: `spmv` and `bsrmv` within their limits, `access` within the limits of Phase 6, `select` over 1.5 as in every earlier line with no regression beyond noise (Rule 6); no limit was exceeded, so Rule 10 did not start and no budget was re-baselined.
- The downstream record: section 1 of the Phase 3 record has 117 library and 51 test lines, section 2 has 741 lines (528 renamed, 213 deleted; the 686 unchanged names are counted, not listed), section 3 names the final modules and has the 68 rows of the SciLeanFEM names; their checks are in the records of s17 and s18 of this phase (every target is a file at `HEAD`, every name resolves in `NumLean`).

#### 7. Lines

Item 6. The counts are `wc -l` (the number of newline characters) of the files of the tree at two commits: before Phase 4, the gate commit of Phase 3 (`010fb117`, merge base with master `6ed62afb`, `git merge-base 010fb117 master` = `6ed62afbfc72d4495978f8d575d152614169cbfd`), and now (`7cc70904`, the head of s19; `git merge-base HEAD master` = `a22b96a6718e928a3052604222c4d92059d33fdc`, the tip of master, since the port of decision 11 merged master). A script outside the repository (`/tmp/p7count/count.py`) lists the files with `git ls-tree -r --name-only <commit> -- <paths>` and counts them with `git cat-file --batch` (the same as `git show <commit>:<file> | wc -l`); the totals were cross-checked on the worktree with `find NumLean/Sparse -name '*.lean' -print0 | xargs -0 cat | wc -l` (15494, plus 110 for `NumLean/Sparse.lean`) and the same for `Tests/` (32770 plus 266 for `Tests.lean`). Tiers are those of `scripts/lint-layout.sh`: tier 3 is below `Internal/`, tier 2 is `*Lemmas.lean` or below `Bridge/`, tier 1 is the rest; the umbrella `NumLean/Sparse.lean` is counted apart. "Elsewhere" is a file below `NumLean/` (not `Sparse/`) that exists at the commit and not at its merge base with master, and "added to master's files" is the sum of `git diff --numstat -M0 <base> <commit> -- NumLean ':!NumLean/Sparse' ':!NumLean/Sparse.lean'` over the files of status `M`; the same two counts for `Tests/` and `Tests.lean`.

| | before Phase 4 (`010fb117`) | now (`7cc70904`) |
|---|---|---|
| **1. `NumLean/Sparse/`, total** | 15754 lines, 84 files | 15604 lines, 79 files |
| tier 1 (types and operations) | 2672 lines, 12 files | 2233 lines, 8 files |
| tier 2 (lemma files, `Bridge/`) | 697 lines, 6 files | 2406 lines, 10 files |
| tier 3 (`Internal/`) | 12273 lines, 65 files | 10855 lines, 60 files |
| umbrella `NumLean/Sparse.lean` | 112 lines | 110 lines |
| **2. What the plan added elsewhere in `NumLean/`: files** | 6901 lines, 35 files | 8146 lines, 43 files |
| of which `Storage/` | 2783 lines, 10 files | 4034 lines, 16 files |
| of which `Tensor/` | 3381 lines, 19 files | 3791 lines, 21 files |
| of which `Interface/`, `Index/`, `SmallTensor/`, `Mathlib/` | 737 lines, 6 files | 321 lines, 6 files |
| lines added to master's files below `NumLean/` | +1237 −21 in 26 files | +1473 −100 in 31 files |
| other code of the plan (`Benchmarks/`, `scripts/`, the C baselines) | 1514 lines, 8 files | 2073 lines, 8 files |
| **3. `Tests/`: the plan's test files** (and `Tests.lean`) | 7814 lines, 53 files | 8432 lines, 53 files |
| lines added to master's test files | +55 −1 in 2 files | +97 −7 in 7 files |
| `Tests/Sparse/` | 7606 lines, 51 files | 4076 lines, 25 files |
| the whole of `Tests/` and `Tests.lean` | 31961 lines, 200 files | 33036 lines, 204 files |

What the numbers say. `NumLean/Sparse/` is 150 lines smaller (15754 → 15604) and has five files fewer: the theorems moved from tier 1 to tier 2 (2672 → 2233 lines in tier 1, 697 → 2406 in tier 2, with the lemma files for every type) and the internal code shrank by 1418 lines (12273 → 10855, after Phases 4 to 6: the duplicate lemmas, the loops written once, the one model of `add`, the pass-through wrappers). What the plan keeps outside `Sparse/` grew by 1245 lines (6901 → 8146), mostly `Storage/` (2783 → 4034: `IndexArray`, `IndexInteger`, the scatter and their internal files) and `Tensor/` (3381 → 3791: the compressed layout, the gathers, the radix sort, `transposeBlocks`); the lines of the plan in master's files rose from 1237 to 1473 (the plan's definitions and lemmas in master's files, among them `Tensor/`, `SmallTensor/` and `Buffer`, and the port of decision 11). In total the plan's library code (`Sparse/` plus the new files plus the lines added to master's files) is 23892 lines before Phase 4 and 25223 now. The sparse tests dropped from 51 files (7606 lines) to 25 files (4076 lines) because Phase 4 moved the tests of `IndexArray`, the gathers, the compressed layout and the IR tests to the folders of what they test (`Tests/Storage/`, `Tests/Tensor/`, `Tests/IR/`, `Tests/SmallTensor/`); the plan's test files are 7814 → 8432 lines, and `Tests/` grew from 31961 to 33036 lines, of which 457 come from master's own test files since `6ed62afb` and the lines the plan added to them.
