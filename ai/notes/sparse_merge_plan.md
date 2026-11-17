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
7. **Mathlib is never compiled** (no `lake clean`, `lake update`, no edits under `.lake`). The two new Mathlib
   imports of `SparseMatrixMathlib` (`Mathlib.LinearAlgebra.Matrix.Symmetric`, `Mathlib.LinearAlgebra.Matrix.PosDef`)
   are in the cache.
8. **Trusted code:** the sparse code adds no `implemented_by`, `extern`, `unsafe`, `unsafeCast` or `lcProof`
   beyond the 2 allowed sites; `scripts/check_trusted_sparse.py` (Phase 1) checks it on `NumLean/Sparse/` and
   whatever Phase 2 moves out of it.

## Phase 1: Plain copy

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

## Phase 2: The gap entries

Work through `ai/notes/sparse_merge_gaps.md` and the target table of the merge section. The table is written at
the pin's C5d layout, which is the layout of master; recheck each target file exists, and where the int-index
plan added an equivalent (e.g. in `Index/`, `Loop/`, `Storage/`), use it.

1. Shared infrastructure moves out of `NumLean/Sparse/` with `scripts/mv`: `IndexArray` (+ lemmas, internal
   files) to `Storage/IndexArray.lean`, `IndexInteger` to `Storage/IndexInteger.lean`, `CompressedPattern`,
   `CompressedLayout` and the compressed folds to `Tensor/Compressed.lean` (the folds keep `@[specialize]`).
2. Each generic helper moves to its target file (`Loop/Internal/RcoNative.lean`, `Storage/BufferOps*.lean`,
   `Interface/ArrayType*.lean`, `Tensor/{Gather,Ragged,Bucket,Lookup,Basic,Transpose}.lean`,
   `Index/Instances/IndexType.lean`, `SmallTensor/…`, `Mathlib/Data/Fin/Foldl.lean`, `Mathlib/Data/UInt.lean`, …)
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
IR tests, `check_trusted_sparse.py` pass; the benchmarks whose kernels moved are rerun within budget.

## Phase 3: Documentation and close

- `NumLean/README.md` gets a short section on sparse formats (what exists, where); the module docstrings of
  `NumLean/Sparse/` and of the moved files name NumLean paths, not NumLeanSparse ones; `AGENTS.md` matches
  `scripts/lint-layout.sh --agents`.
- The package's plan notes are copied for reference as `ai/notes/sparse_first_pass_plan.md`,
  `ai/notes/sparse_fem_support_plan.md` and `ai/notes/sparse_kernel_definitions_plan.md`, each with a
  `Workflow-archived: merged from NumLeanSparse 2026-11-17, kept as a record` line so that they are not run.
- The record of this plan lists, for downstream: the module mapping (from Phase 1, updated by Phase 2's moves),
  every renamed or deleted declaration, and what SciLeanFEM's bump needs (import `NumLean` or `NumLean.Sparse.*`
  instead of `NumLeanSparse.*`).

**Exit criterion:** `lake build NumLeanAll Tests`, `lake test`, `scripts/lint-layout.sh` pass; README section and
docstrings checked by the gate; the downstream mapping is complete.
