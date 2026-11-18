# FEM support: diagonal, submatrix, symmetry, the bridge to Mathlib (2026-11-16)

Workflow-archived: merged from NumLeanSparse 2026-11-17, kept as a record

Third plan of NumLeanSparse, after `sparse_first_pass_plan.md` and `kernel_definitions_plan.md`. SciLeanFEM still
has its own square CSR matrix (`SciLeanFEM/Assembly/Types.lean`, `Assembly.CSR`, marker `GAP(S1)`), with the
operations in `SciLeanFEM/Assembly/Internal/Impl/CSR.lean` and about 1.4k lines of proofs in
`SciLeanFEM/Assembly/Internal/Spec/{CSR,OfTriples,Eliminate,Solve}.lean`. Sparse matrix building blocks do not belong
in SciLeanFEM. This plan adds what NumLeanSparse is missing for SciLeanFEM to drop its CSR: `diagonal`, a submatrix by
index maps (Dirichlet elimination), a symmetry check, and the bridge to Mathlib's `Matrix`. After this plan the package
merges into NumLean, and SciLeanFEM switches to `CsrMatrix` in its own plan.

Read the SciLeanFEM files above (read-only, `~/scilean/SciLeanFEM`) to see the use. Do not edit SciLeanFEM.

Base: master after the bump to NumLean `edd7fb8` (C5 done: `SmallTensor`, the C5d module layout, the umbrella
`import NumLean`). The pin never changes from a step. Never `lake update`, never `lake clean`, never build Mathlib.
Read `AGENTS.md` first: it binds you, in particular the template of `kernel_definitions_plan.md` (`## The template`):
a public operation is a one-line call of its `Internal/` kernel, its meaning a theorem below it, then
`attribute [irreducible]`; no `implemented_by`, `lcProof` or `unsafe` (`scripts/check_trusted.py`); one `USize.size`
comparison per call outside the loops; an IR check through `DispatchCheck.lean` for every new dispatch.

**Out of scope:** solvers, preconditioners, residuals (SciLean `LinearAlgebra`), a fixed-pattern scatter-add for
re-assembly (later plan), sparse × sparse products, reordering, SuiteSparse.

## Owner decisions (2026-11-16, fixed)

1. **Scope: the core four.** `diagonal`, submatrix by index maps, symmetry check, Mathlib bridge. Nothing else.
2. **The merge into NumLean follows the split rule** (the recommendation of `## Comparison` in
   `kernel_definitions_plan.md`): this package keeps kernels as definitions; NumLean keeps C5d rule 3 for foreign
   code. So new code here follows the template, no exceptions.
3. **No SciLean dependency.** Statements about the inner product of `ℝ^[n]` (SciLean's) stay in SciLeanFEM; this
   plan states the Mathlib side (`Matrix`, `Matrix.mulVec`, `dotProduct`, `Matrix.IsHermitian`, `Matrix.PosDef`) and
   whatever NumLean has (`Tensor.matrixEquiv`, `Tensor.toRealMatrix`, `matrixEquiv_mulVec`). Reuse them; do not
   define a second `toMatrix` on dense tensors.

## Rules

1. Kernels, not element loops, and GPU-friendly where it is natural: `diagonal` and `submatrix` are one pass over the
   pointers and the stored entries (search in a sorted segment, gather, filter, prefix sum of the counts), the same
   shape as `ofCoo`/`compress`. No per-entry allocation, no `Array` of tuples.
2. Statements by entries (`A[(i, j)]`, `toDense`), exact for every `X` where the operation only moves values.
   No statement mentions the index width.
3. Benchmark budget: `diagonal` and `submatrix` of the 2D 5-point Laplacian with `10^6` rows (in
   `NumLeanSparseBench/Main.lean`, the harness of Phase 5/6 of the first pass) within 1.5× of a C loop over the same
   arrays (`NumLeanSparseBench/c/`). C baselines run only on an idle machine, never from checks; flag numbers from a
   loaded machine as ungated.
4. Each phase ends with: the build with no warnings, `lake exe numleansparsetests`, the IR tests, `check_trusted.py`
   with no new site, tier-1 files readable on their own, `NUMLEAN_GAPS.md` current.

## Phase 1: `diagonal` and symmetry [done]

- `CsrMatrix.diagonal (A : CsrMatrix X I I) : Tensor X I` and the same for `CscMatrix`, with
  `getElem_diagonal : A.diagonal[i] = A[(i, i)]` (exact for every `X`). One sorted search per row.
- Symmetry: the `Prop` `A.IsSymmetric := toDense A = toDense A.transpose`-style (pick the readable form; entries:
  `∀ i j, A[(i, j)] = A[(j, i)]`) with a decidable `Bool` check `isSymmetric` and `isSymmetric_eq_true_iff` under
  `LawfulBEq X`. Plus a tolerance check for floats, the way SciLeanFEM uses it (`CSR.isSymmetric tol`): a function
  returning the largest `|A[(i, j)] - A[(j, i)]|` over the stored entries (`symmetryDefect`, name settled), stated at a
  scalar with `ROps` against the entries; no float identities (rule of `AGENTS.md`).
- Exit criterion: rule 4; the run-time tests compare with `toDense` on random matrices, including empty rows and a
  missing diagonal entry.

Settled in the phase (done):

- Topic files `SparseMatrixDiagonal.lean` and `SparseMatrixSymmetry.lean` (tier 1; `SparseMatrixSymmetryLemmas.lean`
  for `isSymmetric_iff_toDense` and `isSymmetric_transpose`), with `Internal/SparseMatrixDiagonal/` (`Kernel`,
  `KernelSpec`, `Dispatch`), `Internal/SparseMatrixSymmetry/` (`Kernels`, `KernelsSpec`, `Dispatch`, `Spec`) and, shared,
  `Internal/Compressed/SearchSegment.lean` (`searchSegment`, the search in one segment from `USize` positions) and
  `Internal/Compressed/Reindex.lean`.
- `diagonal` is one `ArrayType.ofFnBlocks`, a gather of blocks, for every `X`: block `o` is one `searchSegment` of the
  index `o` in the segment `o`, and the block at the found position is moved (or the zero block). So it is exact,
  with no laws and no scalar structure, and `getElem_diagonal` holds for blocks too.
- The symmetry operations are at scalar entries only. Symmetry of a block matrix is symmetry of `expandBlocks`
  (transposed blocks), which is not what an entrywise check on the blocks says; `symmetryDefect` needs `ROps` for
  `|v - w|` and `max`. Blocks are out of scope here.
- One mirrored-fold kernel (`mirrorFoldKernel`) serves `isSymmetric` (`acc && v == w`) and `symmetryDefect`
  (`max acc |v - w|`): for each stored `(i, j)` it searches `i` in the segment `j` (`w` is the value or `0`). It visits
  every stored entry, with no early exit, so that the kernel stays a fixed pass; it is exact for every combining
  function (`mirrorFoldKernel_eq`).
- `CompressedLayout.foldStored` (`Internal/Compressed/Fold.lean`) folds over all stored entries, segment by segment, in
  stored order. It is the meaning of the mirrored fold, and the statements of the dispatch go through it
  (`isSymmetric_eq_foldStored`, `symmetryDefect_eq`).
- `isSymmetric_eq_true_iff` holds under `LawfulBEq`, which gives `Decidable A.IsSymmetric`.
- Names and statements (both `CsrMatrix` and `CscMatrix`): `IsSymmetric A := ∀ i j, A[(i, j)] = A[(j, i)]`;
  `isSymmetric` and `symmetryDefect` (the tolerance check: `symmetryDefect ≤ tol` is SciLeanFEM's `CSR.isSymmetric tol`;
  at `[ROps R]`, the largest `|v - w|` over the stored entries, `0` for the missing mirror) with the meaning theorems
  `isSymmetric_eq_foldStored` and `symmetryDefect_eq`; `NaN` gives `false` under `==`. In
  `SparseMatrixSymmetryLemmas.lean`: `isSymmetric_iff_toDense` (against `toDense` of the transpose) and
  `isSymmetric_transpose`; Phase 3 states `IsSymmetric` against `Matrix.IsSymm` from these.
- `searchSegment` (`@[inline]`, so that the packed pointer reads sit inside the calling loop for the IR check) has the
  specification `toNat_searchSegment` (the answer is the position of the entry in `CompressedPattern.find`, or the
  sentinel `nnz`), and is the search the next kernels (`submatrix`'s column lookup, if it searches) reuse. It compares
  as `USize` only and needs `nInner < USize.size`; the size test of `diagonalKernel` (`DiagonalFit`) and
  `mirrorFoldKernel` is the one comparison per call.
- Kernel code shape to copy: bind `USize` sizes (`nnzU`, `wU`, `endU`) with `let` before `ofFnBlocks`, so that no
  `Nat.mul` or `USize.ofNat` is left in the loops; a generic cold formula that takes a function argument is
  `@[noinline, specialize]` (`mirrorFoldFormula`), so that `checkNestedDispatch` needs no `allow` or `passesFunction`.
  `Tensor.getElem_reindex_of_fin'` and `getElem_reindex_to_fin'` (at `X : Type u`) moved to
  `Internal/Compressed/Reindex.lean`.
- IR checks: `SparseMatrixDiagonalIR.lean` (`checkNestedDispatch`, `checkPerRowCode`) and `SparseMatrixSymmetryIR.lean`
  (`checkNestedDispatch`, `checkLoops`), with nothing exempted. Run-time tests: `SparseMatrixDiagonalRun.lean` and
  `SparseMatrixSymmetryRun.lean` (in `Main.lean`; random and named patterns, all index storages and all 9 pointer and
  index storage pairs, scalar and `SmallTensor` blocks for `diagonal`); a test-local `unsafe` `kernelRuns` asserts
  that a kernel applies (returns `some`) on the layouts tested.
- `NUMLEAN_GAPS.md` has the new entries: the search in one segment (`searchSegment` against `Ragged`) and
  `Fin.foldl_eq_true_iff` (moves next to `Fin.foldl_add_eq_sum` at the merge). `toNat_lowerBoundLoop` now asks for its
  bound only on the entries of the store.

## Phase 2: submatrix by index maps [done]

Available from Phase 1: `searchSegment` (`Internal/Compressed/SearchSegment.lean`), `ArrayType.ofFnBlocks` gathers
as in `diagonalKernel`, and `foldStored`. The per-kernel loop checks of `SparseMatrixDiagonalIR.lean`
(`checkPerRowCode`) and `SparseMatrixSymmetryIR.lean` (`checkLoops`) are the pattern to copy for a new kernel's loops
(they are local to their files and name the loops they check); the shared helper is `checkNestedDispatch` in
`DispatchCheck.lean`.

- `CsrMatrix.submatrix (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ) :
  CsrMatrix X (Fin rows.nnz) (Fin cols.nnz)`: the rows `rows[i']` and the columns `cols[j']` of `A` (selections are
  sorted patterns, see the owner decision below). The column selection needs the partial inverse of `cols`, built
  once inside the kernel (`rank`). `getElem_submatrix : (A.submatrix rows cols)[(i', j')] = A[(rows[i'], cols[j'])]`
  with no hypothesis (done).
- The Dirichlet use of SciLeanFEM (`eliminate` in `Assembly/Internal/Impl/Dirichlet.lean`): `A_ff` is
  `A.submatrix free free` and `A_fc g` is `A.submatrix free fixed *ᵥ g`. Write both as a compile-time example in the
  tests; no extra operation for them.
- `CscMatrix.submatrix` through `transpose`: free (same layout, selections swapped; `transpose_submatrix` is `rfl`).
- Exit criterion: rule 4; the benchmark of rule 3 for `diagonal` and `submatrix` written and run once (flag the load).
  Met; the budget itself is not (see the benchmark below), and stays open.

Owner decision (2026-11-16, option (A)): both `rows` and `cols` are `SparseVector.Pattern` (strictly increasing,
bounded). The signature is `CsrMatrix.submatrix (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI)
(cols : SparseVector.Pattern nJ) : CsrMatrix X (Fin rows.nnz) (Fin cols.nnz)`, and the same for `CscMatrix` through
`transpose`. `getElem_submatrix` has no hypothesis. The kernel is one pass: the inverse of `cols` via
`countPointers`, a count per row, a prefix sum, a gather. Duplicated or permuted selections are out of scope (that is
reordering). Phase 3 states it as `Matrix.submatrix` with the order embeddings of the pattern indices. This replaces
the open choice of the index data and of the injectivity hypothesis in the first bullet above.

Settled by the plan (later steps read this):

- Files: the topic `SparseMatrixSubmatrix`, with tier 1 `NumLeanSparse/SparseMatrixSubmatrix.lean` and
  `NumLeanSparse/Internal/SparseMatrixSubmatrix/{Rank,Formula,Segments,Kernel,KernelSpec,Assembly,Dispatch}.lean`.
- The layout operation: `CompressedLayout.Internal.submatrix (L : CompressedLayout X nOuter nInner)
  (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner) :
  CompressedLayout X outerSel.nnz innerSel.nnz`. CSR passes `(rows, cols)`; CSC passes `(cols, rows)` on the same
  layout, which is what `transpose` amounts to.
- Its meaning is `submatrixFormula` (kept linear positions, as in `compressByInnerFormula`). The segment description
  is `keptInSegment` and `submatrixSources`.
- The kernel `submatrixKernel` has the fit test `SubmatrixFit`. It is generic over the storages of the layout's
  pointers and indices and over the output entry type. It reads the selections as 64-bit tables made once per call:
  the words of `rows`, and the rank table of `cols` built with the counting loops of `countPointers`. Its loops are
  `submatrixCountLoop`, the existing `prefixLoop` and `submatrixFillLoop`. The values are gathered by
  `Gather.Internal.gatherKernel` at `UInt64` through the source positions.
- The dispatch is nested, pointers then indices, nine copies per output type. The output entry type comes from the
  bound, as `IndexArray.ofFn` chooses.
- The benchmark is a `--select` mode of `NumLeanSparseBench/Main.lean` with `NumLeanSparseBench/c/select.c` and
  `scripts/bench_select.sh`.
- The selection as indices: `p[k] : Fin n` for `p : SparseVector.Pattern n` (`GetElem` instance, `val_getElem`;
  `getElem_lt_getElem_iff` and `getElem_injective` in `SparseVectorLemmas.lean`), and the partial inverse of a pattern
  is `SparseVector.Pattern.Internal.rank` (`Internal/SparseMatrixSubmatrix/Rank.lean`): entry `j` counts the
  positions below `j`, `rank[j] < rank[j + 1] ↔ j ∈ p` (`rank_lt_rank_succ_iff`), and then `rank[j]` is the number
  `k` with `p[k] = j` (`getElem_rank_getElem`, `indices_getElem_rank`). `val_getElem` is stated as
  `(p[k.1]'k.2).1 = p.indices[k]`, the form `simp` normalises `p[k]` to. The `rank` lemmas take `Nat` indices with
  `j : Fin n` or `j < n + 1`: a `Fin` index on `rank p` triggers the `getElemSetElemLhs` linter. Both are the
  conventions for later lemmas on tables.

Benchmark of rule 3 (`scripts/bench_select.sh --rounds 2`, `numleansparsebench --lines --select` against
`NumLeanSparseBench/c/select.c`; budget `select.budget`, 1.5 per kernel; record in `perf/kernels/select.jsonl`).
The matrix is the 5-point Laplacian of the 1000 x 1000 grid (n = 10^6, 4 996 000 entries); `free` is the 996 004
interior nodes, `fixed` the 3 996 boundary nodes. The C side is a plain loop: a 32-bit rank table of the selected
columns, a count per selected row with the prefix sum, a fill of the indices and values in one pass, all
allocated per pass; the Lean guards (checksums) equal the C ones for all six kernels, and the two widths give
identical results. Run of 2026-11-16 (commit `4ff31fe`, working tree dirty because the step was uncommitted):
**gated: true** (2 of 2 rounds gated), `load_max` 4.9, only 2 rounds, so the medians are of two ratios:

| kernel | n | Lean ns | C ns | ratio |
|---|---|---|---|---|
| `csr_diagonal_laplace5_i32` | 10^6 | 6 885 701 | 3 325 684 | 2.09 |
| `csr_diagonal_laplace5_i64` | 10^6 | 7 614 929 | 4 876 070 | 1.53 |
| `csr_submatrix_ff_laplace5_i32` | 996 004 | 41 718 541 | 24 861 752 | 1.65 |
| `csr_submatrix_ff_laplace5_i64` | 996 004 | 43 579 998 | 24 405 776 | 1.78 |
| `csr_submatrix_fc_laplace5_i32` | 996 004 | 13 524 772 | 8 307 228 | 1.63 |
| `csr_submatrix_fc_laplace5_i64` | 996 004 | 14 712 072 | 9 470 004 | 1.55 |

All six are over the budget of 1.5 (`ok: false`): a finding, not a reason to raise the budget. The Lean kernel
builds 64-bit tables (selection words, rank table, counters, source positions) and gathers the indices and the
values through the source positions, where the C loop fills both in one pass from a 32-bit rank table; the
diagonal has the one comparison per row and the `ofFnBlocks` gather against a bare bisection. Two rounds with
`load_max` 4.9 are a thin base: a re-run with `--rounds 8` on an idle machine settles the numbers before any
optimization.

Settled in the phase (done):

- Tier 1: `SparseMatrixSubmatrix.lean` (`CsrMatrix.submatrix`, `CscMatrix.submatrix`, one-line `@[inline]` calls;
  `getElem_submatrix` with no hypothesis, `getElem_toDense_submatrix`, `transpose_submatrix`, then
  `attribute [irreducible]`) and `SparseVectorPattern.lean` (`p[k] : Fin n`, `val_getElem`). Lemmas in
  `SparseVectorLemmas.lean` (`getElem_lt_getElem_iff`, `getElem_injective`, `Pattern.nnz_le`).
- Internal, `Internal/SparseMatrixSubmatrix/`: `Rank` (partial inverse of a pattern), `Formula`
  (`submatrixFormula`, `get_submatrixFormula`), `Segments` (`keptInSegment`, `submatrixSources`, the four
  segment-wise theorems), `Kernel`/`KernelSpec` (selection words, `rankTable`, counts, pointers, fill, index gather),
  `Assembly` (`SubmatrixFit`, `submatrixKernel`, `submatrixKernel_eq`), `Dispatch`. `IndexArray.toBuffer64Wrapping` in
  `Internal/IndexArray/Raw.lean`.
- The layout operation is `CompressedLayout.Internal.submatrix L outerSel innerSel`; CSR passes `(rows, cols)`, CSC
  `(cols, rows)`, so `transpose_submatrix` is `rfl`. The statements mention no index width.
- Dispatch: nested, pointers then indices (`submatrixAt`, `submatrixInner`), nine kernel copies per output type; the
  output entry type is chosen from `submatrixBound L innerSel := max (nnz + 1) innerSel.nnz`. The selection words are
  built once in `submatrix`, before the dispatch, and passed down with equations. The `Nat` output branch is the cold
  formula (it runs only at >= 2^63 entries). `submatrixAt` is `@[inline]`, not `@[specialize]`.
- The fill pushes only the source positions (one `Buffer UInt64`); the new inner indices are a gather through it
  (`submatrixIndices`), so every loop has one output and no `Prod` is allocated. The values are
  `Gather.Internal.gatherKernel` through the sources.
- IR check `SparseMatrixSubmatrixIR.lean`: `Float64` probes of `submatrixAt UInt32` and of the tier-1 operation,
  `checkNestedDispatch` (`coldInstances := true`, and a new `ownReads` argument in `DispatchCheck.lean`: the kernel
  reads its own 64-bit tables, so `ureadUInt64` does not prove a 64-bit input) and `checkLoops` on all kernel loops.
  Exemptions: `Nat.shiftRight` and `Nat.mul` on the two loops that push (`submatrixSegmentFill`, `prefixLoop`), the
  recorded `Buffer.push` gap.
- Run-time tests `SparseMatrixSubmatrixRun.lean` (random and named matrices, nine storage pairs, CSR and CSC, `Float64`
  and `SmallTensor` entries with `-0.0`, selections of all kinds and bounds, against `toDense`, `A[...]` and a list
  model; `kernelRuns` asserts the kernel, not the fallback, ran). Compile-time `SparseMatrixSubmatrix.lean`: the
  Dirichlet use (`A.submatrix free free`, `A.submatrix free fixed *ᵥ g`), the dense form, CSC.
- Benchmark: see above; **gated** but only two rounds with `load_max` 4.9, all six kernels over the 1.5 budget
  (1.53 to 2.09). Open: a re-run with `--rounds 8` on an idle machine, then optimization (32-bit tables, fewer passes).
- Done in Phase 4: the docstring of `Rank.lean` named `getElem_getElem_rank`, which did not exist; it now names
  `indices_getElem_rank`. The gate also could not re-run `lake exe numleansparsetests` and `check_trusted.py`; the step reports
  say both pass. The tier-1 files `SparseMatrixSubmatrix.lean` (136 lines) and `SparseVectorPattern.lean` (93 lines)
  were checked for length only, not read for readability on their own; do that at the close (Phase 4).
- Lessons for later kernels: a loop that returns a `Prod` allocates per exit and the hot-path preset rejects it (one
  output per loop; push one store and gather the rest); build widened tables once before the dispatch and pass
  them down with equations, or the widening code is copied into every kernel copy; `rankTable` takes `CountFit` as a
  hypothesis instead of testing again, so that `none` comes only from the one fit test and the gather.
- `NUMLEAN_GAPS.md`: the segmented selection with renumbering, `toBuffer64Wrapping`, and the small lemmas of
  `KernelSpec`/`Segments`.

## Phase 3: the bridge to Mathlib [done]

- `toMatrix`-style statements over NumLean's `Tensor.matrixEquiv` (or `toRealMatrix` at a real model): the matrix
  of `A` is `matrixEquiv (toDense A)`; `A *ᵥ x` is `Matrix.mulVec` of it (from `toDense_matVecMul` and NumLean's
  `matrixEquiv_mulVec`); `x *ᵥ A` is `Matrix.vecMul`; `transpose` is `Matrix.transpose`; `diagonal` is
  `Matrix.diag`; `submatrix` is `Matrix.submatrix` with the order embeddings given by the pattern indices
  (`k ↦ p[k]`, strictly monotone by `getElem_lt_getElem_iff`; no hypothesis, the selections are patterns);
  `IsSymmetric` is `Matrix.IsSymm`.
- The mat-vec as a linear map `Tensor R J →ₗ[R] Tensor R I` at a lawful ring, with `coe` equal to `A *ᵥ ·`. Settled name:
  `CsrMatrix.matVecMulLinearMap` / `CscMatrix.matVecMulLinearMap` with `coe_matVecMulLinearMap`.
- At `ℝ`: `Matrix.PosDef` of the matrix of `A` gives `0 < A.diagonal[i]`; `Matrix.IsHermitian` gives that the linear
  map is symmetric for `dotProduct` (state against Mathlib's `dotProduct`; SciLeanFEM links it to SciLean's inner
  product in a few lines).
- Exit criterion: rule 4; every theorem of `SciLeanFEM/Assembly/Internal/Spec/CSR.lean` (`toMatrix_apply`,
  `toMatrix_eq_sum`, `toDense_real`, `diagonal_real`, `matVec_eq_sum`, `matVec_real`, `matVecLin`, `coe_matVecLin`,
  `inner_matVec_eq`, `matVecLin_isSymmetric`, `inner_matVec_pos`, `diagonal_pos`) and `entry_ofTriples`
  (`Spec/OfTriples.lean`) has a counterpart here or follows from one in a few lines; the table is in this note.

### Counterparts of the SciLeanFEM theorems (Phase 3)

`A.toMatrix` is `Tensor.matrixEquiv (toDense A)` (`SparseMatrixMathlib.lean`), `CSR.matVec A x` is `A *ᵥ x`,
`CSR.diagonal A` is `A.diagonal`, `matVecLin` is `matVecMulLinearMap`, `inner ℝ x y` is
`Tensor.linearEquivFun x ⬝ᵥ Tensor.linearEquivFun y`, and `CSR.ofTriples n ts` is `CsrMatrix.ofCoo` of a
`CooTensor ℝ (Fin n × Fin n)`. Index change: the `Nat` triples become `CooTensor ℝ (Fin n × Fin n)`, so the
out-of-range case of `entry_ofTriples` (`0` outside `n × n`) disappears: an index is in range by its type.
All counterparts hold for `CsrMatrix` and `CscMatrix` (`CsrMatrix.` and `CscMatrix.` namespaces). The examples are
in `NumLeanSparseTests/SparseMatrixMathlib.lean`.

| SciLeanFEM theorem | NumLeanSparse counterpart | how |
|---|---|---|
| `toMatrix_apply` | `matrixEquiv_toDense_apply` | counterpart |
| `toMatrix_eq_sum` | `getElem_toDense_index`, `getElem_toDense_of_forall_ne` | follows in 12 lines (example in `NumLeanSparseTests/SparseMatrixMathlib.lean`): the entry is the stored value of the row at that column, or `0` |
| `toDense_real` | `matrixEquiv_toDense_apply` with `getElem_toDense` | follows in 1 line (example) |
| `diagonal_real` | `getElem_diagonal`, `linearEquivFun_diagonal` | follows in 1 line (example) |
| `matVec_eq_sum` | `getElem_matVecMul` | counterpart: the fold over the stored entries of the row |
| `matVec_real` | `getElem_matVecMul_eq_sum` | follows in 1 line (example), by `simp` |
| `matVecLin` | `matVecMulLinearMap` | counterpart |
| `coe_matVecLin` | `coe_matVecMulLinearMap` | counterpart |
| `inner_matVec_eq` | `dotProduct_matVecMul_eq_sum` | follows in 1 line (example), by `simp` |
| `matVecLin_isSymmetric` | `dotProduct_matVecMul_comm` (with `isHermitian_of_isSymmetric`) | counterpart, against `dotProduct`; SciLeanFEM links it to its inner product |
| `inner_matVec_pos` | `dotProduct_matVecMul_pos` | counterpart, against `dotProduct` |
| `diagonal_pos` | `diagonal_pos` | counterpart |
| `entry_ofTriples` (`Spec/OfTriples.lean`) | `getElem_ofCoo`, `getElem_toDense_eq_sum` | counterpart: the sum of the values at the position (`keySum`), no out-of-range case |

Settled in the phase (done):

- Files: tier 1 `SparseMatrixMathlib.lean` (218 lines: matrix, products, transpose, diagonal, `IsSymm`, submatrix, the
  linear map) and `SparseMatrixMathlibLemmas.lean` (the facts at `ℝ`); `Internal/SparseMatrixMathlib/TensorEquiv.lean`
  (the local `Tensor.matrixEquiv_transpose`, in `NUMLEAN_GAPS.md`); `getElem_toDense_eq_sum` in
  `CooTensorLemmas.lean` and `getElem_ofCoo` in `CsrMatrixLemmas.lean`/`CscMatrixLemmas.lean`; the examples in
  `NumLeanSparseTests/SparseMatrixMathlib.lean`.
- Names: `matrixEquiv_toDense_apply`, `matrixEquiv_mulVec`, `matrixEquiv_vecMul`, `matrixEquiv_mul`,
  `getElem_matVecMul_eq_sum`, `getElem_vecMatMul_eq_sum`, `matrixEquiv_transpose`, `linearEquivFun_diagonal`,
  `isSymmetric_iff_isSymm`, `matrixEquiv_submatrix`, `SparseVector.Pattern.orderEmbedding`, `matVecMulLinearMap`,
  `coe_matVecMulLinearMap`, `dotProduct_matVecMul_eq_sum`, `isHermitian_of_isSymmetric`, `dotProduct_matVecMul_comm`,
  `dotProduct_matVecMul_pos`, `diagonal_pos`; all for `CsrMatrix` and `CscMatrix`, none mentions an index width.
- No `toMatrix` definition: the matrix of `A` is `Tensor.matrixEquiv (toDense A)`.
- Mathlib's products are written `Matrix.mulVec`/`Matrix.vecMul`, because `*ᵥ` is NumLean's `VMul` here.
- Imports added: `Mathlib.LinearAlgebra.Matrix.Symmetric` and `Mathlib.LinearAlgebra.Matrix.PosDef` (prebuilt).
- The phase adds no dispatch, so no new IR check.
- Spelling: sums carry explicit binder types (`∑ j : J`, `∑ i : I`; a bare `∑ j,` leaves the type a metavariable and
  `simp` fails), and `Tensor.linearEquivFun` is written in full (it is not in namespace `NumLean`).
- `getElem_toDense_eq_sum` (from `getElem_toDense`, `Fin.foldl_add_eq_sum`) and `getElem_ofCoo` hold at
  `[AddCommMonoid X]`, with no index hypothesis; `CsrMatrixLemmas` imports `CooTensorLemmas`.
- Every proof is short (at most a few lines), so no `Spec.lean` was created for the topic; the only local copy of a
  NumLean lemma is `Tensor.matrixEquiv_transpose`.
- Examples: `toMatrix_eq_sum` is the one that exceeds 5 lines (12), because the stored-value form needs no
  uniqueness argument; SciLeanFEM uses it only for `matVec_real`, which is a library theorem here.
- Open for Phase 4: the gate could not run `lake exe numleansparsetests` or `check_trusted.py` (steps s3 and s7 ran
  them: all passed, only the existing `unsafeStorage` site); run both again at the close. The counterpart table above
  is the source for the `Spec/CSR.lean` and `entry_ofTriples` rows of the migration table.

## SciLeanFEM migration

What SciLeanFEM changes when it drops its CSR (`SciLeanFEM/Assembly/Types.lean`, `Assembly/Basic.lean`,
`Assembly/Internal/Impl/{CSR,Dirichlet}.lean`). SciLeanFEM is not edited by this plan; this section is the table for
its own plan. Every NumLeanSparse name below exists in `NumLeanSparse/` (checked by grep, the Phase 4 close).

**The type.** `Assembly.CSR R` is a structure `(n, nnz, rowPtr : Array ℕ, colIdx : Array ℕ, vals : R^[nnz])` whose
invariants (`rowPtr.size = n + 1`, monotone from `0` to `nnz`, columns strictly increasing and `< n` in each row) are
checked by `wellFormed` and not carried. It becomes `CsrMatrix R (Fin n) (Fin n)`: square by its type (`n` is the
index type, no field), the invariants are proofs in the `CompressedPattern` inside it, and the width of the index
arrays is chosen from the bound `n` (`IndexArray`), so no statement or signature of SciLeanFEM mentions it. A
function that took `A : CSR R` and used `A.n` takes `n` and `A : CsrMatrix R (Fin n) (Fin n)`; `R^[A.n]` is
`R^[n]`. The value type is the scalar `R` of `[RealModelOps R Rs]`, which supplies what `CsrMatrix` asks
(`HasDefaultFlatRepr`, `ArrayType`, `Zero`, `Add`, `Mul`, `ROps`).

**The index type change.** The `Nat` data become typed data:

- the triples `ts : Array (ℕ × ℕ × R)` of `CSR.ofTriples n ts` become a `CooTensor R (Fin n × Fin n)`; one builds it by
  `CooTensor.empty` and `CooTensor.push x (i, j) v` per scattered entry (`getElem_toDense_push`), or by
  `CooTensor.ofFn`; the indices of a `CooTensor` are stored as row-major linear positions, the user never sees them;
- the indices `i j : ℕ` of `entry A i j` become `i j : Fin n`.

So the out-of-range cases disappear: `entry A i j` is `0` for `i ≥ n` and `ofTriples` drops the triples outside
`n × n`; in `A[(i, j)]` and `CooTensor R (Fin n × Fin n)` every index is in range by its type. Whoever converts `Nat`
data (the global DOFs `g : ℕ` that `scatterMatrix` pushes, the `Array (Option ℕ)` of `freeIndex`) checks the range
once, at the conversion (`if h : i < n then ⟨i, h⟩ else …`), and not in every entry.

**The namespaces.** SciLeanFEM: the structure `SciLean.FEM.Assembly.CSR`, the public wrappers in `SciLean.FEM.Assembly`
(`CSR.ofTriples`, `CSR.matVec`, …, `eliminate`, `solve`), the kernels in `SciLean.FEM.Impl.Assembly.CSR`, the theorems in
`SciLean.FEM.Spec.Assembly`. NumLeanSparse: `NumLean.CsrMatrix` (and `NumLean.CscMatrix`, the same API), with the
operations as `CsrMatrix.…` or by notation (`A[(i, j)]`, `A *ᵥ x`, `A.diagonal`).

### Operations

The matrix `A` below is `CsrMatrix R (Fin n) (Fin n)`. "Exact" means a theorem for every `R`, floats included, that
states the fold the kernel performs; there is no theorem that pins the order of float additions beyond that fold.

| SciLeanFEM declaration | NumLeanSparse replacement | note |
|---|---|---|
| `Assembly.CSR R` (structure) | `CsrMatrix R (Fin n) (Fin n)` | `n`, `nnz`, `rowPtr`, `colIdx`, `vals` become `n` (the type), `A.nnz`, `A.pointers`, `A.indices`, `A.values`; the invariants are proofs, not checked |
| `CSR.wellFormed` (`CSR.isWellFormed`) | none needed | the invariants are fields. Raw arrays are checked once by `CsrMatrix.mk?` (an `Option`) or come with a proof through `CsrMatrix.ofValid` (a `CompressedPattern.Valid`) |
| `CSR.tripleLe` | none: internal to `ofTriples` | the comparator of `mergeSort` on the triples; replaced by the stable sort inside `CooTensor.compress`, which `CsrMatrix.ofCoo` runs (`sorted_compress`) |
| `CSR.ofTriples n ts` (`CSR.ofTriples`) | `CsrMatrix.ofCoo` of a `CooTensor R (Fin n × Fin n)`; `getElem_ofCoo`, `toDense_ofCoo` | duplicates are summed, nothing is dropped (see the index type change). The entry is the sum of the values at that position (`getElem_ofCoo`, at `[AddCommMonoid R]`, so at `ℝ`); `toDense_ofCoo` is exact for every `R` and adds in stored order from `0`. No theorem pins the order of the additions of the duplicates: SciLeanFEM adds `a + b` in the order of the sorted triples (`mergeSort` is stable), `ofCoo` adds `0 + a + b` in the order of the triples. They agree at `ℝ`; at floats they can differ in the sign of a zero (`0.0 + -0.0`) |
| `CSR.entry A i j` | `A[(i, j)]` | `(i, j : Fin n)`; `getElem_toDense` relates it to `toDense`. The `0` outside `n × n` is gone |
| `CSR.matVec A x` | `A *ᵥ x`; `getElem_matVecMul`, `toDense_matVecMul` | the same fold: row by row, `s + v * x[j]` over the stored entries in increasing column order, from `0` (exact). `toDense_matVecMul : toDense A *ᵥ x = A *ᵥ x` needs a commutative ring; at a commutative ring there are also `getElem_matVecMul_eq_sum` and `matrixEquiv_mulVec` (the Mathlib product) |
| `CSR.diagonal A` | `A.diagonal`; `getElem_diagonal` | `A.diagonal[i] = A[(i, i)]`, exact; one search per row, no `entry` call |
| `CSR.toDense A : R^[A.n, A.n]` | `CsrMatrix.toDense A` | `R^[n, n]` is notation for `Tensor R (Fin n × Fin n)`, the type of `CsrMatrix.toDense A : Tensor R (I × J)` at `I = J = Fin n`: the same type. The entries agree by `getElem_toDense : (toDense A)[(i, j)] = A[(i, j)]` |
| `CSR.isSymmetric A tol` | `A.symmetryDefect ≤ tol` at `[ROps R]`; the exact `A.isSymmetric` (a `Bool`, `==`) and `A.IsSymmetric` (the `Prop`, `isSymmetric_eq_true_iff`) | all three look at the stored entries and compare with the mirror entry `A[(j, i)]` (`0` if not stored). SciLeanFEM is `true` iff no stored `(i, j, v)` has `tol < v - w` or `tol < w - v`; `symmetryDefect` is the largest `\|v - w\|` (`symmetryDefect_eq`: a fold of `ROps.max` and `ROps.abs` from `0`), so for finite data `isSymmetric A tol = true` is `A.symmetryDefect ≤ tol`. **NaN differs**: SciLeanFEM's two `decide (tol < …)` are `false` on a NaN, so a NaN entry, a NaN mirror or a NaN `tol` gives `true`; at `Float64` `ROps.max` returns a NaN second operand, so a NaN entry makes `symmetryDefect` NaN and `NaN ≤ tol` is `false`; `isSymmetric` compares with `==`, `NaN == NaN` is `false`, so it is `false` too. A caller that needs SciLeanFEM's NaN behaviour writes it by hand; the replacement refuses NaN data. `-0.0 == 0.0` is `true` and `\|-0.0 - 0.0\| = 0`: no difference. No float identity is stated |
| `CSR.residual A b x` (`Impl`, no wrapper) | goes to SciLean LinearAlgebra | it is `b - A *ᵥ x`, not a sparse matrix operation (residuals are out of scope of this plan). SciLean's version is written on `(A *ᵥ ·)`, the product above |
| `CSR.residualNorm A b x` | goes to SciLean LinearAlgebra | the norm (`RNorm.rnorm`) of `b - A *ᵥ x`, written there on `(A *ᵥ ·)`; out of scope (residuals) |
| `CSR.jacobiPreconditioner A` | goes to SciLean LinearAlgebra | `r ↦ diag(A)⁻¹ r` (`1` at a zero entry), out of scope (preconditioners); it is built from `A.diagonal` (`getElem_diagonal`), and SciLeanFEM's `jacobiPreconditioner_eq` is stated on `A.diagonal[i]` |
| `eliminate A b c` | stays in SciLeanFEM | it is about `DofConstraints` and `ReducedSystem`. Its body becomes `A.submatrix free free` for `A_ff` and `b_f - A.submatrix free fixed *ᵥ g` (the example in `NumLeanSparseTests/SparseMatrixSubmatrix.lean`), where `free` and `fixed : SparseVector.Pattern n` are the free and the fixed DOFs and `g` the values at the fixed ones; `getElem_submatrix`, `getElem_toDense_submatrix`, `matrixEquiv_submatrix`. The patterns come from the constraints: `(SparseVector.ofDense m).pattern`, with `m` a `Tensor` that is nonzero exactly at the DOFs wanted (a `1` at the free DOFs for `free`, at the fixed ones for `fixed`); `ofDense_eq` says its positions are the entries with `!(m[i] == 0)`, in increasing order, which is the order of `DofConstraints.freeList`, so `p[k]` is the DOF of the `k`-th free unknown and `free.nnz = c.nFree`. No operation is added by this plan (owner decision 1) |
| `ReducedSystem R` | stays in SciLeanFEM | its fields become `A : CsrMatrix R (Fin k) (Fin k)` and `b : R^[k]` with `k = free.nnz` (`A.submatrix free free`), instead of `A.n` |
| `cgJacobi A b x0 cfg` | stays in SciLeanFEM | SciLean's `cg` on `(A *ᵥ ·)` with the Jacobi preconditioner; `CSR R` is replaced by `CsrMatrix R (Fin n) (Fin n)` and `CSR.matVec A` by `(A *ᵥ ·)` |
| `solve A b c cfg`, `expand c xf` | stay in SciLeanFEM | `solve` is `eliminate`, `cgJacobi`, `expand`, with the same replacement of the type; `expand` mentions no `CSR` (it is about `DofConstraints` and `R^[n]`) and does not change |
| `assembleMatrix`, `assembleStiffness`, `assembleMass`, `boundaryMass` (`Impl` and the wrappers) | stay in SciLeanFEM | the return type `CSR R` becomes `CsrMatrix R (Fin (FESpace.nDofs M r k)) (Fin (FESpace.nDofs M r k))`; the body ends in `CsrMatrix.ofCoo` of a `CooTensor R (Fin nDofs × Fin nDofs)` filled by `scatterMatrix` through `CooTensor.push`, instead of `CSR.ofTriples nDofs triples` of an `Array (ℕ × ℕ × R)` (the global DOFs are made `Fin nDofs` where the entry is pushed) |
| `assembleAndSolve`, `boundaryProjection`, `dirichletOf` | stay in SciLeanFEM | their types mention no `CSR`; they call `assembleMatrix`, `boundaryMass` and `solve`, so they change only through those |
| `assembleVector`, `boundaryLoad`, `boundaryConstraints` | stay in SciLeanFEM | no `CSR` in the type or the body |
| the theorems of `Spec/CSR.lean` and `entry_ofTriples` | the table `### Counterparts of the SciLeanFEM theorems (Phase 3)` | statements on `A.toMatrix` become statements on `Tensor.matrixEquiv (CsrMatrix.toDense A)` |
| the CSR facts of `Spec/Eliminate.lean`, `Spec/Solve.lean`, `Spec/Assemble.lean` (`entry_eliminate`, `eliminate_solves`, `cgJacobi_finite_termination`, `solve_finite_termination`, `entry_assembleMatrix`, the symmetry of the assembled matrices) | stay in SciLeanFEM | they are about `DofConstraints`, SciLean's `cg` and the quadrature. They use `CSR.entry` and `A.toMatrix`, which become `A[(i, j)]` and the Mathlib matrix of `A` (Phase 3 table); the symmetry of the assembled matrices is `A.IsSymmetric`, i.e. `∀ i j, A[(i, j)] = A[(j, i)]` (`isSymmetric_iff_isSymm` for `Matrix.IsSymm`); their `Nat`-index hypotheses (`i j : ℕ` with `i < n`) become `Fin n` |

### Theorems of Spec/CSR.lean and Spec/OfTriples.lean

`SciLeanFEM/Assembly/Internal/Spec/CSR.lean` turns the kernel loops of `CSR` into sums over `ℝ` (so that Mathlib's
matrix and SciLean's inner product apply); `Spec/OfTriples.lean` is the proof of `entry_ofTriples` for SciLeanFEM's
own build (`mergeSort`, `merge`, `rowCounts`, `rowPtrOf`). Here the loops are kernels with their own theorems
(`getElem_matVecMul`, `getElem_diagonal`, `CooTensor.compress` with `sorted_compress`), so most of it has no
counterpart. Every name below exists in `NumLeanSparse/`.

| SciLeanFEM declaration (`Spec/CSR.lean`) | what it was for | replacement |
|---|---|---|
| `toMatrix_apply`, `toMatrix_eq_sum`, `toDense_real`, `diagonal_real`, `matVec_eq_sum`, `matVec_real`, `matVecLin`, `coe_matVecLin`, `inner_matVec_eq`, `matVecLin_isSymmetric`, `inner_matVec_pos`, `diagonal_pos` | the headline theorems | the table `### Counterparts of the SciLeanFEM theorems (Phase 3)` |
| `foldl_add_range'`, `foldl_range'_sub` | turn a `foldl` over `List.range'` into a sum, and regroup a range by a split point | none needed: the row loop of the product is `layout.foldSegment` over the segment of the row (`getElem_matVecMul`); the sum over all columns is `getElem_matVecMul_eq_sum`, which is proved through the dense product (`toDense_matVecMul`), and the step from a `Fin.foldl` to a sum is only in the COO entry (`CooTensor.getElem_toDense_eq_sum`). No `List.range'` arithmetic is needed |
| `storedAt` (def) | the entry of stored position `p` if its column is `j`, else `0` | none needed: the stored position is `Fin A.nnz` and the column test is `A.indices[k]`; the same content is `getElem_toDense_index` (the dense entry at a stored position `k` of a row is `values[k]`) and `getElem_toDense_of_forall_ne` (`0` when no stored entry of the row has that column) |
| `entry_eq` | `CSR.entry` as a sum of `storedAt` over the positions of the row | `getElem_toDense_index`, `getElem_toDense_of_forall_ne`: the dense entry is the stored value at a stored position of the row, or `0` if no stored entry of the row has that column (the example of `toMatrix_eq_sum` in `NumLeanSparseTests/SparseMatrixMathlib.lean` uses them) |
| `toMatrix` (def) | the Mathlib matrix of a `CSR ℝ` | no definition: `Tensor.matrixEquiv (toDense A)` (`matrixEquiv_toDense_apply`) |
| `termAt` (def) | the term `storedAt * x` of the `matVec` sum | none needed: the term is `acc + v * x[j]` of the fold in `getElem_matVecMul`; `getElem_matVecMul_eq_sum` states the sum over all columns |
| `sum_storedAt_mul` | regroup the sum over stored positions by column, `∑ p, storedAt A j p * x[j]` to `∑ j, entry A i j * x[j]` | `getElem_matVecMul_eq_sum`: it states `∑ j : J, A[(i, j)] * x[j]` directly, over all columns, so there is no sum over stored positions to regroup |
| `inner_eq_sum` | SciLean's `inner ℝ x y` is `∑ i, x[i] * y[i]` | stays in SciLeanFEM (SciLean's inner product, owner decision 3); NumLeanSparse states `dotProduct_matVecMul_eq_sum` against Mathlib's `dotProduct` |

| SciLeanFEM declaration (`Spec/OfTriples.lean`) | role | replacement |
|---|---|---|
| `key`, `tripleLe_iff`, `tripleLe_trans`, `tripleLe_total`, `sortedTriples_perm`, `sortedTriples_pairwise` | sort order: the lexicographic key `(row, col)` of a triple, the comparator of `mergeSort` is a total preorder, the sorted array is a permutation and pairwise ordered | none needed: the sort is the stable sort of `CooTensor.compress` by the linear index (`StableSortOf`, `Internal/CooTensor/SortSpec.lean`), seen through `sorted_compress` and `exists_indices_compress_iff` |
| `keySum` (def), `keySum_nil`, `keySum_cons`, `keySum_append`, `keySum_perm` | the sum of the values of a list of triples at a position, invariant under permutation | `getElem_ofCoo` and `getElem_toDense_eq_sum` state it for the data: the entry is `∑ k : Fin x.nnz with x.indices[k] = (toFin (i, j)).1, x.values[k]`, a sum over the stored triples whose linear index is that of `(i, j)`; the statements on lists and their permutations (`keySum_nil`, `keySum_cons`, `keySum_append`, `keySum_perm`) have no counterpart, since `getElem_ofCoo` is not stated on lists |
| `mergeStep`, `merge` (defs), `mergeStep_nil`, `mergeStep_append_singleton`, `mergeStep_cases`, `foldl_mergeStep_pairwise`, `keySum_foldl_mergeStep`, `key_mem_foldl_mergeStep`, `merge_keys_strictMono`, `keySum_merge`, `merge_key_mem` | merge of duplicates: adjacent equal keys are added, the keys become strictly increasing, `keySum` is kept, no key is invented | none needed: the run numbering and the scatter-add of `CooTensor.compress` (`RunsOf`, `runNumbers_spec`, `Internal/CooTensor/RunsSpec.lean`, `CompressKernel.lean`) merge the duplicates; its results are `sorted_compress` (the indices are strictly increasing), `getElem_values_compress` (the value at a position is the dense entry of the input, the sum of the entries there) and `toDense_compress` (the dense tensor is unchanged) |
| `rowCounts`, `rowPtrOf` (defs), `foldl_modify_counts`, `countP_lt_succ`, `rowPtrOf_eq_foldl`, `rowPtr_foldl`, `rowCounts_spec`, `rowPtrOf_spec`, `row_lt_iff` | row pointers: the count of entries per row, the prefix sum, and that `rowPtr i ≤ p < rowPtr (i + 1)` iff the row of entry `p` is `i` | none needed: the pointers are a field of the `CompressedPattern` inside the matrix, with their validity as a proof; `CsrMatrix.ofCoo` builds them (a counting pass, `CompressedPattern.countPointers`, see `CsrMatrix.ofSparseVector`), and `getElem_ofCoo` is the statement about the result |
| `keySum_eq_sum_range`, `keySum_filter` | `keySum` as a sum over `Finset.range` of the array, and over the filtered list | `getElem_toDense_eq_sum`, whose statement is a sum over `Fin x.nnz` with a filter on the index; no sum over `range` of an array is stated |
| `ofSorted` (def), `ofTriples_sorted`, `storedAt_ofSorted`, `entry_ofSorted` | the sorted build: `CSR.ofTriples` is `ofSorted` of the sorted kept triples, and the entry of `ofSorted` is `keySum` | `CsrMatrix.ofCoo` (the sort and the build in one) with `getElem_ofCoo`; there is no separate sorted entry point |
| `entry_ofTriples` | the headline | the table `### Counterparts of the SciLeanFEM theorems (Phase 3)` (`getElem_ofCoo`, `getElem_toDense_eq_sum`) |

Conclusion: after the switch nothing of `Spec/OfTriples.lean` is needed, and of `Spec/CSR.lean` only `inner_eq_sum`
stays (SciLeanFEM links `dotProduct` to SciLean's inner product); the others are replaced by the library theorems named
above. The `keySum` of `getElem_ofCoo` is the sum over the stored triples with the linear index of `(i, j)`, not over
a list with a key test on two `ℕ`.

### Theorems of Spec/Eliminate.lean and Spec/Solve.lean (CSR parts)

`Spec/Eliminate.lean` proves that `eliminate` (a loop over the stored entries of `A` that pushes triples and updates an
accumulator, then `CSR.ofTriples`) has the entries of `A_ff` and the right-hand side `b_f - A_fc g`, and that the
expansion of a solution of the reduced system solves the full system on the free rows. `Spec/Solve.lean` proves the
finite termination of Jacobi-preconditioned CG. After the switch `eliminate` is `A.submatrix free free` and
`b_f - A.submatrix free fixed *ᵥ g`, with `b_f = Tensor.gatherAt b free.indices free.bounded` (`getElem_gatherAt`) and `g`
the gather of `c.value` at `fixed` in the same way, so the loop and its proof are not needed. Every name below exists
in `NumLeanSparse/`. "Constraints" are `DofConstraints`, `free` and `fixed` the patterns of the free and the fixed DOFs
(see the row `eliminate A b c` of `### Operations`).

**Not CSR parts: they stay in SciLeanFEM unchanged** (no `CSR`, no matrix):

| SciLeanFEM declaration | what it is about | note |
|---|---|---|
| `freeBelow`, `forIn_id_foldl`, `freeIndex_eq`, `freeIndex_size`, `freeIndex_getElem`, `freeIndex_of_fixed`, `filter_range_getElem?`, `freeIndex_of_free`, `freeList_getElem_spec`, `freeIndex_freeList`, `freeList_of_freeIndex`, `sum_range_freeIndex` | the numbering of the free DOFs: `freeIndex c : Array (Option ℕ)` sends a DOF to `some k` if it is the `k`-th free one, `freeList` is the inverse, and `sum_range_freeIndex` regroups a sum over the DOFs below `i` | stay: they are facts about `DofConstraints`. A NumLeanSparse notion matches: `freeIndex` is the partial inverse of the pattern `free`, which is `SparseVector.Pattern.Internal.rank free` (the entry `j` is the number of positions below `j`; `j ∈ free` is `rank[j] < rank[j + 1]`, `rank_lt_rank_succ_iff`, and then the entry is the `k` with `free[k] = j`, `getElem_rank_getElem`, `indices_getElem_rank`), and `free[k]` is `freeList[k]`. That table is internal to `submatrix`; SciLeanFEM needs `freeIndex` only to put the solution back (`expand`), and may keep its own |
| `expand_of_fixed`, `expand_of_free` | the values of `expand c xf`: `c.value` on the fixed DOFs, `xf[k]` at the free DOF `freeList[k]` | stay: `expand` is SciLeanFEM's and has no `CSR` |
| `scaleLin`, `scaleLin_apply`, `scaleEquiv`, `scaleEquiv_apply`, `scaleLin_isSymmetric` | the diagonal scaling `x ↦ (s i * x[i])` of `ℝ^[n]` as a linear map, an equivalence for nonzero `s`, and symmetric for SciLean's inner product | stay: they use SciLean's `inner` (owner decision 3). Their only consumer is `jacobiPreconditioner_eq` (below); they follow it if that goes to SciLean LinearAlgebra |

**CSR parts of `Eliminate.lean`:**

| SciLeanFEM declaration | what it was for | replacement |
|---|---|---|
| `freeTerm`, `fixedTerm`, `stepEntry`, `stepRow`, `elimInit`, `elimState` (defs) | the loop of `eliminate` as a specification: for a stored position `p`, the triple it pushes if its column is free and the value it subtracts from the accumulator if it is fixed; the state after a row, after all rows | none needed: `eliminate` is `A.submatrix free free` and `A.submatrix free fixed *ᵥ g`, kernels with their own theorems (`getElem_submatrix`, `getElem_matVecMul`); no stored position is visited by SciLeanFEM |
| `eliminate_eq`, `eliminate_A`, `eliminate_b_getElem` | `eliminate A b c` unfolded to `ofTriples` of the pushed triples and the accumulator | none needed (same reason): the definition of `eliminate` is the two operations |
| `keySum_stepEntry`, `keySum_foldl_stepEntry`, `keySum_stepRow`, `keySum_foldl_stepRow`, `acc_stepEntry`, `acc_foldl_stepEntry`, `acc_stepRow`, `acc_foldl_stepRow`, `getD_modify`, `freeTerm_eq_storedAt` | the loop invariants: what the triples pushed so far sum to at a position (`keySum`), and the accumulator entries (`Array.modify`, `getD_modify`), with `freeTerm` compared with `storedAt` | none needed: induction on the loop that is no longer written |
| `entry_eliminate` | `entry (eliminate A b c).A fi fj = entry A i j` for the free DOFs `i`, `j` numbered `fi`, `fj` | `CsrMatrix.getElem_submatrix`: `(A.submatrix free free)[(fi, fj)] = A[(free[fi], free[fj])]`, exact for every `R`, no hypothesis on the numbering (the example `Aff` in `NumLeanSparseTests/SparseMatrixSubmatrix.lean`); `getElem_toDense_submatrix` for the dense form |
| `eliminate_b_apply` | the right-hand side at the free row `i` is `b_i` minus `fixedTerm` summed over the stored positions of the row | `getElem_matVecMul_eq_sum` with `getElem_submatrix`: `(A.submatrix free fixed *ᵥ g)[i] = ∑ j : Fin fixed.nnz, A[(free[i], fixed[j])] * g[j]`, so the entry of `b_f - A.submatrix free fixed *ᵥ g` is `b[free[i]]` minus that sum. **Follows in 1 line** (`simp [getElem_matVecMul_eq_sum, getElem_submatrix]`; example `eliminate_b_apply` in `NumLeanSparseTests/SparseMatrixMathlib.lean`, the statement of 3 lines); at a commutative ring, so at `ℝ`. `fixedTerm` and the sum over stored positions are gone |
| `sum_fixed_storedAt`, `sum_fixed_toMatrix` | the fixed columns of a row of `A`, applied to the constraint values, are the sum of `fixedTerm` over the stored positions of the row | stay in SciLeanFEM, restated: the statement `∑ j fixed, A i j * c.value[j] = (A.submatrix free fixed *ᵥ g)[k]` splits a sum over the columns by `c.isFixed` and reindexes it by the numbering of the fixed DOFs, which are `DofConstraints`. The CSR ingredients are `getElem_matVecMul_eq_sum` and `getElem_submatrix`; `sum_fixed_storedAt` (about `storedAt`, `fixedTerm`) is not needed |
| `sum_free_toMatrix` | the free columns of the row `i` of `A`, applied to `expand c xf`, are the row `fi` of the reduced matrix applied to `xf` | stays in SciLeanFEM: it splits the sum by `c.isFixed` and uses `expand` (`Finset.sum_bij` through `freeList_getElem_spec`, as now). The CSR ingredients are `getElem_matVecMul_eq_sum` for `A.submatrix free free *ᵥ xf`, `getElem_submatrix` (replaces `entry_eliminate`) and `matrixEquiv_toDense_apply` (replaces `toMatrix_apply`) |
| `eliminate_solves` | the expansion of a solution `xf` of the reduced system has the constraint values on the fixed DOFs and solves the full system on the free rows | stays in SciLeanFEM: it is about `expand` and `DofConstraints`. The CSR ingredients are `getElem_matVecMul_eq_sum` (replaces `matVec_real`) with `matrixEquiv_toDense_apply`, and `getElem_submatrix`; `hx : (A.submatrix free free *ᵥ xf) = b_f - A.submatrix free fixed *ᵥ g` |

**CSR parts of `Solve.lean`:**

| SciLeanFEM declaration | what it was for | replacement |
|---|---|---|
| `jacobiScale`, `jacobiPreconditioner_eq` | the scaling `√(1 / A.diagonal[i])`, and `jacobiPreconditioner A = T ∘ T` for it when the diagonal is positive | go to SciLean LinearAlgebra with the Jacobi preconditioner (out of scope of this plan: preconditioners). The CSR ingredient is `A.diagonal`: `getElem_diagonal` (the entry is `A[(i, i)]`) and `diagonal_pos` (`0 < A.diagonal[i]` from `(Tensor.matrixEquiv (toDense A)).PosDef`) |
| `cgJacobi_finite_termination` | at `ℝ`, with zero tolerances and `A.n ≤ cfg.maxIter`, `cgJacobi` on a positive definite `A` converges in at most `A.n` iterations to a solution of `A x = b` | stays in SciLeanFEM: it is about `cgJacobi`, which stays (its proof is SciLean's `cg_real` and SciLeanFEM's `Theory/PCG.lean`). The statement reads `(Tensor.matrixEquiv (toDense A)).PosDef` for `A.toMatrix.PosDef` and `A *ᵥ ·` for `CSR.matVec A`. The CSR ingredients: `matVecMulLinearMap` and `coe_matVecMulLinearMap` for `matVecLin` and `coe_matVecLin`; `dotProduct_matVecMul_comm` for `matVecLin_isSymmetric` (its hypothesis is `IsHermitian`, which is `hA.isHermitian` of the `PosDef`), and `dotProduct_matVecMul_pos` for `inner_matVec_pos`; `diagonal_pos`. The last two are stated against Mathlib's `dotProduct` of `Tensor.linearEquivFun`; SciLeanFEM links it to its `inner` with `inner_eq_sum` (owner decision 3) |
| `solve_finite_termination` | the same for `solve`: if `(eliminate A b c).A` is positive definite, the result solves the reduced system | stays in SciLeanFEM: it is about `solve`, `eliminate` and `DofConstraints`; it is `cgJacobi_finite_termination` applied to the reduced system. The hypothesis reads `(Tensor.matrixEquiv (toDense (A.submatrix free free))).PosDef`, which `matrixEquiv_submatrix` rewrites as the `Matrix.submatrix` of the matrix of `A` by `SparseVector.Pattern.orderEmbedding`; the CSR ingredients are those of the row above |

Conclusion: of `Spec/Eliminate.lean` the loop and its proof (20 declarations, about 250 lines) are not needed;
`entry_eliminate` and `eliminate_b_apply` are library theorems (`getElem_submatrix`; `getElem_matVecMul_eq_sum` with
`getElem_submatrix`, 1 line); the numbering, `expand`, and the splitting of the sums over free and fixed DOFs stay in
SciLeanFEM with the CSR ingredients named above. Of `Spec/Solve.lean` the Jacobi facts go with the preconditioner to
SciLean LinearAlgebra and the two finite-termination theorems stay.

## Phase 4: SciLeanFEM migration table and close [done]

- `## SciLeanFEM migration` in this note: for every declaration of SciLeanFEM's CSR (`Assembly.CSR`, `wellFormed`,
  `ofTriples`, `entry`, `matVec`, `diagonal`, `toDense`, `isSymmetric`, `residual`, `residualNorm`,
  `jacobiPreconditioner`, `eliminate`, and the theorems of `Spec/CSR.lean`, `Spec/OfTriples.lean`, the CSR parts of
  `Spec/Eliminate.lean` and `Spec/Solve.lean`) its replacement in NumLeanSparse, or "stays in SciLeanFEM" / "goes to
  SciLean LinearAlgebra" with the reason. Note the index type change (`Nat` triples → `CooTensor X (Fin n × Fin n)`).
  The theorems of `Spec/CSR.lean` and `entry_ofTriples` are in the table `### Counterparts of the SciLeanFEM
  theorems (Phase 3)`.
- Read tier-1 `SparseMatrixSubmatrix.lean` and `SparseVectorPattern.lean` for readability on their own (Phase 2 only
  checked their length) and fix the `Rank.lean` docstring (`getElem_getElem_rank` → `indices_getElem_rank`).
- `README.md`, `AGENTS.md` (if the template changed), `NUMLEAN_GAPS.md` current; the merge section of
  `sparse_first_pass_plan.md` lists the new files.
- Exit criterion: rule 4; the table covers every declaration listed.

Settled in the phase (done):

- `## SciLeanFEM migration` in this note: the introduction (the type, the index type change, the namespaces) and three
  tables: `### Operations`, `### Theorems of Spec/CSR.lean and Spec/OfTriples.lean` and
  `### Theorems of Spec/Eliminate.lean and Spec/Solve.lean (CSR parts)`. Every declaration listed in the phase has a
  row or a named group; every NumLeanSparse name in them was checked by grep. The theorems of `Spec/CSR.lean` and
  `entry_ofTriples` are in the Phase 3 table.
- The tier-1 files `SparseMatrixSubmatrix.lean` and `SparseVectorPattern.lean` were read for readability on their own:
  shared binders in `variable`, the CSR, CSC, transpose order with the `irreducible` attributes last and explained, the
  module docstrings up to date. No statement or name changed.
- The `Rank.lean` docstring names `indices_getElem_rank`.
- `NUMLEAN_GAPS.md` and the merge section of `sparse_first_pass_plan.md` are at the pin's (edd7fb8) layout and list the
  new files of this plan.
- The example `eliminate_b_apply` (the reduced right-hand side) is in `NumLeanSparseTests/SparseMatrixMathlib.lean`.
- `README.md` points to the migration table. `AGENTS.md` is unchanged: this plan did not change the template of
  `kernel_definitions_plan.md`.
- Open, unchanged: the benchmark of rule 3 is over the 1.5 budget (1.53 to 2.09, two rounds at `load_max` 4.9) and
  waits for a re-run with `--rounds 8` on an idle machine. No benchmark was run in this phase.
