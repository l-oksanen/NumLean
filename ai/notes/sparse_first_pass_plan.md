# Sparse first pass: index arrays, `SparseVector`, `CooTensor`, `CsrMatrix`/`CscMatrix` (2026-11-13)

Workflow-archived: merged from NumLeanSparse 2026-11-17, kept as a record

NumLeanSparse adds sparse vectors, tensors and matrices to NumLean. It is a separate package only because
NumLean is being reorganized (cleanup C5); when that is done this package is merged into NumLean. So every
declaration is in namespace `NumLean` and is written as if it were already there.

This plan builds the first pass: the index array, three formats, their dense meaning, and the matrix–vector
products. **Out of scope:** solvers and any link against SuiteSparse itself, GPU code, ELL/SELL, CSF,
sparse × sparse products, reordering, I/O formats.

Base: the skeleton commit. NumLean is pinned at `612b185` (Lean 4.35.0); the pin never changes from a step.
Never `lake update`, never `lake clean`, never build Mathlib. Read `AGENTS.md` first: it binds you.

## Owner decisions (2026-11-13, fixed)

1. **One concrete type per format.** The format is not a type argument. Code that is generic over "a linear
   operator" is written over the vector-space classes, not over formats.
2. **The sparsity pattern is data, not part of a type.** Each type carries a checked invariant, built with a
   `mk?` that validates and a `mk` that takes the proof, as `Ragged`, `Bucketed` and `LookupMap` do. An
   operation on two operands with the same pattern takes `(h : A.pattern = B.pattern)`.
3. **Binary layout of SuiteSparse.** A compressed matrix is three flat arrays: pointers (length `n + 1`),
   indices (length `nnz`), values (length `nnz`); indices are sorted within a row/column and have no
   duplicates.
4. **Index width: one user-facing type with `Nat` values, three storages**, chosen dynamically: 32-bit
   (`Buffer UInt32`), 64-bit (`Buffer UInt64`), unbounded (`Array Nat`). The buffers are unsigned, so `toNat`
   is the meaning and NumLean's `Ragged`, `Bucketed` and `LookupMap` (`Buffer UInt64`) can be reused; with the
   thresholds below the sign bit is never set, so the bytes are those of SuiteSparse's signed arrays. The unbounded storage exists for consistency (an index space can
   be larger than 2^63); the others for speed. No statement and no public signature mentions the width.
5. **The width dispatch sits in the `implemented_by` body** of an operation: match once on the storage, run
   the kernel for that width. Where no kernel applies, the reference definition over `Nat` runs: very slow,
   but correct. A branch never panics. There is no user-facing width conversion.
6. **No block format.** A block matrix is `CsrMatrix` with entries `STensor R h(m, n)` (see decision 9). A
   tensor of `STensor` entries is stored flat in NumLean, so its values array has the BSR layout.
7. **No generic product over a pairing `X × Y → Z`.** There are explicit variants: scalar entries, and block
   entries (`STensor R h(m, n)` times `STensor R h(n)` gives `STensor R h(m)`), so that the block product is
   implemented with NumLean's batched GEMV/GEMM.
8. **Products are `VMul` instances** (`A *ᵥ x`), one per variant. Not `HMul`.
9. **Names.** `SparseVector`, `CooTensor`, `CsrMatrix`, `CscMatrix`: spelled out. NumLean renames `STensor` to
   `SmallTensor` in its cleanup; at the pin the name is still `STensor`. Use it as it is at the pin and write
   "small tensor" in running text; the rename is applied when the pin is bumped.

Defaults proposed by the manager and not objected to; stop with a decision question if one of them turns out
wrong, do not silently choose otherwise:

- The switch between the three storages is at the level of **one array** (`IndexArray`, Phase 1), and the
  sparse types have fields of that type. Pointers and indices of one matrix may so have different widths.
- A storage is chosen at construction from a bound on the values: below 2^31 the 32-bit storage, below 2^63
  the 64-bit one (SuiteSparse indices are signed; below these bounds signed and unsigned layouts agree).
  This default was confirmed by the owner together with decision 4.
- `CsrMatrix` and `CscMatrix` are two readings of one compressed layout; `transpose` between them moves no
  data.
- Higher rank is covered by index types: `CsrMatrix X I J` with `I`, `J` any `IndexType` (for example
  `I = Fin n × Fin m`). `CooTensor X I` has one index type `I` of any rank.

## Rules

1. **Dense meaning first.** Every type has `toDense` into the corresponding `Tensor`, and every operation has
   a theorem `toDense (op a) = op' (toDense a)` (or the `VMul` form of it). These theorems are the
   specification; they are stated in the tier-1 file of the topic.
2. **Reference definition + kernel.** An operation is a readable definition over the `Nat`-valued API. Its
   compiled body is attached with `implemented_by` (decision 5) and lives under `Internal/`. Each such pair
   has a run-time test comparing kernel and reference on random inputs for all three storages, since Lean
   does not check `implemented_by`.
3. **Kernels, not element loops.** A product is: gather by index, a batched dense kernel, a segmented
   reduction over the pointers. Use NumLean's kernel stack (`TensorKernelOps`, the batched GEMM/GEMV of
   `TensorRingOps`, `Ragged` segments) where it fits. What is missing in NumLean is written locally under
   `Internal/` and recorded in `NUMLEAN_GAPS.md` with the signature NumLean should have.
4. **Scalars.** Algebraic statements are for a lawful scalar (the weakest `Lawful*` class that makes the
   statement true). For `Float64`/`Float32` state no identity that depends on the evaluation order: only
   that the kernel computes what the reference definition computes with a stated summation order, and
   NaN/zero facts. Error bounds are not in this plan.
5. **Benchmark budgets.** Phases 5 and 6 compare with a plain C baseline (`NumLeanSparseBench/c/`, the line
   format of NumLean's `scripts/c_baseline.sh`). Budget: within 1.5× of C for the 32-bit and 64-bit storages
   at `Float64`. Numbers from a loaded machine are recorded as ungated and do not settle the budget; then the
   phase closes with the IR evidence (no boxing, no per-element dispatch in the loop) and the open
   measurement is listed for the owner.
6. Three tiers and all the rules of `AGENTS.md`. Each phase ends with the tier-1 files of its topic readable
   on their own.

## Phase 1: `IndexArray` [done]

- `IndexArray n`: an array of `n` natural numbers with three storages (decision 4). API: `get : Fin n → Nat`
  with `x[i]` notation, `ofFn`, `set`, `toList`, `map`/`fold` as far as later phases need them, `Decidable`
  equality, extensionality by `get`. Two arrays with the same entries are equal as far as every statement is
  concerned, whatever their storage: decide and document how (a quotient, as `Buffer` does, or a normal-form
  invariant "the smallest storage that fits"); stop with a decision question if neither works cleanly.
- Construction from a bound: `IndexArray.ofFn (bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound)` picks the
  storage; `set` beyond the current storage re-packs.
- The pattern for kernels: a combinator or a small set of `@[specialize]` loops generic over an index-integer
  class with instances for `UInt32`, `UInt64` and `Nat`, so that later phases write a kernel once. Show with an
  IR test that the 32-bit and 64-bit instances compile to loops on unboxed integers.
- Predicates later phases need: `Sorted` (strictly increasing on a range), `Bounded` (all entries `< m`),
  monotone pointers (compare `OffsetsValid` in NumLean's `Data/Tensor/Ragged.lean`: reuse or generalize it,
  do not copy it), each with a decision procedure that compiles to a loop.
- Raw access for foreign code: the 32-bit and 64-bit storages expose their `Buffer` without a copy.

### Decisions taken in Phase 1

- **`IndexArray n` is a quotient of its three storages** (`IndexArray.Storage n`: `u32`, `u64`, `nat`) by
  equal entries, as NumLean's `Buffer` is the quotient of `ByteArray`. The storage is invisible in the logic:
  arrays with the same entries are equal (`IndexArray.ext`, no proof obligation), `DecidableEq` is the loop
  over the entries, and `set` never re-packs down; an operation picks a storage for its result and no
  statement depends on the choice.
- **Rejected: a normal form** ("the smallest storage that fits" as an invariant). `set` of the last large
  entry back to a small value would need an O(n) scan to know that the array fits a smaller storage again,
  and every kernel output would have to be normalized (a scan and a possible re-pack) to establish the
  invariant, which is cost for no statement that needs it.

- **Raw access lives in `Internal/IndexArray/Raw.lean`.** `toBuffer32`/`toBuffer64` return the stored buffer
  without a copy when the width matches and convert otherwise; `ofBuffer32`/`ofBuffer64` wrap a buffer. They
  carry the SuiteSparse `int32_t`/`int64_t` byte layout. `unsafeStorage` (in `IndexArray.lean`) is the view
  for kernels and tests; it never defines a logical value.
- **The kernel template is `withStorage` with `IndexInteger`.** A kernel is a named `@[specialize]` function
  over `[IndexInteger ι]`; `Internal.withStorage` matches once on the storage and applies the kernel at
  `UInt32`, `UInt64` or `Nat`. Each compiled operation is a reference definition plus an `implemented_by`
  body that does this; the IR test shows no boxing in the 32-bit and 64-bit loops. Operations defined in
  `IndexArray.lean` itself match on `unsafeStorage` and call the `Storage`-level kernels of `Kernels.lean`,
  because that file cannot import `IndexArray`.
- **Offsets generalize NumLean's.** `IndexArray.OffsetsValid` is `Tensor.OffsetsValid` for any storage
  (`offsetsValid_ofBuffer64_iff`); the merge entry is in `NUMLEAN_GAPS.md`.

State at the end of the phase (all items done; later phases use these names):

- **API of `IndexArray n`** (`IndexArray.lean`, tier 1): `x[i]` for `Fin n` and for `Nat` with `i < n`,
  `@[ext] ext`, `DecidableEq` through the named loop `decideEq`, `ofFn bound f h` (storage by `bound`:
  below 2^31 `u32`, below 2^63 `u64`, else `nat`), `ofArray` (bound from one pass), `set` (re-packs up only),
  `toList`, `foldl`, `map`, `Inhabited`, `Repr`. Lemmas in `IndexArrayLemmas.lean` (`getElem_ofFn`,
  `getElem_set`, `foldl_eq_foldl_toList`, `getElem_map`, `toList_map`, `foldl_ofFn`, ...); no lemma or
  signature mentions a width.
- **Predicates, each a `Prop`, a reference `Bool` check, an `_eq_true_iff` theorem and a `Decidable` instance
  that names a compiled loop:** `Bounded x m` / `isBounded`, `Sorted x start stop` / `isSorted` (strictly
  increasing on the range, `stop` cut at `n`; `sorted_iff_adjacent` reduces it to neighbours),
  `OffsetsValid nValues p` / `isOffsetsValid` (fields `size_pos`, `getElem_zero`, `getElem_le_getElem_succ`,
  `getElem_le`). The width-free generic parts (`pairwise_iff_adjacent`, `adjacentIncreasing`,
  `offsetsValidCheck`) are in `Internal/IndexArray/Predicates.lean`.
- **Layering.** `Internal/IndexArray/Storage.lean` (storage, `Storage.set`, `Storage.get_set`),
  `IndexInteger.lean` (class and `@[specialize]` loops: `foldRange`, `allRange`, `allAdjacent`, `map`),
  `Kernels.lean` (kernels on `Storage`, no `IndexArray`), `Dispatch.lean` (`withStorage`), `Raw.lean`.
  `implemented_by` bodies in `IndexArray.lean` are thin unsafe wrappers that match once on
  `x.unsafeStorage`; a new operation outside `IndexArray.lean` itself (later phases) uses `withStorage`.
- **Kernel rules found by the IR test** (`NumLeanSparseTests/IndexArrayIR.lean`): the kernel is a named
  `@[specialize]` def and the lambda given to `withStorage` only applies it (a kernel body in the lambda
  is shared across the three branches and goes through closures with boxed entries); a test whose outcome
  depends on the width (does `m` fit the entry type?) is decided outside the loop, with one loop body per
  case; `Nat` to `USize` conversions happen only on values below the store size. The loops stop at the
  first failure (`allRange`, `allAdjacent`), since NumLean's `Fold` cannot break.
- **Checks Phase 1 has.** Every kernel has a run-time test against its reference on all three storages, and
  the tests were mutation-checked (a deliberate change made `numleansparsetests` exit 1). IR assertions
  (`checkLoop`: no box/unbox in the family, `assertHotPath` on each loop with nothing exempted except the
  listed cold set-up) exist for the `IndexInteger` loops (sum, below-`m`, increasing, subrange, widening and
  narrowing `map`) and for the `bounded`, `sorted` and `offsets` kernels, at 32 and 64 bits. `foldl` and
  `map` (`foldlKernel`, `mapKernel`) have run-time tests only, no IR assertion (their IR was inspected on
  probe wrappers). Where a phase needs IR evidence (Phases 5 and 6, rule 5), `checkLoop` and the mutation
  checks are the pattern to reuse.
- **Unused-variable linter** is disabled on the few defs whose hypothesis is only for the value lemma
  (`Storage.ofFn`, `toBuffer32`, `toBuffer64`); the statement is then part of the docstring.
- **`NUMLEAN_GAPS.md`** has entries, each with a merge signature: early-exit `USize` range loops
  (`Buffer.allRange`, `Buffer.allAdjacent`), `Buffer.usize`, the `IndexInteger` class, and the width of
  `Ragged.offsets` / `Tensor.OffsetsValid`.
- `NumLeanSparse.lean` starts with `module` (public imports need it). `Raw.lean` imports
  `NumLean.Data.Tensor.Ragged` for the offsets link.

**Exit criterion:** `lake build` with no warnings; run-time tests of all three storages incl. re-packing; the
IR test; `NUMLEAN_GAPS.md` current. **Met** (gate passed; the benchmarks and C baselines of rule 5 start in Phase 5).

## Phase 2: `SparseVector` [done]

- `SparseVector X I`: indices (`IndexArray`, sorted, bounded by the size of `I`) and values (a flat tensor of
  `X`). `mk?`/`mk`, `nnz`, `toDense : Tensor X I`, `ofDense` (drops zeros), `getElem` by binary search with
  `x[i] = (toDense x)[i]`.
- Operations with their `toDense` theorems: scalar multiple, negation, `dot` with a dense vector (gather +
  dot), `axpy` into a dense vector (scatter-add), sparse + sparse (merge; the same-pattern variant with
  `h : x.pattern = y.pattern` is a dense operation on the values).
- The vector-space instances a format can honestly have (for example scalar multiplication); addition
  changes the pattern and is a function, not necessarily an instance: decide by what NumLean's classes
  require and record the choice.

**Exit criterion:** builds with no warnings; the `toDense` theorems; run-time tests for all three storages. **Met** (gate passed; all items done, the instance choice recorded above).

### Decisions taken in Phase 2

- **The pattern is a structure, checked data.** `SparseVector.Pattern n` (`SparseVectorPattern.lean`) holds
  `nnz`, `indices : IndexArray nnz`, `sorted` and `bounded`, with a `DecidableEq` (the numbers, then the
  arrays), `union`, a `Membership Nat` instance decided by `findSorted`, `mem_union` and `ext_of_mem`. A
  `SparseVector X I` is `pattern` and `values : Tensor X (Fin pattern.nnz)`; no type mentions the pattern.
  The same-pattern operation takes `h : x.pattern = y.pattern` (decidable) and acts on the values
  (`addSamePattern`, with `addSamePattern_eq_add`).
- **Instances: `Zero`, `SMul K`, `Neg` and `Add` (the merge).** Each has its `toDense` theorem. `AddMonoidOps`,
  `AddGroupOps`, `LawfulModuleOps` and Mathlib's `Module` are not given: their laws are equations of vectors,
  and vectors are equal only when their patterns are, so `(0 : K) • x` and `-x + x` (explicit zeros kept) are
  not `0`, although their `toDense` is. Equality of `toDense` plus equal patterns gives equality
  (`ext_of_toDense`).
- **Reference definitions with an `implemented_by` kernel:** `IndexArray.findSorted`, `toDense` (scatter),
  `ofDense` (compaction), `Tensor.gatherAt`, `axpy` (scatter-add, in place on an exclusive `y`) and `add`
  (one two-pointer merge pass over two index arrays of any widths). Each body matches once on the storage
  (the inner dispatch of `add` is a named `@[specialize]` kernel), never panics, and runs the reference where
  a size does not fit a `USize`. **Compositions of kernels, no body of their own:** `dot` (`gatherAt` and
  `tensorDot`), `•` and `-` (tensor operations on the values) and `addSamePattern` (a tensor sum on the
  values).
- **The storage of an output is chosen from the bound `nI`** (`IndexArray.ofFn`'s rule: `UInt32` up to 2^31,
  `UInt64` up to 2^63, `Nat` above): `ofDense`, `union` and `add` do it; the pattern-preserving operations
  keep the storage of their input.
- **`IndexInteger` has a builder** (`emptyWithCapacity`, `push`, with their size laws) and `ofNatUSize` with
  `IndexInteger.cast`, the cross-width conversion of the merge. The kernels that build an index store
  (compaction, merge) are written once over it.
- **`add` combines two stored entries with `X`'s `+`**, not the flat add of `K`, because `add` takes `[Add X]`
  (an `implemented_by` body has the signature of its reference). The run-time body of `axpy` instead computes
  `a * v + y` on the flat components of `K`, so it equals the reference only where `•` and `+` of `X` act
  componentwise (scalars, pairs); its docstring says so. A later kernel states which of the two it uses.
- **`dot` is `x.values.dot ((y.reindex (J := Fin nI) rfl).gatherAt x.indices x.pattern.bounded)`**: the value is that of `tensorDot` over the stored entries
  in increasing position order, components in flat order; no `Float` identity beyond that. `dot_eq_dot_toDense`
  needs `StarAddMonoid K` (for `star 0 = 0`) and `LawfulZero` of `X`. Its proof is
  `Internal.dot_gatherAt_eq_dot` with `IndexArray.Sorted.injective`.
- **`findSorted`** (`IndexArray.findSorted a start stop v`, binary search on a position range; width-free part
  `Internal.lowerBound` in `Internal/IndexArray/Search.lean`) has the characterization `findSorted_eq_some_iff` /
  `findSorted_eq_none_iff` under `Sorted`; its kernel returns `none` where `v` does not fit the entry type, as
  the reference does.
- **Dispatch forms, as the IR showed them (this qualifies Phase 1's "a new operation uses `withStorage`").**
  (a) `toDense` and `axpy` match on the `Storage` directly (`scatterStorage`, `scatterAddStorage`), and `gatherAt`
  on `idx.unsafeStorage`: with `withStorage` the IR had one kernel copy shared by the three storages, with the
  instance as a run-time object. (b) `add` dispatches with two nested `withStorage` calls inside the choice of
  the output width from `nI` (27 kernel copies, none with closures), which works only because each lambda
  merely applies a named `@[specialize]` kernel (`mergeKernelLeft`, `mergeKernel`); an inline inner
  `withStorage` made the outer branches share one copy that read through closures. A later phase uses (a) when
  it has one index array and (b) when a kernel needs several widths at once, and checks the IR either way.
- **`lcProof` has two uses, both documented.** In `toDenseImpl`, `axpyImpl` and `gatherAtImpl` it links the
  unsafe storage view to `Bounded` of the pattern, so the unchecked accesses are justified (they also rest on
  `IndexInteger.toNat_toUSize`). In `ofDenseImpl` and `addImpl` it stands for `Sorted` and `Bounded` of the
  indices the kernel computed.
- **Tier-1 size:** `SparseVector.lean` is 324 lines, slightly over the ~300 guide; `Pattern` moved to
  `SparseVectorPattern.lean` and the long proofs are `Internal.*` (`eq_add_of_cases`, `eq_of_kept_indices`,
  `dot_gatherAt_eq_dot`, ...). A later phase that adds to the file moves something out first.

State at the end of the phase (later phases use these names):

- **`SparseVector X I`** (`SparseVector.lean`, tier 1): `mk?`/`mk`, `nnz`, `indices`, `x[i]` (`get`),
  `toDense`, `ofDense`, `Zero`/`SMul`/`Neg`/`Add`, `addSamePattern`, `axpy`, `dot`, with `getElem_toDense`,
  `getElem_toDense_index`, `getElem_toDense_of_forall_ne`, `toDense_ofDense`, `toDense_zero`, `toDense_smul`,
  `toDense_neg`, `toDense_add`, `toDense_addSamePattern`, `axpy_eq`, `dot_eq_dot_toDense`. Smaller lemmas
  (`mk?_eq_some`, `pattern_*`, `ext_of_toDense`, `union_comm`, `nnz_ofDense`, ...) in `SparseVectorLemmas.lean`.
- **For `CsrMatrix`'s `A[i, j]`:** `IndexArray.findSorted x start stop v` on the range of a row.
- **For the products:** `Tensor.gatherAt xs idx h` (`Gather.lean`) gathers through an index array of any width,
  and the scatter kernels (`Internal/SparseVector/Kernels.lean`: `scatterLoop` with `copyBlock`/`axpyBlock`,
  `scatterStorage`, `scatterAddStorage`) write or add blocks at the positions of an index store.
- **For `toSparseVector` and `row`:** `SparseVector.mk` (or `mk?` when the facts are to be decided).
  A `SparseVector` owns its arrays, so a Phase 4 `row` copies its segment of the column indices and values
  unless Phase 4 decides on a view type. Phase 4 decided: it copies (see "Decisions taken in Phase 4").
- **`NUMLEAN_GAPS.md`** has, besides Phase 1's entries, the scatter, scatter-add and gather entries and the
  `IndexInteger` class with its builder and `cast`, each with the merge signature and file.
- **Checks.** Every `implemented_by` of the phase has a run-time test on the three storages (bounds 2^31,
  2^40, 2^70, widths checked), mutation-checked, and an IR probe for the kernels with `app`/`pap`/instance
  objects forbidden (`SparseVectorIR.lean`, `GatherIR.lean`).

## Phase 3: `CooTensor` [done]

- `CooTensor X I`: a list of (index, value) entries, index in `I` of any rank stored as its linear position
  (`IndexArray`; the per-axis alternative was rejected, reasons below). Duplicates are allowed and mean the
  sum; the order is free.
- `empty`, `push`, `append`, `ofFn`, `toDense` (sum of the entries at each index, in stored order), `nnz`,
  with the `toDense` theorems of the constructors (exact or lawful, below) and a compiled `toDense`
  (scatter-add).
- `compress`: sort by index and sum duplicates (`toDense` unchanged; result sorted and duplicate-free). The
  reference definition and a compiled body (stable `bucket?` sort, run numbering, scatter-add); the pieces
  NumLean lacks are gaps.
- `toSparseVector`, for every `I` (rank 1 included).

**Exit criterion:** as Phase 2. **Met** (gate passed; all items done. The decisions below record the choices).

### Decisions taken in Phase 3

- **An index is stored as its linear position, in one `IndexArray`.** `CooTensor X I` (`CooTensor.lean`)
  holds `nnz`, `indices : IndexArray nnz` with `Bounded nI` (the entries `(toFin i).1`), and
  `values : Tensor X (Fin nnz)`. Rejected: one `IndexArray` per axis. Reasons: (1) `IndexType I nI` has no
  axes, only `toFin : I → Fin nI`, so arrays per axis would need a shape structure on `I` that a single
  index type of any rank does not have; (2) assembly stores one number per entry under one bound `nI`, and
  `SparseVector.Pattern` already holds linear positions, so `toSparseVector` re-wraps the compressed arrays
  for every `I`; (3) the position of `I × J` is row-major (`toFin (a, b) = toFin b + nJ * toFin a`), so the
  order `compress` produces is the CSR order of Phase 4, whose `ofCoo` reads the row `p / nJ` and the column
  `p % nJ` of each compressed position.
  Cost: one division per entry in Phase 4, and positions up to `nI * nJ`, so a 64-bit storage where two
  32-bit axis arrays would take the same bytes.
- **The summation order of `toDense` is part of its definition.** `(toDense x)[i]` is
  `Fin.foldl x.nnz (fun acc k => if x.indices[k] = (toFin i).1 then acc + x.values[k] else acc) 0`
  (`getElem_toDense`): the entries at an index are added in stored order, starting from `0`, with `X`'s `+`
  and the accumulator on the left. Two kernels compute this order bit for bit at `Float64`: the scatter-add of
  `toDense` (`scatterAddKernel`, whole `X`s read and written with `HasFlatRepr.get`/`set`, `o + e`) and the
  same kernel run through the run numbers inside `compress`. The run-time tests compare both with a model that
  adds in the same order, and with the fold of `getElem_toDense`, including `-0.0` and NaN payloads; no
  theorem pins any other order.
- **`toDense` facts: exact for `push`, `ofFn` and empty positions, lawful for `empty` and `append`.**
  `getElem_toDense_push`, `getElem_toDense_ofFn` and `getElem_toDense_of_forall_ne` hold for every `X`
  (they follow the fold, so they are true at `Float64`). `toDense_empty` and `toDense_append` need the flat
  laws (`LawfulZero`, `LawfulAdd`, and `SparseVector.Internal.add_assoc_of_flat`): the first part's sum is the
  start of the second part's fold, and the fold started at `a` is `a +` the fold started at `0` only for an
  associative `+`. At `Float64` the append is therefore a run-time fact (the tests compare bit for bit with
  the model that adds in stored order), not a theorem. The folds are generic lemmas about index arrays and
  tensors in `Internal/CooTensor/ToDense.lean` (`condFold_push`, `condFold_append`, ...).
- **`compress` reuses the kept positions of `ofDense`.** `compress x` has the positions with at least one entry
  (`keptPositions nI (hasEntry nI x.indices)`, `keptIndices`: sorted, bounded, storage chosen from `nI`) and the
  value `(toDense x)[p]` at each. It is a reference definition (one search of the entries per position, so
  `O(nI * nnz)`); its compiled body (`Internal.compressImpl`) is the stable sort, one pass that numbers
  the runs of equal positions (pushing each distinct position once, in the width chosen from `nI`), and
  the scatter-add of `toDense` through the run numbers, which gives the reference bits. `sorted_compress`, `getElem_values_compress`,
  `exists_indices_compress_iff`, `getElem_toSparseVector` and `toDense_toSparseVector` are exact for every `X`;
  only `toDense_compress` needs `0 + a = a` (flat laws), because a position with an entry holds `0 + (the
  sum)`. `toSparseVector` is `compress` as a `SparseVector X I` for every `I` (rank 1 is `Fin n`; for `I × J`
  it is the vector of the linear positions).
- **The sort of `compress` is `bucket?` passes.** `CooTensor.Internal.sortPermutation`
  (`Internal/CooTensor/Sort.lean`) is a stable sort permutation (`LookupMap n n`) of an index store of any
  width: one `bucket?` pass when the bound is at most `max (2 * n) (2 ^ 16)`, otherwise an LSD radix sort of
  `8`- to `16`-bit digits, each pass one `bucket?` call (its linear certificate check runs once per pass),
  the passes composed with `Tensor.gather`. Digits are computed on words below `USize.size` and on `Nat`s
  above, so every storage sorts. `none` (the reference runs) where a size does not fit or a pass is
  rejected. The multi-pass sort with one certificate is a gap (`NUMLEAN_GAPS.md`).
- **`mk?` decides `Bounded`, `mk` takes the proof; the constructors keep the invariant.** `push`, `append`
  and `ofFn` use `IndexArray.push`, `IndexArray.append` and `IndexArray.ofFn nI` (the storage is chosen from
  `nI`; `push` and `append` re-pack up only), so no constructor scans the indices.
- **The compiled `compress` is sort, run numbering, scatter-add; its output width comes from `nI`.**
  `Internal.compressImpl` (`CooTensor.lean`) calls `compressStorage` (`Internal/CooTensor/Kernels.lean`), which
  picks the entry type of the new positions from `nI` as `IndexArray.ofFn` does (`UInt32` up to 2^31, `UInt64`
  up to 2^63 when `nI ≤ USize.size`, `Nat` above), then matches once on the input storage (`withStorage`, each
  lambda only applying the named kernel `compressKernel`). The kernel: `sortPermutation`; `runNumbers` (one
  pass along the sorted order that pushes each distinct position once and writes the run number of every
  source entry into a `Buffer UInt64`); `scatterAddKernel` through the run numbers into `replicate 0` with one
  entry per run. The reference runs where a size does not fit or a sort pass is rejected. Reusing the
  scatter-add of `toDense` is what makes both bit-identical to the fold.
- **`lcProof` has three uses in this phase, all documented.** `toDenseImpl` (stands for `x.bounded`, linking the
  unsafe storage view to `Bounded`); `compressImpl` (the facts about the computed result: the new positions
  are below `nI`); `compressKernel` (the run numbers are below the number of runs, the hypothesis of
  `scatterAddKernel`). A wrong run number would index out of the output with no run-time guard; a mutation
  showed it, and the tests are what stands between the kernel and that.
- **`toSparseVector` is for every `I`.** It is `compress x` as a `SparseVector X I` (rank 1 is `I = Fin n`; for
  `I × J` it is the vector of the linear positions). `getElem_toSparseVector` and `toDense_toSparseVector` are
  exact for every `X`; no per-rank conversion exists or is needed.
- **Open style point.** `Internal.hasEntry` (`Internal/CooTensor/Compress.lean`) takes its argument `p` after
  the colon (`: Fin n → Bool := fun p => …`) instead of naming it before; to be fixed when that file is next
  touched.
- **`IndexArray.push` and `append`** (`IndexArray.lean`, from `Storage.push`, `Storage.append`) re-pack up only;
  `append` of different widths gives the wider storage. No statement mentions the width; the tests check it.
- **Where the proofs are.** `CooTensor.lean` has statements and proofs of at most about 10 lines; the folds
  are generic lemmas about `IndexArray` and `Tensor` in `Internal/CooTensor/ToDense.lean` and `Compress.lean`
  (no import cycle: they do not mention `CooTensor`). With `SparseVector.Internal.Algebra` imported, NumLean's
  `getElemSetElemLhs` linter is active, so the `getElem` lemmas of `push`, `append` and `ofFn` cast the index
  (`Fin.cast (nnz_push x i v).symm …`) to keep `Tensor`'s own `getElem` and are not `simp` lemmas.

State at the end of the phase (later phases use these names):

- **`CooTensor X I`** (`CooTensor.lean`, tier 1): fields `nnz`, `indices : IndexArray nnz`, `bounded :
  indices.Bounded nI`, `values : Tensor X (Fin nnz)`; `mk?`/`mk`, `empty`, `push x i v`, `append` (`++`), `ofFn`,
  `toDense`, `compress`, `toSparseVector`. Smaller lemmas (`mk?_eq_some`, `nnz_*`, the `getElem` of `indices` and
  `values` for `push`/`append`/`ofFn`) in `CooTensorLemmas.lean`.
- **For `CsrMatrix.ofCoo`:** `compress x` with `sorted_compress` (strictly increasing linear positions, so
  CSR order for `I × J`), `getElem_values_compress` (the value at a position is `(toDense x)[p]`),
  `exists_indices_compress_iff` (positions are exactly the ones with an entry) and `toDense_compress`
  (lawful `X`). The position `p` splits into the row `p / nJ` and the column `p % nJ`.
- **Exact for every `X`:** `getElem_toDense`, `getElem_toDense_push`, `getElem_toDense_ofFn`,
  `getElem_toDense_of_forall_ne`, `getElem_values_compress`, `getElem_toSparseVector`,
  `toDense_toSparseVector`. **Lawful** (flat laws): `toDense_empty`, `toDense_append`, `toDense_compress`.
- **Kernels** (`Internal/CooTensor/`): `scatterAddKernel`/`scatterAddStorage` (`Kernels.lean`: scatter-add of
  whole `X`s through an index store, repeated positions in table order, generic target `Tensor X I'`);
  `sortPermutation`/`sortPermutationStorage` (`Sort.lean`: stable sort permutation as a `LookupMap n n` of a
  store of any width, one `bucket?` pass or an LSD radix sort, the passes composed with `lookupComp`);
  `runNumbers`, `compressKernel`, `compressStorage` (`Kernels.lean`). A counting sort of the other index
  (CSR ↔ CSC) reuses `sortPermutation`.
- **`IndexArray.push`/`append`** with `getElem_push`, `getElem_append`, `toList_push`, `toList_append`,
  `Bounded.push`, `Bounded.append`.
- **Checks.** Run-time tests on the three storages (bounds 2^31, 2^40, 2^70, widths checked) with duplicates,
  `-0.0` and NaN, bit for bit: `CooTensorRun.lean` (constructors, `toDense`, reference `compress`),
  `CooTensorSortRun.lean`, `CooTensorCompressRun.lean`; IR probes in `CooTensorIR.lean` (`toDenseImpl`, the
  sort, `compressStorage`: no `app`/`pap`/`IndexInteger.mk`, unboxed). Mutation-checked.
- **`NUMLEAN_GAPS.md`** has, for this phase, the COO scatter-add with repeated positions (in the scatter-add
  entry), the stable radix sort of keys below a bound (`radixSort?`, `LookupMap.comp`) and the runs of equal
  keys with a segmented reduction (`Runs`, `Ragged.segmentFold`), each with its merge signature and file.

## Phase 4: `CsrMatrix` and `CscMatrix` [done]

- One compressed layout (decision 3) under `Internal/`, with its invariant: pointers monotone from `0` to
  `nnz`, indices bounded, sorted and duplicate-free within each segment. Compare with `Ragged`: a compressed
  matrix is a ragged array of sparse rows. Build on `Ragged`/`OffsetsValid` if the widths allow it; otherwise
  say in `NUMLEAN_GAPS.md` what `Ragged` would need (it is fixed to `Buffer UInt64` at the pin, which is the
  64-bit storage here).
- `CsrMatrix X I J` and `CscMatrix X I J` as its two readings: `mk?`/`mk`, `nnz`, `toDense : Tensor X (I × J)`,
  `getElem` at `(i, j)`, `row`/`col` as a `SparseVector` (the segment copied, see the decisions), `transpose` (no data moved) with
  `toDense A.transpose = (toDense A).transpose`, `ofCoo` (through `compress`) and `toCoo`, `ofDense`,
  CSR ↔ CSC conversion (a real conversion: counting sort by the other index).
- The values of a matrix with a fixed pattern form a vector space: scalar multiple, and same-pattern addition
  with `h : A.pattern = B.pattern`.
- Raw access for foreign code: the three arrays as buffers, without a copy, for the 32- and 64-bit storages,
  and a test that reads them from a C function through a struct with the field layout of CSparse's `cs`
  (no SuiteSparse is linked).

**Exit criterion:** as Phase 2, plus the C layout test. **Met** (gate passed; all items done. The decisions and the state below record the result).

### Decisions taken in Phase 4

- **`row` and `col` copy their segment; there is no view type.** `CsrMatrix.row A i : SparseVector X J` and
  `CscMatrix.col A j : SparseVector X I` (`CsrMatrix.lean`, `CscMatrix.lean`) build a `SparseVector` that owns
  its arrays: the indices of the segment by `IndexArray.extract` (in the storage of the matrix, so the
  width is kept), the values by NumLean's `Tensor.View.extract` of the contiguous window
  `Layout.contiguous1D`, as `Ragged.segment` builds the view of a segment
  (`Internal/Compressed/Segment.lean`). The cost is `O(entries of the segment)`, stated in the docstrings; the
  entry law is `getElem_row : (A.row i)[j] = A[i, j]` (and `getElem_col`). Rejected: a `SparseVectorView`
  (or a `SparseVector` over a window of the matrix's arrays): it would be a second sparse-vector type, with
  every operation of `SparseVector` stated twice or lifted through a class, which goes against decision 1
  (one concrete type per format); and the pattern of a window is not a `SparseVector.Pattern`, whose
  `indices` array has exactly `nnz` entries. Reasons for copying: the segment of a sorted array is
  sorted, so the copy needs no check; it is one `memcpy` of the words per array; and a caller that
  wants no copy reads `A[i, j]` or the arrays of the matrix directly. This closes the point that Phase 2 left
  open.
- **One layout under `Internal/Compressed/`.** `CompressedPattern nOuter nInner` (`nnz`, `pointers : IndexArray
  (nOuter + 1)`, `indices : IndexArray nnz`, with the four invariant facts as fields: offsets valid, last
  pointer `nnz`, indices bounded, sorted and duplicate-free in each segment) and `CompressedLayout X`, which adds
  the values. `CsrMatrix X I J` (rows outer) and `CscMatrix X I J` (columns outer) are structures with the one
  field `layout`, so `transpose` is `⟨A.layout⟩` and moves nothing. `Ragged` is not the base: its offsets are a
  `Buffer UInt64` at the pin, a fixed width, while the pointers here are 32-bit, 64-bit or `Nat` by `nnz`.
  `NUMLEAN_GAPS.md` says what `Ragged` needs to be the base.
- **Linear positions.** `CompressedPattern.positions so si bound` (`outer k * so + indices[k] * si`) gives
  `toLinear` (`so = nInner`, `si = 1`), a `SparseVector.Pattern (nOuter * nInner)`, and `ofLinear` is its
  inverse (quotient and remainder, pointers by `countPointers`), with `toLinear_ofLinear` and the search
  correspondence `findSorted_toLinear`. Through it `toDense` (`SparseVector.toDense` of `toSparseVector`),
  `ofDense` (`SparseVector.ofDense`), `ofCoo` (`CooTensor.compress`, then `ofLinear`) and `toCoo` reuse the
  kernels of `SparseVector` and `CooTensor`; none is written twice.
- **Exact and lawful.** Exact for every `X` (they follow the folds, so they are true at `Float64`): `getElem_*`
  entry laws, `toDense_ofCoo`, `toDense_ofDense` (with `LawfulBEq`), `toDense_toCsc`/`toDense_toCsr` (the
  values are moved, never added), `getElem_toDense_transpose`, `getElem_row`/`getElem_col`. Lawful (`LawfulZero`,
  `LawfulAdd`, ...): `toDense_toCoo` (`0 + v` is `v` only under the flat laws; at `Float64`, `0.0 + -0.0`), and
  `toDense_zero`/`smul`/`neg`/`addSamePattern`.
- **`transpose` versus `toCsc`/`toCsr`.** `transpose` reinterprets the layout. `toCsc`/`toCsr`
  (`compressByInner`) are real conversions: a reference (search of every position, `O(nI * nJ)`) and a
  compiled body that is a counting sort: the outer indices by `positions`, the stable `sortPermutation` of the
  inner indices, `countPointers` of the sorted keys as the new pointers, and gathers of the outer indices and of
  the values through the permutation. The radix test runs at `2^20` columns, since `2^40` pointers cannot be
  allocated.
- **`toDense_transpose` at scalar entries only.** `Tensor.transpose` takes scalars at the pin, so
  `toDense A.transpose = (toDense A).transpose` is stated for scalar `R`; for blocks only the entrywise
  `getElem_toDense_transpose` holds. `NUMLEAN_GAPS.md` has `Tensor.transposeBlocks`.
- **Vector space: no `Module` instance.** `0`, `c • A`, `-A` and `addSamePattern A B h` (`h : A.pattern =
  B.pattern`) act on the values and keep the pattern, as for `SparseVector`: no `AddMonoidOps`, `AddGroupOps`,
  `LawfulModuleOps` or `Module` instance, because explicit zeros keep the pattern, so `0 + A` and `A` differ
  as data. The theorems are `toDense_zero`, `toDense_smul`, `toDense_neg` and `toDense_addSamePattern`.
- **Raw access.** `pointersBuffer32/64` and `indicesBuffer32/64` (and `valuesData`) return the stored `Buffer`
  without a copy where the width matches and a converted copy otherwise; `ofBuffers32/64` wrap and validate
  through `mk?`. For CSC the arrays are the `p` and `i` of CSparse's `cs`; for CSR they are the `cs` of the
  transpose. The test (`CompressedRawRun.lean`) declares `@[extern c inline]` functions that fill a struct
  with the field layout of `cs_di`/`cs_dl` from `lean_sarray_cptr` pointers and run a gaxpy; no SuiteSparse
  is linked; the extern functions are never evaluated at compile time.
- **Uses of `lcProof`.** Only where the kernel computes facts the logic does not see: `CscMatrix.toDense`
  (the bound of the column-major positions, `columnMajor_lt`) and `compressByInner` (`bounded` and `sorted`
  of the gathered indices, documented as for `compress`). The kernels of `positions` and `countPointers`
  clamp or guard instead and use none. No `implemented_by` body panics.

### State at the end of Phase 4

- `CsrMatrix X I J`, `CscMatrix X I J` (`CsrMatrix.lean`, `CscMatrix.lean`, `CsrCscConversion.lean`), with
  `pointers`, `indices`, `values`, `nnz`, `pattern`, `layout`, `mk?`, `ofValid`, `A[i, j]`, `toDense`, `ofDense`,
  `ofCoo`, `toCoo`, `row`/`col`, `transpose`, `toCsc`/`toCsr`, `0`, `c • A`, `-A`, `addSamePattern`, raw buffers.
- Phase 5 needs: `CsrMatrix`/`CscMatrix`; `pointers`, `indices`, `values`; `CompressedPattern.positions`
  (`so si bound`) and `CompressedPattern.outer` (the outer index of a stored entry; `positions 1 0 nOuter` is
  the compiled expansion, the outer index of each entry); `CompressedPattern.countPointers` (compiled offsets from
  keys); `toSparseVector` and `toLinear`; the gather `Tensor.gatherAt` and the scatter-add kernels of
  `SparseVector`/`CooTensor`.
- Phase 6 needs `expandBlocks` and its prerequisites: the expanded indices are affine in the block indices
  (`positions` with strides `m` and `n` gives the scalar positions) and `ofLinear` rebuilds the layout;
  the block values are a `Tensor (STensor R h(m, n)) (Fin nnz)`, whose scalars are the entries in row-major
  block order (checked in Phase 6 by `BlockLayout` and `BlockLayoutRun`); `Tensor.transpose` for non-scalar entries
  is a gap (Phase 6 transposes the blocks with `STensor.transpose` inside the product).
- New general-purpose API outside the matrix files: `IndexArray.extract` (with `Storage.extract`; a gap entry
  gives its merge signature) and `Gather.Internal` widened from `X : Type` to `X : Type u`. Everything else
  is additive and local under `Internal/`, each kernel that NumLean lacks or has only in narrower form
  (offset expansion, counted offsets, the index-store gather) has a `NUMLEAN_GAPS.md` entry.
- Sizes of tier 1: `CsrMatrix.lean` is 311 lines, a little over the ~300 guide; `CscMatrix.lean` is 257 and
  the conversions and `transpose` are in `CsrCscConversion.lean` (198). Line 121 of `CsrCscConversion.lean`
  is too long and should be wrapped when the file is next touched.
- Width-specific names (`…32`/`…64`) appear only in `Internal/Compressed/Raw.lean` and the two matrix types'
  raw accessors, as raw access needs; no statement mentions a width.
- Tests: `Main.lean` runs `CompressedPatternRun`, `CsrMatrixRun`, `CscMatrixRun`, `CompressedOpsRun`,
  `CompressedRawRun`, `CompressedConversionRun` and `CompressedKernelsRun`; IR checks are in
  `CompressedIR.lean`.

## Phase 5: Products with scalar entries [done]

- `VMul` instances: `CsrMatrix R I J *ᵥ Tensor R J`, `Tensor R I *ᵥ CsrMatrix R I J`, the same two for
  `CscMatrix`, and matrix times dense matrix (`Tensor R (J × L)`), each with
  `toDense A *ᵥ x = A *ᵥ x` as the specification.
- Kernels per rule 3 for the 32- and 64-bit storages, the reference definition otherwise (decision 5).
  The row-oriented product is gather + multiply + segmented sum; the column-oriented one is scatter-add.
- Benchmark per rule 5: a 5-point Laplacian on a square grid and a random matrix with about 10 entries per
  row, `n` about 10^6, against a C CSR loop.

**Exit criterion:** builds with no warnings; the specification theorems; kernel-against-reference tests; IR
evidence; benchmark numbers recorded with the load of the machine.

**Benchmark result** (`scripts/bench_spmv.sh --rounds 4`, `GATE_TRIES=6`; line appended to
`perf/kernels/spmv.jsonl`): 2026-11-14, commit `3c45859`, `gated: true`, `rounds_gated: 4` of 4,
`load_max: 2.53`, cpu 11. Median over the rounds, `n = 10^6`, budget 1.5× for every kernel (all within budget,
no finding):

| kernel | Lean ns | C ns | ratio | budget |
|---|---|---|---|---|
| `csr_matvec_laplace5_i32` | 3 846 514 | 3 396 153 | 1.049 | 1.5 |
| `csr_matvec_laplace5_i64` | 4 552 620 | 3 792 624 | 1.114 | 1.5 |
| `csr_vecmat_laplace5_i32` | 5 142 787 | 3 991 472 | 1.173 | 1.5 |
| `csr_vecmat_laplace5_i64` | 5 938 121 | 4 414 528 | 1.220 | 1.5 |
| `csr_matvec_random10_i32` | 22 630 580 | 20 710 958 | 1.012 | 1.5 |
| `csr_matvec_random10_i64` | 25 036 118 | 23 182 696 | 1.023 | 1.5 |
| `csr_vecmat_random10_i32` | 26 804 074 | 22 812 304 | 1.075 | 1.5 |
| `csr_vecmat_random10_i64` | 29 996 606 | 24 079 790 | 1.162 | 1.5 |

**Exit criterion: met.** Builds with no warnings; the six specification theorems; kernel-against-reference tests
(bit for bit at `Float64`, all nine pointer/index storage pairs); IR evidence (s3 to s5); a gated benchmark with
the load recorded (above), all ratios within 1.5×. Nothing is open; the benchmark could be repeated on a quieter
machine (`load_max` was 2.53, below the gate's 6) but no number is ungated.
The benchmark times only `matVecMul` and `vecMatMul`; the later fix of the dense-matrix loop order did not touch
them, so the numbers stand.

### Decisions taken in Phase 5

- **Fused kernels, one pass each.** The row kernel gathers, multiplies and sums in one loop; the scatter kernel
  adds into the output in place. Separate gather, batched multiply and segmented-sum passes would store the
  gathered vector and the products, which doubles or triples the memory traffic of a loop bound by it and would
  miss the 1.5× budget of rule 5. The gap entries give the merge forms (`Ragged.segmentGatherDot`,
  `Ragged.scatterAddScaled`, and the row-block forms for the dense matrix).
- **The stored value is on the left in every product**, `v * x[·]`, also in `x *ᵥ A`, where the dense law is
  `x[i] * A[i, j]`. For a commutative scalar the two agree, so the specification theorems (which assume a
  commutative ring) are unaffected; one row kernel and one scatter kernel serve all six products. The block
  entries of Phase 6 are not commutative: settled in Phase 6 (see its decision on the factor order).
- **`foldSegment` and `foldInner` are the reference orders** (`Internal/Compressed/Fold.lean`): the first adds the
  entries of a segment in stored order, the second adds into each inner index in increasing stored position.
  The kernels follow them, so at `Float64` they give the reference's bits (tested with NaN payloads, signed
  zeros, infinities), the dense-matrix kernels included (their inner loop `addScaledBlock` adds
  `out + a * b`, not `SparseVector.Internal.axpyBlock`'s `a * b + out`, which `SparseVector.axpy` needs). The
  factor order of a product is not observable (the compiler treats `fmul` as commutative), so no test tells
  `out + a * b` from `a * b + out`: that the kernel matches its reference is a matter of the code, which the
  review checks.
- **The `Nat` storage gets the generic kernel** (`ι = Nat`); the reference definition runs only where a size does
  not fit a `USize` (`SegmentProductFit`, `MatrixProductFit` give `none`). No body panics.
- **`lcProof`** stands for the bound `pattern.bounded` of the unchecked reads and writes at `idx[k]`, in
  `segmentProductLeft`, `scatterProductLeft`, `rowMatrixLeft` and `scatterMatrixLeft` (the dispatch lambdas of
  `withStorage`): `unsafeStorage` is a view of the stored indices, so the kernel can use the fact and the logic
  cannot see it. Each use is documented at the definition.
- **The products live in `SparseMatrixProduct.lean`**, not in `CsrMatrix.lean`, which is already over 300 lines;
  the file is 223 lines, with no proof over 2 lines (the layout-level sum lemmas are in
  `Internal/SparseMatrixProduct/Spec.lean`).
- **Benchmark matrices**: the 5-point Laplacian of a 1000×1000 grid (nnz 4 996 000) and a random matrix with 10
  distinct columns per row (nnz 10^7), `n = 10^6`, built from NumLean's xorshift64 on both sides. Pointers and
  indices are `Buffer UInt32`/`Buffer UInt64`, made into matrices by `CsrMatrix.ofBuffers32`/`ofBuffers64`, so the
  widths are forced. The Lean code is in `NumLeanSparseBench/Main.lean` only: Lake builds the root module of a
  `lean_exe`, and a second module would need a `lean_lib` in `lakefile.toml`.

### State at the end of Phase 5

- Tier 1 `SparseMatrixProduct.lean`: `CsrMatrix.matVecMul`/`vecMatMul`/`matMul`, the same for `CscMatrix`, their
  `VMul` instances, entry laws (`getElem_matVecMul`, …) and the six `toDense_…` specification theorems.
- Reference folds: `CompressedLayout.foldSegment`, `foldInner` (with `foldSegment_add_eq_sum`,
  `foldInner_add_eq_sum`) in `Internal/Compressed/Fold.lean`; the sum lemmas of the products in
  `Internal/SparseMatrixProduct/Spec.lean`.
- Kernels (namespace `CompressedLayout.Internal`): row kernel `segmentProductStorage` (`Kernels.lean`), scatter
  kernel `scatterProductStorage` (`ScatterKernels.lean`), dense-matrix forms `rowMatrixStorage` and
  `scatterMatrixStorage` (`MatrixKernels.lean`, inner loop `addScaledBlock`); bodies
  `…Impl` attached by `@[implemented_by]`, fallbacks `…Ref`. Phase 6 reuses the folds as the reference orders and
  the dispatch form (b).
- Tests: `SparseMatrixProduct` (compile time), `SparseMatrixProductRun`, `SparseMatrixProductKernelsRun` (from
  `Main.lean`), `SparseMatrixProductIR`. Benchmark: `NumLeanSparseBench/Main.lean`, `c/spmv.c`, `c/spmv.budget`,
  `scripts/bench_spmv.sh`, records in `perf/kernels/spmv.jsonl`.
- Open style points in `SparseMatrixProduct.lean` (not blocking): four proof lines over 100 characters, and
  entry laws written `[(i, l)]` where NumLean writes `[i, l]`; to be fixed when the file is next touched.

## Phase 6: Products with block entries [done]

- Check and state as a test that `Tensor (STensor R h(m, n)) (Fin nnz)` is stored as `nnz * m * n` scalars in
  row-major block order (decision 6).
- `VMul` instances for `CsrMatrix (STensor R h(m, n)) I J` with vectors `Tensor (STensor R h(n)) J`, giving
  `Tensor (STensor R h(m)) I`, and the transposed product. Specification: the product agrees with the scalar
  matrix obtained by expanding the blocks (`expandBlocks : CsrMatrix (STensor R h(m, n)) I J →
  CsrMatrix R (I × Fin m) (J × Fin n)`, with its `toDense` theorem).
- Kernel: gather the `x` blocks by column index, one batched GEMV over the nonzeros, segmented sum over the
  row pointers. If NumLean's batched GEMV at the pin cannot express this without a copy, record the gap and
  use the nearest form.
- Benchmark per rule 5: 3 × 3 blocks on the grid Laplacian pattern, against a C BSR loop.
- This note: what the merge into NumLean needs (`NUMLEAN_GAPS.md` reviewed, names to change at the pin bump,
  files that extend existing NumLean files).

**Exit criterion:** as Phase 5.

**Exit criterion: met, with one open measurement.** Builds with no warnings; the specification theorems (the
`toDense` laws of `expandBlocks` and the four product theorems); kernel-against-reference tests (bit for bit at
`Float64`, shapes `h(3, 3)`, `h(2, 3)`, `h(5, 2)`, all nine pointer/index storage pairs); IR evidence (s6, s7:
straight-line inner loops at `h(3, 3)`, the hot-path preset with nothing exempted); the benchmark recorded with
the load of the machine (below). **Open:** that recording is ungated and three of its four ratios are over the
1.5× budget, so the budget is not settled; the gated repeat on an idle machine is the owner's.

**Benchmark result** (`scripts/bench_bsrmv.sh --rounds 4`, `GATE_TRIES=6`; line appended to
`perf/kernels/bsrmv.jsonl`): 2026-11-14, commit `f47c994`, **`gated: false`**, `rounds_gated: 1` of 4,
`load_max: 4.34`, cpu 11. **Every number below is ungated: it does not settle the budget.** The gate (the pinned
core idle) opened in one round only; other jobs were running on the machine (load average 3.5 to 4.3). Median
over the rounds, `n = 10^6` block rows, 4 996 000 blocks of 3 × 3, budget 1.5×:

| kernel | Lean ns | C ns | ratio | budget |
|---|---|---|---|---|
| `bsr3_matvec_laplace5_i32` | 59 940 946 | 47 870 927 | 1.302 | 1.5 |
| `bsr3_matvec_laplace5_i64` | 101 088 790 | 51 787 350 | 2.343 | 1.5 (over, ungated) |
| `bsr3_vecmat_laplace5_i32` | 112 392 530 | 43 051 958 | 2.530 | 1.5 (over, ungated) |
| `bsr3_vecmat_laplace5_i64` | 72 524 506 | 40 082 450 | 2.171 | 1.5 (over, ungated) |

Three of the four ratios are over 1.5, but none of them is gated, and the spread between the i32 and i64 rows
(the `matvec` i64 row is slower than i32, the `vecmat` i32 row slower than i64, the reverse of what the widths
suggest) is typical of a loaded machine. They are not findings yet and the budget is not raised. The phase
closes on the IR evidence of s6 and s7 (straight-line inner loops at `Float64` `h(3, 3)`, no box, unbox or
`Nat.`). **Open for the owner:** repeat `scripts/bench_bsrmv.sh --rounds 4` with `GATE_TRIES=6` on an idle
machine; if a gated ratio is then over 1.5 it is a finding about the kernels (the scatter kernel allocates the
row's `x` block once per row, s7), not a reason to raise the budget.

### Decisions taken in Phase 6

- **`expandBlocks` is `ofCoo` of the scalar entries in block order.** `Internal.expandedCoo A` is a
  `CooTensor` over `(I × Fin m) × (J × Fin n)` with `nnz * (m * n)` entries; entry `k * (m * n) + a * n + b`
  is component `(a, b)` of block `k`, at the row-major position of `((i, a), (j, b))` (`blockPosition`, the
  product instance of `IndexType` twice) computed from the linear position of the block (`toLinear`, once).
  The values are `Tensor.flat A.values` with no copy (decision 6: the values array has the BSR layout), and
  the index array is `IndexArray.ofFn`, so the width follows the size of the scalar matrix. It has no kernel
  of its own, like `dot`: it is a composition of `ofCoo`'s kernels (a sort of `nnz * m * n` positions), for
  specifications and tests. Its `toDense` law, `getElem_toDense_expandBlocks` (and the matrix form
  `getElem_expandBlocks`), is stated for `[AddZeroClass R]`: `ofCoo` adds every entry to `0`, so a stored `v`
  reads back as `0 + v`. At `Float64`, which has no such instance, a stored `-0.0` reads back as `0.0`; the
  run-time tests use values without `-0.0` and check the identity there.
- **The block products are two new definitions and their `VMul` instances.** `blockMatVecMul` and
  `blockVecMatMul` fold `acc + v.matVecMul x[j]` (`foldSegment`) and `acc + (STensor.transpose v).matVecMul
  x[i]` (`foldInner`), reusing NumLean's `STensor.matVecMul` and `STensor.transpose`, with `[Zero R] [Add R]
  [Mul R]`; no small-tensor operation was added. The `VMul` instances are on the types
  `CsrMatrix (STensor R h(m, n)) I J`, so the scalar instances of Phase 5 are not chosen (a compile-time test
  states it by `rfl`). The entry laws are `Tensor.getElem_ofFn`, exact for every `R`.
- **The factor order settles the point Phase 5 left open.** The stored scalar is on the left in every scalar
  product, `v[a, b] * x[j][b]` and, for the transposed product, `v[a, b] * x[i][a]`: `x *ᵥ A` at block level is
  the sum of `Aᵀ x[i]`, a matrix-vector product with the transposed block on the left, not `x[i]ᵀ A`. The
  entries of the blocks are scalars of a commutative ring in the specification, so the order of the two
  factors of one scalar product does not matter for the theorems; what matters for the code is that one row
  kernel and one scatter kernel serve both, and that every product of the scalar-entry case is the same
  expression at `m = n = 1`. The blocks themselves do not commute, which is why `x *ᵥ A` uses the transposed
  block as the matrix and not a vector-matrix product. Not an observable choice at `Float64`
  (the compiler treats `fmul` as commutative), as in Phase 5.
- **Fused kernels, not NumLean's batched GEMM.** The plan's wording was a gather, one batched GEMV over the
  nonzeros and a segmented sum. At the pin `TensorRingOps.tensorGemm` with a batch shape takes its operands
  through affine layouts: the stored blocks are affine in `k` (`k * (m * n) + a * n + b`), but the blocks of
  `x` are at `idx[k] * n + b`, which no affine layout describes, so the batched form needs a copy of the
  gathered blocks (`nnz * n` scalars) and stores the products (`nnz * m`) before a segmented sum that NumLean
  lacks: three passes and two temporaries for a loop bound by memory traffic, as in Phase 5. So the row kernel
  (`blockProductStorage`) and the scatter kernel (`blockScatterStorage`) are single passes with the additions of
  the references. The gaps are "A segmented block product with a gathered operand (the BSR product)", the
  scatter-add entry (its block form) and "Reads and writes of a small tensor at a `USize` offset"
  (`blockRead`, `blockWrites`: NumLean's `readFlatImpl`/`writeFlatImpl` take a `Nat` offset, which left a
  `USize.toNat`/`USize.ofNat` round trip in the loop).
- **How the literal shape reaches the loops.** The shape `(m, n)` is a `Nat`, which the specialiser does not
  specialise on. The loops (`blockSegmentLoop`, `blockProductLoop`, `blockScatterSegmentLoop`,
  `blockScatterLoop`) take the block step `(k, j, o, out) ↦ out'` (and, for the scatter, the load of `x[o]`) as
  function arguments, which the specialiser compiles into them; `blockStep`/`blockScatterStep` build the step
  from the shape, and the dispatch `blockProductStorage`/`blockScatterStorage` and the bodies
  `blockMatVecMulImpl`/`blockVecMatMulImpl` are `@[inline]`. At a call with a literal shape the small tensors
  of the step fold to straight-line scalar code (15 loads, 9 multiplications, 9 additions and 3 stores per
  block at `h(3, 3)`, pinned by the IR test). The cost is a rule for callers: **call the products at a literal
  shape.** At a concrete scalar and a variable shape the step is NumLean's dispatch over every covered shape,
  and the code generator does not finish (`LCNF simp`, 200 000 heartbeats). The reference definitions are
  `@[nospecialize]` for the same reason, and the run-time tests that are generic in the shape take the
  product as a function given at each literal shape. This is recorded as the gap "Code generation of
  `STensor.matVecMul` at a concrete scalar".
- **The uses of `lcProof`** are the unchecked reads and writes of the block step (`ArrayType.uget`/`uset` in
  `blockRead`, `blockWrites`) and the size hypothesis `hstep` of the kernels, for which `blockProductLeft` and
  `blockScatterLeft` (the dispatch lambdas of `withStorage`) give `lcProof`: every write is an `ArrayType.uset`,
  which keeps the size, and the reads are in range because the segment ends are clamped to `nnz`, the stored
  column is below `nInner` (`pattern.bounded`, which the logic does not see through `unsafeStorage`) and the
  scalar counts fit a `USize` (`BlockProductFit`, `none` otherwise). Each use is documented at the definition,
  as in Phase 5.
- **The scatter kernel loads `x[o]` once per row**, as a small tensor passed to the inner loop: one small
  tensor per row, none per stored block (the IR test exempts exactly that constructor,
  `STensor.Float64.T3.mk`, in the row loop at packed widths). The alternative, reading the block per stored
  block, costs three extra loads per block and no allocation; it is the first thing to try if the gated
  benchmark finds the scatter kernel over budget.
- **The specification** is four theorems under `[CommRing R] [Star R] [TensorRingOps Ks R]
  [LawfulTensorRingOps Ks R]`, the class set of Phase 5, on the flattened vectors (the zero-copy
  `STensor.toTensors` then `Tensor.uncurry`): `toDense_expandBlocks_blockMatVecMul`,
  `blockVecMatMul_toDense_expandBlocks`, `expandBlocks_blockMatVecMul`, `blockVecMatMul_expandBlocks`. The two
  sides add in different orders, so they are not facts about `Float64`; the run-time tests compare the
  products with the model of the stored blocks bit for bit and with the expanded matrix on integer data.
  The proofs of the dense theorems are 9 lines in tier 1, chaining the fold-to-sum lemmas of
  `Internal/BlockMatrixProduct/Spec.lean` (the tier-1 file cannot be imported by Internal, which would have
  to mention the definitions).
- **The tier-1 file** `BlockMatrixProduct.lean` is 235 lines, no proof over 9 lines, no line over 100
  characters; the module doc has the products table and the summation order.

### State at the end of Phase 6

- Tier 1 `BlockMatrixProduct.lean`: `CsrMatrix.expandBlocks`, `getElem_toDense_expandBlocks`,
  `getElem_expandBlocks`, `blockMatVecMul`, `blockVecMatMul` (with `@[implemented_by]` bodies), the two `VMul`
  instances, `getElem_blockMatVecMul`, `getElem_blockVecMatMul`, `toDense_expandBlocks_blockMatVecMul`,
  `blockVecMatMul_toDense_expandBlocks`, `expandBlocks_blockMatVecMul`, `blockVecMatMul_expandBlocks`.
- Internal, `Internal/BlockMatrixProduct/`: `Layout.lean` (`STensor.blockIndex_lt`, `size_flat_blocks`,
  `getElem_getElem_eq_getElem_flat`), `Expand.lean` (`blockPosition`, `blockPosition_lt`, `expandedCoo`, its three
  entry lemmas), `ExpandSpec.lean` (the `toDense` of `expandedCoo`), `Spec.lean` (the fold-to-sum lemmas,
  `getElem_sum_stensor`, `matVecMul_zero_left`, `transpose_matVecMul_zero_left`), `Kernels.lean` (row kernel:
  `blockSegmentLoop`, `blockProductLoop`, `blockProductKernel`, `BlockProductFit`, `blockProductLeft`,
  `blockProductStorage`, `blockStep`, `blockRead`, `blockWrites`, `blockMatVecMulImpl`, `blockMatVecMulRef`),
  `ScatterKernels.lean` (scatter kernel: `blockScatterSegmentLoop`, `blockScatterLoop`, `blockScatterKernel`,
  `blockScatterLeft`, `blockScatterStorage`, `blockScatterStep`, `blockVecMatMulImpl`, `blockVecMatMulRef`).
- Tests: compile time `BlockLayout`, `BlockMatrixProduct`; run time `BlockLayoutRun`, `BlockMatrixProductRun`
  (expansion, products against the model and the expanded matrix), `BlockMatrixProductKernelsRun` (kernels
  against the references, bit for bit, with NaN payloads, signed zeros and infinities); IR
  `BlockMatrixProductIR` (hot-path preset at 32 and 64 bits, exact instruction counts). Benchmark:
  `NumLeanSparseBench/Main.lean` (`--lines --blocks`), `c/bsrmv.c`, `c/bsrmv.budget`, `scripts/bench_bsrmv.sh`,
  records in `perf/kernels/bsrmv.jsonl` (one run, ungated, see above).
- Gaps added in this phase: the BSR row product, the block scatter-add, reads and writes of a small tensor at a
  `USize` offset, the rank-2 component law, the code generation of `STensor.matVecMul`, the sums and zero
  products of small tensors (`NUMLEAN_GAPS.md`).

### Merge into NumLean

The package becomes part of NumLean: its declarations are named as if they were already there. This answers the
last bullet of Phase 6, in three parts.

**(1) `NUMLEAN_GAPS.md`, reviewed.** The file was reviewed again against the code after
`kernel_definitions_plan.md` (its step s4, and s6 for the two entries that review added). The review checked
every declaration the file names (the local ones in `NumLeanSparse/`, the NumLean ones in the pin,
`.lake/packages/NumLean/NumLean`; a declaration that exists in neither and has a signature is a proposed
signature of the merge) and every `.lean` path it gives. It removed the names that no longer exist
(`gatherStorage`, `TensorAxpyOps`), corrected the file of several local declarations, deleted the entry that was not
a gap (the `Prop` helper for a dependent lift over a quotient), and recorded what the plan's Awkward lists name
and the file lacked: `getNat!_data_eq`, `Tensor.toFin_pair`, `getElem_eq_get_data` and the no-overflow `USize`
arithmetic. Each entry names the NumLean file it extends, and the table in part (3) agrees with those targets.
The check is of names (do they exist, where) and of target files; the proposed signatures were not compiled, and
the pin is the only NumLean this package has built against, so the entries must be rechecked at the pin bump.

**(2) Names changed at the pin bump (done).** The bump to NumLean `edd7fb8` (commit 3898fa1, after the C5 cleanup)
did the renames: `STensor` became `SmallTensor` (type, class and namespace, in the package, its tests, the
benchmark and the prose), the imports of moved NumLean modules became the umbrella `import NumLean` (the exact
imports are chosen at the merge), and the helpers that C5b replaced by `Nat` lemmas, `HasFlatRepr.block_add_le/lt`,
`Tensor.index_lt_size` and `SmallTensor.mul_add_lt`, were removed from the package's uses. The package is written
against the names of the pin; a further rename in NumLean is found by the build and the IR tests.

Names that this package defines and that NumLean has an equivalent for after the merge are removed, not
renamed: the list is in the gap entries (the local `IndexInteger.allRange`, `scatterLoop`, `copyBlock`,
`gatherKernel`, `bucketCounts`, `countPointers`, `positionsKernel`, `blockSegmentLoop`, …, "go away at the
merge").

**(3) NumLean files that the merge extends, and the new files.** The left column is in the layout of the pin
(`.lake/packages/NumLean/NumLean/`) and names the same targets as `NUMLEAN_GAPS.md`; a file marked "proposed" does
not exist at the pin and is chosen at the merge.

| NumLean file at the pin | receives (from NumLeanSparse) |
|---|---|
| `Loop/Internal/RcoNative.lean` | `allRcoNative`, `allRcoNative_eq_true` (from `IndexInteger.allRange`, `allAdjacent`); `rcoNativeEntriesFrom_usize_map_toNat`; `rangeLoop_eq_foldl`, `obs_foldl_eq_foldl` (from `SegmentLoop.lean`) |
| `Storage/BufferOps.lean`, `Storage/BufferOpsLemmas.lean` | `Buffer.allRange`, `Buffer.allAdjacent`; `Buffer.pushAt` (`pushAt_eq` in `Storage/BufferOpsLemmas.lean`); `get_uset_eq_ite` (the read of a `Buffer` after `uset`, in `Storage/BufferOpsLemmas.lean`) |
| `Storage/Buffer.lean`, `Storage/BufferLemmas.lean` | a `USize` size of a `Buffer`, `Buffer.usize` (from `IndexInteger.usize`, in `Storage/Buffer.lean`); `Buffer.size_lt_usize_size` (`Storage/BufferLemmas.lean`) |
| `Interface/ArrayType.lean`, `Interface/ArrayTypeLemmas.lean` | `ArrayType.scatterBlocks` and `toArray_scatterBlocks`; `ArrayType.scatterAddBlocks` (from `SparseVector.Internal.scatterLoop`, `copyBlock`, `scatterAddKernel`); the scatter lemma `scatter_obs_eq_foldl` (the laws and lemmas in `Interface/ArrayTypeLemmas.lean`) |
| `Interface/Host/Internal/Buffer.lean`, `Interface/Host/Internal/TensorType.lean` | the `Buffer` instances of `scatterBlocks` and `scatterAddBlocks` (the `TensorScatterAddOps` instance goes with them), next to `copyGather` |
| `Interface/TensorType.lean`, `Interface/Host/Internal/StridedTensorType.lean` | `copyGatherAt` (from `Gather.Internal.gatherKernel`) |
| `Tensor/Gather.lean` | `Tensor.gatherAt` over an `IndexArray`; `IndexArray.gather` and its law |
| `Tensor/Ragged.lean` (or the proposed `Tensor/Compressed.lean`) | `Ragged X nValues segmentCount` with `offsets : IndexArray (segmentCount + 1)` and `IndexArray.OffsetsValid` (the number of segments is an index of the type, and every proposed `Ragged` signature below is written against it); `Ragged.segmentFold`, `segmentFoldIdx`, `segmentIds`, `affinePositions`; the products `segmentGatherDot`, `segmentGatherBlockMatVec`, `segmentGatherRowsDot` (CSR row kernels: scalar, block, dense matrix) and `scatterAddScaled`, `scatterAddBlockMatVec`, `scatterAddScaledRows` (the scatter kernels); the search in one segment, `CompressedPattern.Internal.searchSegment` with `toNat_searchSegment` and `toNat_searchSegment_of_lt` (`Internal/Compressed/SearchSegment.lean`), written against `CompressedPattern.find`; the segmented selection with renumbering, `Ragged.selectSegments` and `getElem_selectSegments` (from `CompressedPattern.Internal.submatrixKernel`, `Internal/SparseMatrixSubmatrix/{Kernel,Assembly}.lean`) |
| `Tensor/Bucket.lean` | `Sorted`, `radixSort?`, `radixSortAt?`, `Tensor.bucket?_eq_some_of_keysInRange`, `Tensor.countOffsets` and its laws, `Runs` |
| `Tensor/Lookup.lean` | `LookupMap.comp` and `LookupMap.get_comp`; `getNat!_data_eq` |
| `Tensor/Basic.lean` | `getElem_eq_get_data` |
| `Tensor/Reshape.lean` | no declaration: NumLean's `Tensor.getElem_reindex_of_fin` and `getElem_reindex_to_fin` already hold for index types in any universe, so the local `Tensor.getElem_reindex_of_fin'` and `getElem_reindex_to_fin'` (`Internal/Compressed/Reindex.lean`) go away and their callers use NumLean's |
| `Index/Instances/IndexType.lean` | `Tensor.toFin_pair`, `val_toFin_pair` (next to `IndexType.toFin_prod`) |
| `Tensor/Transpose.lean` | `Tensor.transposeBlocks` and `getElem_transposeBlocks`; `Tensor.transpose` for entries with a flat representation (its scalar case becomes a one-line wrapper, with `toDense_transpose` of the compressed matrices as a corollary) |
| `Tensor/Algebra/Equiv.lean` (or `Tensor/Algebra/ProductsLemmas.lean`, next to `Tensor.matrixEquiv_mul`) | `Tensor.matrixEquiv_transpose` (from `Internal/SparseMatrixMathlib/TensorEquiv.lean`) |
| `Mathlib/Data/Fin/Foldl.lean` | `Fin.foldl_add_eq_add_sum` (`Fin.foldl_add_eq_sum` becomes its case `a = 0`); `Fin.foldl_eq_true_iff` (from `Internal/SparseMatrixSymmetry/Spec.lean`) |
| `Mathlib/Data/UInt.lean` | the no-overflow `USize` arithmetic of `Internal/IndexArray/USize.lean` (the local `toNat_add_of_lt` is `USize.toNat_add_of_lt_size`, already there) |
| upstream, not NumLean files: Lean core `Init/Data/Fin/Fold.lean` and `Init/Data/List/Lemmas.lean`, Mathlib `Mathlib/Data/Fintype/Fin.lean` and `Mathlib/Data/Fintype/BigOperators.lean` | the small lemmas of `Internal/SparseMatrixSubmatrix/{KernelSpec,Segments}.lean`: `List.card_filter_getElem` (`Mathlib/Data/Fintype/Fin.lean`), `foldl_ite_eq`, `foldl_append_of_step` (next to `Fin.foldl_succ_last`), `map_filter_congr` (next to `List.filter_congr`), `sum_filter_castSucc_lt` (`Mathlib/Data/Fintype/BigOperators.lean`), and `toNat_foldl_ite_add_one` (next to the `UInt64` lemmas of Mathlib); NumLean files only if upstream does not take them |
| `SmallTensor/Internal/HasFlatRepr.lean` | `SmallTensor.ureadFlat`, `uwriteFlat` (from `blockRead`, `blockWrites`, `BlockWrites`); `readFlatImpl` and `writeFlatImpl` become `ureadFlat ks off.toUSize` and `uwriteFlat ks off.toUSize` |
| `SmallTensor/Convert.lean` | `SmallTensor.blockIndex_lt`, `size_flat_blocks`, `getElem_getElem_eq_getElem_flat` |
| `SmallTensor/Internal/Sum.lean` | `SmallTensor.unrolledSum_eq_foldl` (the local `unrolledSum_eq_foldl_of_le` and `unrolledSum_eq_foldl` go away) |
| `SmallTensor/Equiv.lean` | `getElem_sum_stensor`, `matVecMul_zero_left`, `transpose_matVecMul_zero_left` |
| `SmallTensor/LinAlg.lean`, `SmallTensor/Internal/Generate.lean` | no declaration; the code-generation entry asks for a loop form of `matVecMul` at a symbolic length |
| `Storage/IndexArray.lean`, `Storage/IndexInteger.lean` (proposed, new) | `IndexArray.toBuffer64Wrapping` (from `Internal/IndexArray/Raw.lean`), next to `IndexArray.toBuffer64`; the rest of `IndexArray` and `IndexInteger`, below |

New files of the merge, which NumLean does not have at the pin (the paths are proposals, as in `NUMLEAN_GAPS.md`):
`Storage/IndexArray.lean` (`IndexArray`, its `Storage`, `extract`, `push`, `append`, the predicates and the search;
the files `IndexArray.lean`, `IndexArrayLemmas.lean` and `Internal/IndexArray/`), `Storage/IndexInteger.lean` (the class
`IndexInteger` and its loops, `Internal/IndexArray/IndexInteger.lean`) and `Tensor/Compressed.lean`
(`CompressedPattern`, `CompressedLayout`, the folds `foldSegment` and `foldInner`, which need `@[specialize]`;
`Internal/Compressed/`). The topic files, under the layout of `AGENTS.md`, each with its `Internal/<Topic>/`
directory where it has one; every `.lean` file under `NumLeanSparse/` is one of these or in one of these directories:

- before this plan: `SparseVector.lean`, `SparseVectorLemmas.lean` (`Internal/SparseVector/`), `CooTensor.lean`,
  `CooTensorLemmas.lean` (`Internal/CooTensor/`), `CsrMatrix.lean`, `CsrMatrixLemmas.lean` (`Internal/CsrMatrix/`),
  `CscMatrix.lean`, `CscMatrixLemmas.lean` (`Internal/CscMatrix/`), `CsrCscConversion.lean`, `Gather.lean`
  (`Internal/Gather/`; it goes into `Tensor/Gather.lean` as the row above says), `SparseMatrixProduct.lean`
  (`Internal/SparseMatrixProduct/`) and `BlockMatrixProduct.lean` (`Internal/BlockMatrixProduct/`);
- `fem_support_plan.md`: `SparseVectorPattern.lean` (`SparseVector.Pattern`, with the rank table
  `Internal/SparseMatrixSubmatrix/Rank.lean`), `SparseMatrixDiagonal.lean` (`Internal/SparseMatrixDiagonal/`),
  `SparseMatrixSymmetry.lean` and `SparseMatrixSymmetryLemmas.lean` (`Internal/SparseMatrixSymmetry/`),
  `SparseMatrixSubmatrix.lean` (`Internal/SparseMatrixSubmatrix/`), `SparseMatrixMathlib.lean` and
  `SparseMatrixMathlibLemmas.lean` (`Internal/SparseMatrixMathlib/`; they import
  `Mathlib.LinearAlgebra.Matrix.Symmetric` and `Mathlib.LinearAlgebra.Matrix.PosDef`, so the merge needs those two
  Mathlib modules in NumLean's imports), and in `Internal/Compressed/` the files `SearchSegment.lean`,
  `Reindex.lean` and `Fold.lean`.

The tests and benchmark files of `fem_support_plan.md` move with them: `NumLeanSparseTests/SparseMatrix{Diagonal,
Symmetry,Submatrix}{IR,Run}.lean` (IR checks and run-time tests, registered in `NumLeanSparseTests/Main.lean`),
the compile-time examples `NumLeanSparseTests/SparseMatrixSubmatrix.lean` and `NumLeanSparseTests/SparseMatrixMathlib.lean`
(the SciLeanFEM counterparts), and the `--select` mode of `NumLeanSparseBench/Main.lean` with the C baseline
`NumLeanSparseBench/c/select.c` (`select.budget`), `scripts/bench_select.sh` and the record `perf/kernels/select.jsonl`.

What `kernel_definitions_plan.md` created, and what moves with the merge:

- `Internal/IndexArray/Dispatch.lean`: the dispatch `IndexArray.Internal.withStorage` with the size rule (one
  comparison with `USize.size` per call, a cold `@[noinline]` formula where it fails) and its template
  docstring. It moves with `IndexArray`; the cold branch goes only if NumLean states `Buffer.size_lt_usize_size`.
- `scripts/check_trusted.py` with its allow-list (the permanent `unsafeStorage` view of
  `Internal/IndexArray/Raw.lean`): next to NumLean's `scripts/codegen_check.py`.
- `NumLeanSparseTests/DispatchCheck.lean` (`checkDispatch`, `checkNestedDispatch` and the exemptions): next to
  NumLean's codegen checks, `NumLean/Meta/CodegenCheck.lean`, which it uses.
- `NumLeanSparseTests/UnsafeStorage.lean` (`NumLean.Tests.unsafeWithStorage`): a test helper that moves with the
  tests, not into the library.

What stays in `Internal/` after the merge: the kernels that have no NumLean counterpart, together with their
specifications (`…Spec.lean`), their cold formulas and the dispatch `withStorage` with the size rule. What is
replaced by a NumLean function is listed in the entries of `NUMLEAN_GAPS.md` ("go away at the merge"). That
replacement keeps the theorems about running code only under the conditions of `## Comparison` in
`kernel_definitions_plan.md`: if NumLean keeps C5d rule 3, a replacement whose run-time body is an
`implemented_by` function (for example `Tensor.gather` through `copyGather`, with its `lcProof`s) brings trusted
code back into the package, and the trusted-code count of that note rises again; if NumLean adopts the inverted
rule, the NumLean function must be the code that runs, or have a proved equation with it. The choice of rule is
the owner's and is not settled here. `NumLeanSparseBench/` and `scripts/bench_*.sh` move to NumLean's
`Benchmarks/` and `scripts/` with their budgets, and the C baselines to `Benchmarks/CBaseline/`.
