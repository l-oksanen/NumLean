Copied from NumLeanSparse `NUMLEAN_GAPS.md` at 64d8dbb on 2026-11-17 (Phase 1 of ai/notes/sparse_merge_plan.md), with the package paths rewritten to their NumLean places; it is the work list of Phase 2, each entry and each bullet of "Smaller gaps" with a status line, "Status" and the phase in parentheses (done, with the final name and file, or not done, with the reason).
# NumLean gaps found by NumLeanSparse

Things NumLeanSparse wants from NumLean that are not there yet. The pin is never changed from a plan step.
Because this package will be merged into NumLean, an entry here is also the list of what the merge adds to
NumLean's existing files.

Every declaration named below was looked up: the local ones in `NumLean/Sparse/` (with the file the entry
gives), the NumLean ones in the pin (`.lake/packages/NumLean/NumLean`). A declaration that exists in neither,
and that is given with a signature, is *proposed*: it is the signature that the merge adds. Each entry names
the NumLean file it extends, in the layout of the pin (`Tensor/`, `Storage/`, `Interface/`, `Index/`, `Loop/`,
`SmallTensor/`, `Mathlib/`); a theorem goes to the `…Lemmas.lean` of its topic where the layout has one. The files
that do not exist at the pin are the new files of the merge, named as a proposal because the directory is chosen at
the merge: the `IndexArray` files (`Storage/IndexArray.lean`, `Storage/IndexInteger.lean`, next to
`Storage/Buffer.lean`) and the compressed format (`Tensor/Compressed.lean`, next to `Tensor/Ragged.lean`). The table of files and the
declarations each receives is in `ai/notes/sparse_first_pass_plan.md`, "Merge into NumLean".

A proposal that replaces a local kernel by a NumLean function keeps the theorems about the code that runs only
if NumLean's function is that code, or has a proved equation with it (the template of
`ai/notes/kernel_definitions_plan.md`: a public operation is a call of its kernel, and its theorems are about
that kernel). At the pin some of the functions in question have their run-time body attached by
`implemented_by` with `lcProof`s (`copyGather`, `SmallTensor.readFlat` and `writeFlat`); the entries that
propose to use them say so.

`## Open` holds the entries that are still open and `## Closed` the entries that are done, each ending with a line "Status (index storage plan, 2026-11-21): closed" that gives the final names and files as they are in the tree.

## Open

### A bound on the size of an `Array` or `Buffer` in the logic

An operation on an array of `n` entries that reads positions as `USize` needs `n < USize.size` for
`i.toUSize` to be exact. Lean's runtime guarantees it (an array cannot have `USize.size` elements,
`Init/Data/Array/Basic.lean`), but the logic has no lemma `a.size < USize.size` for `Array`, and NumLean has
none for `Buffer`, so every operation of `IndexArray` tests `n < USize.size` once per call (`withStorage`,
`NumLean/Sparse/Internal/IndexArray/Dispatch.lean`) and keeps a cold branch with the meaning of the
operation for the case that cannot happen. NumLean should state it for the buffers that its allocation functions build:

```lean
theorem Buffer.size_lt_usize_size (xs : Buffer K) : xs.size < USize.size
```

at least for a `Buffer` built by `ofFn`/`ofUFn`/`push` (the in-place builders, `Storage/BufferBuild.lean`
already branch on `m < USize.size`), which gives `n < USize.size` for the stores of an `IndexArray`. At the
merge this extends `Storage/BufferLemmas.lean`; with it, the size test and the cold branch of `withStorage`
disappear and the hypothesis `hn` comes from the store.

Status (Phase 2): not done — decision 8(2): `Buffer.size_lt_usize_size` has no proof from the available facts short of assuming it (the logic does not bound `ByteArray.size`), so it is not added; the size test and the cold branch of `withStorage` stay. `Buffer.toNat_usize` and `Buffer.usize_eq` take the bound as a hypothesis instead (`xs.size * n < USize.size`).

### Code generation of `SmallTensor.matVecMul` at a concrete scalar

`CsrMatrix.blockMatVecMul` and `blockVecMatMul` (`BlockMatrixProduct.lean`) call `SmallTensor.matVecMul` and
`SmallTensor.transpose` in a fold. Specialised to `Float64` (the code generator specialises a definition on its
instance arguments), the unrolled `unrolledSum` (a 16-case match on the length) is inlined into every caller
and the code generator runs out of heartbeats (`LCNF simp`) even at `h(2, 3)`. The two definitions are
`nospecialize`, which compiles them once for a generic scalar. NumLean could keep `matVecMul` from being
unrolled at a symbolic length, or give it a loop form for the callers that fold over many blocks. The place
is `SmallTensor/LinAlg.lean` (`SmallTensor.matVecMul`) and `SmallTensor/Internal/Generate.lean` (`unrolledSum`); nothing
here is added to NumLean by this entry.

`CsrMatrix.blockMatVecMul` has a kernel (the entry "A segmented block product with a gathered operand"), whose
body is `@[inline]` so that the shape of the caller reaches the loop. At a literal shape the block step
folds to straight-line code. At a concrete scalar and a variable shape, the same timeout happens in the
caller. The tests (`Tests/Sparse/BlockMatrixProductRun.lean`, `BlockMatrixProductKernelsRun.lean`)
are generic in the shape, so they take the product as a function given at each literal shape. The
formula `blockProductFormula`, the fallback of the dispatch, is `nospecialize`, so that it is compiled once for
a generic scalar; its cold call so passes the instance objects of the scalar, which the IR check
(`Tests/Sparse/BlockMatrixProductIR.lean`) accepts in the cold branch only (`coldInstances`). `blockVecMatMul` has the scatter kernel
(the entry "A scatter-add through an index table", its block form) with the same inlined body and the same
condition on the caller; its fallback `blockScatterFormula` is `nospecialize` too.

Status (Phase 2): not done — the entry proposes no declaration ("nothing here is added to NumLean by this entry"); it describes a code-generation limit that the callers work around (`nospecialize` formulas, products called at a literal shape).

## Closed

### Early-exit loops over a `USize` range

NumLean's native range loops (`Fold` over `Std.Rco USize`, hence `for_all`, and `ForAllIn'`) have no
break, and `Nat.all` (`Nat.decideForallFin`) counts with a `Nat`. A check such as "all entries below `m`"
or "strictly increasing" wants a `USize` counter and a stop at the first failure. Written locally as
`IndexInteger.allRange` and `IndexInteger.allAdjacent` (with `allRange.loop`, `allAdjacent.loop`) in
`NumLean/Sparse/Internal/IndexArray/IndexInteger.lean`. NumLean should have, next to `foldRcoNativeLoop`
(`Loop/Internal/RcoNative.lean`), with the lemma that it decides the bounded `∀`:

```lean
@[specialize] def allRcoNative {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    (xs : Std.Rco α) (p : (a : α) → a ∈ xs → Bool) : Bool
theorem allRcoNative_eq_true {α : Type u} [LE α] [LT α] [DecidableLT α] [RcoNativeStep α]
    [LawfulRcoNativeStep α] (xs : Std.Rco α) (p : (a : α) → a ∈ xs → Bool) :
    allRcoNative xs p = true ↔ ∀ a (h : a ∈ xs), p a h = true
```

and on top of it, in `Storage/BufferOps.lean`,

```lean
@[inline] def Buffer.allRange (xs : Buffer K) (start stop : USize) (h : stop.toNat ≤ xs.size)
    (p : K → Bool) : Bool
@[inline] def Buffer.allAdjacent (xs : Buffer K) (start stop : USize) (h : stop.toNat ≤ xs.size)
    (p : K → K → Bool) : Bool   -- `p xs[k] xs[k + 1]` for `start ≤ k`, `k + 1 < stop`, one read per entry
```

At the merge: `allRcoNative` extends `Loop/Internal/RcoNative.lean`; `Buffer.allRange` and
`Buffer.allAdjacent` extend `Storage/BufferOps.lean`.

Status (Phase 2): done — `allRcoNative` and `allRcoNative_eq_true` (with the loop `allRcoNativeLoop` and `allRcoNativeLoop_eq_all`) in `NumLean/Loop/Internal/RcoNative.lean`, next to `foldRcoNativeLoop`: the upper bound is a parameter of the loop, so a range costs no allocation, and the loop stops at the first `false`. `IndexInteger.allRange`, `allRange.loop`, `allRange.loop_eq_true_iff` and `allRange_eq_true_iff` are deleted; `IndexArray.Internal.boundedKernel` and the probes of `Tests/Sparse/IndexArrayIR.lean` take `allRcoNative (0...usize s) fun k hk => …`. `Buffer.allRange` and `Buffer.allAdjacent` are not added: these loops run over `IndexInteger.Store`, which is also `Array Nat`, so a `Buffer`-only form would have no caller. `IndexInteger.allAdjacent` stays: it carries the previous entry and reads each entry once, so it is not an `allRcoNative`.

Status (index storage plan, 2026-11-21): closed — `allRcoNative`, `allRcoNative_eq_true`, `allRcoNativeLoop` and `allRcoNativeLoop_eq_all` in `Loop/Internal/RcoNative.lean`, and `IndexInteger.allAdjacent` in `Storage/IndexInteger.lean`, as above; the IR probes of the loops are in `Tests/IR/IndexArrayIR.lean`.

### The enumeration of a `USize` range

`rcoNativeEntriesFrom_nat_map_val` (`Loop/Internal/RcoNative.lean`) gives the positions of the
enumeration of a `Nat` range, and nothing gives them for `USize`, the range of every loop over a store.
Written locally in `NumLean/Sparse/Internal/IndexArray/IndexIntegerLemmas.lean`, by the same induction on the
measure (with `USize.toNat_add_one_of_lt`), as the base of the lemmas of `IndexInteger.foldRange`.
NumLean should have it next to the `Nat` one:

```lean
theorem rcoNativeEntriesFrom_usize_map_toNat (xs : Std.Rco USize) (i : USize) (hlo : xs.lower ≤ i) :
    (rcoNativeEntriesFrom xs i hlo).map (fun a => a.1.toNat) =
      List.range' i.toNat (xs.upper.toNat - i.toNat)
```

At the merge it extends `Loop/Internal/RcoNative.lean`, and the local copy goes away.

The loops of the kernels over a store are written by hand on `USize` (no `Std.Rco` object per segment, see
`Internal/SparseMatrixProduct/Kernels.lean`), so `foldRcoNativeLoop_eq_foldl` does not apply to them either.
What they need is the same fact for any loop given by its unfolding equation, and the fact on a `Fin.foldl`
that changes one slot per step. Both are written locally in
`NumLean/Sparse/Internal/Compressed/SegmentLoop.lean` (`rangeLoop_eq_foldl`, by the induction on
`stop - k`; `obs_foldl_eq_foldl`, by `Fin.foldl_succ_last`), and `SparseVector.Internal.scatter_obs_eq_foldl`
(`Internal/SparseVector/ScatterSpec.lean`) is the two in a row. NumLean should have them next to `foldRcoNativeLoop_eq_foldl`:

```lean
theorem rangeLoop_eq_foldl (stop : USize) (loop : USize → σ → σ)
    (step : (k : USize) → k < stop → σ → σ)
    (hloop : ∀ k s, loop k s = if hk : k < stop then loop (k + 1) (step k hk s) else s)
    (start : USize) {n : Nat} (hn : stop.toNat - start.toNat = n) (s : σ) :
    loop start s = Fin.foldl n (fun s t => step (start.toNat + t.1).toUSize _ s) s

theorem obs_foldl_eq_foldl (step : Fin n → σ → σ) (obs : σ → α) (idx : Fin n → P) (g : Fin n → α → α)
    (q : P) (hstep : ∀ k s, obs (step k s) = if idx k = q then g k (obs s) else obs s) (s : σ) :
    obs (Fin.foldl n (fun s k => step k s) s) =
      Fin.foldl n (fun acc k => if idx k = q then g k acc else acc) (obs s)
```

At the merge the two move there; the segment loop of the compressed layouts (`segmentLoop_eq_foldl`, with
the pointer facts) stays with the sparse formats.

Status (Phase 2): done — `rcoNativeEntriesFrom_usize_map_toNat` (as `NumLean.rcoNativeEntriesFrom_usize_map_toNat`), `NumLean.rangeLoop_eq_foldl` (with `toUSize_add_lt` and its private helpers) and `NumLean.obs_foldl_eq_foldl` in `NumLean/Loop/Internal/RcoNative.lean`, statements unchanged, the old namespaces `IndexInteger`, `CompressedPattern.Internal` dropped; the local copies are deleted. Phase 3 change: `obs_foldl_eq_foldl` is now `Fin.obs_foldl_eq_foldl`, in `NumLean/Mathlib/Data/Fin/Foldl.lean` (statement and proof unchanged, every use switched); `rangeLoop_eq_foldl` and `rcoNativeEntriesFrom_usize_map_toNat` stay in `RcoNative.lean`. `segmentLoop_eq_foldl` and the pointer facts stay in `Internal/Compressed/SegmentLoop.lean`.

Status (index storage plan, 2026-11-21): closed — `rcoNativeEntriesFrom_usize_map_toNat` and `rangeLoop_eq_foldl` in `Loop/Internal/RcoNative.lean`, `Fin.obs_foldl_eq_foldl` in `Mathlib/Data/Fin/Foldl.lean`. The segment loop is `Tensor.Offsets.Internal.segmentLoop_eq_foldl` in `Tensor/Internal/Offsets/Walk.lean`, on `Offsets`.

### The number of elements of a `Buffer` as a `USize`

`Buffer.size` is the byte size divided by the element size, a `Nat` division (`Nat.shiftRight` for
4 and 8 bytes), so every loop over a whole buffer starts with one `Nat` operation; the IR checks of
`Tests/Sparse/IndexArrayIR.lean` allow it as the one cold instruction. Used locally as
`IndexInteger.usize s = (size s).toUSize`. NumLean should have a `USize` size read from the
`ByteArray` (`ByteArray.usize` shifted by the element size, through `implemented_by`):

```lean
@[implemented_by usizeImpl] def Buffer.usize (xs : @& Buffer K) : USize := xs.size.toUSize
```

At the merge this extends `Storage/Buffer.lean`.

Status (Phase 2): done — `Buffer.usize (xs : @& Buffer K) : USize` in `NumLean/Storage/Buffer.lean`, a safe definition (no `implemented_by`, decision 8(2)): `ByteArray.usize` divided by `n.toUSize` when `n` divides `2 ^ 32` (and fits a `USize`), and the `Nat` quotient `Buffer.usizeCold` (out of line) for any other `n`. Well-definedness: the logic does not bound the byte count and `ByteArray.usize` wraps at `USize.size`; when `n ∣ 2 ^ 32` (hence `n ∣ USize.size`) the wrap cuts whole elements, so the quotient is `(size) % (USize.size / n)`, a function of the number of elements (`USize.toNat_toUSize_div_toUSize`); for other `n` it is not (`n = 3`: `2 ^ 64 - 1` and `2 ^ 64 + 1` bytes hold the same number of elements, but `ByteArray.usize / 3` gives `(2 ^ 64 - 1) / 3` and `0`), hence the `Nat` branch rather than a hypothesis on `usize`. The test is written `2 ^ 32 / n * n = 2 ^ 32 ∧ n.toUSize.toNat = n` so that the compiler folds it at a literal `n` (`Nat.mod` and `∣` do not fold). Laws in `NumLean/Storage/BufferLemmas.lean`: `Buffer.usize_ofByteArray`, `Buffer.toNat_usize_le` (no hypothesis), and `Buffer.toNat_usize` and `Buffer.usize_eq` with the hypothesis `xs.size * n < USize.size` — the entry's `xs.size < USize.size` is false for `n > 1` (`n = 8`, `2 ^ 62` elements are `2 ^ 65` bytes, and the byte count wraps to `0`). Tests and IR check: `Tests/Storage/BufferUSize.lean`. Not used in `IndexInteger` (s14.1): `IndexInteger.usize` stays the definition `(size s).toUSize`, not a class field, and `toNat_usize` and `toNat_usize_le` are unchanged. Under the `n < USize.size` that `withStorage` gives, `Buffer.usize` is not exact at `UInt64` (`2 ^ 61` words are `2 ^ 64` bytes on a 64-bit platform, `ByteArray.usize` wraps to `0`, and `Buffer.toNat_usize` needs `size * 8 < USize.size`), so `IndexInteger.toNat_usize (h : size s < USize.size)`, which `Tests/Sparse/IndexArrayIR.lean` uses, would be false; decision 8(2) keeps the size test of `withStorage` and adds no size bound. The full-range size reads keep one `Nat.shiftRight` per call, before the loops, as the IR tests already allow.

Status (index storage plan, 2026-11-21): closed — `Buffer.usize`, `Buffer.usizeCold` and the laws `Buffer.usize_ofByteArray`, `Buffer.toNat_usize_le`, `Buffer.toNat_usize` and `Buffer.usize_eq` are deleted: nothing used them. The `USize` size of a store is `IndexInteger.usize` (`Storage/IndexInteger.lean`, `(size s).toUSize`) with `IndexInteger.toNat_usize` and `IndexInteger.toNat_usize_le` (`Storage/IndexIntegerLemmas.lean`).

### `Buffer.push` without `Nat` arithmetic

`Buffer.push` on a packed buffer reads `ByteArray.size`, divides it by the element size
(`Nat.shiftRight`) and multiplies back to get the offset of the new entry (`Nat.mul`), then `shrink`s,
`pushZeros` and `writeUInt32`/`writeUInt64` in place: two `Nat` operations on small tagged integers at every
entry. The loop that builds its output by pushing (`positionsSegment`; `prefixLoop` pushes the same way) passes the
hot-path preset of `NumLean.CodegenCheck` only with `Nat.shiftRight` and `Nat.mul` allowed
(`Tests/Sparse/CompressedIR.lean`). So does the merge loop of `SparseVector.add`
(`SparseVector.Internal.mergeLoop`, `Internal/SparseVector/Merge.lean`), which pushes each union position
(`IndexInteger.push`) and each merged value (`HasFlatRepr.push`, the same byte-size arithmetic on the value
buffer) (`Tests/Sparse/SparseVectorIR.lean`). So do the fill of the source positions of the submatrix
(`submatrixSegmentFill`) and its `prefixLoop` (`Tests/Sparse/SparseMatrixSubmatrixIR.lean`). NumLean should
have a push that appends at the byte size it
already has, with the offset as a `USize` (the loops have the number of entries they have written):

```lean
@[inline] def Buffer.pushAt (xs : Buffer K) (k : USize) (hk : k.toNat = xs.size) (x : K) : Buffer K
theorem Buffer.pushAt_eq (xs : Buffer K) (k : USize) (hk : k.toNat = xs.size) (x : K) :
    xs.pushAt k hk x = xs.push x
```

At the merge this extends `Storage/BufferOps.lean` (`pushAt_eq` in `Storage/BufferOpsLemmas.lean`); `IndexInteger.push` would then take the position, and the
two exemptions disappear.

Status (Phase 2): done — `Buffer.pushAt (xs : Buffer K) (k : USize) (hk : k.toNat = xs.size) (x : K) : Buffer K` in `NumLean/Storage/BufferOps.lean`, with the signature of the entry, safe. The byte offset is the `USize` product `k * n.toUSize`; the bytes are `Bytes.pushZeros bs n` with `x` written at that offset (`Buffer.pushAtBytes`), in place when exclusive, and trailing bytes of the representing array are not cut: `x` overwrites them, and as many zero bytes are left after it as trailing bytes, which `Rel` does not see. Because the logic does not bound the size, the product can wrap; the body (`Buffer.pushAtBody`, `NumLean/Storage/Internal/BufferOps.lean`) tests `n.toUSize.toNat = n ∧ k * n.toUSize / n.toUSize = k` and otherwise is `push` (`pushBytes`), written as the out-of-line, instance-free byte helpers `Buffer.growCold` and `Buffer.endCold` (`@[noinline]`, they take `n : Nat`; with `Buffer.endCold_add_le_size_growCold`) and the write of the element through the instance in the caller, so `pushAt_eq` needs no hypothesis. (s13 had `Buffer.pushCold`, `@[noinline, nospecialize]` with the instance as an argument; s14.1 replaced it, because in a specialised loop it made the compiler build the `ByteRepr` instance as closed constants with `pap`s and box the element, which the IR checks of `CompressedIR`, `CooTensorIR` and `SparseMatrixSubmatrixIR` reject.) At a literal `n` the test of `n` folds and the overflow test is a shift and a compare; in a loop specialised over a `ByteRepr` instance, where `n` is a run-time `Nat` argument, the test of `n` stays (`USize.ofNat`, `USize.toNat`, `Nat.decEq`; still no `Nat.mul` or `Nat.shiftRight`). Laws in `NumLean/Storage/BufferOpsLemmas.lean`: `Buffer.pushAt_eq : xs.pushAt k hk x = xs.push x`, `Buffer.pushAt_ofByteArray`, `Buffer.size_pushAt`. The IR check of `Tests/Storage/BufferUSize.lean` (a copy loop into a `Buffer UInt64` bounded by `usize`) passes `assertHotPath` with no exemption. Where it is used (s14.1): the class field `IndexInteger.pushAt` with the law `IndexInteger.pushAt_eq` (`Buffer.pushAt` at `UInt32` and `UInt64`, `Array.push` at `Nat`) and the lemma `IndexInteger.size_pushAt`; called by `Tensor.Internal.prefixLoop` (`countOffsets`, the rank table and the pointers of the submatrix), `IndexArray.Internal.gatherLoop` and `CooTensor.Internal.runLoop` (s14.2), and by `CompressedPattern.Internal.positionsSegment` with `positionsLoop` (s14.3; `positionsLoop` now tests the end of a segment, `cur ≤ next ≤ nnz`, instead of clamping it, so that the start of a segment is the number of entries pushed); none of these loops has `Nat.shiftRight` or `Nat.mul` in its IR any more. `submatrixSegmentFill` (its count, the kept positions so far, is not at hand: passing it back from the segment loop would be a pair per segment, which the IR check forbids), `SparseVector.Internal.mergeLoop` and `compactLoop` (their output count is not a loop variable) and the single pushes before the loops keep `push`. The IR exemptions (`Nat.shiftRight`, `Nat.mul`) stay in the test files unchanged: the IR tests are not edited, and the fill (`SparseMatrixSubmatrixIR.lean`) and the sparse-vector merge (`SparseVectorIR.lean`) still need them; those of `CompressedIR.lean` now match nothing in its loops.

Status (index storage plan, 2026-11-21): closed — `Buffer.pushAt` in `Storage/Buffer/Ops.lean`, with `Buffer.Lemmas.pushAt_eq`, `Buffer.Lemmas.size_pushAt` and `Buffer.Lemmas.pushAt_ofByteArray` in `Storage/Buffer/OpsLemmas.lean`; the class field `IndexInteger.pushAt` with its law `IndexInteger.pushAt_eq` in `Storage/IndexInteger.lean`, and `IndexInteger.size_pushAt` in `Storage/IndexIntegerLemmas.lean`. The loops that push with it are `Tensor.Internal.prefixLoop` (`Tensor/Internal/CountOffsets.lean`), `Tensor.Internal.runLoop` (`Tensor/Internal/Runs/Kernels.lean`) and `Tensor.Offsets.Internal.positionsLoop` (`Tensor/Internal/Offsets/Positions/Kernels.lean`); its IR check is `Tests/Storage/BufferPushAt.lean`.

### An index-integer class: packed word stores and `Array Nat` behind one interface

A kernel over an `IndexArray` is written once and compiled for its three storages (`Buffer UInt32`,
`Buffer UInt64`, `Array Nat`). NumLean's `ByteRepr` abstracts the packed element of a `Buffer`, but
nothing abstracts "a store of index integers with an unchecked `USize` read, a builder, `toNat` and
`toUSize`" across a packed buffer and an `Array Nat`. Written locally as `NumLean.IndexInteger`
(`NumLean/Sparse/Internal/IndexArray/IndexInteger.lean`), instances `UInt32`, `UInt64` and `Nat`; the
merge moves it to NumLean as it is:

```lean
class IndexInteger (ι : Type) extends LT ι, LE ι where
  Store : Type
  size (s : Store) : Nat
  uget (s : Store) (k : USize) (hk : k.toNat < size s) : ι
  toNat (x : ι) : Nat
  toUSize (x : ι) : USize
  toNat_toUSize (x : ι) (h : toNat x < USize.size) : (toUSize x).toNat = toNat x
  ofNat (v : Nat) : ι
  ofNatUSize (v : Nat) (u : USize) : ι          -- `u = v.toUSize`; the fixed widths read `u`
  ofUFn (m : Nat) (f : (k : USize) → k.toNat < m → ι) : Store
  size_ofUFn (m : Nat) (f : (k : USize) → k.toNat < m → ι) : size (ofUFn m f) = m
  emptyWithCapacity (c : Nat) : Store
  size_emptyWithCapacity (c : Nat) : size (emptyWithCapacity c) = 0
  push (s : Store) (x : ι) : Store              -- in place when `s` is exclusive
  size_push (s : Store) (x : ι) : size (push s x) = size s + 1
  wrap {n : Nat} (s : Store) (h : size s = n) : IndexArray.Storage n
  decLt (x y : ι) : Decidable (x < y)
  decLe (x y : ι) : Decidable (x ≤ y)
  decEq (x y : ι) : Decidable (x = y)
```

(`wrap` names `IndexArray.Storage`, which the merge brings along.) The loops `foldRange` (NumLean's
`Fold` over `start...stop`), `allRange`, `allAdjacent` and `map` are generic over it, and
`cast x := ofNatUSize (toNat x) (toUSize x)` converts between two entry types (the merge of
`SparseVector.add` compares the entries of two storages in the output's type). At the merge it is a new file `Storage/IndexInteger.lean` (a proposal) next to
`Storage/Buffer.lean`, and its loops use the two `Buffer` helpers above instead of the local ones.

Status (Phase 2): done — moved as it is to `NumLean/Storage/IndexInteger.lean` (lemmas: `NumLean/Storage/IndexIntegerLemmas.lean`), declaration names unchanged; its loops are covered by the entry "Early-exit loops over a `USize` range" (`allRcoNative` replaces `allRange`; `allAdjacent` stays). The files of `IndexArray` that it serves moved with it: `Storage/IndexArray.lean`, `Storage/IndexArrayLemmas.lean` and `Storage/Internal/IndexArray/` (`Dispatch`, `Kernels`, `Predicates`, `Raw`, `Search`, `Storage`). They import specific modules of `Loop/`, `Storage/` and `Mathlib/`, no topic umbrella and nothing of `Tensor/` or `Sparse/`.

Status (index storage plan, 2026-11-21): closed — `IndexInteger` and its three instances are in `Storage/IndexInteger.lean`, its lemmas in `Storage/IndexIntegerLemmas.lean`; `IndexArray` is in `Storage/IndexArray.lean` and `Storage/IndexArrayLemmas.lean`, with its representation, dispatch and kernels in `Storage/Internal/IndexArray/` (`Storage.lean`, `WithStorage.lean`, `Formula.lean`, `Kernels.lean`, `KernelsSpec.lean`, `Dispatch.lean`, `Fit.lean`, `Adjacent.lean`, `Raw.lean`). `IndexArray n` is the one index storage of the host: the table of `Tensor.LookupMap`, the table of `Tensor.Offsets`, the keys of `Tensor.bucket?` and `Tensor.radixSort?`, and the indices of the sparse formats.

### `Ragged.offsets` and `Tensor.OffsetsValid` are fixed to `Buffer UInt64`

`Tensor.OffsetsValid` (`Tensor/Ragged.lean`) states its four conditions through `Buffer.getNat!` of
a `Buffer UInt64`, and `Ragged.offsets` is that buffer, so a ragged tensor cannot hold 32-bit offsets and
every CSR pointer array is 64-bit. `NumLeanSparse` has the same conditions for any storage as
`IndexArray.OffsetsValid` (`NumLean/Sparse/IndexArray.lean`), with the loop `IndexArray.isOffsetsValid` (one
fused loop at `UInt32`, `UInt64` or `Nat`), `decideOffsetsValid` and the lemmas `le_of_le`, `le_nValues` (`NumLean/Sparse/IndexArrayLemmas.lean`);
`IndexArray.offsetsValid_ofBuffer64_iff` (`Internal/IndexArray/Raw.lean`) shows that on a wrapped 64-bit
buffer it is `Tensor.OffsetsValid`. At the merge:

```lean
-- Tensor/Ragged.lean
structure Ragged (X : Type u) (nValues : Nat) (segmentCount : Nat) ... where
  values : Tensor X (Fin nValues)
  offsets : IndexArray (segmentCount + 1)
  valid : offsets.OffsetsValid nValues

-- the 64-bit special case, kept for the callers of `Buffer UInt64` offsets
abbrev Tensor.OffsetsValid (nValues : Nat) (offsets : Buffer UInt64) : Prop :=
  (IndexArray.ofBuffer64 offsets rfl).OffsetsValid nValues
```

`Ragged.segmentCount` is then the index of the type, not `offsets.size - 1`, and `Ragged.mk?` takes an
`IndexArray (segmentCount + 1)` and decides `OffsetsValid` by `isOffsetsValid`.

Every proposed `Ragged` signature in this file is written against this structure: `Ragged X nValues segmentCount`,
with `nValues`, `segmentCount` and the other sizes (`n`, `nd`, `nx`, `m`) implicit `Nat` binders in the style
of a `variable {nValues segmentCount : Nat}`, and `segmentCount` itself where the number of segments appears (the
`Fin segmentCount` of a segment, the size of the result of a segmented reduction).

At the merge `IndexArray` itself and `IndexArray.OffsetsValid` are new files, and the change above extends
`Tensor/Ragged.lean`.

A compressed matrix is a ragged array of sparse segments: `Ragged` offsets over `IndexArray`, with the
last offset equal to `nValues` (`Ragged` allows `≤`: a ragged array may leave values unused, a compressed
matrix may not), plus an inner index array that shares the offsets (segment `o` is the stored positions
`offsets[o] ≤ k < offsets[o + 1]`, in which the inner indices are bounded and strictly increasing).
`CompressedPattern` (`NumLean/Sparse/Internal/Compressed/Pattern.lean`) is exactly that, written locally
because `Ragged` fixes the offsets to `Buffer UInt64`: `nnz`, `pointers : IndexArray (nOuter + 1)` with
`OffsetsValid nnz` and last entry `nnz`, `indices : IndexArray nnz`, and the per-segment `Sorted`; it
is shared by CSR (outer = row) and CSC (outer = column), and `CompressedLayout` adds the values as
`Tensor X (Fin nnz)`. At the merge, with `Ragged.offsets : IndexArray (segmentCount + 1)`:

```lean
-- Tensor/Ragged.lean or a new (proposed) Tensor/Compressed.lean: the ragged array of `nnz` values
-- whose offsets end at `nnz`, with the segments' shared inner indices
structure CompressedPattern (nOuter nInner : Nat) where
  nnz : Nat
  offsets : IndexArray (nOuter + 1)      -- `Ragged.offsets` of a `Ragged (Fin nInner) nnz nOuter`
  indices : IndexArray nnz               -- `Ragged.values`, a `Tensor (Fin nInner) (Fin nnz)`
  ...                                    -- `OffsetsValid`, last entry, `Bounded`, per-segment `Sorted`
```

so the pointers, `OffsetsValid`, `start`/`stop` and the segment lookup are `Ragged`'s (`Ragged.segment`)
and `CompressedPattern` keeps only the last-entry equality and the sortedness of each segment as extra
fields; `CompressedPattern.mk?` decides the four facts through `Ragged.mk?` (offsets) and the per-segment
`IndexArray.decideSorted`. The `outer` of a stored position (the inverse of the segments) would be a
`Ragged` function too: the segment of a value position, by bisection on the offsets.

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); `Ragged.offsets` and `Tensor.OffsetsValid` are unchanged (decision 8(2)). `IndexArray` and `IndexArray.OffsetsValid` (with `isOffsetsValid`, `decideOffsetsValid`, `le_of_le`, `le_nValues`) moved to `NumLean/Storage/IndexArray.lean` and `NumLean/Storage/IndexArrayLemmas.lean`, and `IndexArray.offsetsValid_ofBuffer64_iff` to `NumLean/Tensor/Ragged.lean`.

Status (index storage plan, 2026-11-21): closed — `Tensor.Offsets nSegments nValues` (`Tensor/Lookup.lean`) holds a `table : IndexArray (nSegments + 1)` that is `IndexArray.OffsetsValid nValues` (`Storage/IndexArray.lean`), the one definition of valid offsets, checked by `IndexArray.isOffsetsValid`; `Tensor.Offsets.mk?` builds it, its laws are `Tensor.Lemmas.Offsets.mk?_eq_some` and the other lemmas of `Tensor.Lemmas.Offsets` (`Tensor/LookupLemmas.lean`). `Tensor.Ragged X nSegments nValues` has `offsets : Offsets nSegments nValues` and `Tensor.Ragged.mk?` takes an `IndexArray` (`Tensor/Indirect.lean`). `Tensor.OffsetsValid`, `Tensor.decideOffsetsValid` and `IndexArray.offsetsValid_ofBuffer64_iff` are deleted; `IndexArray.Lemmas.OffsetsValid.le_of_le` is in `Storage/IndexArrayLemmas.lean`.

### A search for a value in one segment of a ragged array, from `USize` positions

`CompressedPattern.Internal.searchSegment` (`NumLean/Sparse/Internal/Compressed/SearchSegment.lean`) finds the
stored position of an inner index `v` in the segment `o` of a compressed pattern, or returns the sentinel `nx`
(the number of stored values) if there is none. It reads the two pointers `sp[o]`, `sp[o + 1]` from the raw
store of the pointers, clamps the end to `nx`, bisects the segment of the store of the inner indices by
`IndexArray.Internal.lowerBoundLoop` (`Internal/IndexArray/Kernels.lean`), and compares as `USize` only: no
`Nat`, no allocation, no dispatch over the widths (the caller has done it once). Its specification
`toNat_searchSegment` (and `toNat_searchSegment_of_lt` for a `USize` segment) says the answer is the position of
`CompressedPattern.find`. The `diagonal` kernel (`Internal/SparseMatrixDiagonal/Kernel.lean`) runs it once per
block, and the mirrored fold kernel of the symmetry checks (`Internal/SparseMatrixSymmetry/Kernels.lean`) once
per stored entry.

NumLean's `Ragged` has no search inside a segment. At the pin (`NumLean/Tensor/Ragged.lean`, the module that the other entries of this file call
`Tensor/Ragged.lean`) it is
`Ragged X nValues` with implicit `{Ks K nX}` and the instance arguments of a flat representation, fields
`values : Tensor X (Fin nValues)`, `offsets : Buffer UInt64` and `valid`, and it has the defs `segmentCount`
(`xs.offsets.size - 1`), `start`, `finish`, `segmentLength`, `segmentIndex` and `segment` (a `Tensor.View`), all
at `i : Fin xs.segmentCount`. Its offsets are a `Buffer UInt64`, so a search over its raw stores could not read
32-bit pointers (see the entry "`Ragged.offsets` and `Tensor.OffsetsValid` are fixed to `Buffer UInt64`").

The signature that this package has, and the specification that the merge keeps, with `Store`, `size` and `wrap`
the fields of the class `IndexInteger` (`NumLean/Sparse/Internal/IndexArray/IndexInteger.lean`, a new file of the
merge with `IndexArray`): a `Store ι` is the raw word array of an `IndexArray`, and `wrap` links it to the
`IndexArray` (`hlp`, `hlx` below):

```lean
-- the local definition (Internal/Compressed/SearchSegment.lean), the proposed signature at the merge
@[inline] def searchSegment {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sp : Store ι) (sx : Store κ)
    (nx : USize) (hnx : nx.toNat ≤ size sx) (o : USize) (ho : o.toNat + 1 < size sp) (v : USize) : USize

theorem toNat_searchSegment {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner : Nat}
    (p : CompressedPattern nOuter nInner) {sp : Store ι} {hp : size sp = nOuter + 1} {sx : Store κ}
    {hx : size sx = p.nnz} (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnOuter : nOuter + 1 < USize.size)
    (hnInner : nInner < USize.size) {nx : USize} (hnx : nx.toNat = p.nnz) (o : Fin nOuter) (v : Fin nInner) :
    (searchSegment sp sx nx (hnx.trans hx.symm).le o.1.toUSize
        (toNat_toUSize_add_one_lt_size hp hnOuter o) v.1.toUSize).toNat =
      match p.find o v.1 with | some k => k.1 | none => p.nnz
```

This is a proposal: at the pin none of `searchSegment`, `CompressedPattern`, `CompressedPattern.find` or the
stores exists in NumLean. The merge needs two changes first. (1) The offsets of `Ragged` become an `IndexArray`
(the existing entry above), so that `sp` can be the store of `Ragged.offsets`; `segmentCount` is then an index
of the type, as that entry proposes. (2) The sorted inner indices are the values of a ragged array, as that entry
also says, so that `CompressedPattern` reduces to a `Ragged` plus the last-offset equality and the sortedness of
each segment; `p.find o v` is then the position `Ragged.start o + j` of the entry `Ragged.segmentIndex o j`
equal to `v` (the least such position of the sorted segment), found by bisection in `[start o, finish o)`, and
`p.nnz` is `nValues`. The statement is written against `CompressedPattern` and its `find` because those are the
names that exist and are proved (`toNat_searchSegment`, `toNat_searchSegment_of_lt`).

`toNat_lowerBoundLoop` (`Internal/IndexArray/Kernels.lean`) now asks for its test `below` only on the entries
of the store (`∀ k hk, below (uget s k hk) = decide (toNat (uget s k hk) < w)`). That belongs with this entry:
the search compares `toUSize e < v`, which is `toNat e < v.toNat` only for the entries of the store, and the
loop and its theorem move to NumLean together with `lowerBound` (`Internal/IndexArray/Search.lean`).

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels moved unchanged: `searchSegment` (with `toNat_searchSegment`) is in `NumLean/Tensor/Internal/Compressed/SearchSegment.lean`, and `lowerBoundLoop` and `toNat_lowerBoundLoop` are in `NumLean/Storage/Internal/IndexArray/Kernels.lean`. `Ragged.searchSegment` is not added.

Status (index storage plan, 2026-11-21): closed — `Tensor.Offsets.Internal.searchSegment` and `toNat_searchSegment` in `Tensor/Internal/Offsets/SearchSegment.lean`, on `Offsets` and a `LookupMap` table over `IndexArray.findSorted`; `lowerBoundLoop` is in `Storage/Internal/IndexArray/Kernels.lean` and `toNat_lowerBoundLoop` in `Storage/Internal/IndexArray/KernelsSpec.lean`. `Ragged.searchSegment` is not added: the search is on `Offsets`, and the element read `A[i, j]` of a compressed matrix (`Tensor/Internal/Compressed/Get.lean`) calls it.

### A scatter of blocks through an index table

`TensorType.copyGather` only gathers (`dst[k] := src[map[k]]`), and `TensorScatterAddOps` takes affine
`Layout`s, so there is no way to write blocks at positions that a table gives. `SparseVector.toDense`
(a scatter of the values into zeros) and, later, the scatter-add of `axpy` need one. Written locally as
`SparseVector.Internal.scatterLoop` and `copyBlock` (`NumLean/Sparse/Internal/SparseVector/Kernels.lean`)
on `ArrayType.uset`, with the table as an `IndexInteger` store, so that the table has the width of its
storage. NumLean should have, next to `copyGather`, a scatter of `width`-blocks through a map of `m`
distinct positions, the map in any index width:

```lean
/-- `dst` with the block `dst[map[k] * width, (map[k] + 1) * width)` replaced by the block
`src[k * width, (k + 1) * width)`, for `k < m`, in place when `dst` is exclusive. The positions are
distinct and below `dst.size / width` (hypothesis `hmap`), so the writes commute. -/
def ArrayType.scatterBlocks {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]
    (src : Ks) (m width : Nat) (map : IndexInteger.Store ι) (hmap_size : IndexInteger.size map = m)
    (hsrc : ArrayType.size src = m * width) (dst : Ks)
    (hmap : ∀ k (hk : k < m), IndexInteger.toNat (map[k]) * width + width ≤ ArrayType.size dst) : Ks
theorem ArrayType.toArray_scatterBlocks ...  -- block `map[k]` of the result is block `k` of `src`,
                                             -- all other elements are those of `dst`
```

(`IndexInteger.Store` has no indexing notation yet: `map[k]` is `uget`.) At the merge it extends
`Interface/ArrayType.lean` (the operation; its law in `Interface/ArrayTypeLemmas.lean`) with a `Buffer` instance in
`Interface/Host/Internal/Buffer.lean`
and the matching instance next to `copyGather` (`Interface/Host/Internal/TensorType.lean`); the value-level kernel `scatterLoop` goes away, and `SparseVector.toDense`
calls it after `Tensor.replicate 0`.

The law of the in-place loop is `SparseVector.Internal.scatter_obs_eq_foldl`
(`NumLean/Sparse/Internal/SparseVector/ScatterSpec.lean`), stated once for every loop `loop : USize → σ → σ`
given by its unfolding equation over the entries `k < n` of an index table, whose step changes one slot
`idx k` (`obs p (step k _ s) = if idx k = p then g k (obs p s) else obs p s`): the observation of the slot
`p` after the loop is `Fin.foldl n (fun acc k => if idx k = p then g k acc else acc)` from the start
observation, with the two corollaries for writes, `foldl_write_of_eq` (injective table, `idx k = p`: the
value `w k`) and `foldl_write_of_forall_ne` (a position that is never hit keeps its value). NumLean has no
such lemma (searched `Loop/`, `Storage/BufferBuild.lean`). It belongs in `Interface/ArrayTypeLemmas.lean`
next to `ArrayType.scatterBlocks`, as the proof of `toArray_scatterBlocks`.

Status (Phase 2): done — (a) the scatter lemma: `NumLean.scatter_obs_eq_foldl`, `NumLean.foldl_write_of_eq`, `NumLean.foldl_write_of_forall_ne`, `NumLean.foldl_update_of_eq` and `NumLean.foldl_update_of_forall_ne` in `NumLean/Loop/Internal/RcoNative.lean` (statements unchanged, namespace `SparseVector.Internal` dropped; Phase 3 change: the four `foldl_*` lemmas are now `Fin.foldl_write_of_eq`, `Fin.foldl_write_of_forall_ne`, `Fin.foldl_update_of_eq` and `Fin.foldl_update_of_forall_ne` in `NumLean/Mathlib/Data/Fin/Foldl.lean`, statements and proofs unchanged, every use switched; `NumLean.scatter_obs_eq_foldl` stays in `RcoNative.lean`), not in `Interface/ArrayTypeLemmas.lean` as the entry says: the lemma is the specification of every scatter kernel (the block scatter, the scatter-add of `SparseVector.axpy` and `CooTensor.toDense`, the product kernels), none of which mentions an `ArrayType`, so it lives with the loops that it is about. The operation `ArrayType.scatterBlocks` is (b). (b) the operation: `ArrayType.scatterBlocks` in `NumLean/Interface/ArrayTypeScatter.lean`, with its laws in `NumLean/Interface/ArrayTypeScatterLemmas.lean` (`ArrayType.get_scatterBlocks` for any table, with repeated positions; `get_scatterBlocks_of_injective`, `get_scatterBlocks_of_forall_ne`; `size_scatterBlocks`). The operations are not in `Interface/ArrayType.lean` or `ArrayTypeLemmas.lean` as the entry says: they take an `IndexInteger.Store` as the index table, and `Storage/Internal/BufferBuild.lean` imports those two files, so importing `Storage/IndexInteger.lean` there would be a cycle. Signature changes of the entry: the table is indexed as the local loop does (by `USize`, `hmap : ∀ k hk, map[k] * width + width ≤ size dst`), and there is an extra hypothesis `hfit : ArrayType.ScatterFit m width (size dst)` (the `USize` fit facts the loop needs). No `Buffer` instance, `implemented_by` or class field is added (decision 8(2)); the scatter lemma is `scatter_obs_eq_foldl` in `Loop/Internal/RcoNative.lean`. `SparseVector.Internal.scatterLoop`, `copyBlock`, `axpyBlock`, `BlockOp`, `get_scatterLoop`, `get_copyBlock`, `get_axpyBlock` are deleted (the loops are `ArrayType.Internal.blocksLoop`, `writeBlock`, `addBlock`); `get_blockLoop` is not deleted: the dense-matrix products (`addScaledBlock`) use it, so it is `ArrayType.get_blockLoop` in `ArrayTypeScatterLemmas.lean`, with `mem_block_iff` (`ArrayType.mem_block_iff`).

Status (index storage plan, 2026-11-21): closed — `ArrayType.scatterBlocks` and `ArrayType.ScatterFit` are in `Storage/Scatter.lean` (not `Interface/ArrayTypeScatter.lean`), their laws `ArrayType.get_scatterBlocks`, `ArrayType.size_scatterBlocks`, `ArrayType.get_scatterBlocks_of_injective` and `ArrayType.get_scatterBlocks_of_forall_ne` in `Storage/ScatterLemmas.lean`. The loops `ArrayType.Internal.blocksLoop`, `ArrayType.Internal.writeBlock`, `ArrayType.Internal.addBlock` and `ArrayType.Internal.pushBlock` and their laws `ArrayType.Internal.get_blocksLoop`, `ArrayType.Internal.get_writeBlock`, `ArrayType.Internal.get_addBlock`, `ArrayType.Internal.get_blockLoop` and `ArrayType.Internal.mem_block_iff` are in `Storage/Internal/Scatter.lean` (the names `ArrayType.get_blockLoop` and `ArrayType.mem_block_iff` are gone). `scatter_obs_eq_foldl` is in `Loop/Internal/RcoNative.lean`; `Fin.foldl_write_of_eq`, `Fin.foldl_write_of_forall_ne`, `Fin.foldl_update_of_eq` and `Fin.foldl_update_of_forall_ne` are in `Mathlib/Data/Fin/Foldl.lean`. The scatters of `SparseVector` are `SparseVector.Internal.scatterKernel` and `SparseVector.Internal.scatterAddKernel` (`Sparse/Internal/SparseVector/Kernels.lean`).

### A gather through an index table of any width

Status (Phase 2): done (as far as decision 8(2) allows) — `Tensor.gatherAt` and `Tensor.getElem_gatherAt` are in `NumLean/Tensor/Gather.lean`, with the kernel, spec and dispatch in `NumLean/Tensor/Internal/GatherAt/` (namespace `Tensor.Internal`, `gatherKernel` → `gatherAtKernel`). `IndexArray.gather`, `IndexArray.getElem_gather` and `IndexArray.Bounded.gather` are in `NumLean/Tensor/Gather.lean`, with the kernel (`gatherLoop`, `gatherKernel`), its law and the dispatch (`gatherFormula`, `gatherArray`, `gather`) in `NumLean/Tensor/Internal/IndexArrayGather.lean` (namespace `IndexArray.Internal`) and the reads of the table of a `LookupMap` (`uget_table_lt`, `sourceAt`, `toNat_sourceAt`, now for `LookupMap m n`) in `NumLean/Tensor/Internal/LookupMapRead.lean` (namespace `Tensor.LookupMap.Internal`). Signature changes of the entry, as the step asked: the lookup map is `LookupMap m n` (not `n n`) and the `bound` argument is dropped (the kernel keeps the storage of `x`; the cold formula builds `Nat`s). The kernel tests `m < USize.size` itself (`none` otherwise, then the formula), because `m` is not given by the dispatch. Not done, per decision 8(2): `TensorType.copyGatherAt`, a `LookupMap` over `IndexArray`, and the universe change of `Tensor.gather`. `Internal/Compressed/ConversionKernels.lean` and `GatherIndices.lean` are deleted.

`TensorType.copyGather` and `Tensor.gather` (`Tensor/Gather.lean`) take a `LookupMap m n`, whose table
is a `Buffer UInt64`, so a gather through a 32-bit index array (SuiteSparse's `int32_t` indices, and the
default of `IndexArray` below `2 ^ 31`) first widens the indices to a new 64-bit buffer, and a gather through
`Nat` indices has no form at all. `NumLeanSparse` has `Tensor.gatherAt` (`NumLean/Sparse/Gather.lean`): all three storages, the 64-bit one
included, run one local kernel, `Gather.Internal.gatherKernel` (`NumLean/Sparse/Internal/Gather/Kernels.lean`),
built like `copyGatherImpl` (one `ArrayType.ofFnBlocks`, the base of each block carrying its range proof). The
64-bit storage does not go to NumLean's `Tensor.gather` on the stored buffer, although that avoids a copy
too: `Tensor.gather` is `ArrayType.copyGather`, whose run-time body is `copyGatherImpl` (`@[implemented_by]`,
`unsafe`, with `lcProof` bounds; `Interface/Host/Internal/TensorType.lean`, `StridedTensorType.lean`), so it cannot be the
code of a definition whose meaning is a theorem (`getElem_gatherAt`, proved from the kernel in
`Internal/Gather/Spec.lean`), and the kernel reads the 64-bit words in place just the same. Under the template
of `ai/notes/kernel_definitions_plan.md`, replacing `gatherKernel` by `Tensor.gather` keeps `getElem_gatherAt`
about the code that runs only if NumLean's gather is the kernel's code or has a proved equation with it; at the
pin `Tensor.getElem_gather` is a law of the logical body, and the equation to `copyGatherImpl` is not a theorem.
NumLean should
have the gather generic over the index store of `IndexInteger` (the class of the gap above):

```lean
-- Interface/TensorType.lean: next to `copyGather`
class TensorType (Ks : Type) {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where
  copyGatherAt {m n width : Nat} {ι : Type} [IndexInteger ι] (src : Tensor K (Fin (n * width)))
    (map : IndexInteger.Store ι) (hm : IndexInteger.size map = m)
    (hn : ∀ k hk, IndexInteger.toNat (IndexInteger.uget map k hk) < n) : Tensor K (Fin (m * width))
```

or, keeping `copyGather` as it is, a `LookupMap` over an `IndexArray` (`LookupMap m n` with `table : IndexArray m`,
`Valid` as `IndexArray.Bounded n`), which `Tensor.gather` then takes, so that the 64-bit table is the special case
`IndexArray.ofBuffer64`. At the merge `Gather.Internal.gatherKernel` becomes the generic body of
`copyGatherAt` in `Interface/Host/Internal/StridedTensorType.lean` next to `copyGatherImpl`, and `Tensor.gatherAt` goes
into `Tensor/Gather.lean` as the `IndexArray` form of `Tensor.gather`.

The other direction is missing too: a gather *of* an index array through a `LookupMap`. `Tensor.gather`
gathers a `Tensor X` with `X : Type` and `[TensorType Ks]`, so neither an `IndexArray` (32-bit words or
`Nat`s) nor the values of a `CompressedLayout X` (`X : Type u` with only `[ArrayType Ks K]`) can go through
it. The CSR ↔ CSC conversion (`CompressedLayout.compressByInner`, kernel
`CompressedLayout.Internal.compressByInnerKernel`) needs both: the outer indices and the values of the
stored entries, moved into the order of the stable sort of the inner indices. Written locally:

* `CompressedLayout.Internal.gatherKernel` (`NumLean/Sparse/Internal/Compressed/ConversionKernels.lean`) and its
  dispatch `CompressedLayout.Internal.gatherIndices` (`GatherIndices.lean`): `out[p] = s[perm[p]]` for an index
  store over `[IndexInteger ι]`, the output in the storage of the input, one `withStorage`; the law is
  `getElem_gatherIndices` (`(gatherIndices x bound hb perm)[p] = x[perm.get p]`);
* the values through `Gather.Internal.gatherKernel` with the permutation table as a 64-bit index store
  (its `X` generalised to `Type u` for it).

NumLean should have, next to `Tensor.gather`:

```lean
-- Tensor/Gather.lean (with `IndexArray` merged)
def IndexArray.gather (x : IndexArray n) (map : LookupMap m n) : IndexArray m  -- the storage of `x`
theorem IndexArray.getElem_gather (x : IndexArray n) (map : LookupMap m n) (i : Fin m) :
    (x.gather map)[i] = x[map.get i]
```

and `Tensor.gather` for every universe of `X` with only the flat representation (the copy of the blocks
needs no more). `Tensor.gather` is `copyGather`, `implemented_by copyGatherImpl` at the pin, so under the template
of `ai/notes/kernel_definitions_plan.md` the replacement of the two local gathers by it keeps `getElem_gatherIndices`
and `getElem_gatherKernel` about the code that runs only if its code is the kernel's or has a proved
equation with it. At the merge the CSR ↔ CSC conversion is then the stable `sort` of the inner indices
(the entry "A stable radix sort of keys below a bound"), the counted offsets (the entry "Offsets from
keys of any width, by counting") and two gathers, and `gatherKernel`, `gatherLoop` (`ConversionKernels.lean`)
and `gatherIndices` (`GatherIndices.lean`) go away.

Status (index storage plan, 2026-11-21): closed — `Tensor.gather xs map` (`Tensor/Indirect.lean`, law `Tensor.Lemmas.getElem_gather`) through a `LookupMap m n` (`Tensor/Lookup.lean`) whose table is an `IndexArray` of any storage: `TensorType.copyGather` on the flat components, which `ArrayType.copyGather` (`Interface/Host/Internal/TensorType.lean`) runs as the dispatch `Tensor.Internal.gatherBlocks` (`Tensor/Internal/Gather/Dispatch.lean`, law `Tensor.Internal.gatherBlocks_eq`), one kernel `Tensor.Internal.gatherKernel` per width (`Tensor/Internal/Gather/Kernels.lean`); no `implemented_by` and no trusted code. For kernels with no `TensorType` in their signatures there is `Tensor.Internal.gatherTensor` with `Tensor.Internal.getElem_gatherTensor` (`Tensor/Internal/Gather/TensorGather.lean`). `Tensor.gather` is for `X : Type u`. `Tensor.gatherAt`, `Tensor.getElem_gatherAt`, `IndexArray.gather`, `IndexArray.getElem_gather`, `IndexArray.Bounded.gather`, `copyGatherImpl`, `Tensor/Gather.lean`, `Tensor/Internal/GatherAt/` and `Tensor/Internal/IndexArrayGather.lean` are deleted. The gather of an index array is the composition `Tensor.LookupMap.comp` (`Tensor/Lookup.lean`, laws `Tensor.Lemmas.LookupMap.get_comp` and `Tensor.Lemmas.LookupMap.getElem_table_comp`), whose kernel is `Tensor.LookupMap.Internal.comp` (`Tensor/Internal/LookupMap/CompDispatch.lean`); the reads of a table are `Tensor.LookupMap.Internal.sourceAt` (`Tensor/Internal/LookupMap/Read.lean`, was `Tensor/Internal/LookupMapRead.lean`).

### A scatter-add through an index table

`TensorScatterAddOps.tensorScatterAdd` (`Interface/TensorScatter.lean`) takes the source and destination as
affine `Layout`s, so it cannot add blocks at positions that a table gives, and a scatter-add of a sparse vector
into a dense one (`SparseVector.axpy`) has no NumLean operation to call. Written locally as
`SparseVector.Internal.scatterLoop` with the block operation `axpyBlock a`
(`NumLean/Sparse/Internal/SparseVector/Kernels.lean`), the same loop as the scatter of the gap above with
`copyBlock` replaced by an add; both go away at the merge. NumLean should have, next to the scatter
(`ArrayType.scatterBlocks`) and in the same file:

```lean
/-- `dst` with `a * src[k * width + j] + dst[map[k] * width + j]` written at `map[k] * width + j`, for
`k < m` and `j < width`, in place when `dst` is exclusive. The positions are distinct and below
`dst.size / width` (hypothesis `hmap`), so the writes commute. -/
def ArrayType.scatterAddBlocks {Ks : Type u} {K : Type v} [ArrayType Ks K] [Mul K] [Add K]
    {ι : Type} [IndexInteger ι] (a : K) (src : Ks) (m width : Nat) (map : IndexInteger.Store ι)
    (hmap_size : IndexInteger.size map = m) (hsrc : ArrayType.size src = m * width) (dst : Ks)
    (hmap : ∀ k (hk : k < m), IndexInteger.toNat (IndexInteger.uget map k hk) * width + width ≤
      ArrayType.size dst) : Ks
```

and the `TensorScatterAddOps` instance for it (`Tensor K (Fin m)` with the table in any index width, `a` the
scalar of `axpy`), with its law against `Vector.tensorScatterAdd`. At the merge it extends
`Interface/ArrayType.lean` with a `Buffer` instance in `Interface/Host/Internal/Buffer.lean`, and `SparseVector.axpy` calls it.

The COO tensor has the same need with **repeated positions**: `CooTensor.toDense`
(`CooTensor.Internal.scatterAddKernel`, `NumLean/Sparse/Internal/CooTensor/Kernels.lean`) adds the stored
values into `Tensor.replicate 0` through a table that may repeat a position, and the additions at one position
are applied in table order, `out[p] := out[p] + vals[k]` with `X`'s `+` and the accumulator on the left; it
reads and writes whole `X`s (`HasFlatRepr.get`/`set`), not components. Its law is the sequential fold
(`getElem_toDense`), not a commuting write: `scatterAddBlocks` above must therefore not assume distinct
positions for this use, or a second operation with the sequential law is needed. NumLean's
`Vector.tensorScatterAdd` allows collisions, which is the law to match, in table order. The target index type
is generic (`compress` reuses the kernel with `I' = Fin nnz'`). The kernel goes away at the merge, into the
operation above.

The same lemma, `SparseVector.Internal.scatter_obs_eq_foldl` (the entry above), is the proof of its law:
the state is the destination, the observation of a position `p` is the `X` stored there, and the update
`g k` is `acc + vals[k]`, so the law is the fold over the table in order, repeated positions included. It
belongs in `Interface/ArrayType.lean` next to `ArrayType.scatterAddBlocks`.

The column-oriented products of a compressed matrix (`CscMatrix *ᵥ x`, `x *ᵥ CsrMatrix`) need the same
sequential law in a **scaled, segment-by-segment** form: the table is the inner indices, cut into segments
by the pointers, and the stored values of the segment `o` are scaled by `x[o]`, read once per segment:
`out[idx[k]] := out[idx[k]] + vals[k] * x[o]` for the stored positions `k` of the segments `o` in order, so
that an output entry receives its additions in increasing stored position, the law of
`CompressedLayout.foldInner`. Written locally as `CompressedLayout.Internal.scatterSegmentLoop` (one
segment), `scatterProductLoop` (the segments) and `scatterProductKernel`
(`NumLean/Sparse/Internal/SparseMatrixProduct/ScatterKernels.lean`), with the dispatch
`CompressedLayout.Internal.scatterProduct` (`ScatterDispatch.lean`: the nested `withStorage` with
`scatterProductInner`, `scatterProductArray` and the cold `scatterProductFormula`). NumLean should have, next to
`Ragged.segmentFold` (the entry "Runs of equal keys") and with the offsets over `IndexArray` (the entry
"`Ragged.offsets` and `Tensor.OffsetsValid` are fixed to `Buffer UInt64`"):

```lean
/-- `dst` with, for the segments `s` in order and their value positions `k` in order,
`dst[idx[k]] := dst[idx[k]] + xs.values[k] * scale[s]` (the accumulator on the left, positions may
repeat across segments), in place when `dst` is exclusive; `scale[s]` is read once per segment. -/
def Ragged.scatterAddScaled [Add R] [Mul R] (xs : Ragged R nValues segmentCount) (idx : IndexArray nValues)
    (scale : Tensor R (Fin segmentCount)) (dst : Tensor R (Fin n)) (h : idx.Bounded n) :
    Tensor R (Fin n)
theorem Ragged.getElem_scatterAddScaled [Add R] [Mul R] (xs : Ragged R nValues segmentCount)
    (idx : IndexArray nValues) (scale : Tensor R (Fin segmentCount)) (dst : Tensor R (Fin n))
    (h : idx.Bounded n) (i : Fin n) :
    (xs.scatterAddScaled idx scale dst h)[i] =
      (List.finRange segmentCount).foldl (fun acc s =>
        ((List.finRange nValues).filter fun k =>
            xs.start s ≤ k.1 ∧ k.1 < xs.finish s ∧ idx[k] = i.1).foldl
          (fun acc k => acc + xs.values[k] * scale[s]) acc) dst[i]
```

At the merge it extends `Tensor/Ragged.lean`; `CscMatrix.Internal.matVecMul` and
`CsrMatrix.Internal.vecMatMul` apply it to the values of the layout as a `Ragged` with the pointers as
offsets, the indices as `idx`, `x` as `scale` and `Tensor.replicate 0` as `dst`, and `scatterSegmentLoop`,
`scatterProductLoop`, `scatterProductKernel`, `scatterProduct`, `scatterProductInner`, `scatterProductArray`
and `scatterProductFormula` go away.

The transposed block product `x *ᵥ A` of a block matrix (`CsrMatrix.blockVecMatMul`,
`A : CsrMatrix (SmallTensor R h(m, n)) I J`, `x : Tensor (SmallTensor R h(m)) I`) is the **block form** of the same
operation. The scale of the segment `s` is a block `x[s] : SmallTensor R h(m)`, read once per segment, and the
stored value of position `k` is a block `v : SmallTensor R h(m, n)`. The addition is a small-matrix product:
`dst[idx[k]] := dst[idx[k]] + (SmallTensor.transpose v).matVecMul x[s]`, in place, the accumulator on the left,
an output block receiving its additions in increasing stored position (the law of
`CompressedLayout.foldInner`). NumLean's batched GEMV cannot express it either: the destination blocks are at
`idx[k] * n` (no affine `Layout`, see the entry "A segmented block product with a gathered operand"), and
positions repeat. It is written locally in `NumLean/Sparse/Internal/BlockMatrixProduct/ScatterKernels.lean`:
`CompressedLayout.Internal.blockScatterSegmentLoop` (one segment), `blockScatterLoop` (the segments, the
block `x[s]` loaded once each), `blockScatterKernel`, the load `blockScatterLoad` and the block step
`blockScatterStep` (on `blockRead` and `blockWrites`, the entry "Reads
and writes of a small tensor at a `USize` offset"), with the dispatch `CompressedLayout.Internal.blockScatter`
(`ScatterDispatch.lean`: nested `withStorage`, `blockScatterInner`, `blockScatterArray` and the cold
`blockScatterFormula`). The size test is the row kernel's `BlockProductFit`.
NumLean should have, in `Tensor/Ragged.lean` next to `Ragged.scatterAddScaled`:

```lean
/-- `dst` with, for the segments `s` in order and their value positions `k` in order,
`dst[idx[k]] := dst[idx[k]] + (SmallTensor.transpose xs.values[k]).matVecMul scale[s]` (the accumulator on the
left, positions may repeat across segments), in place when `dst` is exclusive; `scale[s]` is read once per
segment. `@[inline]`, so that the block step is built at the shape of the caller. -/
def Ragged.scatterAddBlockMatVec [Zero R] [Add R] [Mul R] (xs : Ragged (SmallTensor R h(m, n)) nValues segmentCount)
    (idx : IndexArray nValues) (scale : Tensor (SmallTensor R h(m)) (Fin segmentCount))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd)) (h : idx.Bounded nd) : Tensor (SmallTensor R h(n)) (Fin nd)
theorem Ragged.getElem_scatterAddBlockMatVec [Zero R] [Add R] [Mul R]
    (xs : Ragged (SmallTensor R h(m, n)) nValues segmentCount) (idx : IndexArray nValues)
    (scale : Tensor (SmallTensor R h(m)) (Fin segmentCount)) (dst : Tensor (SmallTensor R h(n)) (Fin nd))
    (h : idx.Bounded nd) (i : Fin nd) :
    (xs.scatterAddBlockMatVec idx scale dst h)[i] =
      (List.finRange segmentCount).foldl (fun acc s =>
        ((List.finRange nValues).filter fun k =>
            xs.start s ≤ k.1 ∧ k.1 < xs.finish s ∧ idx[k] = i.1).foldl
          (fun acc k => acc + (SmallTensor.transpose xs.values[k]).matVecMul scale[s]) acc) dst[i]
```

`Ragged.scatterAddScaled` is its case `m = n = 1` up to the small tensors of one component. At the merge
`CsrMatrix.Internal.blockVecMatMul` applies it to the values of the layout as a `Ragged` with the pointers
as offsets, the indices as `idx`, `x` as `scale` and `Tensor.replicate 0` as `dst`, and
`blockScatterSegmentLoop`, `blockScatterLoop`, `blockScatterKernel`, `blockScatter`, `blockScatterInner`,
`blockScatterArray`, `blockScatterFormula`, `blockScatterLoad` and `blockScatterStep` go away.

Status (Phase 2): done for the block form — `ArrayType.scatterAddBlocks` and `ArrayType.get_scatterAddBlocks` (order `a * src + dst`, the accumulator on the right, in table order with repeated positions) in `NumLean/Interface/ArrayTypeScatter.lean` and `ArrayTypeScatterLemmas.lean`; `SparseVector.Internal.scatterAddKernel` (`axpy`) calls it. The COO scatter-add (`CooTensor.Internal.scatterAddLoop`/`scatterAddKernel`) stays: it adds whole `X`s with `X`'s `+` at repeated positions, while `scatterAddBlocks` adds components with `K`'s `*` and `+`, a different operation. The scaled segment forms `Ragged.scatterAddScaled` and `Ragged.scatterAddBlockMatVec` are not done — deferred: need a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8; decision 8(1)(b)); the kernels stay in `NumLean/Sparse/Internal/SparseVector/Kernels.lean` (`scatterAddKernel`) and `NumLean/Sparse/Internal/SparseMatrixProduct/`.

Status (index storage plan, 2026-11-21): closed — the block form is `ArrayType.scatterAddBlocks` with `ArrayType.get_scatterAddBlocks` (`Storage/Scatter.lean`, `Storage/ScatterLemmas.lean`). The scatter-add of whole entries through a lookup map is `Tensor.scatterAdd dst map src` (`Tensor/Indirect.lean`; `Tensor.Internal.scatterAdd` and `Tensor.Internal.scatterAddKernel` in `Tensor/Internal/ScatterAdd/`) with the law `Tensor.Lemmas.getElem_scatterAdd` (the order-independent sum), and the affine one is `View.scatterAdd`; it and the scatters of blocks run the one loop `ArrayType.Internal.blocksLoop` (`Storage/Internal/Scatter.lean`). The scaled segment forms are `Tensor.Ragged.scatterAddScaled` and `Tensor.Ragged.scatterAddScaledRows` (`Tensor/Indirect.lean`) and `Tensor.Ragged.scatterAddBlockMatVec` (`SmallTensor/Ragged.lean`). `CooTensor.toDense` runs `CooTensor.toDenseImpl`, one `Tensor.scatterAdd` into zeros (`CooTensor.Lemmas.toDense_eq_toDenseImpl`, `Sparse/CooTensor.lean`); `CooTensor.Internal.scatterAddLoop` and `CooTensor.Internal.scatterAddKernel` are deleted. The scatter-add of `SparseVector.axpy` is `SparseVector.Internal.scatterAddKernel` (`Sparse/Internal/SparseVector/Kernels.lean`).

### A stable radix sort of keys below a bound

`Tensor.bucket?` (`Tensor/Bucket.lean`) sorts keys below `nBuckets` with `nBuckets` counters (and
`nBuckets + 1` offsets), so keys with a large bound, such as the linear positions of a matrix
(`nI * nJ`, up to and above `2 ^ 64` at the `Nat` storage), cannot be sorted in one call: they need several
passes on digits. NumLean also has no composition of two `LookupMap`s, which chaining the passes needs.
Written locally as `CooTensor.Internal.sortPermutation` (`NumLean/Sparse/Internal/CooTensor/Sort.lean`),
over `[IndexInteger ι]`: one `bucket?` pass when the bound is at most `max (2 * n) (2 ^ 16)`, otherwise an
LSD radix sort of `b`-bit digits (`8 ≤ b ≤ 16`, chosen from `n`), each pass one `bucket?` on the digit keys
gathered into the current order (`Tensor.gather`), the permutations composed by `lookupComp` (a
`Tensor.gather` of the outer table). Each pass runs `bucket?`'s linear certificate check. The order of the
result is a theorem: `StableSortOf` (`NumLean/Sparse/Internal/CooTensor/SortSpec.lean`) says that a permutation
sorts stably, `stableSortOf_bucketPass` that one `bucket?` pass does, `StableSortOf.comp` that the LSD step
composes two of them, and `sortPermutation_spec` that `sortPermutation` gives one. `StableSortOf.eq_sort` reads
it against Mathlib's `Tuple.sort`. So NumLean's `radixSort?` below can carry its certificate without the final
run-time check, from the same proof.

The sort relies on two things of NumLean that no theorem of NumLean states. `Tensor.gather` (the digits
gathered into the current order, and `lookupComp`) is `ArrayType.copyGather`, whose run-time body is
`copyGatherImpl` (`@[implemented_by]`, `lcProof` bounds, no theorem of equality); the proofs use only its law
(`Tensor.getElem_gather`). And `Tensor.bucket?` accepts keys in range in fact, but no theorem says that it does
not return `none` then; `sortPermutation` therefore returns `none` in that case and the dispatches fall back to the
formula. NumLean should state

```lean
theorem Tensor.bucket?_eq_some_of_keysInRange (nBuckets : Nat) (keys : Buffer UInt64)
    (h : Tensor.KeysInRange nBuckets keys) : (Tensor.bucket? nBuckets keys).isSome
```

(the converse of `bucket?_eq_none_of_key_out_of_range`: the check of the certificate is the only other `none`, and its success is the theorem), after which the `none` branches of `compressKernel` and
`compressByInnerKernel` are unreachable under the bound and the formula fallbacks go.
NumLean should have, next to `bucket?`, the certified radix sort, with the metadata of `Bucketed` without
the offsets (whose size would be the bound):

```lean
/-- The checkable certificate of a stable sort order of `n` keys: `permutation` (sorted position ↦ source
position) and `inverse` are inverse permutations, the keys are non-decreasing along `permutation`, and
equal keys keep their source order. `Bucketed.Certificate` without the offsets. -/
structure Sorted.Certificate (n : Nat) (key : Fin n → Nat) (permutation inverse : Buffer UInt64) : Prop
structure Sorted (n : Nat) (key : Fin n → Nat) where
  permutation : Buffer UInt64
  inverse : Buffer UInt64
  valid : Sorted.Certificate n key permutation inverse

def Sorted.sourceMap (sorted : Sorted n key) : LookupMap n n

/-- Stable LSD radix sort of the keys below `bound`, by `bucket?` passes on digits; `none` where a key is
not below `bound` or a size does not fit. -/
def radixSort? (bound : Nat) (keys : Buffer UInt64) : Option (Sorted keys.size (keys.getNat! ·))

/-- The same on an index store of any width (the class of the `IndexInteger` entry above). -/
def radixSortAt? {ι : Type} [IndexInteger ι] (bound : Nat) (keys : IndexInteger.Store ι)
    (hs : IndexInteger.size keys = n) : Option (Sorted n fun i => IndexInteger.toNat keys[i])

/-- `i ↦ outer (inner i)`, a gather of the table of `outer`. -/
def LookupMap.comp (outer : LookupMap m n) (inner : LookupMap l m) : LookupMap l n
theorem LookupMap.get_comp (outer : LookupMap m n) (inner : LookupMap l m) (i : Fin l) :
    (outer.comp inner).get i = outer.get (inner.get i)
```

The order of the composed passes is a theorem (`StableSortOf.comp` over `stableSortOf_bucketPass`), so
`radixSort?` builds `Sorted.Certificate` from that proof and does no final check; `Sorted` can keep the linear
certificate (adjacent sortedness and stability, as `LinearCertificate`) as its data. At the merge
`Sorted`, `radixSort?` and `radixSortAt?` extend `Tensor/Bucket.lean`, `LookupMap.comp` extends
`Tensor/Lookup.lean`, and `sortPermutation`, `lookupComp` and `getNat!_lookupComp` go away.

`radixSort?` would replace `sortPermutation`, a local safe kernel whose order is proved (`sortPermutation_spec`).
Under the template of `ai/notes/kernel_definitions_plan.md`, those theorems carry over to `radixSort?` only if
its code is `sortPermutation`'s or it has a proved equation with it, in particular if its passes and its gathers
are not an `implemented_by` body. At the pin `Tensor.bucket?` and its loops (`bucketCounts`, `bucketMaps`) are
ordinary definitions over the primitives `Buffer.getNat!`, `get!` and `set!`, so a pass is the code that its
theorems speak about; its gathers are `Tensor.gather`, the `implemented_by` function of the entry "A gather
through an index table of any width".

Status (Phase 2): done, with the parts below not added — `Tensor.LookupMap.comp`, `Tensor.LookupMap.get_comp`, `Tensor.LookupMap.toTensor` and `Tensor.getNat!_data_eq` are in `NumLean/Tensor/Lookup.lean`. `comp`'s table is built directly with `Buffer.ofFn` (one word of the table of `outer` per entry of `inner`, no bound on `n`), not with `Tensor.gather`: `Lookup.lean` cannot import `Gather.lean`, and this keeps it free of the `implemented_by` gather. `getNat!_lookupComp` is deleted (no user). `Tensor.StableSortOf` (with `surjective`, `bijective`, `congr`, `eq_sort`, `comp`) is in `NumLean/Tensor/Bucket.lean`. `Tensor.radixSortAt?` (was `sortPermutation`, same argument order, `Option (LookupMap n n)`), `Tensor.radixSortAt?_spec` (was `sortPermutation_spec`), `Tensor.radixSort? (bound) (keys : Buffer UInt64) : Option (LookupMap keys.size keys.size)` and `Tensor.radixSort?_spec` are in `NumLean/Tensor/RadixSort.lean`, a new tier-1 file and not `Bucket.lean`: the kernel calls `bucket?`, so `Bucket.lean` cannot import it (a cycle); `StableSortOf` stays in `Bucket.lean`, which the proofs import. The kernel pieces (`wordDigits`, `natDigits`, `passDigits`, `passBuckets`, `bucketPass`, `radixLoop`, `boundBits`, `sortPlan`, the driver `Tensor.Internal.radixSortAt?` and `radixSortStorage`, was `sortPermutationStorage`) are in `NumLean/Tensor/Internal/RadixSort.lean`, and the proofs in `NumLean/Tensor/Internal/RadixSortSpec.lean` (namespace `Tensor.Internal`). `Internal/CooTensor/Sort.lean` and `SortSpec.lean` are deleted. Not added, with reasons: `Sorted`, `Sorted.Certificate` and the entry's `inverse` — the order of the result is the theorem `radixSortAt?_spec`, so the permutation needs no certificate, and no caller uses an inverse; `Tensor.bucket?_eq_some_of_keysInRange` — its proof needs what NumLean's `bucketCounts`/`bucketMaps` compute, which no theorem states, and those stay as they are (decision 8(2)), so the `none` fallbacks of `compressKernel` and `compressByInnerKernel` stay.

Status (index storage plan, 2026-11-21): closed — `Tensor.radixSort? bound keys : Option (LookupMap n n)` on `IndexArray` keys (`Tensor/RadixSort.lean`, laws `Tensor.Lemmas.radixSort?_eq_none_iff`, `Tensor.Lemmas.radixSort?_spec` and `Tensor.Lemmas.get_radixSort?` in `Tensor/RadixSortLemmas.lean`), the dispatch `Tensor.Internal.radixSort` (`Tensor/Internal/RadixSortDispatch.lean`) and the store-level kernel `Tensor.Internal.radixSortAt?` with `Tensor.Internal.radixSortAt?_spec` (`Tensor/Internal/RadixSort.lean`, `Tensor/Internal/RadixSortSpec.lean`). `Tensor.LookupMap.comp` and `Tensor.Lemmas.LookupMap.get_comp` are in `Tensor/Lookup.lean` and `Tensor/LookupLemmas.lean`; `Tensor.StableSortOf` with `Tensor.Lemmas.StableSortOf.eq_sort` is in the same two files (not in `Tensor/Bucket.lean`), the one statement of stability, which `bucket?` carries as `Tensor.Bucketed.Certificate.stableSortOf`. `Tensor.Lemmas.getNat!_data_eq` is in `Tensor/IndirectLemmas.lean`. `Tensor.LookupMap.toTensor` is deleted. Not added, as in the status above: `Sorted.Certificate`, an `inverse` of the sort, and `Tensor.bucket?_eq_some_of_keysInRange`.

### Offsets from keys of any width, by counting

`Tensor.bucketCounts` and `Tensor.bucketOffsets` (`Tensor/Internal/BucketSort.lean`) count the keys of a
`Buffer UInt64` into `nBuckets` counters and sum them into `nBuckets + 1` offsets, with `Nat` arithmetic
and no statement of what they compute (`bucket?` certifies a result afterwards). A compressed matrix
needs exactly this, the pointers of the segments of its entries, from keys in 32-bit words, 64-bit words
or `Nat`s (the segment `v / nInner` of a linear position, `CompressedPattern.ofLinear`), into offsets of
the width that `n + 1` chooses. Written locally as `CompressedPattern.countPointers`
(`NumLean/Sparse/Internal/Compressed/Pointers.lean`, with its value lemmas `getElem_countPointers`,
`offsetsValid_countPointers`, `getElem_countPointers_last` and, for non-decreasing keys, the segment
characterization `countPointers_le_and_lt_iff`) and its kernel `countPointersKernel`
(`NumLean/Sparse/Internal/Compressed/Kernels.lean`): one pass over the keys adds one to a `UInt64`
counter in place (each access guarded by a `USize` comparison, so it never panics), one pass pushes the
running total, a `USize`, into the output store, over `[IndexInteger ι]` (keys) and `[IndexInteger μ]`
(output). NumLean should have, next to `bucketCounts`:

```lean
/-- `offsets[s]` is the number of positions `k` with `keys[k] < s`, for `s ≤ nBuckets`: the offsets of the
buckets `keys[k] = s` if the keys are non-decreasing. -/
def Tensor.countOffsets (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    IndexArray (nBuckets + 1)
theorem Tensor.getElem_countOffsets (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)
    (s : Fin (nBuckets + 1)) :
    (Tensor.countOffsets nBuckets keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card
theorem Tensor.offsetsValid_countOffsets ... : (Tensor.countOffsets nBuckets keys h).OffsetsValid n
```

with `bucketCounts`/`bucketOffsets` its 64-bit special case (`countOffsets` of `IndexArray.ofBuffer64`,
whose `Buffer UInt64` result is the 64-bit storage), so `bucket?` takes its offsets from it. At the
merge `countOffsets` extends `Tensor/Bucket.lean` (with the generic kernel as its body over the
`IndexInteger` class of the gap above), `countPointers`, `countPointersFormula` and `countPointersKernel` go
away, and `CompressedPattern.ofLinear` calls it. The rank table of the submatrix
(`SparseVector.Pattern.Internal.rank`, `rankTable`) runs the same `countLoop` and `prefixLoop` on the words of a
pattern, so it moves with them.

Status (Phase 2): done — `Tensor.countOffsets`, `Tensor.getElem_countOffsets`, `Tensor.offsetsValid_countOffsets`, `Tensor.getElem_countOffsets_last`, `Tensor.lt_countOffsets_iff` and `Tensor.countOffsets_le_and_lt_iff` in `NumLean/Tensor/Bucket.lean` (statements as the local ones, with `nSeg` renamed `nBuckets`; the proofs are `Tensor.Internal.…`). The kernel (`countLoop`, `prefixLoop`, `CountFit`, `countOffsetsKernel`, `countOffsetsFormula`, `countOffsetsArray`) is in `NumLean/Tensor/Internal/CountOffsets.lean`, its spec (`toNat_get_countLoop`, `size_prefixLoop`, `uget_prefixLoop_of_lt`, `toNat_uget_prefixLoop_of_le`, `countOffsetsKernel_eq`, …) in `Tensor/Internal/CountOffsetsSpec.lean`, and the dispatch (`countOffsetsArray_eq`, `Tensor.Internal.countOffsets`, `countOffsets_eq`) with the proofs of the laws in `Tensor/Internal/CountOffsetsDispatch.lean`: three files, not two, because the dispatch needs the spec, which needs the kernel. `CompressedPattern.countPointers` and its modules `Pointers`, `CountPointers`, `CountPointersSpec` are deleted. `Tensor.bucketCounts` and `Tensor.bucketOffsets` are not rebased on `countOffsets` (decision 8(2)).

Status (index storage plan, 2026-11-21): closed — `Tensor.countOffsets nBuckets keys h` (`Tensor/Indirect.lean`) with `Tensor.Lemmas.getElem_countOffsets`, `Tensor.Lemmas.offsetsValid_countOffsets`, `Tensor.Lemmas.getElem_countOffsets_last`, `Tensor.Lemmas.lt_countOffsets_iff` and `Tensor.Lemmas.countOffsets_le_and_lt_iff` (`Tensor/IndirectLemmas.lean`); the dispatch `Tensor.Internal.countOffsets` (`Tensor/Internal/CountOffsetsDispatch.lean`), the kernel `Tensor.Internal.countOffsetsKernel` with `Tensor.Internal.countLoop` and `Tensor.Internal.prefixLoop` (`Tensor/Internal/CountOffsets.lean`) and its specification (`Tensor/Internal/CountOffsetsSpec.lean`), on keys in an `IndexArray` of any storage. The counting sort `Tensor.bucket?` calls the same counting kernel, through `Tensor.Internal.bucketTables` and `Tensor.Internal.bucketKernel` (`Tensor/Internal/Bucket/Dispatch.lean`, `Tensor/Internal/Bucket/Kernels.lean`). `CompressedPattern.countPointers` is deleted.

### A segmented selection of a ragged array, with renumbering of the inner indices

`Ragged`, `Bucketed` and `LookupMap` have no segmented filter: nothing keeps, in each of a chosen list of
segments, the entries whose inner index is in a chosen set, and renumbers the inner indices. A compressed
matrix needs it for the submatrix of selected rows and columns. Written locally as
`CompressedPattern.Internal.submatrixKernel` (`NumLean/Sparse/Internal/SparseMatrixSubmatrix/{Kernel,Assembly}.lean`,
meaning `submatrixFormula`, segment description `keptInSegment`/`submatrixSources`, specification
`submatrixKernel_eq`): a rank table of the inner selection (`SparseVector.Pattern.Internal.rank`, made by
`countLoop` and `prefixLoop` of `countPointers`, so it is the one offsets pass again), a count per selected
segment, a prefix sum, a fill of the source positions and a gather of the inner indices and of the values
through them. NumLean should have, next to `Ragged`:

```lean
/-- The segments `outer[o']` of `r`, each keeping the entries whose inner index `j` is in `inner`, renumbered
to `rank inner j`; with the source positions, so that the values are one gather. -/
def Ragged.selectSegments (r : Ragged ..) (outer : Pattern nOuter) (inner : Pattern nInner) :
    Ragged .. × IndexArray (kept count)
theorem Ragged.getElem_selectSegments ... -- entry `(o', j')` is entry `(outer[o'], inner[j'])`
```

At the merge it extends `Tensor/Ragged.lean` (or the proposed `Tensor/Compressed.lean`); `submatrixKernel` is its body at
a sparse matrix, and `Pattern`/`rank` move with `SparseVector`.

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels stay in `NumLean/Sparse/Internal/SparseMatrixSubmatrix/` (`submatrixKernel`, `Rank`, `Segments`, `Assembly`; only the counting pass moved, as `Tensor.countOffsets`). `Ragged.selectSegments` is not added.

Status (index storage plan, 2026-11-21): closed — the loops `Tensor.Offsets.Internal.selectCountLoop`, `Tensor.Offsets.Internal.selectPointers`, `Tensor.Offsets.Internal.selectFillLoop`, `Tensor.Offsets.Internal.selectSources`, `Tensor.Offsets.Internal.selectInner` and the fit `Tensor.Offsets.Internal.SelectFit` in `Tensor/Internal/Offsets/Select/Kernels.lean`, with the specification on `Offsets` and `LookupMap` in `Tensor/Internal/Offsets/Select/Formula.lean` and `Tensor/Internal/Offsets/Select/KernelsSpec.lean`. The submatrix of a compressed layout calls them (`CompressedLayout.Internal.submatrixKernel`, `Sparse/Internal/Submatrix/Assembly.lean`). `Ragged.selectSegments` is not added: the selection is on `Offsets`.

### The 64-bit word view of an `IndexArray` with no bound

`IndexArray.toBuffer64` needs `Bounded (2 ^ 63)`. A kernel that already knows its entries are below
`USize.size` (the submatrix kernel: the selections fit through `SparseVector.Pattern.nnz_le`) needs the words
without that hypothesis. Written locally as `IndexArray.toBuffer64Wrapping`
(`NumLean/Sparse/Internal/IndexArray/Raw.lean`: `size_toBuffer64Wrapping`, `toNat_get_toBuffer64Wrapping`, exact below
`2 ^ 64`, and `ofBuffer64_toBuffer64Wrapping`); it is `toBuffer64` for a 64-bit storage, no copy. At the merge it
goes next to `IndexArray.toBuffer64`, which could take it as its definition with the bound as a lemma.

Status (Phase 2): done — `IndexArray.toBuffer64Wrapping` (with `size_toBuffer64Wrapping`, `toNat_get_toBuffer64Wrapping`, `ofBuffer64_toBuffer64Wrapping`) is next to `IndexArray.toBuffer64` in `NumLean/Storage/Internal/IndexArray/Raw.lean`.

Status (index storage plan, 2026-11-21): closed — `IndexArray.toBuffer64Wrapping` in `Storage/IndexArray.lean`, with `IndexArray.Lemmas.size_toBuffer64Wrapping`, `IndexArray.Lemmas.toNat_get_toBuffer64Wrapping` and `IndexArray.Lemmas.ofBuffer_toBuffer64Wrapping` (was `ofBuffer64_toBuffer64Wrapping`) in `Storage/IndexArrayLemmas.lean`, next to `IndexArray.ofBuffer` and `IndexArray.toBuffer`.

### `Tensor.transpose` for entries with a flat representation

`Tensor.transpose` (`Tensor/Transpose.lean`) is stated for `R : Type` with
`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`, a scalar entry type, so `toDense (A.transpose) =
(toDense A).transpose` of a `CsrMatrix` or `CscMatrix` (`CsrMatrix.toDense_transpose`,
`CscMatrix.toDense_transpose`, `NumLean/Sparse/CsrCscConversion.lean`) holds only for scalar entries. The matrices have entries `X` with `[HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]`,
among them the small tensors of the block matrices (`NumLean/Sparse/BlockMatrixProduct.lean`), and for those
only the entrywise `getElem_toDense_transpose` (`CsrCscConversion.lean`) is stated: the entry `(j, i)` of the dense transpose is the entry `(i, j)`,
for every `X`, the blocks not transposed inside. NumLean should have the transpose of
`Tensor X (I × J)` for any `X` with a flat representation, moving the blocks of `nX` components:

```lean
def Tensor.transposeBlocks {X : Type u} {Ks K nX} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] {I J nI nJ} [IndexType I nI] [IndexType J nJ] (A : Tensor X (I × J)) :
    Tensor X (J × I)
theorem Tensor.getElem_transposeBlocks ... : (A.transposeBlocks)[j, i] = A[i, j]
```

with `Tensor.transpose` its scalar special case (`nX = 1`), which at the merge becomes a one-line wrapper
and gets `toDense_transpose` for the compressed matrices as a corollary for every entry type.

Status (Phase 2): done — `Tensor.transposeBlocks`, `Tensor.getElem_transposeBlocks` and `Tensor.transposeBlocks_eq_transpose` in `NumLean/Tensor/Transpose.lean`, with the signature of the entry (binders as in `Tensor/Reshape.lean`). The body is one `Tensor.ofFn fun ji => A[ji.2, ji.1]` (one `HasFlatRepr.ofFn` pass, nothing filled first, no `Array`), so it needs no `Tensor/Internal/` file. `Tensor.transpose` and its lemmas are unchanged (decision 8(2)), so `transpose` is not a one-line wrapper of `transposeBlocks`: it keeps its `View.extract` gather, and the equivalence is the theorem `transposeBlocks_eq_transpose`. `toDense_transpose` of the compressed matrices for every entry type is not added: the public sparse API keeps its Phase 1 statements, and the entrywise `getElem_toDense_transpose` already holds for every `X`. Test: `Tests/Tensor/TransposeBlocks.lean` (`SmallTensor Float64 h(2)` over `Fin 2 × Fin 3`, and the scalar case against `Tensor.transpose`).

Status (index storage plan, 2026-11-21): closed — `Tensor.transposeBlocks` in `Tensor/Operations.lean`, with `Tensor.Lemmas.getElem_transposeBlocks` and `Tensor.Lemmas.transposeBlocks_eq_transpose` in `Tensor/OperationsLemmas.lean`; the test is `Tests/Tensor/TransposeBlocks.lean`.

### Runs of equal keys: a run numbering and a segmented reduction

After the sort, `compress` needs the runs of equal keys along the sorted order: the distinct keys, each
once, and a reduction of the values of each run. NumLean has neither piece. `Bucketed` has offsets per
*bucket* (a key value), not per run, and its offsets have `nBuckets + 1` entries, so for keys with a large
bound they cannot be formed; `Ragged` (`Tensor/Ragged.lean`) has segments and `segment`, but no
reduction over its segments, and no constructor from the run boundaries of a sorted sequence. Written
locally in `NumLean/Sparse/Internal/CooTensor/Kernels.lean`. Their law is proved in `RunsSpec.lean`:
`runNumbers_slot_lt` (every run number is below the number of runs, for any permutation) and `runNumbers_spec`
(under a stable sort, `RunsOf`: the distinct keys in increasing order, and `slot[k] = r ↔ key k = idx[r]`,
`RunsOf.slot_eq_iff`).

* `runNumbers` / `runLoop`: one pass along the sort permutation that pushes each distinct key once, in
  the entry type chosen from `nI`, and writes `slot[k]`, the run of the source entry `k`;
* the reduction is the scatter-add of `toDense` (`scatterAddKernel`, the entry "A scatter-add through an
  index table") through `slot`, in source order, so that the sum of a run is in stored order from `0`
  with the accumulator on the left, the law of `CooTensor.toDense`. A segmented sum over the values
  gathered into sorted order (`Bucketed.gather`) gives the same order, because the sort is stable.

NumLean should have, next to `Bucketed` and `Ragged`:

```lean
/-- The runs of equal keys along `sorted`: the distinct keys in increasing order, `offsets` of the runs
in sorted-position space (`Ragged`'s `OffsetsValid`), and `run[i]`, the run of the source position `i`. -/
structure Runs (n : Nat) (key : Fin n → Nat) where
  runCount : Nat
  keys : IndexArray runCount
  offsets : IndexArray (runCount + 1)
  run : IndexArray n
  valid : Runs.Certificate n key keys offsets run
def Sorted.runs (sorted : Sorted n key) : Runs n key        -- `Sorted` of the radix-sort entry

/-- The sequential fold of each segment from `init`, the accumulator on the left: segment `s` is
`f (… (f init xs[start s]) …) xs[finish s - 1]`. -/
def Ragged.segmentFold (xs : Ragged X nValues segmentCount) (init : Y) (f : Y → X → Y) :
    Tensor Y (Fin segmentCount)
theorem Ragged.getElem_segmentFold (xs : Ragged X nValues segmentCount) (init : Y) (f : Y → X → Y)
    (s : Fin segmentCount) :
    (xs.segmentFold init f)[s] = (List.ofFn (xs.segment s)[·]).foldl f init
```

`compress` is then `sort`, `runs`, `Bucketed.gather` of the values and `segmentFold 0 (· + ·)` over the
runs. At the merge `Runs` extends `Tensor/Bucket.lean`, `segmentFold` extends
`Tensor/Ragged.lean`, and `runNumbers`, `runLoop` and the second use of `scatterAddKernel` go away.

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels stay in `NumLean/Sparse/Internal/CooTensor/Kernels.lean` (`runLoop`, `runNumbers`) with their laws in `RunsSpec.lean`; the radix sort they follow moved to `Tensor/RadixSort.lean` (entry above). `Ragged.segmentFold` and a `Ragged` from the run boundaries are not added.

Status (index storage plan, 2026-11-21): closed — the run numbering `Tensor.Internal.runNumbers` with `Tensor.Internal.runLoop` (`Tensor/Internal/Runs/Kernels.lean`), `Tensor.Internal.RunsOf`, `Tensor.Internal.runNumbers_spec` and `Tensor.Internal.runNumbers_slot_lt` (`Tensor/Internal/Runs/KernelsSpec.lean`), on the store of a `LookupMap` table. The segmented reduction is `Tensor.Ragged.segmentFold` (`Tensor/Indirect.lean`) over `Tensor.Offsets.foldSegment` (`Tensor/Lookup.lean`), with `Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum` (the segment sum) and `Tensor.Lemmas.Ragged.getElem_segmentFold` (`Tensor/IndirectLemmas.lean`); it has no kernel of its own, and no `Ragged` from the run boundaries is added.

### The segment of an `IndexArray`, and a `Ragged` of sparse segments

`CompressedLayout.segment` (`NumLean/Sparse/Internal/Compressed/Segment.lean`) copies the stored positions
`offsets[o] ≤ k < offsets[o + 1]` of the inner indices into a new array, in the storage of the source, and the
values through `Tensor.View.extract` of the contiguous window `Ragged.segment` builds. NumLean has `Buffer.extract`
and `Array.extract` but no extraction on an array of indices of any width, so `NumLeanSparse` has
`IndexArray.extract` (`NumLean/Sparse/IndexArray.lean`, with `Storage.extract` in
`Internal/IndexArray/Storage.lean`: one `Buffer.extract` for the word storages, one `Array.extract` for `Nat`).
It extends `IndexArray`, which is a new file at the merge:

```lean
-- Storage/IndexArray.lean (new at the merge, a proposal, with the rest of IndexArray)
def IndexArray.extract (x : IndexArray n) (start len : Nat) (h : start + len ≤ n) : IndexArray len
theorem IndexArray.getElem_extract (x : IndexArray n) (start len : Nat) (h) (k : Fin len) :
    (x.extract start len h)[k] = x[start + k]
theorem IndexArray.Sorted.extract ...   -- sorted on `[a, b)` gives sorted on the window
```

With `Ragged.offsets` over `IndexArray` (the entry "`Ragged.offsets` and `Tensor.OffsetsValid` are fixed to
`Buffer UInt64`"), `CompressedLayout.segment` is `Ragged.segment` of the ragged array of inner indices together
with the values of the same window, and `segmentIndices`, `segmentLength` and `segmentPattern` go away.

Status (Phase 2): done for `IndexArray`, deferred for `Ragged` — `IndexArray.extract`, `IndexArray.getElem_extract` and `IndexArray.Sorted.extract` are in `NumLean/Storage/IndexArray.lean` and `NumLean/Storage/IndexArrayLemmas.lean` (with `Storage.extract` in `Storage/Internal/IndexArray/Storage.lean`), moved with the rest of `IndexArray` and unchanged. The `Ragged` part is not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); `CompressedLayout.segment` stays in `NumLean/Sparse/Internal/Compressed/Segment.lean`.

Status (index storage plan, 2026-11-21): closed — `IndexArray.extract`, `IndexArray.Lemmas.getElem_extract` and `IndexArray.Lemmas.Sorted.extract` are in `Storage/IndexArray.lean` and `Storage/IndexArrayLemmas.lean`. For a `Ragged`, `Tensor.Offsets.segmentLength` and `Tensor.Offsets.segment` (`Tensor/Lookup.lean`), with `Tensor.Lemmas.Offsets.getElem_segment` and `Tensor.Lemmas.Offsets.sorted_segment` (`Tensor/LookupLemmas.lean`); `CompressedPattern.segmentPattern` (`Sparse/Compressed.lean`) uses `Offsets.segment`, and `CompressedLayout.segment` reads the same segment as a sparse vector.

### The segment of each value of a `Ragged`

A compressed matrix often needs the segment of every stored entry: the row of each entry of a CSR matrix
(for `toCoo`, for the position `j + nJ * i` of an entry in `I × J`, for a transpose by counting sort), or
the column of each entry of a CSC matrix. That is the expansion of the offsets into one segment number
per value, and the affine positions `segment * so + x * si` built from it. NumLean's `Ragged`
(`Tensor/Ragged.lean`) has `segment` (the values of one segment) and `segmentIndex` (a value position
inside a given segment), but nothing that goes from a value position to its segment, and no kernel that
expands the offsets. Written locally:

* `CompressedPattern.positions so si bound` (`NumLean/Sparse/Internal/Compressed/Linear.lean`), whose
  meaning is the formula `outer k * so + indices[k] * si` (`CompressedPattern.Internal.positionsFormula`, `Internal/Compressed/Positions.lean`;
  `outer` searches the segment of `k`, `Fin.find`);
* its kernel `CompressedPattern.Internal.positionsKernel` (`NumLean/Sparse/Internal/Compressed/Kernels.lean`):
  one loop over the segments and, inside it, over the value positions of the segment, over
  `[IndexInteger ι]` for the offsets, `[IndexInteger κ]` for the inner indices and `[IndexInteger μ]` for
  the output (the class of the entry "An index-integer class"), the output width chosen from the bound.

NumLean should have, with `Ragged.offsets` over `IndexArray` (the entry "`Ragged.offsets` and
`Tensor.OffsetsValid` are fixed to `Buffer UInt64`"):

```lean
-- Tensor/Ragged.lean
/-- The segment of every value: `segmentIds[k] = s` for `offsets[s] ≤ k < offsets[s + 1]`, in the storage
that `segmentCount` chooses; one pass over the offsets at run time. -/
def Ragged.segmentIds (xs : Ragged X nValues segmentCount) (h : xs.offsets[segmentCount] = nValues) :
    IndexArray nValues
theorem Ragged.segmentIds_spec (xs : Ragged X nValues segmentCount) (h) (k : Fin nValues) (s : Fin segmentCount) :
    (xs.segmentIds h)[k] = s.1 ↔ xs.start s ≤ k.1 ∧ k.1 < xs.finish s

/-- The affine positions `segment * so + values[k] * si` of a ragged array of indices, below `bound`: the
expansion fused with the affine map, so that the segment numbers are not stored. -/
def Ragged.affinePositions (xs : Ragged Nat nValues segmentCount) (so si bound : Nat)
    (h : ∀ k, (segment of k) * so + xs.values[k] * si < bound) : IndexArray nValues
```

At the merge `CompressedPattern.outer` is `Ragged.segmentIds` read at `k`, `CompressedPattern.positions` is
`Ragged.affinePositions` of the pattern as a `Ragged` of inner indices, and `positionsKernel`, with its
dispatch (`CompressedPattern.Internal.positions` and the functions it applies: `positionsInner`,
`positionsInnerNat`, `positionsArray`, `positionsArrayNat`, `positionsFormula`,
`Internal/Compressed/Positions.lean`) and its proofs (`Internal/Compressed/PositionsSpec.lean`), goes away.

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels stay in `NumLean/Sparse/Internal/Compressed/Linear.lean` (`CompressedPattern.positions`), and the positions kernel moved unchanged in name to `NumLean/Tensor/Internal/Compressed/{Positions,PositionsSpec,Kernels,SegmentLoop}.lean` (it pushes with `IndexInteger.pushAt` since s14). `Ragged.segmentIds` and `Ragged.affinePositions` are not added.

Status (index storage plan, 2026-11-21): closed — `Tensor.Offsets.segmentOf` with `Tensor.Lemmas.Offsets.segmentOf_eq_iff` (`Tensor/Lookup.lean`, `Tensor/LookupLemmas.lean`), and the affine positions `Tensor.Offsets.positions` with `Tensor.Lemmas.Offsets.getElem_positions` (`Tensor/Indirect.lean`, `Tensor/IndirectLemmas.lean`), whose kernel is `Tensor.Offsets.Internal.positionsLoop` (`Tensor/Internal/Offsets/Positions/`). `Ragged.segmentIds` and `Ragged.affinePositions` are not added: they are `segmentOf` and `positions` on the `Offsets` of the ragged tensor.

### A `Fin.foldl` that adds, from any start

Status (Phase 2): done — `Fin.foldl_add_eq_add_sum` in `NumLean/Mathlib/Data/Fin/Foldl.lean`; `Fin.foldl_add_eq_sum` is reproved as its case `a = 0`.

NumLean's `Fin.foldl_add_eq_sum` (`Mathlib/Data/Fin/Foldl.lean`) evaluates an additive `Fin.foldl` loop
that starts at `0`; a loop that continues an accumulator (the fold of a segment of a compressed layout,
started at the sum of the earlier segments) starts at any `a`, and neither NumLean nor Mathlib has that
form. Written locally as `Fin.foldl_add_eq_add_sum` (`NumLean/Sparse/Internal/Compressed/Fold.lean`):

```lean
theorem Fin.foldl_add_eq_add_sum [AddCommMonoid R] (n : Nat) (a : R) (f : Fin n → R) :
    Fin.foldl n (fun acc i => acc + f i) a = a + ∑ i, f i
```

At the merge it moves next to `Fin.foldl_add_eq_sum` in `Mathlib/Data/Fin/Foldl.lean`, which becomes
its case `a = 0`.

Status (index storage plan, 2026-11-21): closed — `Fin.foldl_add_eq_add_sum` and `Fin.foldl_add_eq_sum` in `Mathlib/Data/Fin/Foldl.lean`, as above.

### A `Fin.foldl` of a Bool test

Status (Phase 2): done — `Fin.foldl_eq_true_iff` in `NumLean/Mathlib/Data/Fin/Foldl.lean` (root namespace `Fin`, no longer `NumLean.Fin`).

A `Fin.foldl` that keeps a `Bool` accumulator with a test per index (`acc && p i`, or a step `g` that is
`true` from `a` iff `a` is and its own test holds) is `true` iff the start is and every test holds. Neither
NumLean (`Mathlib/Data/Fin/Foldl.lean` has only the additive `Fin.foldl_add_eq_sum`) nor Mathlib has this
form (Loogle on `Fin.foldl`, `Bool`, `true`: nothing). Written locally as `Fin.foldl_eq_true_iff`
(`NumLean/Sparse/Internal/SparseMatrixSymmetry/Spec.lean`, declared inside `namespace NumLean`, so its full
name is `NumLean.Fin.foldl_eq_true_iff`):

```lean
theorem Fin.foldl_eq_true_iff {n : Nat} (g : Bool → Fin n → Bool) (Q : Fin n → Prop)
    (hg : ∀ (a : Bool) (o : Fin n), g a o = true ↔ a = true ∧ Q o) (a : Bool) :
    Fin.foldl n g a = true ↔ a = true ∧ ∀ o, Q o
```

Its users are `CompressedLayout.Internal.foldSegment_and_eq_true_iff` and `foldStored_and_eq_true_iff` (the
symmetry check `isSymmetric` of `CsrMatrix` and `CscMatrix` is `true` iff every stored entry equals its
mirror). At the merge it moves next to `Fin.foldl_add_eq_sum` in `Mathlib/Data/Fin/Foldl.lean`, as the entry
above says of `Fin.foldl_add_eq_add_sum`.

Status (index storage plan, 2026-11-21): closed — `Fin.foldl_eq_true_iff` in `Mathlib/Data/Fin/Foldl.lean`, as above.

### A segmented reduction with a gathered operand (the CSR product)

The product of a compressed matrix with a dense vector, summed over the stored entries of one segment
(`CsrMatrix *ᵥ x`, `x *ᵥ CscMatrix`), is a gather of `x` at the inner indices, a multiplication by the
values, and a segmented sum over the pointers. NumLean has the gather (`Tensor.gather` through a
`LookupMap`) but no segmented reduction (the entry "Runs of equal keys": `Ragged.segmentFold` is
missing), and composing the three as separate passes stores the gathered vector and the products, which
doubles or triples the memory traffic of a loop that is bound by it. The fused loop is written locally in
`NumLean/Sparse/Internal/SparseMatrixProduct/Kernels.lean`: `CompressedLayout.Internal.segmentDotLoop`
(the stored positions of one segment), `segmentProductLoop` (the segments) and `segmentProductKernel`
(over `[IndexInteger ι] [IndexInteger κ]` for the pointers and the indices). Its dispatch is
`CompressedLayout.Internal.segmentProduct` (`RowDispatch.lean`: the nested `withStorage` with
`segmentProductInner`, `segmentProductArray` and the cold `segmentProductFormula`), called by
`CsrMatrix.Internal.matVecMul` and `CscMatrix.Internal.vecMatMul`.

NumLean should have, in `Tensor/Ragged.lean` on top of `Ragged.segmentFold`, with the offsets over
`IndexArray` (the entry "`Ragged.offsets` and `Tensor.OffsetsValid` are fixed to `Buffer UInt64`"):

```lean
/-- The sequential fold of each segment, `f` also given the value position `k`, so that it can read
another array that shares the offsets (the inner indices of a compressed matrix): segment `s` is
`f (… (f init (start s) xs.values[start s]) …) (finish s - 1) xs.values[finish s - 1]`. -/
def Ragged.segmentFoldIdx (xs : Ragged X nValues segmentCount) (init : Y) (f : Y → Fin nValues → X → Y) :
    Tensor Y (Fin segmentCount)
theorem Ragged.segmentFold_eq_segmentFoldIdx (xs : Ragged X nValues segmentCount) (init : Y) (f : Y → X → Y) :
    xs.segmentFold init f = xs.segmentFoldIdx init fun acc _ v => f acc v

/-- The segmented dot product with a gathered operand: segment `s` adds `xs.values[k] * x[idx[k]]` over
its value positions `k`, in order, from `0`, in one pass (no gathered vector, no products stored); the
read of `x` is unchecked by `h`. -/
def Ragged.segmentGatherDot [Zero R] [Add R] [Mul R] (xs : Ragged R nValues segmentCount)
    (idx : IndexArray nValues) (x : Tensor R (Fin n)) (h : idx.Bounded n) :
    Tensor R (Fin segmentCount)
theorem Ragged.segmentGatherDot_eq [Zero R] [Add R] [Mul R] (xs : Ragged R nValues segmentCount)
    (idx : IndexArray nValues) (x : Tensor R (Fin n)) (h : idx.Bounded n) :
    xs.segmentGatherDot idx x h =
      xs.segmentFoldIdx 0 fun acc k v => acc + v * x[(⟨idx[k], h k⟩ : Fin n)]
```

At the merge `CsrMatrix.Internal.matVecMul` and `CscMatrix.Internal.vecMatMul` apply
`segmentGatherDot` to the values of the layout as a `Ragged` with the pointers as offsets and the
indices as `idx`, and `segmentDotLoop`, `segmentProductLoop`, `segmentProductKernel`, `segmentProduct`,
`segmentProductInner`, `segmentProductArray`, `segmentProductFormula` and `SegmentProductFit` go away.

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels stay in `NumLean/Sparse/Internal/SparseMatrixProduct/` (`Kernels.lean`: `segmentDotLoop`, `segmentProductLoop`, `segmentProductKernel`; `RowDispatch.lean`). `Ragged.segmentGatherDot` is not added.

Status (index storage plan, 2026-11-21): closed — `Tensor.Ragged.segmentGatherDot` (`Tensor/Indirect.lean`), with the kernel `Tensor.Ragged.Internal.segmentGatherDotKernel` and its dispatch in `Tensor/Internal/Ragged/DotKernels.lean`, `DotKernelsSpec.lean` and `DotDispatch.lean`, and the laws `Tensor.Lemmas.Ragged.getElem_segmentGatherDot` (the segment sum) and `Tensor.Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment` (`Tensor/IndirectLemmas.lean`). The fold of a segment that also gets the position is `Tensor.Offsets.foldSegment` (`Tensor/Lookup.lean`), so there is no `Ragged.segmentFoldIdx`. `SparseMatrix.matVecMul` and `SparseMatrix.vecMatMul` (`Sparse/LinAlg.lean`) are one call of it, or of `Tensor.Ragged.scatterAddScaled`, by orientation. `Sparse/Internal/SparseMatrixProduct/` is deleted.

### Smaller gaps: lemmas and an attribute

Lemmas and one attribute that the dispatches and the sort needed, each a few lines:

* `Tensor.getElem_reindex_of_fin'` and `Tensor.getElem_reindex_to_fin'` (`Internal/Compressed/Reindex.lean`): the entry of
  a tensor reindexed from or to `Fin nI`, for index types in any universe and entry types with a flat representation.
  At the pin `Tensor.getElem_reindex_of_fin` and `Tensor.getElem_reindex_to_fin` (`Tensor/Reshape.lean`, next to
  `Tensor.getElem_reindex`) have these hypotheses (`{X : Type u} {I : Type v}`, a flat representation of `X`), so
  the primed local copies are the same statements as NumLean's and the entry is settled at the merge: the callers
  use NumLean's.
  Status (Phase 2): done — deleted; the uses take `Tensor.getElem_reindex_of_fin` and `Tensor.getElem_reindex_to_fin` of `NumLean/Tensor/Reshape.lean` (same statements, same universes); `Internal/Compressed/Reindex.lean` is deleted.
  Status (index storage plan, 2026-11-21): closed — `Tensor.Lemmas.getElem_reindex_of_fin` and `Tensor.Lemmas.getElem_reindex_to_fin` are in `Tensor/BasicLemmas.lean`.
* `Tensor.toFin_pair` and `Tensor.val_toFin_pair` (`Internal/Compressed/Linear.lean`): the flat position of a pair,
  `toFin (a, l) = ⟨(toFin a).1 * nL + (toFin l).1, _⟩`, for index types in any universe. NumLean has only
  `IndexType.toFin_prod` (`Index/Instances/IndexType.lean`), which states it through `finProdFinEquiv`; the lemma belongs
  next to it.
  Status (Phase 2): done — `IndexType.toFin_pair` and `IndexType.val_toFin_pair` in `NumLean/Index/Instances/IndexType.lean`.
  Status (index storage plan, 2026-11-21): closed — `IndexType.toFin_pair` and `IndexType.val_toFin_pair` are in `Index/IndexTypeLemmas.lean`, next to `IndexType.toFin_prod` of `Index/IndexType.lean`.
* `CompressedLayout.foldSegment` and `CompressedLayout.foldInner` (`Internal/Compressed/Fold.lean`) are
  `@[specialize]`, so that a formula that calls them with a lambda has no closure in its cold copy. NumLean's
  `Fin.foldl` loop is specialised but a definition that passes its function on to it is not, unless it is
  marked.
  Status (Phase 2): done — `CompressedLayout.foldSegment`, `foldInner` and `foldStored` keep `@[specialize]` in `NumLean/Tensor/Compressed.lean` (with `segmentPosition` and `innerIndex`); their laws (`foldSegment_add_eq_sum`, `foldInner_add_eq_sum`, …) are in `NumLean/Tensor/CompressedLemmas.lean`; `Internal/Compressed/Fold.lean` is deleted.
  Status (index storage plan, 2026-11-21): closed — `CompressedLayout.foldSegment`, `CompressedLayout.foldInner` and `CompressedLayout.foldStored` are `@[specialize]` in `Tensor/Compressed.lean`; the sums over them are `CompressedLayout.Lemmas.sum_segmentOf_eq_sum` and `CompressedLayout.Lemmas.sum_indices_eq_sum` in `Tensor/CompressedLemmas.lean`.
* `CooTensor.Internal.getNat!_data_eq` (`Internal/CooTensor/Sort.lean`): the entry `i` of a `Tensor UInt64
  (Fin n)` is `Buffer.getNat!` of its buffer, `t.data.getNat! i = t[i].toNat`. `LookupMap` and `Bucketed` read
  their tables with `getNat!`, and NumLean has no lemma between a `Tensor` entry and `getNat!` (searched the
  `getNat!` theorems of `Storage/BufferLemmas.lean`), so the local `lookupTensor`, `getNat!_lookupComp` and the gather law of the
  sort go through it. It belongs in `Tensor/Lookup.lean`, next to the `getNat!` reads of `LookupMap.get`.
  Status (Phase 2): done — `Tensor.getNat!_data_eq` in `NumLean/Tensor/Lookup.lean` (namespace `Tensor`, no longer `CooTensor.Internal`).
  Status (index storage plan, 2026-11-21): closed — `Tensor.Lemmas.getNat!_data_eq` in `Tensor/IndirectLemmas.lean`.
* `getElem_eq_get_data` (`Internal/SparseMatrixProduct/KernelsSpec.lean:46`): for `z : Tensor R (Fin n)` and
  `h : i.1 < ArrayType.size z.data`, `z[i] = ArrayType.get z.data i.1 h`. NumLean states the two halves,
  `Tensor.getElem_eq_getElem_flat` and `Tensor.get_data_eq_getElem_flat`, through the flat view; the kernels that
  read and write the storage of a tensor over `Fin n` (the kernel laws of the products, and `getNat!_data_eq`
  above) need the composition. It belongs in `Tensor/Basic.lean`, next to `Tensor.getElem_eq_get`.
  Status (Phase 2): done — `Tensor.getElem_eq_get_data` in `NumLean/Tensor/Internal/Flat.lean` (its proof uses `Tensor.getElem_eq_getElem_flat`, which is there and imports `Basic.lean`).
  Status (index storage plan, 2026-11-21): closed — `Tensor.Lemmas.getElem_eq_get_data` and `Tensor.Lemmas.getElem_eq_getElem_flat` in `Tensor/Internal/Flat.lean`.
* `Internal/IndexArray/USize.lean` (namespace `IndexArray.Internal`): the `USize` arithmetic that exact positions
  need, stated without wrap-around: `toNat_mul_of_lt`, `toNat_succ_of_lt`, `toNat_toUSize_of_lt`,
  `toNat_toUSize_mul_toUSize` and `toNat_affine_toUSize` (a truncated affine position `o * so + x * si` is exact
  when its `Nat` value fits, whatever the truncation of the four factors), `toNat_mul_block`,
  `toNat_mul_toUSize_block` (the block of `w` entries at `a * w`), `toNat_add_toUSize`, `toNat_add_lt_of_lt` and
  `pow31_le_usizeSize`. NumLean has `USize.toNat_add_of_lt_size` and `USize.toNat_add_one_of_lt`
  (`Mathlib/Data/UInt.lean`), and Lean core `USize.toNat_ofNat_of_lt`, but nothing for the product, the
  truncated `Nat` factors or the block position; the local `toNat_add_of_lt` is `USize.toNat_add_of_lt_size`
  and goes at the merge. The rest belongs in `Mathlib/Data/UInt.lean` next to it, and is what every loop over a
  store that reads at `USize` offsets needs (the entries "The enumeration of a `USize` range" and "Reads and
  writes of a small tensor at a `USize` offset").
  Status (Phase 2): done — `USize.toNat_add_lt_of_lt`, `USize.toNat_mul_of_lt`, `USize.toNat_succ_of_lt`, `USize.toNat_toUSize_of_lt`, `USize.pow31_le_size` (renamed from `pow31_le_usizeSize`), `USize.toNat_toUSize_mul_toUSize`, `USize.toNat_affine_toUSize`, `USize.toNat_mul_block`, `USize.toNat_mul_toUSize_block`, `USize.toNat_add_toUSize` in `NumLean/Mathlib/Data/UInt.lean`; the local `toNat_add_of_lt` is deleted, its uses take `USize.toNat_add_of_lt_size`; `Internal/IndexArray/USize.lean` is deleted.
  Status (index storage plan, 2026-11-21): closed — `USize.toNat_add_lt_of_lt`, `USize.toNat_mul_of_lt`, `USize.toNat_toUSize_of_lt`, `USize.toNat_toUSize_mul_toUSize`, `USize.toNat_affine_toUSize`, `USize.toNat_mul_block`, `USize.toNat_mul_toUSize_block` and `USize.toNat_add_toUSize` are in `Mathlib/Data/UInt.lean`; `USize.toNat_succ_of_lt` and `USize.pow31_le_size` are deleted (the uses take `USize.toNat_add_one_of_lt` and `USize.toNat_add_of_lt_size` of the same file, and core's `USize.le_size`).
* `List.card_filter_getElem` (`Internal/SparseMatrixSubmatrix/Segments.lean`, declared inside `namespace NumLean`,
  so its full name is `NumLean.List.card_filter_getElem`): the number of positions `k : Fin l.length` with
  `P l[k]` is `(l.filter P).length`. Mathlib has only the form for `List.count` of a `List.Vector`
  (`Fin.card_filter_univ_eq_vector_get_eq_count`; Loogle on `Finset.card`, `Finset.filter`, `List.length`,
  `List.filter`: nothing). The pointers of the submatrix (`getElem_pointers_submatrixFormula`) count the
  entries of a `countPointers` through it. It belongs in Mathlib's `Mathlib/Data/Fintype/Fin.lean`, next to
  `Fin.card_filter_univ_eq_vector_get_eq_count`.
  Status (Phase 2): done — `List.card_filter_getElem` in `NumLean/Mathlib/Data/Fintype/Fin.lean` (root namespace `List`, no longer `NumLean.List`; the proof no longer uses `SparseVector.Internal.sum_ite_eq_length_filter`).
  Status (index storage plan, 2026-11-21): closed — `List.card_filter_getElem` in `Mathlib/Data/Fintype/Fin.lean`.
* `Internal/SparseMatrixSubmatrix/KernelSpec.lean` (namespace `CompressedPattern.Internal`) has four small lemmas
  that the counting loops of the submatrix kernel need and that neither NumLean nor Mathlib has (Loogle on
  `Fin.foldl` with an `if`, LeanSearch on the sums; core has only `Fin.foldl_succ_last` and the like):
  `get_uset_eq_ite`, the read of a `Buffer UInt64` after `uset` as one `if` (NumLean has the form for
  `ArrayType`, `ArrayType.get_set`, and for `Buffer` only `Buffer.get_set_eq` and `Buffer.get_set_ne`; it belongs
  in `Storage/BufferOpsLemmas.lean` for every `Buffer K`); `toNat_foldl_ite_add_one`, a count in a `UInt64` by
  `Fin.foldl` is the number of the counted positions while no sum reaches `2 ^ 64` (next to the `UInt64`
  lemmas of Mathlib); `foldl_ite_eq`, a `Fin.foldl` that overwrites its state at one step `q` ends with the
  value of step `q` (next to `Fin.foldl_succ_last` in Lean core's `Init/Data/Fin/Fold.lean`); and
  `sum_filter_castSucc_lt`, a sum over `o'' : Fin m` with `o''.castSucc < o'` is the sum over `range o'`
  (next to `Finset.sum_fin_eq_sum_range` in `Mathlib/Data/Fintype/BigOperators.lean`). The fill loop of the same
  kernel adds two more (Loogle on `List.map` of two `List.filter`, and on `Fin.foldl` with `List.flatMap`
  of `List.finRange`: nothing): `map_filter_congr`, two filters of one list mapped are equal where the tests
  agree and the maps agree on the kept entries (next to `List.filter_congr` in Lean core), and
  `foldl_append_of_step`, the invariant of a `Fin.foldl` whose step `t` appends a list `L t`: the fold appends
  `(finRange n).flatMap L` (next to `Fin.foldl_succ_last`).
  Status (Phase 2): done — `Buffer.get_uset_eq_ite` (every `Buffer K`) in `NumLean/Storage/BufferOpsLemmas.lean`; `UInt64.toNat_foldl_ite_add_one` in `NumLean/Mathlib/Data/UInt.lean`; `Fin.foldl_ite_eq` and `Fin.foldl_append_of_step` in `NumLean/Mathlib/Data/Fin/Foldl.lean` (Phase 3 change: `Fin.foldl_ite_eq` keeps its statement and is now proved as the instance `Fin.foldl_write_of_eq (fun t => t.1) g q a ⟨q, hq⟩ Fin.val_injective rfl` of the write lemma, which moved to the same file); `Fin.sum_filter_castSucc_lt` in `NumLean/Mathlib/Data/Fintype/BigOperators.lean`; `List.map_filter_congr` in `NumLean/Mathlib/Data/List/Filter.lean`.
  Status (index storage plan, 2026-11-21): closed — `Buffer.Lemmas.get_uset_eq_ite` in `Storage/Buffer/OpsLemmas.lean` (not `Storage/BufferOpsLemmas.lean`); `UInt64.toNat_foldl_ite_add_one` in `Mathlib/Data/UInt.lean`; `Fin.foldl_ite_eq` and `Fin.foldl_append_of_step` in `Mathlib/Data/Fin/Foldl.lean`; `Fin.sum_filter_castSucc_lt` in `Mathlib/Data/Fintype/BigOperators.lean`; `List.map_filter_congr` in `Mathlib/Data/List/Filter.lean`.

Status (index storage plan, 2026-11-21): closed — every bullet above is closed, with the final names in the bullet's line.

### A segmented block product with a gathered operand (the BSR product)

`CsrMatrix.blockMatVecMul` (`A : CsrMatrix (SmallTensor R h(m, n)) I J` times `x : Tensor (SmallTensor R h(n)) J`) is the
product of the entry above with a block per stored entry: a gather of the blocks of `x` at the column indices,
one `m × n` block product per stored block, and a segmented sum over the row pointers. NumLean's batched
GEMV/GEMM (`TensorRingOps.tensorGemm` with a batch shape `bs`, and `tensorGemvNew`) takes its operands through
affine `Layout`s (`FinHTupleMap`, an affine map of the multi-index): the stored blocks are affine in the batch
index `k` (`k * (m * n) + a * n + b`), but the blocks of `x` are at `idx[k] * n + b`, which no affine layout
describes. So the batched product needs the gathered blocks copied first (`nnz * n` scalars), stores the
`nnz * m` products, and then needs the segmented sum, which NumLean lacks (the entry "Runs of equal keys":
`Ragged.segmentFold`). That is three passes and two temporaries for a loop that is bound by memory traffic.
The fused loop is written locally in `NumLean/Sparse/Internal/BlockMatrixProduct/Kernels.lean`:
`CompressedLayout.Internal.blockSegmentLoop` (the stored blocks of one row), `blockProductLoop` (the rows),
`blockProductKernel` with its size test `BlockProductFit`, and the block step `blockStep` with `blockRead` and
`blockWrites` (`BlockWrites`, see the entry below); the dispatch `blockProduct` (two nested `withStorage`,
`blockProductInner`, `blockProductArray`, the cold formula `blockProductFormula`) is in
`Internal/BlockMatrixProduct/RowDispatch.lean`. The block step is a function argument of the loops, built in
`blockProduct`, which is `@[inline]` as is the tier-1 `CsrMatrix.blockMatVecMul`, so that the literal shape of
the caller reaches the loop. The shape is a `Nat`, which the specialiser does not
specialise on.

NumLean should have, in `Tensor/Ragged.lean` next to `Ragged.segmentGatherDot` (on top of
`Ragged.segmentFoldIdx`, with the offsets over `IndexArray`):

```lean
/-- The segmented block product with gathered blocks: block `s` of the result adds
`xs.values[k].matVecMul x[idx[k]]` over the value positions `k` of the segment `s`, in order, from `0`
(the accumulator on the left), in one pass: neither the gathered blocks nor the products are stored, and
the reads of `x` are unchecked by `h`. `@[inline]`, so that the block step is built at the shape of the
caller. -/
def Ragged.segmentGatherBlockMatVec [Zero R] [Add R] [Mul R] (xs : Ragged (SmallTensor R h(m, n)) nValues segmentCount)
    (idx : IndexArray nValues) (x : Tensor (SmallTensor R h(n)) (Fin nx)) (h : idx.Bounded nx) :
    Tensor (SmallTensor R h(m)) (Fin segmentCount)
theorem Ragged.segmentGatherBlockMatVec_eq [Zero R] [Add R] [Mul R]
    (xs : Ragged (SmallTensor R h(m, n)) nValues segmentCount) (idx : IndexArray nValues)
    (x : Tensor (SmallTensor R h(n)) (Fin nx)) (h : idx.Bounded nx) :
    xs.segmentGatherBlockMatVec idx x h =
      xs.segmentFoldIdx 0 fun acc k v => acc + v.matVecMul x[(⟨idx[k], h k⟩ : Fin nx)]
```

`Ragged.segmentGatherDot` is its case `m = n = 1` up to the small tensors of one component. At the merge
`CompressedLayout.Internal.blockProductArray` applies it to the values of the layout as a `Ragged` with the
pointers as offsets and the indices as `idx`, and `blockSegmentLoop`, `blockProductLoop`, `blockProductKernel`,
`BlockProductFit` and `blockStep` go away (`blockRead`, `blockWrites` and `BlockWrites` with the entry below).

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels stay in `NumLean/Sparse/Internal/BlockMatrixProduct/` (`Kernels.lean`, `ScatterKernels.lean`, `RowDispatch.lean`, `ScatterDispatch.lean`). Only their reads and writes moved: `SmallTensor.ureadFlat`, `SmallTensor.uwriteFlat` and `SmallTensor.BlockWrites` (entry below). `blockSegmentLoop`, `blockProductLoop`, `blockProductKernel`, `BlockProductFit` and `blockStep` stay, so `Ragged.segmentGatherBlockMatVec` and its scatter form are not added.

Status (index storage plan, 2026-11-21): closed — `Tensor.Ragged.segmentGatherBlockMatVec` in `SmallTensor/Ragged.lean`, with the kernel and dispatch `Tensor.Ragged.Internal.segmentGatherBlockMatVec` (`SmallTensor/Internal/Ragged/BlockDispatch.lean`, `BlockKernels.lean`, `BlockKernelsSpec.lean`) and the law `Tensor.Lemmas.Ragged.getElem_segmentGatherBlockMatVec` (`SmallTensor/RaggedLemmas.lean`); its scatter form is `Tensor.Ragged.scatterAddBlockMatVec` (`SmallTensor/Ragged.lean`, `SmallTensor/Internal/Ragged/BlockScatterDispatch.lean`, `BlockScatterKernels.lean`). It is in `SmallTensor/` and not in `Tensor/`: the blocks are `SmallTensor`s and `Tensor/` cannot import `SmallTensor/`. `SparseMatrix.blockMatVecMul` and `SparseMatrix.blockVecMatMul` (`Sparse/LinAlg.lean`) are one call of them. `Sparse/Internal/BlockMatrixProduct/` is deleted.

### Reads and writes of a small tensor at a `USize` offset

NumLean's flat reader and writer of small tensors, `SmallTensor.readFlatImpl` and `SmallTensor.writeFlatImpl`
(`SmallTensor/Internal/HasFlatRepr.lean`), take the offset as a `Nat` and convert it with `Nat.toUSize` per call. A
kernel that holds the offset as a `USize` has to pass `o.toNat`, and the compiler keeps the
`USize.toNat`/`USize.ofNat` round trip in the loop: a `Nat` operation, and a possible allocation of a big
`Nat`. The block kernel above therefore has its own reader and writer at a `USize` offset
(`Internal/BlockMatrixProduct/Kernels.lean`): `blockRead`, the body of `readFlatImpl` with the offset already
a `USize`, and `blockWrites`, one `ArrayType.uset` per component, composed by `SmallTensor.unrolledSum` over
`BlockWrites` (a one-field structure of a write, so that the write of a component is a one-argument function
that `unrolledSum`'s `inline` markers inline: one store per component, straight-line, at the shapes where the
sums are unrolled). NumLean should have, in `SmallTensor/Internal/HasFlatRepr.lean` next to the readers and
writers with a `Nat` offset (the generated straight-line writer at the covered shapes, as
`generate_small_tensor_flat_writer` emits it):

```lean
/-- The small tensor stored row-major at `base, …, base + numel s - 1` of `ks`, `USize` offsets. -/
unsafe def SmallTensor.ureadFlat [ArrayType Ks R] (ks : Ks) (base : USize) : SmallTensor R s
/-- Write the components of `x` row-major at `base, …`: one `ArrayType.uset` per component at a covered shape. -/
unsafe def SmallTensor.uwriteFlat [ArrayType Ks R] (ks : Ks) (base : USize) (x : SmallTensor R s) : Ks
```

with `readFlatImpl` and `writeFlatImpl` as `ureadFlat ks off.toUSize` and `uwriteFlat ks off.toUSize`.
`SmallTensor.readFlat` and `writeFlat` are `@[implemented_by readFlatImpl]` and `writeFlatImpl` at the pin, with
`lcProof` bounds and no equation to their logical bodies; under the template of
`ai/notes/kernel_definitions_plan.md`, the local safe `blockRead` and `blockWrites` (whose laws `getElem_blockRead`
and `get_blockWrites` are about the code that runs) are replaced by NumLean's `ureadFlat` and `uwriteFlat` only
if those are that code, or have a proved equation with it.
At the merge `blockRead`, `blockWrites` and `BlockWrites` go away. The local ones are safe: they take the bound
of the block (`base.toNat + numel s ≤ size ks`) and `size ks < USize.size` as proofs, so the `USize` positions
are exact, and `BlockWrites` carries the store with its size (`{ks // size ks = N}`, erased by the compiler);
the code is the same (`Tests/Sparse/BlockMatrixProductIR.lean`). NumLean's would take the same two
proofs, with the laws of `NumLean/Sparse/Internal/BlockMatrixProduct/StepSpec.lean` (`getElem_blockRead`,
`get_blockWrites`).

Status (Phase 2): done — `SmallTensor.ureadFlat`, `SmallTensor.uwriteFlat` and `SmallTensor.BlockWrites` (with `andThen`) in `NumLean/SmallTensor/Internal/HasFlatRepr.lean`, with the laws `SmallTensor.getElem_ureadFlat`, `SmallTensor.get_uwriteFlat`, `SmallTensor.size_uwriteFlat` and `SmallTensor.BlockWrites.run_unrolledSum` in `NumLean/SmallTensor/Internal/HasFlatReprLemmas.lean`. They are the local `blockRead`, `blockWrites` and `BlockWrites` moved, still safe (the bound of the block and `size ks < USize.size` are proof arguments); no `unsafe`, `implemented_by` or `lcProof` is added, and the IR is unchanged (`Tests/Sparse/BlockMatrixProductIR.lean` passes unchanged). `readFlatImpl` and `writeFlatImpl` are unchanged (decision 8(2)), so they are not defined through `ureadFlat`/`uwriteFlat`. The reader is for any shape; the writer is for rank 1 (`SmallTensor R h(m)`), like the local one: the any-shape writer of the entry has no caller and is not added. The local theorems `blockRead_eq_getElem` and `getElem_blockWrites` of `KernelsSpec.lean` are renamed `ureadFlat_eq_getElem` and `getElem_uwriteFlat_block`.

Status (index storage plan, 2026-11-21): closed — `SmallTensor.ureadFlat`, `SmallTensor.uwriteFlat` and `SmallTensor.BlockWrites` in `SmallTensor/Internal/HasFlatRepr.lean`, with `SmallTensor.getElem_ureadFlat`, `SmallTensor.get_uwriteFlat`, `SmallTensor.size_uwriteFlat` and `SmallTensor.BlockWrites.run_unrolledSum` in `SmallTensor/Internal/HasFlatReprLemmas.lean`.

### A law of `SmallTensor.unrolledSum` with no algebraic structure

NumLean states the value of `SmallTensor.unrolledSum` only in an `AddCommMonoid` (`unrolledSum_eq_sum`,
`SmallTensor/Internal/Sum.lean`), and has an induction principle for `unrolledAltSum` only. A sum over a type with
no laws, such as the composition of writes in `blockWrites` (`+` is "then", `0` the identity write), needs
the fold form: the unrolled alternatives are `((f 0 + f 1) + …)` with no `0 +`, and the loop above 16 starts
at `0`, so the two agree when `0` is a left unit. Written locally in
`NumLean/Sparse/Internal/BlockMatrixProduct/StepSpec.lean`, by induction on `n ≤ 16` with
`unrolledSum_castSucc`; NumLean should have it next to `unrolledSum_eq_sum`:

```lean
theorem unrolledSum_eq_foldl [Add R] [Zero R] (hzero : ∀ x : R, 0 + x = x) (f : Fin n → R) :
    unrolledSum f = Fin.foldl n (fun acc i => acc + f i) 0
```

At the merge the local `SmallTensor.unrolledSum_eq_foldl_of_le` and `SmallTensor.unrolledSum_eq_foldl` go away.

`CooTensor.Internal.scatterAddLoop` (`Internal/CooTensor/Kernels.lean`), the scatter-add of whole `X`s, has the
same cost: it reads and writes `X` with `HasFlatRepr.get`/`set` at the `Nat` offsets `k * nX` and
`indices[k] * nX`, so that its loops have two `Nat.mul` (on small tagged `Nat`s), which the IR check of
`CooTensor.toDense` (`Tests/Sparse/CooTensorIR.lean`) exempts. The merge loop of `SparseVector.add`
(`SparseVector.Internal.mergeLoop`) reads the two entries of a two-sided position with `HasFlatRepr.get` at
`i.toNat * nX` and `j.toNat * nX`, the same `Nat.mul` (`Tests/Sparse/SparseVectorIR.lean`). A
`USize`-offset `HasFlatRepr.get`/`set` would remove them.

Status (Phase 2): done — `SmallTensor.unrolledSum_eq_foldl` in `NumLean/SmallTensor/Internal/Sum.lean`, next to `unrolledSum_eq_sum`, with the statement of the entry. `unrolledSum_eq_foldl_of_le` is a private helper there: the public name disappears. The `USize`-offset `HasFlatRepr.get`/`set` mentioned at the end of the entry is not done: it proposes no declaration (no name, no signature, no law), and the loops that would use it (`CooTensor.Internal.scatterAddLoop`, `SparseVector.Internal.mergeLoop`) stay as they are, so there is nothing to move.

Status (index storage plan, 2026-11-21): closed — `SmallTensor.Lemmas.unrolledSum_eq_foldl` in `SmallTensor/Internal/Sum.lean`.

### The products with a dense matrix: the row-block forms of the two kernels above

`CsrMatrix *ᵥ B` and `CscMatrix *ᵥ B`, with `B : Tensor R (J × L)` stored row-major (`B[j, l]` at `j * nL + l`),
are the two products above with a block of `nL` entries per index instead of one: the inner loop over `l` is an
axpy of a row of `B` (or of the output) with the stored value as the scale. NumLean's axpy
(`TensorRingOps.tensorAxpy`, through `Layout`s) would be one call per stored entry, with the layout and the dispatch paid
each time, so the block form is a loop of its own on `USize`: the local `addScaledBlock` of
`NumLean/Sparse/Internal/SparseMatrixProduct/MatrixKernels.lean`, `out[dst + l] := out[dst + l] + a * src[src + l]`,
the order of the references (the accumulator on the left). `SparseVector.Internal.axpyBlock` is the same loop
with the sum the other way round (`a * src + out`), which `SparseVector.axpy` depends on, so it is not reused here:
the two differ for a `+` that is not commutative, and at `Float64` in the payload of a NaN that is added to a NaN.
The two kernels are written locally in the same file: the row kernel `rowAxpyLoop` (the stored
positions of a segment), `rowMatrixLoop` (the segments) and `rowMatrixKernel`; the scatter kernel
`scatterAxpyLoop`, `scatterMatrixLoop` and `scatterMatrixKernel`; their dispatch is
`CompressedLayout.Internal.rowMatrix` and `scatterMatrix` (`MatrixDispatch.lean`: nested `withStorage`, the
`…Inner` and `…Array` levels and the cold `rowMatrixFormula`, `scatterMatrixFormula`); `MatrixProductFit` is
their size test, with the products `nOuter * nL` and `nInner * nL` among the sizes. NumLean should have, in the same
files as the vector forms (`Tensor/Ragged.lean`, with the offsets over `IndexArray`), the block forms with a
width `w` (here `nL`):

```lean
/-- The segmented dot product with gathered rows: row `s` of the result, column `l`, adds
`xs.values[k] * B[idx[k] * w + l]` over the value positions `k` of the segment `s`, in order, from `0`, in one
pass; the rows of `B` are read unchecked by `h`. -/
def Ragged.segmentGatherRowsDot [Zero R] [Add R] [Mul R] (xs : Ragged R nValues segmentCount)
    (idx : IndexArray nValues) (w : Nat) (B : Tensor R (Fin (n * w))) (h : idx.Bounded n) :
    Tensor R (Fin (segmentCount * w))
theorem Ragged.getElem_segmentGatherRowsDot … (s : Fin segmentCount) (l : Fin w) :
    (xs.segmentGatherRowsDot idx w B h)[s * w + l] =
      xs.segmentFoldIdx 0 fun acc k v => acc + v * B[idx[k] * w + l]

/-- `dst` with, for the segments `s` in order and their value positions `k` in order,
`dst[idx[k] * w + l] := dst[idx[k] * w + l] + xs.values[k] * scale[s * w + l]` for every `l < w` (the
accumulator on the left, positions may repeat across segments), in place when `dst` is exclusive. -/
def Ragged.scatterAddScaledRows [Add R] [Mul R] (xs : Ragged R nValues segmentCount) (idx : IndexArray nValues)
    (w : Nat) (scale : Tensor R (Fin (segmentCount * w))) (dst : Tensor R (Fin (n * w)))
    (h : idx.Bounded n) : Tensor R (Fin (n * w))
```

with the law of `Ragged.getElem_scatterAddScaled` at the entry `n * w + l`. Both keep the order
`out + a * src` (the accumulator on the left, the stored value on the left of the product), the order of the
entry laws of the products. These two are the vector forms at
`w = 1`, so at the merge `Ragged.segmentGatherDot` and `Ragged.scatterAddScaled` are their special cases.
`CsrMatrix.Internal.matMul` and `CscMatrix.Internal.matMul` apply them to the layout as above, and
`addScaledBlock`, `rowAxpyLoop`, `scatterAxpyLoop`, `rowMatrixLoop`, `scatterMatrixLoop`,
`rowMatrixKernel`, `scatterMatrixKernel`, `rowMatrix`, `scatterMatrix`, the `…Inner`, `…Array` and `…Formula`
definitions of `MatrixDispatch.lean` and `MatrixProductFit` go away.

Status (Phase 2): not done — deferred: needs a `Ragged` over `IndexArray`, part of the index-storage unification (decisions 5 and 8); the kernels stay in `NumLean/Sparse/Internal/SparseMatrixProduct/` (`MatrixKernels.lean`: `addScaledBlock`, `rowAxpyLoop`, `scatterAxpyLoop`, `rowMatrixKernel`, `scatterMatrixKernel`; `MatrixDispatch.lean`). They use `ArrayType.get_blockLoop` and `ArrayType.mem_block_iff` from `Interface/ArrayTypeScatterLemmas.lean`. `Ragged.segmentGatherRowsDot` and `Ragged.scatterAddScaledRows` are not added.

Status (index storage plan, 2026-11-21): closed — `Tensor.Ragged.segmentGatherRowsDot` and `Tensor.Ragged.scatterAddScaledRows` (`Tensor/Indirect.lean`), with the kernels `Tensor.Ragged.Internal.segmentGatherRowsKernel` and `Tensor.Ragged.Internal.scatterAddScaledRowsKernel` (`Tensor/Internal/Ragged/RowsKernels.lean`, `RowsKernelsSpec.lean`, `RowsDispatch.lean`) and the laws `Tensor.Lemmas.Ragged.getElem_segmentGatherRowsDot` and `Tensor.Lemmas.Ragged.getElem_scatterAddScaledRows` (`Tensor/IndirectLemmas.lean`). `SparseMatrix.matMul` (`Sparse/LinAlg.lean`) is one call of them, by orientation. `Sparse/Internal/SparseMatrixProduct/` is deleted.

### Rank-2 component law of a tensor of small matrices

Status (Phase 2): done — `SmallTensor.size_flat_blocks`, `SmallTensor.blockIndex_lt` and `SmallTensor.getElem_getElem_eq_getElem_flat` in `NumLean/SmallTensor/Convert.lean`; `Internal/BlockMatrixProduct/Layout.lean` is deleted.

`SmallTensor.getElem_getElem_eq_getElem_flat` (`Internal/BlockMatrixProduct/Layout.lean`): for
`t : Tensor (SmallTensor R h(m, n)) I`, `t[i][a, b] = t.flat[toFin i * (m * n) + a * n + b]`, with `Nat`
indices. It is the rank-2 form of `SmallTensor.get_getElem_eq_array_get` and would extend
`SmallTensor/Convert.lean` next to it, with `SmallTensor.blockIndex_lt` and `SmallTensor.size_flat_blocks`.

Status (index storage plan, 2026-11-21): closed — `SmallTensor.Lemmas.size_flat_blocks`, `SmallTensor.Lemmas.blockIndex_lt` and `SmallTensor.Lemmas.getElem_getElem_eq_getElem_flat` in `SmallTensor/ConvertLemmas.lean`.

### Sums and zero products of small tensors

Status (Phase 2): done — `SmallTensor.getElem_sum` (for vectors, statement unchanged) in `NumLean/SmallTensor/Equiv.lean`; `SmallTensor.matVecMul_zero_left` and `SmallTensor.transpose_matVecMul_zero_left` in `NumLean/SmallTensor/LinAlgLemmas.lean`, not `Equiv.lean`, because their proofs use `SmallTensor.matrixEquiv_mulVec` of `LinAlgLemmas.lean`, which imports `Equiv.lean`.

The specification of the block products (`Internal/BlockMatrixProduct/Spec.lean`) needs three laws of small
tensors over a commutative ring that NumLean has only for `Tensor` (`Tensor.matVecMul_zero_left`):
`Internal.getElem_sum_stensor` (the component of a finite sum of small vectors is the sum of the components,
from `map_sum SmallTensor.vecEquiv`), `Internal.matVecMul_zero_left` (`(0 : SmallTensor R h(m, n)).matVecMul y = 0`)
and `Internal.transpose_matVecMul_zero_left`, both from `SmallTensor.matrixEquiv_mulVec`. They would go to
`SmallTensor/Equiv.lean`, the first for every shape, next to `getElem_matVecMul_eq_sum` (`SmallTensor/LinAlgLemmas.lean`).

Status (index storage plan, 2026-11-21): closed — `SmallTensor.Lemmas.getElem_sum`, `SmallTensor.Lemmas.matVecMul_zero_left` and `SmallTensor.Lemmas.transpose_matVecMul_zero_left` in `SmallTensor/LinAlgLemmas.lean`.

### `Tensor.matrixEquiv_transpose`

Status (Phase 2): done — `Tensor.matrixEquiv_transpose` in `NumLean/Tensor/Algebra/ProductsLemmas.lean`; `Internal/SparseMatrixMathlib/TensorEquiv.lean` is deleted.

NumLean has `SmallTensor.matrixEquiv_transpose` but no `Tensor.matrixEquiv_transpose`:
`Tensor.matrixEquiv A.transpose = (Tensor.matrixEquiv A).transpose` for `A : Tensor R (I × J)`.
`Internal/SparseMatrixMathlib/TensorEquiv.lean` proves it by `ext` and `Tensor.getElem_transpose`, for
the bridge `CsrMatrix.matrixEquiv_transpose`. It would extend `Tensor/Algebra/Equiv.lean` or
`Tensor/Algebra/ProductsLemmas.lean` at the merge, next to `Tensor.matrixEquiv_mul`.

Status (index storage plan, 2026-11-21): closed — `Tensor.Lemmas.matrixEquiv_transpose` in `Tensor/LinAlgLemmas.lean`.
