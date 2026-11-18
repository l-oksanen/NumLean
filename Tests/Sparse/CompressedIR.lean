module

public import NumLean.Sparse
public import NumLean.Meta.CodegenCheck
public import NumLean
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.Sparse.DispatchCheck

/-!
# IR checks of the kernels of the compressed layout

The expansion kernel of `CompressedPattern.positions` and the counting kernel of
`Tensor.countOffsets`.

## The expansion kernel of `CompressedPattern.positions`

`CompressedPattern.Internal.positions` chooses the output entry type from `bound` outside the loops,
then dispatches with two nested `withStorage` on the storages of the pointers and the indices, each
function only applying a named `@[specialize]` definition (`positionsInner`, then `positionsArray`): the
family has no closure and no instance object, and the loops of the 32-bit and 64-bit stores read the packed
words directly and do not box; below `USize.size` the entry `o * so + indices[k] * si` is computed on
`USize`. The probe is a safe `@[noinline]` caller with the literal bound `2 ^ 20`, so the test of the bound
folds to the 32-bit output and one nested dispatch is left, with the sizes `nOuter`, `nInner` variable so
that its two size tests run. Its cold calls are the formula `positionsFormula` (`@[noinline]`, whose
segment search `Fin.find` takes its predicate as a closure), which is not part of the family.

`checkNestedDispatch` (`Tests/Sparse/DispatchCheck.lean`) asserts the shape: one size test of the
pointers (`Nat.add` for their size `nOuter + 1`, then `Nat.decLt` against the closed constant `USize.size`),
the formula once in the cold branch, three branches each one call of a specialised inner dispatch; each of
those has its own size test (of the indices), the formula once in its cold branch, and three branches each
one call of a specialised kernel: nine kernel copies, none shared. In each copy the loops read the packed
words of the width of their storage, have no `box`/`unbox`, and pass the hot-path preset; the set-up of the
kernel before the loops (the validity test of the pointers, the size of the output, its one allocation,
the test of the result and the fall back to the formula) is cold and not held to it.

The exemption `Nat.shiftRight` and `Nat.mul` (`allow` below) is kept, and the loops no longer use it. It was the
cost of `Buffer.push`, which at each entry reads the byte size of the buffer (`ByteArray.size`) and turns it into
the number of entries (a shift) and the offset of the new entry (a multiply), both on a small tagged `Nat`. The
loops that hold their count (`CompressedPattern.Internal.positionsSegment` and `positionsLoop`,
`Tensor.Internal.prefixLoop`, `IndexArray.Internal.gatherLoop`) now push with `Buffer.pushAt` (through
`IndexInteger.pushAt`), a `USize` offset and no `Nat` arithmetic, so `Nat.shiftRight` and `Nat.mul` match
nothing in them (`ai/notes/sparse_merge_gaps.md`, "`Buffer.push` without `Nat` arithmetic", and section 2.11 of
the Phase 2 record in `ai/notes/sparse_merge_plan.md`). The assertions are unchanged, so an instruction outside
the exemption still fails them; the one `Nat.shiftRight` that remains is the cold size read before the loops
(`coldSize`). -/

namespace NumLean.CompressedIRTests

open NumLean NumLean.CodegenCheck NumLean.DispatchCheck

@[noinline] def positionsProbe {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner) (so si : Nat)
    (h : ∀ k : Fin p.nnz, (p.outer k).1 * so + p.indices[k] * si < 2 ^ 20) : IndexArray p.nnz :=
  CompressedPattern.Internal.positions p so si (2 ^ 20) h

run_meta do
  assertIRLacks ``positionsProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``positionsProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.CompressedPattern.Internal.positionsLoop", "NumLean.CompressedPattern.Internal.positionsSegment",
    "USize.mul", "USize.toUInt32", "UInt64.toUSize"] (family := true)
  checkNestedDispatch ``positionsProbe ``CompressedPattern.Internal.positionsFormula
    (allow := ["Nat.shiftRight", "Nat.mul"])

/-! ### The check is not vacuous

A nested dispatch over two arrays, with the folds of `IndexArray` as kernels: the good one has one call in
the function of each level and is accepted (`pairGood`); a function of two instructions at the inner level
(`pairInnerTwo`) or at the outer level (`pairOuterTwo`) becomes a join point shared by the branches, with
the instance as a run-time object, and must be rejected. -/

open IndexArray.Internal IndexInteger

/-- The meaning of the toys: the sum of the entries of both arrays. -/
@[noinline] def pairFormula {n m : Nat} (x : IndexArray n) (y : IndexArray m) : Nat :=
  foldlFormula x (· + ·) 0 + foldlFormula y (· + ·) 0

@[specialize] def pairKernel {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sx : Store ι) (sy : Store κ) :
    Nat :=
  foldlKernel sx (· + ·) 0 + foldlKernel sy (· + ·) 0

theorem pairKernel_eq {n m : Nat} {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (x : IndexArray n)
    (y : IndexArray m) (sx : Store ι) (hx : size sx = n) (hn : n < USize.size)
    (hlx : Quot.mk _ (wrap sx hx) = x) (sy : Store κ) (hy : size sy = m) (hm : m < USize.size)
    (hly : Quot.mk _ (wrap sy hy) = y) : pairKernel sx sy = pairFormula x y := by
  unfold pairKernel pairFormula
  rw [foldlKernel_eq x sx hx hn hlx, foldlKernel_eq y sy hy hm hly]

@[specialize] def pairInnerOne {n m : Nat} {ι : Type} [IndexInteger ι] (x : IndexArray n)
    (y : IndexArray m) (sx : Store ι) (hx : size sx = n) (hn : n < USize.size)
    (hlx : Quot.mk _ (wrap sx hx) = x) : Nat :=
  withStorage y (fun _ => pairFormula x y) (fun sy _ _ _ => pairKernel sx sy)
    (fun sy hy hm hly => pairKernel_eq x y sx hx hn hlx sy hy hm hly)

theorem pairInnerOne_eq {n m : Nat} {ι : Type} [IndexInteger ι] (x : IndexArray n) (y : IndexArray m)
    (sx : Store ι) (hx : size sx = n) (hn : n < USize.size) (hlx : Quot.mk _ (wrap sx hx) = x) :
    pairInnerOne x y sx hx hn hlx = pairFormula x y :=
  withStorage_eq _ _ _ _

@[specialize] def pairInnerTwo {n m : Nat} {ι : Type} [IndexInteger ι] (x : IndexArray n)
    (y : IndexArray m) (sx : Store ι) (hx : size sx = n) (hn : n < USize.size)
    (hlx : Quot.mk _ (wrap sx hx) = x) : Nat :=
  withStorage y (fun _ => pairFormula x y)
    (fun sy _ _ _ => foldlKernel sx (· + ·) 0 + foldlKernel sy (· + ·) 0)
    (fun sy hy hm hly => pairKernel_eq x y sx hx hn hlx sy hy hm hly)

theorem pairInnerTwo_eq {n m : Nat} {ι : Type} [IndexInteger ι] (x : IndexArray n) (y : IndexArray m)
    (sx : Store ι) (hx : size sx = n) (hn : n < USize.size) (hlx : Quot.mk _ (wrap sx hx) = x) :
    pairInnerTwo x y sx hx hn hlx = pairFormula x y :=
  withStorage_eq _ _ _ _

@[noinline] def pairGood {n m : Nat} (x : @& IndexArray n) (y : @& IndexArray m) : Nat :=
  withStorage x (fun _ => pairFormula x y) (fun sx hx hn hlx => pairInnerOne x y sx hx hn hlx)
    (fun sx hx hn hlx => pairInnerOne_eq x y sx hx hn hlx)

/-- The inner function is two folds and a sum. -/
@[noinline] def pairInnerTwoCaller {n m : Nat} (x : @& IndexArray n) (y : @& IndexArray m) : Nat :=
  withStorage x (fun _ => pairFormula x y) (fun sx hx hn hlx => pairInnerTwo x y sx hx hn hlx)
    (fun sx hx hn hlx => pairInnerTwo_eq x y sx hx hn hlx)

/-- The outer function is the inner dispatch and a sum. -/
@[noinline] def pairOuterTwo {n m : Nat} (x : @& IndexArray n) (y : @& IndexArray m) : Nat :=
  withStorage x (fun _ => pairFormula x y + 1)
    (fun sx hx hn hlx => pairInnerOne x y sx hx hn hlx + 1)
    (fun sx hx hn hlx => by rw [pairInnerOne_eq x y sx hx hn hlx])

run_meta do
  -- the shape of the good toy is accepted
  let _ ← checkNestedShape ``pairGood ``pairFormula
  for decl in [``pairInnerTwoCaller, ``pairOuterTwo] do
    let rejected ← try
        let _ ← checkNestedShape decl ``pairFormula
        pure false
      catch _ => pure true
    unless rejected do
      throwError "checkNestedShape accepted {decl}, whose function is more than one call"

/-! ## The counting kernel of `Tensor.countOffsets`

`Tensor.Internal.countOffsets` chooses the output entry type from `n + 1` outside the loops and
dispatches once on the storage of the keys, the function only applying `countOffsetsArray` (the kernel
`countOffsetsKernel` with its fall back to the formula): the counting loop reads the packed keys and
updates the `UInt64` counters in place, the prefix loop pushes the running total, with no closure, no
instance object and no boxing. The probe is a safe `@[noinline]` caller with a literal `n`. -/

@[noinline] def countOffsetsProbe (keys : IndexArray 40) (nSeg : Nat) (h : keys.Bounded nSeg) :
    IndexArray (nSeg + 1) :=
  Tensor.Internal.countOffsets nSeg keys h

run_meta do
  assertIRLacks ``countOffsetsProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``countOffsetsProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Tensor.Internal.countLoop", "NumLean.Tensor.Internal.prefixLoop",
    "USize.add", "UInt64.toUSize"] (family := true)
  -- the prefix loop pushes with `Buffer.pushAt` (`ai/notes/sparse_merge_gaps.md`, "`Buffer.push` without `Nat`
  -- arithmetic"), so the `Nat.mul` of the `allow` below matches nothing in it
  checkDispatch ``countOffsetsProbe ``Tensor.Internal.countOffsetsFormula
    (coldSize ++ ["Nat.mul"])

/-! ## The gather of an index array through a permutation

`IndexArray.Internal.gather` dispatches once on the storage of the array, the function only
applying `gatherArray` (the kernel `gatherKernel` with its fall back to the formula): the loop reads the
packed words of the array at the positions of the permutation and pushes them into a store of the same width, with
no closure, no instance object and no boxing. The loop pushes with `Buffer.pushAt`
(`ai/notes/sparse_merge_gaps.md`, "`Buffer.push` without `Nat` arithmetic"), so the exemption of `Nat.shiftRight`
(the cold size read) and `Nat.mul` is kept but matches nothing in it. The probe is a safe `@[noinline]` caller with a literal size. -/

@[noinline] def gatherProbe (x : IndexArray 40) (perm : Tensor.LookupMap 40 40) : IndexArray 40 :=
  IndexArray.Internal.gather x perm

run_meta do
  assertIRLacks ``gatherProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``gatherProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.IndexArray.Internal.gatherLoop"] (family := true)
  checkDispatch ``gatherProbe ``IndexArray.Internal.gatherFormula
    (coldSize ++ ["Nat.mul"])

end NumLean.CompressedIRTests

/-! ## The CSR ↔ CSC conversion

`CompressedLayout.Internal.compressByInner` at `Float64` is the size rule and one `withStorage` on the inner
indices, whose function is one call of `compressByInnerArray` (the kernel `compressByInnerKernel` with its fall
back to the formula). Each kernel copy runs the stable sort of the inner indices (`radixSortAt?` at the width
of the storage), the gather of the outer indices through the permutation (`IndexArray.gather`, its own dispatch on
the storage of `positions 1 0 a`) and the gather of the values through the permutation table
(`Tensor.Internal.gatherAtKernel`), with no closure and no instance object; the 32-bit and 64-bit stores are read
as packed words. `positions` and `countOffsets` are called, compiled (the tier-1 definitions, whose body is the
dispatch of `Internal`), with their own probes above. `checkDispatch` asserts the shape (one size test, the
formula once in the cold branch, one specialised kernel per storage). The formula is `nospecialize`: the
closed constants of the family hold the instance objects that its cold call is passed, built once. The
exemptions are `Nat.mul` (kept from before the gather of the outer indices pushed with `Buffer.pushAt`;
`ai/notes/sparse_merge_gaps.md`, "`Buffer.push` without `Nat` arithmetic") and
`Nat.land`: the digit pass of the sort on `Nat`s (`natDigits`), which the sort takes only where the bound
`b` exceeds `USize.size` and which is compiled in every copy because the test of the bound runs at run
time. -/

namespace NumLean.CompressedIRTests

open NumLean NumLean.CodegenCheck NumLean.DispatchCheck

@[noinline] def compressByInnerProbe (L : CompressedLayout Float64 7 9) : CompressedLayout Float64 9 7 :=
  CompressedLayout.Internal.compressByInner L

run_meta do
  -- the family without its closed constants: those hold the instance objects that the cold call of
  -- `compressByInnerFormula` (`nospecialize`) is passed, which are partial applications built once
  let ds ← irDeclsOfFamily ``compressByInnerProbe (boxed := false) (closed := false)
  for d in ds do
    let text := toString (Lean.format d)
    for needle in ["app ", "pap ", "IndexInteger.mk"] do
      if containsStr text needle then
        Lean.throwError "{d.name} mentions `{needle}`:\n{text}"
  assertIRHas ``compressByInnerProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Tensor.Internal.radixSortAt?", "NumLean.IndexArray.Internal.gather",
    "NumLean.Tensor.Internal.gatherAtKernel", "NumLean.CompressedPattern.Internal.positions",
    "NumLean.Tensor.countOffsets"] (family := true)
  checkDispatch ``compressByInnerProbe ``CompressedLayout.Internal.compressByInnerFormula
    (coldSize ++ ["Nat.mul", "Nat.land"]) (coldInstances := true)

end NumLean.CompressedIRTests
