/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean.Meta.CodegenCheck
public import NumLean
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of the kernels of the compressed layout

The expansion kernel of `Tensor.Offsets.positions` (which `CompressedPattern.Internal.linearCompiled` runs on the
pointers and the indices) and the counting kernel of `Tensor.countOffsets`.

## The expansion kernel of `Tensor.Offsets.positions`

`Tensor.Offsets.Internal.positions` chooses the output entry type from `bound` outside the loops,
then dispatches with two nested `withStorage` on the storages of the table of the offsets and the values, each
function only applying a named `@[specialize]` definition (`positionsInner`, then `positionsArray`): the
family has no closure and no instance object, and the loops of the 32-bit and 64-bit stores read the packed
words directly and do not box; below `USize.size` the entry `o * so + indices[k] * si` is computed on
`USize`. The probe is a safe `@[noinline]` caller with the literal bound `2 ^ 20`, so the test of the bound
folds to the 32-bit output and one nested dispatch is left, with the sizes `nSegments`, `nValues` variable so
that its two size tests run. Its cold calls are the formula `positionsFormula` (`@[noinline]`, whose
segment search `Fin.find` takes its predicate as a closure), which is not part of the family.

`checkNestedDispatch` (`Tests/IR/DispatchCheck.lean`) asserts the shape: one size test of the
offsets (`Nat.add` for their size `nSegments + 1`, then `Nat.decLt` against the closed constant `USize.size`),
the formula once in the cold branch, three branches each one call of a specialised inner dispatch; each of
those has its own size test (of the values), the formula once in its cold branch, and three branches each
one call of a specialised kernel: nine kernel copies, none shared. In each copy the loops read the packed
words of the width of their storage, have no `box`/`unbox`, and pass the hot-path preset; the set-up of the
kernel before the loops (the validity test of the offsets, the size of the output, its one allocation,
the test of the result and the fall back to the formula) is cold and not held to it.

The loops that hold their count (`Tensor.Offsets.Internal.positionsSegment` and `positionsLoop`,
`Tensor.Internal.prefixLoop`) push with `Buffer.pushAt` (through
`IndexInteger.pushAt`), a `USize` offset and no `Nat` arithmetic, so `Nat.shiftRight` and `Nat.mul` match
nothing in them. The exemption `Nat.shiftRight` and `Nat.mul` (`allow` below) is for `Buffer.push`, which at each
entry reads the byte size of the buffer (`ByteArray.size`) and turns it into the number of entries (a shift) and the
offset of the new entry (a multiply), both on a small tagged `Nat`. An instruction outside the exemption fails the
assertions; the one `Nat.shiftRight` that remains is the cold size read before the loops (`coldSize`). -/

namespace NumLean.Tests.CompressedIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def positionsProbe {nSegments nValues : Nat} (o : Tensor.Offsets nSegments nValues)
    (values : IndexArray nValues) (so si : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < 2 ^ 20) : IndexArray nValues :=
  Tensor.Offsets.Internal.positions o values so si (2 ^ 20) h

run_meta do
  assertIRLacks ``positionsProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``positionsProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Tensor.Offsets.Internal.positionsLoop", "NumLean.Tensor.Offsets.Internal.positionsSegment",
    "USize.mul", "USize.toUInt32", "UInt64.toUSize"] (family := true)
  checkNestedDispatch ``positionsProbe ``Tensor.Offsets.Internal.positionsFormula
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
  -- the prefix loop pushes with `Buffer.pushAt`, so the `Nat.mul` of the `allow` below matches nothing in it
  checkDispatch ``countOffsetsProbe ``Tensor.Internal.countOffsetsFormula
    (coldSize ++ ["Nat.mul"])

end NumLean.Tests.CompressedIR

/-! ## The CSR ↔ CSC conversion

`CompressedLayout.Internal.compressByInner` at `Float64` is the size rule and one `withStorage` on the inner
indices, whose function is one call of `compressByInnerArray` (the kernel `compressByInnerKernel` with its fall
back to the formula). Each kernel copy runs the stable sort of the inner indices (`radixSortAt?` at the width
of the storage), the composition of the outer indices with the permutation (a call of `LookupMap.comp`: it has no instance
argument, so it is compiled once, with its own two-input dispatch of the composition kernel
`Tensor.LookupMap.Internal.comp`, and is not part of the family) and the gather of the values through the permutation (`Tensor.Internal.gatherTensor`, the gather
dispatch `gatherBlocks` and its kernel `Tensor.Internal.gatherKernel`), with no closure and no instance object; the
32-bit and 64-bit stores are read as packed words. The composition of two index tables and the gather have their own
probes (`Tests/IR/LookupMapIR.lean`, `Tests/IR/GatherIR.lean`). `positions` and `countOffsets` are called, compiled (the tier-1 definitions, whose body is the
dispatch of `Internal`), with their own probes above. `checkDispatch` asserts the shape (one size test, the
formula once in the cold branch, one specialised kernel per storage). The formula is `nospecialize`: the
closed constants of the family hold the instance objects that its cold call is passed, built once. The
exemptions are `Nat.mul` (kept from before the gather of the outer indices pushed with `Buffer.pushAt`) and
`Nat.land`: the digit pass of the sort on `Nat`s (`natDigits`), which the sort takes only where the bound
`b` exceeds `USize.size` and which is compiled in every copy because the test of the bound runs at run
time. The gather of the digits in each pass of the sort (`Tensor.gather`, inlined into `radixLoop`) has its cold
branch `Tensor.Internal.gatherFormula` specialised in the family too, as the formula of this dispatch is: it is the
fallback where a size does not fit a `USize`, with `Nat` arithmetic, and is not walked as a loop of the kernel
(`coldFormulas`); the three gather kernels of the passes are walked and pass the preset. -/

namespace NumLean.Tests.CompressedIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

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
    "NumLean.Tensor.Internal.radixSortAt?", "NumLean.Tensor.LookupMap.comp",
    "NumLean.Tensor.Internal.gatherKernel", "NumLean.CompressedPattern.Internal.linearCompiled",
    "NumLean.Tensor.countOffsets"] (family := true)
  checkDispatch ``compressByInnerProbe ``CompressedLayout.Internal.compressByInnerFormula
    (coldSize ++ ["Nat.mul", "Nat.land"]) (coldInstances := true)
    (coldFormulas := [``Tensor.Internal.gatherFormula])

end NumLean.Tests.CompressedIR
