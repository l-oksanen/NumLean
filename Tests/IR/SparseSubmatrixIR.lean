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
# IR checks of the submatrix

`CompressedLayout.Internal.submatrixAt UInt32` at `Float64` is the two-input form of the template: two nested
`withStorage` on the storages of the pointers and the indices, each function only applying a named
`@[specialize]` definition (`submatrixInner`, then `submatrixArray`). `checkNestedDispatch` asserts the shape
(one size test per array, the formula `submatrixFormula` once in each cold branch, nine kernel copies, no
closure and no instance object) and that the loops of each kernel copy read the 32-bit and 64-bit stores as
packed words, with no `box`/`unbox`, and pass the hot-path preset.

The loops of a kernel are named by `checkLoops`: the counting pass over the selected segments
(`selectCountLoop`, which reads the pointers, and `selectSegmentCount`, which reads the indices and the
rank table), the fill pass of the source positions, of the same shape (`selectFillLoop`,
`selectSegmentFill`), the two passes of the rank table and of the pointers (`countLoop`, `prefixLoop`), the
gather of the new inner indices through the sources (the loop of `ofUFn`) and the gather of the values (the loops
over the blocks and over the components of `ArrayType.ofFnBlocks` in the three kernels of the gather dispatch
`Tensor.Internal.gatherBlocks`, which the kernel calls through `gatherTensor`; the cold branch of that dispatch,
`Tensor.Internal.gatherFormula`, has the same loops with `Nat` arithmetic and is not walked: `coldFormulas`). Each passes the hot-path preset and
has no boxing and no closure; the pointers and the indices are read as packed words. The loops that build their
output by pushing (`selectSegmentFill`, `prefixLoop`) are allowed `Nat.shiftRight` and `Nat.mul`, the byte-size
arithmetic of `Buffer.push`; every other
loop has no `Nat` operation at all. `selectSegmentFill` still pushes with `Buffer.push`, because its count (the
positions kept so far) is not at hand, and still needs the exemption. `prefixLoop` now pushes with `Buffer.pushAt`
and has neither instruction in its IR;
the exemption stays in the assertion, which is unchanged, so the check does not tell whether it is used.

The submatrix kernel reads 64-bit tables of its own (the selection table, the rank table, the counters, the
sources) whatever the storages of its inputs, so `checkNestedDispatch` is told that `ureadUInt64` may be such a
read (`ownReads`), and the formula is `nospecialize` (`coldInstances`).

The second probe calls the tier-1 `SparseMatrix.submatrix`, whose body is the formula and which compiled code replaces
by the `@[inline]` `SparseMatrix.submatrixImpl` (`@[csimp]`), so that it is specialised at `Float64` into the caller, with
the choice of the output entry type: its loops are those of the first probe, which is what an importer of the
generic operation gets. The third probe is the same for `SparseMatrix.submatrix` by columns; it shares the specialised copies of the first, so only the
absence of a closure is asserted.
-/

namespace NumLean.Tests.SparseSubmatrixIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck IndexInteger

@[noinline] def submatrixProbe {nO nI : Nat} (L : CompressedLayout Float64 nO nI)
    (rows : SparseVector.Pattern nO) (cols : SparseVector.Pattern nI) (rowsW colsW : Buffer UInt64)
    (hrowsW : rowsW = CompressedPattern.Internal.selectionTable rows)
    (hcolsW : colsW = CompressedPattern.Internal.selectionTable cols)
    (hμ : ∀ v, v < CompressedLayout.Internal.submatrixBound L cols + 1 →
      toNat (ofNatUSize v v.toUSize : UInt32) = v) :
    CompressedLayout Float64 rows.nnz cols.nnz :=
  CompressedLayout.Internal.submatrixAt UInt32 L rows cols rowsW colsW hrowsW hcolsW hμ

/-- The specialised declarations that the nine kernels of the dispatch `probe` reach (the kernel copies, their
loops and the calls between them): the compiler shares a copy between the families of two probes, so the
loops are found from the kernels, not from the family. -/
meta def kernelDecls (probe : Lean.Name) : Lean.CoreM (Array Lean.Name) := do
  let mut ds : Array Lean.Name := #[]
  for inner in ← storageCallees probe do
    for kernel in ← storageCallees inner do
      for d in ← reachableSpecs kernel #[] (isColdCopy [``Tensor.Internal.gatherFormula]) do
        unless ds.contains d do ds := ds.push d
  return ds

/-- The `Nat` operations of `Buffer.push`: the one exemption of the loops that build their output by pushing. -/
meta def pushArithmetic : List String := ["Nat.shiftRight", "Nat.mul"]

/-- The loops of the dispatch `probe`: the loops over the selected segments of the counting and of the fill
pass (the pointers as packed words), their loops over the stored positions of a segment (the indices as packed
words), the passes of the rank table and of the pointers, and the gather of the values. They pass the hot-path
preset with nothing exempted and have no `Nat` operation, no boxing and no closure. -/
meta def checkLoops (probe : Lean.Name) : Lean.CoreM Unit := do
  let ds ← kernelDecls probe
  let named (prefixStr : String) : Array Lean.Name :=
    ds.filter fun d => (d.toString.splitOn "._at_.").head! == prefixStr
  let countSegments := named "NumLean.Tensor.Offsets.Internal.selectCountLoop"
  let countInner := named "NumLean.Tensor.Offsets.Internal.selectSegmentCount"
  let fillSegments := named "NumLean.Tensor.Offsets.Internal.selectFillLoop"
  let fillInner := named "NumLean.Tensor.Offsets.Internal.selectSegmentFill"
  let counts := named "NumLean.Tensor.Internal.countLoop"
  let prefixes := named "NumLean.Tensor.Internal.prefixLoop"
  let gathered := named "NumLean.Buffer.ofUFn.loop"
  let blocks := named "NumLean.Buffer.ofFnBlocks.loop"
  let components := named "NumLean.Buffer.ofFnBlocks.inner"
  for (what, loops) in [("the loop over the selected segments of the count", countSegments),
      ("the loop over the selected segments of the fill", fillSegments),
      ("the loop over a segment of the count", countInner),
      ("the loop over a segment of the fill", fillInner)] do
    let mut u32 := 0
    let mut u64 := 0
    for d in loops do
      let t ← irOf d
      if containsStr t "ureadUInt32" then u32 := u32 + 1
      if containsStr t "ureadUInt64" then u64 := u64 + 1
    unless u32 ≥ 1 && u64 ≥ 1 do
      throwError "{probe}: expected {what} per packed width, found {loops}"
  for (what, loops) in [("the counting pass of the rank table", counts),
      ("the prefix pass", prefixes), ("the gather of the new inner indices", gathered),
      ("the loop over the blocks of the gather", blocks),
      ("the loop over the components of the gather", components)] do
    unless loops.size ≥ 1 do
      throwError "{probe}: expected {what}, found none"
  for d in countSegments ++ countInner ++ fillSegments ++ counts ++ gathered ++ blocks ++ components do
    assertHotPath d (family := false)
    assertIRLacks d ["box ", "unbox ", "Nat.", "app ", "pap ", "IndexInteger.mk"]
  -- the loops that build their output by pushing: `Nat.shiftRight` and `Nat.mul` are the byte-size arithmetic of
  -- `Buffer.push`, and nothing else;
  -- `selectSegmentFill` still pushes with `push`, `prefixLoop` pushes with `Buffer.pushAt` and does not use them
  for d in fillInner ++ prefixes do
    assertHotPath d (allow := pushArithmetic) (family := false)
    assertIRLacks d ["box ", "unbox ", "app ", "pap ", "IndexInteger.mk"]

/-- The family of `decl` without its closed constants has no closure and no instance object. The closed
constants hold the instance objects that the cold call of `submatrixFormula` (`nospecialize`) is passed,
partial applications built once at initialization. -/
meta def assertNoClosure (decl : Lean.Name) : Lean.CoreM Unit := do
  for d in ← irDeclsOfFamily decl (boxed := false) (closed := false) do
    let text := toString (Lean.format d)
    for needle in ["app ", "pap ", "IndexInteger.mk"] do
      if containsStr text needle then
        throwError "{d.name} mentions `{needle}`:\n{text}"

run_meta do
  assertNoClosure ``submatrixProbe
  assertIRHas ``submatrixProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Bytes.ureadFloat", "NumLean.Bytes.uwriteFloat"] (family := true)
  checkNestedDispatch ``submatrixProbe ``CompressedLayout.Internal.submatrixFormula (coldInstances := true)
    (allow := pushArithmetic) (ownReads := ["ureadUInt64"])
    (coldFormulas := [``Tensor.Internal.gatherFormula])
  checkLoops ``submatrixProbe

/-- The tier-1 operation: the generic definition is specialised at `Float64` in the caller, with the choice of
the output entry type. -/
@[noinline] def csrSubmatrixProbe {n m : Nat} (A : CsrMatrix Float64 (Fin n) (Fin m))
    (rows : SparseVector.Pattern n) (cols : SparseVector.Pattern m) :
    CsrMatrix Float64 (Fin rows.nnz) (Fin cols.nnz) :=
  A.submatrix rows cols

run_meta do
  assertNoClosure ``csrSubmatrixProbe
  assertIRHas ``csrSubmatrixProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64"] (family := true)

/-- The tier-1 operation on a CSC matrix, through the same csimp route. -/
@[noinline] def cscSubmatrixProbe {n m : Nat} (A : CscMatrix Float64 (Fin n) (Fin m))
    (rows : SparseVector.Pattern n) (cols : SparseVector.Pattern m) :
    CscMatrix Float64 (Fin rows.nnz) (Fin cols.nnz) :=
  A.submatrix rows cols

run_meta do
  assertNoClosure ``cscSubmatrixProbe

end NumLean.Tests.SparseSubmatrixIR
