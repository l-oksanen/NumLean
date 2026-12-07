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
# IR checks of the diagonal

`CompressedLayout.Internal.diagonal` at `Float64` is the two-input form of the template: two nested
`withStorage` on the storages of the pointers and the indices, each function only applying a named
`@[specialize]` definition (`diagonalInner`, then `diagonalArray`). `checkNestedDispatch` asserts the shape
(one size test per array, the formula `diagonalFormula` once in each cold branch, nine kernel copies, no
closure and no instance object) and that the loops of each kernel copy read the 32-bit and 64-bit stores as
packed words, with no `box`/`unbox`, and pass the hot-path preset. The size `n + 1` of the pointers is
computed by `Nat.add`, which is the default `sizeCalls` (`n` is a variable, so that both size tests run).

The loops of a kernel are the loop over the blocks of `ArrayType.ofFnBlocks`, which reads the pointers
(`sp[o]`, `sp[o + 1]`) in the inlined search of the segment, the bisection of that search (`lowerBoundLoop`,
which reads the indices and compares `USize`s) and the loop over the components of a block (a read of the
values and a write in place). `checkPerRowCode` asserts that each passes the hot-path preset with nothing
exempted, with no `Nat` operation, no boxing and no closure, and that the pointers and the indices are read
as packed words (`ureadUInt32`, `ureadUInt64`); the sizes `nnz`, `nX` and `nnz * nX` are converted to `USize`
once, before the loops.

The second probe calls the tier-1 `SparseMatrix.diagonal`, whose body is the formula `Tensor.ofFn fun i => A[i, i]` and
which compiled code replaces by the `@[inline]` `SparseMatrix.diagonalImpl` (`@[csimp]`), so that it is specialised at
`Float64` into the caller: its family is that of the first probe, which is what an importer of the generic
operation gets. The third probe is the same for `SparseMatrix.diagonal` by columns.
-/

namespace NumLean.Tests.SparseDiagonalIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def diagonalProbe {n : Nat} (L : CompressedLayout Float64 n n) : Tensor Float64 (Fin n) :=
  CompressedLayout.Internal.diagonal L

/-- The specialised declarations that the nine kernels of the dispatch `probe` reach (the kernel copies, their
loops and the calls between them): the compiler shares a copy between the families of two probes, so the
loops are found from the kernels, not from the family. -/
meta def kernelDecls (probe : Lean.Name) : Lean.CoreM (Array Lean.Name) := do
  let mut ds : Array Lean.Name := #[]
  for inner in ← storageCallees probe do
    for kernel in ← storageCallees inner do
      for d in ← reachableSpecs kernel do
        unless ds.contains d do ds := ds.push d
  return ds

/-- The loops of the per-row code of the dispatch `probe`: the loop over the blocks (`Buffer.ofFnBlocks.loop`:
the search of the segment inlined, with its pointer reads, and the base of the block), the bisection of the
search (`lowerBoundLoop`, one copy per storage of the indices) and the loop over the components of a block
(`Buffer.ofFnBlocks.inner`: the gathered read of the values and the write in place). They pass the hot-path
preset with nothing exempted and have no `Nat` operation, no boxing and no closure. The pointers and the
indices are read as packed words: a copy of the loop over the blocks per packed width of the pointers, a
copy of the bisection per packed width of the indices. -/
meta def checkPerRowCode (probe : Lean.Name) : Lean.CoreM Unit := do
  let ds ← kernelDecls probe
  let named (prefixStr : String) : Array Lean.Name :=
    ds.filter fun d => (d.toString.splitOn "._at_.").head! == prefixStr
  let blocks := named "NumLean.Buffer.ofFnBlocks.loop"
  let bisect := named "NumLean.IndexArray.Internal.lowerBoundLoop"
  let components := named "NumLean.Buffer.ofFnBlocks.inner"
  for (what, loops) in [("the loop over the blocks", blocks), ("the bisection", bisect)] do
    let mut u32 := 0
    let mut u64 := 0
    for d in loops do
      let t ← irOf d
      if containsStr t "ureadUInt32" then u32 := u32 + 1
      if containsStr t "ureadUInt64" then u64 := u64 + 1
    unless u32 ≥ 1 && u64 ≥ 1 do
      throwError "{probe}: expected {what} per packed width, found {loops}"
  unless components.size ≥ 1 do
    throwError "{probe}: expected the loop over the components of a block, found none"
  for d in components do
    let t ← irOf d
    for needle in ["NumLean.Bytes.ureadFloat", "NumLean.Bytes.uwriteFloat"] do
      unless containsStr t needle do
        throwError "{d}: the loop over the components of a block lacks `{needle}`"
  for d in blocks ++ bisect ++ components do
    assertHotPath d (family := false)
    assertIRLacks d ["box ", "unbox ", "Nat.", "app ", "pap "]

run_meta do
  assertIRLacks ``diagonalProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``diagonalProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Bytes.ureadFloat", "NumLean.Bytes.uwriteFloat"] (family := true)
  checkNestedDispatch ``diagonalProbe ``CompressedLayout.Internal.diagonalFormula
  checkPerRowCode ``diagonalProbe

/-- The tier-1 operation: the generic definition is specialised at `Float64` in the caller. -/
@[noinline] def csrDiagonalProbe {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) :
    Tensor Float64 (Fin n) :=
  A.diagonal

run_meta do
  assertIRLacks ``csrDiagonalProbe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  checkNestedDispatch ``csrDiagonalProbe ``CompressedLayout.Internal.diagonalFormula
  checkPerRowCode ``csrDiagonalProbe

/-- The tier-1 operation on a CSC matrix, through the same csimp route. -/
@[noinline] def cscDiagonalProbe {n : Nat} (A : CscMatrix Float64 (Fin n) (Fin n)) :
    Tensor Float64 (Fin n) :=
  A.diagonal

run_meta do
  assertIRLacks ``cscDiagonalProbe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  checkNestedDispatch ``cscDiagonalProbe ``CompressedLayout.Internal.diagonalFormula
  checkPerRowCode ``cscDiagonalProbe

end NumLean.Tests.SparseDiagonalIR
