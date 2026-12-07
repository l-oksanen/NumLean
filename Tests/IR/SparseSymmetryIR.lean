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
# IR checks of the symmetry checks

`CompressedLayout.Internal.mirrorFold` at `Float64` is the two-input form of the template: two nested
`withStorage` on the storages of the pointers and the indices, each function only applying a named
`@[specialize]` definition (`mirrorFoldInner`, then `mirrorFoldArray`). The fold takes a function `f`; the
cold formula `mirrorFoldFormula` is `@[noinline, specialize]`, so its copy in the family has `f` inlined and
the family has no closure (no `app`, no `pap`) and no instance object: `checkNestedDispatch` asserts the shape
(one size test per array, the formula once in each cold branch, nine kernel copies) with nothing exempted.
The size `n + 1` of the pointers is computed by `Nat.add`, which is the default `sizeCalls` (`n` is a
variable, so that both size tests run).

The kernel is the segment walk of `Tensor/Internal/Offsets/Walk.lean` with the step
`mirrorFoldStep`.

Two folds are probed, the combining functions of the checks: `isSymmetric` (`acc && v == w`, accumulator
`Bool`) and `symmetryDefect` (`max acc |v - w|`, accumulator `Float64`). In the nine kernel copies of each
the function is specialised into the loops, which have no closure, no instance object and no boxing: the loop
over the segments (`segmentWalk`, one copy per storage of the pointers) and the loop over the stored
positions of a segment (`segmentWalkSegment`, with the search of the mirrored entry inlined: the pointer
reads, the bisection `lowerBoundLoop`, one copy per storage of the indices) read the 32-bit and 64-bit stores
as packed words, and pass the hot-path preset with nothing exempted: no `Nat` operation, no boxing, no
allocation. The tier-1 `isSymmetric` and `symmetryDefect` of both formats have the folds as bodies, and compiled
code replaces them by the `@[inline]` `isSymmetricImpl` and `symmetryDefectImpl` (`@[csimp]`), so that they are
specialised at `Float64` into the caller: their families are those of the layout probes.
-/

namespace NumLean.Tests.SparseSymmetryIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def isSymmetricProbe {n : Nat} (L : CompressedLayout Float64 n n) : Bool :=
  CompressedLayout.Internal.mirrorFold L true fun acc v w => acc && v == w

@[noinline] def symmetryDefectProbe {n : Nat} (L : CompressedLayout Float64 n n) : Float64 :=
  CompressedLayout.Internal.mirrorFold L 0 fun acc v w => ROps.max acc (ROps.abs (v - w))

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

/-- The loops of the dispatch `probe`: the loop over the segments (`segmentWalk`, the pointers as packed
words), the loop over the stored positions of a segment (`segmentWalkSegment`, the indices and the search of
the mirrored entry) and the bisection of the search (`lowerBoundLoop`, one copy per storage of the indices).
They pass the hot-path preset with nothing exempted and have no `Nat` operation, no boxing and no closure;
the loop over the segments and the bisection have a copy per packed width. -/
meta def checkLoops (probe : Lean.Name) : Lean.CoreM Unit := do
  let ds ← kernelDecls probe
  let named (prefixStr : String) : Array Lean.Name :=
    ds.filter fun d => (d.toString.splitOn "._at_.").head! == prefixStr
  let segments := named "NumLean.Tensor.Offsets.Internal.segmentWalk"
  let inner := named "NumLean.Tensor.Offsets.Internal.segmentWalkSegment"
  let bisect := named "NumLean.IndexArray.Internal.lowerBoundLoop"
  for (what, loops) in [("the loop over the segments", segments), ("the bisection", bisect)] do
    let mut u32 := 0
    let mut u64 := 0
    for d in loops do
      let t ← irOf d
      if containsStr t "ureadUInt32" then u32 := u32 + 1
      if containsStr t "ureadUInt64" then u64 := u64 + 1
    unless u32 ≥ 1 && u64 ≥ 1 do
      throwError "{probe}: expected {what} per packed width, found {loops}"
  unless inner.size ≥ 1 do
    throwError "{probe}: expected the loop over the stored positions of a segment, found none"
  for d in segments ++ inner ++ bisect do
    assertHotPath d (family := false)
    assertIRLacks d ["box ", "unbox ", "Nat.", "app ", "pap ", "IndexInteger.mk"]

/-- The checks of one probe: the shape of the nested dispatch against `mirrorFoldFormula` and the loops. -/
meta def checkProbe (probe : Lean.Name) : Lean.CoreM Unit := do
  checkNestedDispatch probe ``CompressedLayout.Internal.mirrorFoldFormula
  checkLoops probe

run_meta do
  checkProbe ``isSymmetricProbe
  checkProbe ``symmetryDefectProbe

/-- The tier-1 operations: the generic definitions are specialised at `Float64` in the caller. -/
@[noinline] def isSymmetricCsrProbe {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) : Bool :=
  A.isSymmetric

@[noinline] def isSymmetricCscProbe {n : Nat} (A : CscMatrix Float64 (Fin n) (Fin n)) : Bool :=
  A.isSymmetric

@[noinline] def symmetryDefectCsrProbe {n : Nat} (A : CsrMatrix Float64 (Fin n) (Fin n)) : Float64 :=
  A.symmetryDefect

@[noinline] def symmetryDefectCscProbe {n : Nat} (A : CscMatrix Float64 (Fin n) (Fin n)) : Float64 :=
  A.symmetryDefect

run_meta do
  checkProbe ``isSymmetricCsrProbe
  checkProbe ``isSymmetricCscProbe
  checkProbe ``symmetryDefectCsrProbe
  checkProbe ``symmetryDefectCscProbe

end NumLean.Tests.SparseSymmetryIR
