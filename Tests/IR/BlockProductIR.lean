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
# IR checks of the row kernel of the block product

`Tensor.Ragged.Internal.segmentGatherBlockMatVec` at `Float64`, blocks `h(3, 3)` and literal sizes: the dispatch is two nested `withStorage` on
the storages of the pointers and the indices, each function one call of a specialised definition, and the
block step, built in the inlined `segmentGatherBlockMatVec`, reaches the loops at the literal shape.
`checkNestedDispatch` asserts the shape against the cold formula `segmentGatherBlockMatVecFormula`: one size test per
array (folded at the literal sizes), the formula once in each cold branch and as the fall back of each of the
nine kernel copies, which read the packed words with no `box`. The family has no closure (`app`, `pap`) and
no instance object (no `IndexInteger.mk`, no `SmallTensorOps` instance) outside the cold fall back: the 32-bit and
64-bit stores are read as packed words, and the step is specialised into the loops. The formula is
`@[nospecialize]` (at a concrete scalar and a symbolic shape `SmallTensor.matVecMul` does not compile),
so the cold branches pass it
the instance objects of `Float64`: closed constants, built once, and only the declarations that call the
formula mention an `SmallTensorOps` instance (`assertNoInstancesOutsideFallback`, and `checkNestedDispatch` with
`coldInstances`).

The kernel is the segment walk (`Tensor.Offsets.Internal.segmentWalk`) with the block step. Its inner
loop (`segmentWalkSegment`, one copy per storage of the indices) passes the hot-path preset with
nothing exempted, at 32 and at 64 bits: no `Nat` operation, no boxing, no allocation. Its body is
straight-line, with no dispatch on the shape: one `case` (the loop test), the 9 + 3 + 3 loads of the block,
of the block of `x` and of the output block, the 9 products and 6 additions of the unrolled
`SmallTensor.matVecMul`, the 3 additions to the accumulator and the 3 in-place stores. So does the loop over the
rows (`segmentWalk`) where the pointers are packed words.
-/

namespace NumLean.Tests.BlockProductIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def segmentGatherBlockMatVecProbe (L : CompressedLayout (SmallTensor Float64 h(3, 3)) 10 30)
    (x : Tensor (SmallTensor Float64 h(3)) (Fin 30)) : Tensor (SmallTensor Float64 h(3)) (Fin 10) :=
  Tensor.Ragged.Internal.segmentGatherBlockMatVec L.toRagged L.pattern.indices x

/-- The family of `decl` has no closure (`app`, `pap`) and no instance object (`IndexInteger.mk`, an
`SmallTensorOps` instance) outside the cold fall back to `formula`: the closed constants (built once at
initialization) are not read, and an `SmallTensorOps` instance is mentioned only by the declarations that call
`formula`, which is `@[nospecialize]` and takes the instance objects of the scalar (`SmallTensor.matVecMul` at a concrete
scalar and a symbolic shape does not compile). The kernels and their loops mention none. -/
meta def assertNoInstancesOutsideFallback (decl formula : Lean.Name) : Lean.CoreM Unit := do
  for d in ← irDeclsOfFamily decl (boxed := false) (closed := false) do
    let t := toString (Lean.format d)
    for s in ["app ", "pap ", "IndexInteger.mk"] do
      if containsStr t s then throwError "IR of {d.name} mentions `{s}`:\n{t}"
    if (containsStr t "instSmallTensorOps" || containsStr t "SmallTensor.Float64.ops") &&
        !containsStr t formula.toString then
      throwError "IR of {d.name} mentions an `SmallTensorOps` instance outside the fall back:\n{t}"

run_meta do
  assertNoInstancesOutsideFallback ``segmentGatherBlockMatVecProbe ``Tensor.Ragged.Internal.segmentGatherBlockMatVecFormula
  assertIRHas ``segmentGatherBlockMatVecProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Tensor.Offsets.Internal.segmentWalk",
    "NumLean.Tensor.Offsets.Internal.segmentWalkSegment", "NumLean.Bytes.ureadFloat",
    "NumLean.Bytes.uwriteFloat", "Float.add", "Float.mul"]
    (family := true)
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  let family ← irDeclsOfFamily ``segmentGatherBlockMatVecProbe (boxed := false) (closed := false)
  let packed (d : Lean.IR.Decl) : Bool :=
    containsStr (text d) "ureadUInt32" || containsStr (text d) "ureadUInt64"
  -- the inner loop, per packed width of the indices
  let inner := family.filter fun d =>
    containsStr d.name.toString ".spec_" &&
      containsStr d.name.toString "NumLean.Tensor.Offsets.Internal.segmentWalkSegment._at_"
  let inner32 := inner.filter fun d => containsStr (text d) "ureadUInt32"
  let inner64 := inner.filter fun d => containsStr (text d) "ureadUInt64"
  unless inner32.size ≥ 1 && inner64.size ≥ 1 do
    throwError "segmentGatherBlockMatVecProbe: expected an inner loop per packed width, found {inner.map (·.name)}"
  for d in inner32 ++ inner64 do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
    -- straight-line at `h(3, 3)`: the operation counts of one block, and no branch but the loop test
    for (needle, count) in [("case ", 1), ("NumLean.Bytes.ureadFloat", 15), ("Float.mul", 9),
        ("Float.add", 9), ("NumLean.Bytes.uwriteFloat", 3)] do
      let c ← countIn d.name needle (family := false)
      unless c == count do
        throwError "{d.name}: expected {count} of `{needle}` (one block at h(3, 3)), found {c}"
  -- the loop over the rows, where the pointers are packed words
  let outer := family.filter fun d =>
    containsStr d.name.toString ".spec_" &&
      containsStr d.name.toString "NumLean.Tensor.Offsets.Internal.segmentWalk._at_" &&
      !containsStr d.name.toString "segmentWalkSegment" && packed d
  unless outer.size ≥ 2 do
    throwError m!"segmentGatherBlockMatVecProbe: expected the loop over the rows per packed width, " ++
      m!"found {outer.map (·.name)}"
  for d in outer do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
  checkNestedDispatch ``segmentGatherBlockMatVecProbe ``Tensor.Ragged.Internal.segmentGatherBlockMatVecFormula
    (coldInstances := true)

/-! ## The scatter kernel of the transposed block product

`Tensor.Ragged.Internal.scatterAddBlockMatVec` at `Float64`, blocks `h(3, 3)` and literal sizes: the same nested dispatch, asserted by
`checkNestedDispatch` against `scatterAddBlockMatVecFormula` (with `coldInstances`, as for `segmentGatherBlockMatVec`), no closure
and no instance object outside the cold fall back, the 32-bit and 64-bit stores read as packed words. The
inner loop of the segment walk (`segmentWalkSegment`, one copy per storage of the indices) passes the hot-path preset with
nothing exempted, at 32 and at 64 bits. Its body is straight-line: one `case` (the loop test), the 9 + 3 loads
of the stored block and of the output block, the 3 components of the block of `x` read from the small tensor of
the row (`sproj`, no load), the 9 products and 6 additions of the unrolled `SmallTensor.matVecMul` of the
transposed block, the 3 additions to the accumulator and the 3 in-place stores. The loop over the rows
(`segmentWalk`) where the pointers are packed words passes the preset with one exemption: the constructor
of the small tensor `x[o]` (`SmallTensor.Float64.T3.mk`), built once per row and borrowed by the inner loop. -/

@[noinline] def scatterAddBlockMatVecProbe (L : CompressedLayout (SmallTensor Float64 h(3, 3)) 10 30)
    (x : Tensor (SmallTensor Float64 h(3)) (Fin 10)) : Tensor (SmallTensor Float64 h(3)) (Fin 30) :=
  Tensor.Ragged.Internal.scatterAddBlockMatVec L.toRagged L.pattern.indices x (Tensor.replicate 0)

run_meta do
  assertNoInstancesOutsideFallback ``scatterAddBlockMatVecProbe ``Tensor.Ragged.Internal.scatterAddBlockMatVecFormula
  assertIRHas ``scatterAddBlockMatVecProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Tensor.Offsets.Internal.segmentWalk",
    "NumLean.Tensor.Offsets.Internal.segmentWalkSegment", "NumLean.Bytes.ureadFloat",
    "NumLean.Bytes.uwriteFloat", "Float.add", "Float.mul"]
    (family := true)
  -- the loop over the rows builds the small tensor `x[o]` once per row, the one allowed constructor
  checkNestedDispatch ``scatterAddBlockMatVecProbe ``Tensor.Ragged.Internal.scatterAddBlockMatVecFormula
    (allow := ["NumLean.SmallTensor.Float64.T3.mk"]) (coldInstances := true)
  let text (d : Lean.IR.Decl) : String := toString (Lean.format d)
  let family ← irDeclsOfFamily ``scatterAddBlockMatVecProbe (boxed := false) (closed := false)
  let packed (d : Lean.IR.Decl) : Bool :=
    containsStr (text d) "ureadUInt32" || containsStr (text d) "ureadUInt64"
  -- the inner loop, per packed width of the indices
  let inner := family.filter fun d =>
    containsStr d.name.toString ".spec_" &&
      containsStr d.name.toString "NumLean.Tensor.Offsets.Internal.segmentWalkSegment._at_"
  let inner32 := inner.filter fun d => containsStr (text d) "ureadUInt32"
  let inner64 := inner.filter fun d => containsStr (text d) "ureadUInt64"
  unless inner32.size ≥ 1 && inner64.size ≥ 1 do
    throwError "scatterAddBlockMatVecProbe: expected an inner loop per packed width, found {inner.map (·.name)}"
  for d in inner32 ++ inner64 do
    assertHotPath d.name (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
    -- straight-line at `h(3, 3)`: the operation counts of one block, and no branch but the loop test
    for (needle, count) in [("case ", 1), ("NumLean.Bytes.ureadFloat", 12), ("sproj", 3),
        ("Float.mul", 9), ("Float.add", 9), ("NumLean.Bytes.uwriteFloat", 3)] do
      let c ← countIn d.name needle (family := false)
      unless c == count do
        throwError "{d.name}: expected {count} of `{needle}` (one block at h(3, 3)), found {c}"
  -- the loop over the rows, where the pointers are packed words: one small tensor `x[o]` per row
  let outer := family.filter fun d =>
    containsStr d.name.toString ".spec_" &&
      containsStr d.name.toString "NumLean.Tensor.Offsets.Internal.segmentWalk._at_" &&
      !containsStr d.name.toString "segmentWalkSegment" && packed d
  unless outer.size ≥ 2 do
    throwError m!"scatterAddBlockMatVecProbe: expected the loop over the rows per packed width, " ++
      m!"found {outer.map (·.name)}"
  for d in outer do
    assertHotPath d.name (allow := ["NumLean.SmallTensor.Float64.T3.mk"]) (family := false)
    assertIRLacks d.name ["box ", "unbox ", "Nat."]
    let c ← countIn d.name "ctor_" (family := false)
    unless c == 1 do
      throwError "{d.name}: expected one constructor (the block `x[o]`), found {c}"

/-! ## The tier-1 products

`A *ᵥ x` and `x *ᵥ A` at a literal shape, each one call of `Tensor.Ragged.segmentGatherBlockMatVec` and `scatterAddBlockMatVec`: no closure and no instance object outside the cold fall back, and the nested dispatch of the
layout kernel (the specialised loops are shared with the probes above). -/

@[noinline] def blockMatVecMulProbe (A : CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin 10) (Fin 30))
    (x : Tensor (SmallTensor Float64 h(3)) (Fin 30)) : Tensor (SmallTensor Float64 h(3)) (Fin 10) :=
  A *ᵥ x

@[noinline] def blockVecMatMulProbe (x : Tensor (SmallTensor Float64 h(3)) (Fin 10))
    (A : CsrMatrix (SmallTensor Float64 h(3, 3)) (Fin 10) (Fin 30)) : Tensor (SmallTensor Float64 h(3)) (Fin 30) :=
  x *ᵥ A

run_meta do
  assertNoInstancesOutsideFallback ``blockMatVecMulProbe ``Tensor.Ragged.Internal.segmentGatherBlockMatVecFormula
  checkNestedDispatch ``blockMatVecMulProbe ``Tensor.Ragged.Internal.segmentGatherBlockMatVecFormula
    (coldInstances := true)
  assertNoInstancesOutsideFallback ``blockVecMatMulProbe ``Tensor.Ragged.Internal.scatterAddBlockMatVecFormula
  checkNestedDispatch ``blockVecMatMulProbe ``Tensor.Ragged.Internal.scatterAddBlockMatVecFormula
    (allow := ["NumLean.SmallTensor.Float64.T3.mk"]) (coldInstances := true)

end NumLean.Tests.BlockProductIR
