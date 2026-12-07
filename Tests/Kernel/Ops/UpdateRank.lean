/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# `y := a x + y` through NumLean's layouts of any rank: on host tensors, and the axioms

The definitions and the theorems are in `NumLean/Kernel/Ops/Update.lean` and `UpdateLemmas.lean`. This file tests the axioms
of the equality with NumLean's `tensorAxpy`, and `axpy` on host tensors (the interpreter) against NumLean's `tensorAxpy`
on data on which `a * x + y` is exact, bit for bit. The launch on device tensors against the semantics on the
host is tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.UpdateRank

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas NumLean NumLean.Tensor
  NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Ops.Lemmas.axpy_eq_tensorAxpy_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.axpy_eq_tensorAxpy_real

/-! ### On host tensors -/

/-- `axpy` over a shape, for the row-major and the column-major layouts of `x` and of `y`, with data on which
`a * x + y` is exact (small integers): the semantics against NumLean's `tensorAxpy`, bit for bit. -/
def testShape {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let N := shape.numel
  let row : Layout shape h(N) := Layout.rowMajor shape
  let col : Layout shape h(N) := Layout.colMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  have hcol : col.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap shape).1
  let xe : Float32^[N] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let ye : Float32^[N] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 5 + 1) % 11) - 5
  let one (xmap ymap : Layout shape h(N)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    let a : Float32 := 2
    let host : Float32^[N] := axpy a xe xmap ye ymap hy
    let nl : Float32^[N] := TensorRingOps.tensorAxpy a xe xmap ye ymap hy
    check (mism32 host.data.toArray nl.data.toArray == 0)
      s!"UpdateRank: {name}, {lname}: the semantics differs from NumLean's tensorAxpy"
  one row row hrow "row/row"
  one col row hrow "col/row"
  one row col hcol "row/col"
  one col col hcol "col/col"

def run : IO Unit := do
  testShape h(7) "h(7)"
  testShape h(3, 5) "h(3, 5)"
  testShape h(2, 3, 4) "h(2, 3, 4)"
  testShape h(2, 3, 2, 2) "h(2, 3, 2, 2)"
  testShape h(5, 3, 4) "h(5, 3, 4)"
  testShape h(2, 1, 3, 1, 4) "h(2, 1, 3, 1, 4)"
  testShape h(1, 1) "h(1, 1)"
  testShape h(3, 2, 2, 3, 2) "h(3, 2, 2, 3, 2)"

#eval run

end NumLean.Tests.KernelLang.UpdateRank
