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
# The rank-one update through NumLean's layouts of any rank: on host tensors, and the axioms

The definitions and the theorems are in `NumLean/Kernel/Ops/Ger.lean` and `GerLemmas.lean`. This file tests the axioms
of the equality with NumLean's `tensorGer`, and `gerGathered` on host tensors (the interpreter) against NumLean's
`tensorGer` on small integers, bit for bit. The same on device tensors is tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.GerRank

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas NumLean NumLean.Tensor
  NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gerGathered_eq_tensorGer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gerGathered_eq_tensorGer

/-! ### On host tensors -/

/-- `gerGathered` for two shapes, with the row-major and the column-major layouts, with small integers: the semantics
against NumLean's `tensorGer`, bit for bit. -/
def testShapes {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let xn := rows.numel
  let yn := cols.numel
  let an := (rows.prod cols).numel
  let xe : Float32^[xn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let ye : Float32^[yn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 5 + 1) % 11) - 5
  let Ae : Float32^[an] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 3 + 2) % 7) - 3
  let one (xmap : Layout rows h(xn)) (ymap : Layout cols h(yn)) (amap : Layout (rows.prod cols) h(an))
      (ha : amap.Injective) (lname : String) : IO Unit := do
    let alpha : Float32 := 2
    let host := gerGathered alpha xe xmap ye ymap Ae amap ha
    let nl : Float32^[an] := TensorRingOps.tensorGer alpha xe xmap ye ymap Ae amap ha
    check (mism32 host.data.toArray nl.data.toArray == 0)
      s!"GerRank: {name}, {lname}: the semantics differs from NumLean's tensorGer"
  one (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "row"
  one (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    "x and A column-major"
  one (Layout.colMajor _) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    "x and y column-major"

def run : IO Unit := do
  testShapes h(5) h(7) "5 x 7"
  testShapes h(1) h(1) "1 x 1"
  testShapes h(13) h(9) "13 x 9"
  testShapes h(3, 4) h(5) "(3, 4) x 5"
  testShapes h(2, 3) h(2, 2, 3) "(2, 3) x (2, 2, 3)"

#eval run

end NumLean.Tests.KernelLang.GerRank
