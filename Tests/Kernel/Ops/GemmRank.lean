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
# The batched matrix product through NumLean's layouts of any rank: on host tensors, and the axioms

The definitions and the theorems are in `NumLean/Kernel/Ops/Gemm.lean` and `GemmLemmas.lean`. This file tests the axioms
of the equalities with NumLean's `tensorGemmNew` and `tensorGemm`, and the operations on host tensors (the interpreter)
with small integers (the arithmetic is exact): `gemmNewByBlocks` (the one launch of the register-blocked kernel of a batch) for
the four groups of axes and without and with a batch, against NumLean's `tensorGemmNew`, and `gemmByBlocks` against NumLean's
`tensorGemm`, bit for bit. The shapes are small, because the kernels run in the interpreter when the file is compiled;
the same on device tensors is tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.GemmRank

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas NumLean NumLean.Tensor
  NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gemmNewByBlocks_eq_tensorGemmNew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gemmNewByBlocks_eq_tensorGemmNew

/--
info: 'NumLean.KernelLang.Ops.Lemmas.gemmByBlocks_eq_tensorGemm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.gemmByBlocks_eq_tensorGemm

/-! ### On host tensors -/

/-- `gemmNewByBlocks` for the four groups of axes, with the row-major and the column-major layouts of the operands, with
small integers (the arithmetic is exact): the semantics against NumLean's `tensorGemmNew`. And `gemmByBlocks` into a
destination layout, with and without `beta`, against NumLean's `tensorGemm`. -/
def testShapes {rb ri rj rk : Rank} (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let Ae : Float32^[an] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let Be : Float32^[bn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 5 + 1) % 11) - 5
  let cn := (bs.prod (is.prod js)).numel
  let Ce : Float32^[cn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 3 + 2) % 7) - 3
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (lname : String) : IO Unit := do
    let alpha : Float32 := 2
    let host := gemmNewByBlocks alpha Ae amap Be bmap
    let nl : Float32^[_] := TensorRingOps.tensorGemmNew false false alpha Ae amap Be bmap
    check (mism32 host.data.toArray nl.data.toArray == 0)
      s!"GemmRank: {name}, {lname}: the semantics differs from NumLean's tensorGemmNew"
  -- into a destination: `gemmByBlocks` with the row-major and the column-major layout of `C`, with and without `beta`
  let dest (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (beta : Option Float32)
      (lname : String) : IO Unit := do
    let amap : Layout (bs.prod (is.prod ks)) h(an) := Layout.colMajor _
    let bmap : Layout (bs.prod (ks.prod js)) h(bn) := Layout.rowMajor _
    let alpha : Float32 := 2
    let host := gemmByBlocks alpha beta Ae amap Be bmap Ce cmap hc
    let nl : Float32^[cn] := TensorRingOps.tensorGemm false false alpha beta Ae amap Be bmap Ce cmap hc
    check (mism32 host.data.toArray nl.data.toArray == 0)
      s!"GemmRank: {name}, {lname}: gemmByBlocks differs from NumLean's tensorGemm"
  dest (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) none "C row-major, no beta"
  dest (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 none "C column-major, no beta"
  dest (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) (some 3) "C row-major, beta"
  dest (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 (some (-2)) "C column-major, beta"
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) "row/col"
  one (Layout.colMajor _) (Layout.colMajor _) "col/col"

#eval testShapes h(2) h(3) h(5) h(4) "2 x (3 x 4) (4 x 5)"
#eval testShapes h(2, 2) h(2, 3) h(5) h(2, 2) "(2, 2) x ((2, 3) x (2, 2)) ((2, 2) x 5)"
#eval testShapes h(2) h(4) h(3, 2) h(1, 3) "2 x (4 x (1, 3)) ((1, 3) x (3, 2))"
/-- The register-blocked kernel of a batch on host tensors (the groups of `16 x 16` work items are interpreted:
small products): `gemmNewByBlocks`, without a batch and with a batch of two, against NumLean's `tensorGemmNew` on exact
data. -/
def testReg {rb : Rank} (bs : Shape rb) : IO Unit := do
  let (is, js, ks) := (h(3), h(5), h(4))
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let Ae : Float32^[an] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let Be : Float32^[bn] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 5 + 1) % 11) - 5
  let amap : Layout (bs.prod (is.prod ks)) h(an) := Layout.colMajor _
  let bmap : Layout (bs.prod (ks.prod js)) h(bn) := Layout.rowMajor _
  let alpha : Float32 := 2
  let nl : Float32^[_] := TensorRingOps.tensorGemmNew false false alpha Ae amap Be bmap
  check (mism32 (gemmNewByBlocks alpha Ae amap Be bmap).data.toArray nl.data.toArray == 0)
    "GemmRank: gemmNewByBlocks (the register-blocked kernel of a batch) differs from NumLean's tensorGemmNew"

#eval testReg h(1)
#eval testReg h(2)

end NumLean.Tests.KernelLang.GemmRank
