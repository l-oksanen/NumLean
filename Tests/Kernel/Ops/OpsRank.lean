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
# `tensorScal`, `tensorMul` and `tensorAxpySelf` through NumLean's layouts of any rank: on host tensors, and the axioms

The definitions and the theorems are in `NumLean/Kernel/Ops/Update.lean` and `UpdateLemmas.lean`. This file tests the
axioms of the equality with NumLean's `tensorAxpySelf`, and `scal`, `mul` and `axpySelf` on host tensors (the
interpreter) against NumLean's operations on exact data, bit for bit. The same on device tensors is tested in
NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.OpsRank

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas NumLean NumLean.Tensor
  NumLean.Tests.KernelLang

/--
info: 'NumLean.KernelLang.Ops.Lemmas.axpySelf_eq_tensorAxpySelf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Ops.Lemmas.axpySelf_eq_tensorAxpySelf

/-! ### On host tensors -/

/-- `scal` and `mul` over a shape with row- and column-major layouts, on exact data: the semantics on the host
against NumLean's `tensorScal` and `tensorMul`, bit for bit. -/
def testShape {q : Rank} (shape : Shape q) (name : String) : IO Unit := do
  let N := shape.numel
  let row : Layout shape h(N) := Layout.rowMajor shape
  let col : Layout shape h(N) := Layout.colMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  have hcol : col.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap shape).1
  let xe : Float32^[N] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let ye : Float32^[N] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 5 + 1) % 11) - 5
  let a : Float32 := 3
  let one (xmap ymap : Layout shape h(N)) (hy : ymap.Injective) (lname : String) : IO Unit := do
    let nlS : Float32^[N] := TensorRingOps.tensorScal a ye ymap hy
    check (mism32 (scal a ye ymap hy).data.toArray nlS.data.toArray == 0)
      s!"OpsRank: {name}, {lname}: scal differs from tensorScal"
    let nlM : Float32^[N] := TensorRingOps.tensorMul xe xmap ye ymap hy
    check (mism32 (mul xe xmap ye ymap hy).data.toArray nlM.data.toArray == 0)
      s!"OpsRank: {name}, {lname}: mul differs from tensorMul"
  one row row hrow "row/row"
  one col row hrow "col/row"
  one row col hcol "row/col"

/-- The two halves of a buffer, as contiguous layouts, do not meet. -/
theorem halves_disjoint (len : Nat) :
    Disjoint (Layout.contiguous1D (len := len) (n := 2 * len) 0 (by omega)).range
      (Layout.contiguous1D (len := len) (n := 2 * len) len (by omega)).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < len := by simpa using i.isLt
  have hj' : j.val.toScalar < len := by simpa using j.isLt
  simp only [FinHTupleMap.Lemmas.eval_contiguous1D] at h
  simp at h
  omega

/-- `axpySelf`: the second half of a tensor gets `a` times the first half, through two contiguous layouts of one
buffer: the semantics against NumLean's `tensorAxpySelf`, bit for bit. -/
def testSelf (len : Nat) : IO Unit := do
  let n := 2 * len
  let src : Layout h(len) h(n) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(len) h(n) := Layout.contiguous1D len (by omega)
  have hd : dst.Injective := FinHTupleMap.Lemmas.injective_contiguous1D len (by omega)
  let de : Float32^[n] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 3) % 13) - 6
  let a : Float32 := -2
  let nl : Float32^[n] := TensorRingOps.tensorAxpySelf a de src dst hd (halves_disjoint len)
  check (mism32 (axpySelf a de src dst hd (halves_disjoint len)).data.toArray nl.data.toArray == 0)
    s!"OpsRank: axpySelf ({len}) differs from tensorAxpySelf"

def run : IO Unit := do
  testShape h(7) "h(7)"
  testShape h(3, 5) "h(3, 5)"
  testShape h(5, 3, 4) "h(5, 3, 4)"
  testShape h(2, 3, 2, 2) "h(2, 3, 2, 2)"
  testSelf 1
  testSelf 37

#eval run

end NumLean.Tests.KernelLang.OpsRank
