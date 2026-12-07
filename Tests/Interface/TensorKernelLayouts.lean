/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Util
public meta import Tests.Util

/-! The generic `TensorKernelOps` instance (`ArrayType.tensorMap`, `tensorZip`, `tensorMapMax`,
`tensorMapSum`, `NumLean/Interface/Host/Internal/TensorKernel.lean`) at `Buffer Float`, on strided layouts,
bit for bit (`Float.toBits`) against

* the `Vector` specifications (`Vector.tensorMap`, `Vector.tensorZip`, `Vector.tensorSum` of the
  mapped vector) and the `Fin.foldl` expression of `tensorMapMax_eq_foldl`, and
* an independent reference built from the list of flat offsets of the layout (`refOffsets`), which
  also checks that the entries outside the destination layout are unchanged.

The methods are called as `ArrayType.…` so that a later storage-specific instance for `Buffer`
does not shadow the generic one. Layouts: rank 0; rank 1 strided with nonzero offset and a stride-0
broadcast source; rank 2 with a transposed (column-major) source, a row-broadcast source and a
strided destination; products with a unit factor on either side; rank-1 strided layouts for the
maximum (`m = 0`, contiguous, and strided with an offset). -/

@[expose] public section

namespace NumLean.Tests.TensorKernelLayouts

set_option backward.do.legacy false

open NumLean Tensor
open NumLean.Tests.Util

/-! ### Layouts -/

/-- Rank 2, destination: strides `(20, 2)`, offset 12 in `h(7, 10)`. -/
abbrev dst2 : Layout h(3, 4) h(7 * 10) :=
  (FinHTupleMap.rowMajorMap h(7, 10)).comp ((s1 3 7 1 2).pair (s1 4 10 2 2))

theorem injective_dst2 : dst2.Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (injective_s1 _) (injective_s1 _))

/-- Rank 2, transposed (column-major) source, offset 11. -/
abbrev srcT : Layout h(3, 4) h(5 * 6) :=
  (FinHTupleMap.colMajorMap h(5, 6)).comp ((s1 3 5 1 1).pair (s1 4 6 2 1))

/-- Rank 2, row-broadcast source (strides `(0, 1)`). -/
abbrev srcB : Layout h(3, 4) h(1 * 6) :=
  (FinHTupleMap.rowMajorMap h(1, 6)).comp
    ((FinHTupleMap.const h(3) h(1) h(0)).pair (s1 4 6 1 1))

/-- A unit factor first. -/
abbrev dstU1 : Layout (h().prod h(4)) h(1 * 11) :=
  (FinHTupleMap.rowMajorMap (h().prod h(11))).comp ((FinHTupleMap.id h()).pair (s1 4 11 2 2))

theorem injective_dstU1 : dstU1.Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (FinHTupleMap.Lemmas.injective_id _) (injective_s1 _))

abbrev srcU1 : Layout (h().prod h(4)) h(1 * 15) :=
  (FinHTupleMap.rowMajorMap (h().prod h(15))).comp ((FinHTupleMap.id h()).pair (s1 4 15 3 3))

/-- A unit factor last. -/
abbrev dstU2 : Layout (h(4).prod h()) h(11 * 1) :=
  (FinHTupleMap.rowMajorMap (h(11).prod h())).comp ((s1 4 11 2 2).pair (FinHTupleMap.id h()))

theorem injective_dstU2 : dstU2.Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (injective_s1 _) (FinHTupleMap.Lemmas.injective_id _))

abbrev srcU2 : Layout (h(4).prod h()) h(15 * 1) :=
  (FinHTupleMap.rowMajorMap (h(15).prod h())).comp ((s1 4 15 3 3).pair (FinHTupleMap.id h()))

/-! ### References -/

def bitsOf {n : Nat} (x : Tensor Float (Fin n)) : Array UInt64 :=
  x.toVector.toArray.map Float.toBits

def bitsOfVec {n : Nat} (x : _root_.Vector Float n) : Array UInt64 :=
  x.toArray.map Float.toBits

/-! ### The kernels -/

/-- `2 * sin v + exp v`. -/
def f1 (v : Float) : Float := 2 * ROps.sin v + ROps.exp v

def k1 : MapExpr Float 1 0 := .add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0))

theorem hk1 : IsMap₁ k1 ![] f1 := by
  unfold f1 k1
  compile_map

/-- `max a (3 * b) + sin a`. -/
def f2 (a b : Float) : Float := ROps.max a (3 * b) + ROps.sin a

def k2 : MapExpr Float 2 0 :=
  .add (.max (.var 0) (.mul (.lit 3) (.var 1))) (.sin (.var 0))

theorem hk2 : IsMap₂ k2 ![] f2 := by
  unfold f2 k2
  compile_map

/-! ### Checks -/

/-- `tensorMap` through an injective layout. -/
def mapCase {r : Rank} {shape : Shape r} {n : Nat} (xmap : Layout shape h(n))
    (hx : xmap.Injective) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 1
  let out := ArrayType.tensorMap (Ks := Buffer Float) f1 x xmap hx
  let xa := x.toVector.toArray
  let expected := (offsets xmap).foldl (fun acc o => acc.set! o (f1 xa[o]!)) xa
  bitsOf out == bitsOfVec (Vector.tensorMap f1 x.toVector xmap hx)
    && bitsOf out == expected.map Float.toBits

/-- `tensorZip` into the injective layout `xmap` from `ymap`. -/
def zipCase {r : Rank} {shape : Shape r} {n m : Nat} (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ymap : Layout shape h(m)) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 1
  let y : Tensor Float (Fin m) := mkFloat m 2
  let out := ArrayType.tensorZip (Ks := Buffer Float) f2 x xmap hx y ymap
  let xa := x.toVector.toArray
  let ya := y.toVector.toArray
  let expected := ((offsets xmap).zip (offsets ymap)).foldl
    (fun acc (p : Nat × Nat) => acc.set! p.1 (f2 xa[p.1]! ya[p.2]!)) xa
  bitsOf out == bitsOfVec (Vector.tensorZip f2 x.toVector xmap hx y.toVector ymap)
    && bitsOf out == expected.map Float.toBits

/-- `tensorMapSum` over a layout. -/
def sumCase {r : Rank} {shape : Shape r} {n : Nat} (xmap : Layout shape h(n)) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 3
  let out := ArrayType.tensorMapSum (Ks := Buffer Float) f1 x xmap
  let xa := x.toVector.toArray
  let expected := (offsets xmap).foldl (fun acc o => acc + f1 xa[o]!) 0
  out.toBits == (Vector.tensorSum (x.toVector.map f1) xmap).toBits
    && out.toBits == expected.toBits

/-- `tensorMapMax` over a rank-1 layout of `m + 1` entries. -/
def maxCase {m n : Nat} (xmap : Layout h(m + 1) h(n)) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 4
  let out := ArrayType.tensorMapMax (Ks := Buffer Float) f1 x xmap
  let xa := x.toVector.toArray
  let spec := Fin.foldl m
    (fun acc i => ROps.max acc (f1 (x.atLayout xmap (FinHTuple.ofFin i.succ))))
    (f1 (x.atLayout xmap (FinHTuple.ofFin 0)))
  let expected := match offsets xmap with
    | [] => (0 : Float)
    | o :: os => os.foldl (fun acc o => ROps.max acc (f1 xa[o]!)) (f1 xa[o]!)
  out.toBits == spec.toBits && out.toBits == expected.toBits

/-! ### `tensorMap` -/

#guard mapCase (at0 7 3) (injective_rank0 _)
#guard mapCase (s1 4 11 2 2) (injective_s1 _)
#guard mapCase (s1 5 5 0 1) (injective_s1 _)
#guard mapCase dst2 injective_dst2
#guard mapCase dstU1 injective_dstU1
#guard mapCase dstU2 injective_dstU2

/-! ### `tensorZip`: strided destination, source with offset, transposed, broadcast -/

#guard zipCase (at0 7 3) (injective_rank0 _) (at0 9 4)
#guard zipCase (s1 4 11 2 2) (injective_s1 _) (s1 4 15 3 3)
#guard zipCase (s1 4 11 2 2) (injective_s1 _) (FinHTupleMap.const h(4) h(15) h(2))
#guard zipCase dst2 injective_dst2 srcT
#guard zipCase dst2 injective_dst2 srcB
#guard zipCase dstU1 injective_dstU1 srcU1
#guard zipCase dstU2 injective_dstU2 srcU2

/-! ### `tensorMapSum`: also through non-injective (broadcast) layouts -/

#guard sumCase (at0 7 3)
#guard sumCase (s1 4 15 3 3)
#guard sumCase (FinHTupleMap.const h(4) h(15) h(2))
#guard sumCase dst2
#guard sumCase srcT
#guard sumCase srcB
#guard sumCase dstU1
#guard sumCase srcU2

/-! ### `tensorMapMax`: rank-1 layouts of `m + 1` entries -/

#guard maxCase (s1 1 4 2 1)
#guard maxCase (s1 5 5 0 1)
#guard maxCase (s1 5 20 3 3)
#guard maxCase (s1 4 12 1 2)

/-! ### Instances -/

noncomputable example : TensorKernelOps (Array ℝ) ℝ := inferInstance
noncomputable example : LawfulTensorKernelOps (Array ℝ) ℝ := inferInstance
example : LawfulTensorKernelOps (Buffer Float) Float := inferInstance

end NumLean.Tests.TensorKernelLayouts
