module

public import NumLean
public meta import NumLean

/-! The generic `TensorKernelOps` instance (`ArrayType.tensorMap`, `tensorZip`, `tensorMapMax`,
`tensorMapSum`, `NumLean/Data/ArrayType/TensorKernel.lean`) at `Buffer Float`, on strided layouts,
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

def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mkFloat (n seed : Nat) : Tensor Float (Fin n) :=
  Tensor.ofFn fun i => rand seed i.val

/-! ### Layouts -/

/-- `i ↦ off + i * inc` on `h(len)` inside `h(n)`. -/
abbrev s1 (len n off inc : Nat) (h : off + len * inc ≤ n ∧ inc ≠ 0 := by decide) :
    Layout h(len) h(n) :=
  FinHTupleMap.strided1D off inc h

theorem injective_s1 {len n off inc : Nat} (h : off + len * inc ≤ n ∧ inc ≠ 0) :
    (s1 len n off inc h).Injective :=
  FinHTupleMap.injective_strided1D off inc h

/-- `() ↦ off` on the rank-0 shape. -/
def at0 (n off : Nat) (h : off < n := by omega) : Layout h() h(n) :=
  FinHTupleMap.const h() h(n) h(off) (by simpa using h)

theorem injective_rank0 {n : Nat} (f : Layout h() h(n)) : f.Injective := by
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

/-- Rank 2, destination: strides `(20, 2)`, offset 12 in `h(7, 10)`. -/
abbrev dst2 : Layout h(3, 4) h(7 * 10) :=
  (FinHTupleMap.rowMajorMap h(7, 10)).comp ((s1 3 7 1 2).pair (s1 4 10 2 2))

theorem injective_dst2 : dst2.Injective :=
  FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
    (FinHTupleMap.injective_of_pair (injective_s1 _) (injective_s1 _))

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
  FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
    (FinHTupleMap.injective_of_pair (FinHTupleMap.injective_id _) (injective_s1 _))

abbrev srcU1 : Layout (h().prod h(4)) h(1 * 15) :=
  (FinHTupleMap.rowMajorMap (h().prod h(15))).comp ((FinHTupleMap.id h()).pair (s1 4 15 3 3))

/-- A unit factor last. -/
abbrev dstU2 : Layout (h(4).prod h()) h(11 * 1) :=
  (FinHTupleMap.rowMajorMap (h(11).prod h())).comp ((s1 4 11 2 2).pair (FinHTupleMap.id h()))

theorem injective_dstU2 : dstU2.Injective :=
  FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_rowMajorMap _)
    (FinHTupleMap.injective_of_pair (injective_s1 _) (FinHTupleMap.injective_id _))

abbrev srcU2 : Layout (h(4).prod h()) h(15 * 1) :=
  (FinHTupleMap.rowMajorMap (h(15).prod h())).comp ((s1 4 15 3 3).pair (FinHTupleMap.id h()))

/-! ### References -/

/-- The flat offsets of a layout with offset `off` and the axes `(extent, stride)` in row-major
axis order, outer axes first. -/
def refOffsets (off : Nat) : List (Nat × Nat) → List Nat
  | [] => [off]
  | (e, s) :: axes => (List.range e).flatMap fun i => refOffsets (off + i * s) axes

def offsets {r : Rank} {shape : Shape r} {n : Nat} (map : Layout shape h(n)) : List Nat :=
  refOffsets map.offset.toScalar (shape.toList.zip (map.stride.toList.map (·.toScalar)))

def bitsOf {n : Nat} (x : Tensor Float (Fin n)) : Array UInt64 :=
  x.toVector.toArray.map Float.toBits

def bitsOfVec {n : Nat} (x : _root_.Vector Float n) : Array UInt64 :=
  x.toArray.map Float.toBits

/-! ### The kernels -/

/-- `2 * sin v + exp v`. -/
def f1 (v : Float) : Float := 2 * ROps.sin v + ROps.exp v

def k1 : KernelExpr Float 1 0 := .add (.mul (.lit 2) (.sin (.var 0))) (.exp (.var 0))

theorem hk1 : IsKernel₁ k1 ![] f1 := by
  unfold f1 k1
  compile_kernel

/-- `max a (3 * b) + sin a`. -/
def f2 (a b : Float) : Float := ROps.max a (3 * b) + ROps.sin a

def k2 : KernelExpr Float 2 0 :=
  .add (.max (.var 0) (.mul (.lit 3) (.var 1))) (.sin (.var 0))

theorem hk2 : IsKernel₂ k2 ![] f2 := by
  unfold f2 k2
  compile_kernel

/-! ### Checks -/

/-- `tensorMap` through an injective layout. -/
def mapCase {r : Rank} {shape : Shape r} {n : Nat} (xmap : Layout shape h(n))
    (hx : xmap.Injective) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 1
  let out := ArrayType.tensorMap (Ks := Buffer Float) f1 k1 ![] hk1 x xmap hx
  let xa := x.toVector.toArray
  let expected := (offsets xmap).foldl (fun acc o => acc.set! o (f1 xa[o]!)) xa
  bitsOf out == bitsOfVec (Vector.tensorMap f1 x.toVector xmap hx)
    && bitsOf out == expected.map Float.toBits

/-- `tensorZip` into the injective layout `xmap` from `ymap`. -/
def zipCase {r : Rank} {shape : Shape r} {n m : Nat} (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ymap : Layout shape h(m)) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 1
  let y : Tensor Float (Fin m) := mkFloat m 2
  let out := ArrayType.tensorZip (Ks := Buffer Float) f2 k2 ![] hk2 x xmap hx y ymap
  let xa := x.toVector.toArray
  let ya := y.toVector.toArray
  let expected := ((offsets xmap).zip (offsets ymap)).foldl
    (fun acc (p : Nat × Nat) => acc.set! p.1 (f2 xa[p.1]! ya[p.2]!)) xa
  bitsOf out == bitsOfVec (Vector.tensorZip f2 x.toVector xmap hx y.toVector ymap)
    && bitsOf out == expected.map Float.toBits

/-- `tensorMapSum` over a layout. -/
def sumCase {r : Rank} {shape : Shape r} {n : Nat} (xmap : Layout shape h(n)) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 3
  let out := ArrayType.tensorMapSum (Ks := Buffer Float) f1 k1 ![] hk1 x xmap
  let xa := x.toVector.toArray
  let expected := (offsets xmap).foldl (fun acc o => acc + f1 xa[o]!) 0
  out.toBits == (Vector.tensorSum (x.toVector.map f1) xmap).toBits
    && out.toBits == expected.toBits

/-- `tensorMapMax` over a rank-1 layout of `m + 1` entries. -/
def maxCase {m n : Nat} (xmap : Layout h(m + 1) h(n)) : Bool :=
  let x : Tensor Float (Fin n) := mkFloat n 4
  let out := ArrayType.tensorMapMax (Ks := Buffer Float) f1 k1 ![] hk1 x xmap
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
