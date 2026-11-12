module

public import NumLean
public meta import NumLean

/-! The generic `ComplexTensorKernelOps` instance (`ArrayType.complexTensorMap`, `complexTensorZip`,
`complexTensorMapMax`, `complexTensorMapSum`, `NumLean/Data/ArrayType/ComplexTensorKernel.lean`) at
`Buffer Complex64`, called through the class
(`ComplexTensorKernelOps.tensorMap (Ks := Buffer Complex64) …`, trees by `compile_kernel`), bit for
bit (`Float64.toBits` of `re` and `im`; of the result for the real-valued reductions) against

* the `Vector` specifications (`Vector.tensorMap`, `Vector.tensorZip`, `Vector.tensorSum` of the
  mapped vector) and the `Fin.foldl` expression of `tensorMapMax_eq_foldl`, and
* an independent reference built from the list of flat offsets of the layout (`refOffsets`), which
  also checks that the entries outside the destination layout are unchanged.

Layouts: the identity, an offset strided rank-1 layout, a transposed rank-2 layout (column-major
destination, and source). Every case also checks that the input tensors are unchanged (a shared
input is used again afterwards). -/

@[expose] public section

namespace NumLean.Tests.ComplexTensorKernelLayouts

set_option backward.do.legacy false

open NumLean Tensor

def rand (seed i : Nat) : Float64 :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mkC (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed i.val, rand (seed + 17) i.val⟩

/-! ### Layouts -/

/-- `i ↦ off + i * inc` on `h(len)` inside `h(n)`. -/
abbrev s1 (len n off inc : Nat) (h : off + len * inc ≤ n ∧ inc ≠ 0 := by decide) :
    Layout h(len) h(n) :=
  FinHTupleMap.strided1D off inc h

theorem injective_s1 {len n off inc : Nat} (h : off + len * inc ≤ n ∧ inc ≠ 0) :
    (s1 len n off inc h).Injective :=
  FinHTupleMap.injective_strided1D off inc h

/-- Rank 2, column-major (transposed) layout of the `3 × 4` index space. -/
abbrev colT : Layout h(3, 4) h(3 * 4) := FinHTupleMap.colMajorMap h(3, 4)

theorem injective_colT : colT.Injective := (FinHTupleMap.bijective_colMajorMap _).1

/-- Rank 2, row-major layout of the `3 × 4` index space (the destination of the transposed
source). -/
abbrev rowT : Layout h(3, 4) h(3 * 4) := FinHTupleMap.rowMajorMap h(3, 4)

theorem injective_rowT : rowT.Injective := FinHTupleMap.injective_rowMajorMap _

/-- Rank 2, transposed (column-major) source with offset in `h(5, 6)`. -/
abbrev srcT : Layout h(3, 4) h(5 * 6) :=
  (FinHTupleMap.colMajorMap h(5, 6)).comp ((s1 3 5 1 1).pair (s1 4 6 2 1))

/-! ### References -/

/-- The flat offsets of a layout with offset `off` and the axes `(extent, stride)` in row-major
axis order, outer axes first. -/
def refOffsets (off : Nat) : List (Nat × Nat) → List Nat
  | [] => [off]
  | (e, s) :: axes => (List.range e).flatMap fun i => refOffsets (off + i * s) axes

def offsets {r : Rank} {shape : Shape r} {n : Nat} (map : Layout shape h(n)) : List Nat :=
  refOffsets map.offset.toScalar (shape.toList.zip (map.stride.toList.map (·.toScalar)))

/-- The bits of the real and imaginary parts of the entries. -/
def bitsOf {n : Nat} (x : Tensor Complex64 (Fin n)) : Array (UInt64 × UInt64) :=
  x.toVector.toArray.map fun z => (z.re.toBits, z.im.toBits)

def bitsOfVec {n : Nat} (x : _root_.Vector Complex64 n) : Array (UInt64 × UInt64) :=
  x.toArray.map fun z => (z.re.toBits, z.im.toBits)

def bitsOfArr (x : Array Complex64) : Array (UInt64 × UInt64) :=
  x.map fun z => (z.re.toBits, z.im.toBits)

/-! ### The kernels -/

/-- `z * z + conj z`. -/
def f1 (z : Complex64) : Complex64 := z * z + star z

def k1 : ComplexKernelExpr Float64 Complex64 1 0 0 :=
  .add (.mul (.var 0) (.var 0)) (.conj (.var 0))

theorem hk1 : IsComplexKernel₁ k1 ![] ![] f1 := by
  unfold f1 k1
  compile_kernel

/-- `z * conj w + z`. -/
def f2 (z w : Complex64) : Complex64 := z * star w + z

def k2 : ComplexKernelExpr Float64 Complex64 2 0 0 :=
  .add (.mul (.var 0) (.conj (.var 1))) (.var 0)

theorem hk2 : IsComplexKernel₂ k2 ![] ![] f2 := by
  unfold f2 k2
  compile_kernel

/-- The modulus. -/
def g1 (z : Complex64) : Float64 := RCOps.cabs z

def kg1 : RealKernelExpr Float64 Complex64 1 0 0 := .cabs (.var 0)

theorem hkg1 : IsRealKernel₁ kg1 ![] ![] g1 := by
  unfold g1 kg1
  compile_kernel

/-- The squared modulus, `re z * re z + im z * im z`. -/
def g2 (z : Complex64) : Float64 := RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

def kg2 : RealKernelExpr Float64 Complex64 1 0 0 :=
  .add (.mul (.re (.var 0)) (.re (.var 0))) (.mul (.im (.var 0)) (.im (.var 0)))

theorem hkg2 : IsRealKernel₁ kg2 ![] ![] g2 := by
  unfold g2 kg2
  compile_kernel

/-! ### Checks -/

/-- `tensorMap` through an injective layout; the input is unchanged. -/
def mapCase {r : Rank} {shape : Shape r} {n : Nat} (xmap : Layout shape h(n))
    (hx : xmap.Injective) : Bool :=
  let x : Tensor Complex64 (Fin n) := mkC n 1
  let out := ComplexTensorKernelOps.tensorMap (Ks := Buffer Complex64) f1 k1 ![] ![] hk1 x xmap hx
  let xa := x.toVector.toArray
  let expected := (offsets xmap).foldl (fun acc o => acc.set! o (f1 xa[o]!)) xa
  bitsOf out == bitsOfVec (Vector.tensorMap f1 x.toVector xmap hx)
    && bitsOf out == bitsOfArr expected
    && bitsOf x == bitsOf (mkC n 1)

/-- `tensorZip` into the injective layout `xmap` from `ymap`; both inputs are unchanged. -/
def zipCase {r : Rank} {shape : Shape r} {n m : Nat} (xmap : Layout shape h(n))
    (hx : xmap.Injective) (ymap : Layout shape h(m)) : Bool :=
  let x : Tensor Complex64 (Fin n) := mkC n 1
  let y : Tensor Complex64 (Fin m) := mkC m 2
  let out := ComplexTensorKernelOps.tensorZip (Ks := Buffer Complex64) f2 k2 ![] ![] hk2
    x xmap hx y ymap
  let xa := x.toVector.toArray
  let ya := y.toVector.toArray
  let expected := ((offsets xmap).zip (offsets ymap)).foldl
    (fun acc (p : Nat × Nat) => acc.set! p.1 (f2 xa[p.1]! ya[p.2]!)) xa
  bitsOf out == bitsOfVec (Vector.tensorZip f2 x.toVector xmap hx y.toVector ymap)
    && bitsOf out == bitsOfArr expected
    && bitsOf x == bitsOf (mkC n 1) && bitsOf y == bitsOf (mkC m 2)

/-- `tensorMapSum` of the squared modulus over a layout; the input is unchanged. -/
def sumCase {r : Rank} {shape : Shape r} {n : Nat} (xmap : Layout shape h(n)) : Bool :=
  let x : Tensor Complex64 (Fin n) := mkC n 3
  let out := ComplexTensorKernelOps.tensorMapSum (Ks := Buffer Complex64) g2 kg2 ![] ![] hkg2
    x xmap
  let xa := x.toVector.toArray
  let expected := (offsets xmap).foldl (fun acc o => acc + g2 xa[o]!) (0 : Float64)
  out.toBits == (Vector.tensorSum (x.toVector.map g2) xmap).toBits
    && out.toBits == expected.toBits
    && bitsOf x == bitsOf (mkC n 3)

/-- `tensorMapMax` of the modulus over a rank-1 layout of `m + 1` entries; the input is
unchanged. -/
def maxCase {m n : Nat} (xmap : Layout h(m + 1) h(n)) : Bool :=
  let x : Tensor Complex64 (Fin n) := mkC n 4
  let out := ComplexTensorKernelOps.tensorMapMax (Ks := Buffer Complex64) g1 kg1 ![] ![] hkg1
    x xmap
  let xa := x.toVector.toArray
  let spec := Fin.foldl m
    (fun acc i => ROps.max acc (g1 (x.atLayout xmap (FinHTuple.ofFin i.succ))))
    (g1 (x.atLayout xmap (FinHTuple.ofFin 0)))
  let expected := match offsets xmap with
    | [] => (0 : Float64)
    | o :: os => os.foldl (fun acc o => ROps.max acc (g1 xa[o]!)) (g1 xa[o]!)
  out.toBits == spec.toBits && out.toBits == expected.toBits
    && bitsOf x == bitsOf (mkC n 4)

/-! ### `tensorMap` -/

#guard mapCase (Layout.id h(7)) (Layout.injective_id _)
#guard mapCase (s1 4 11 2 2) (injective_s1 _)
#guard mapCase colT injective_colT

/-! ### `tensorZip` -/

#guard zipCase (Layout.id h(7)) (Layout.injective_id _) (Layout.id h(7))
#guard zipCase (s1 4 11 2 2) (injective_s1 _) (s1 4 15 3 3)
#guard zipCase rowT injective_rowT srcT
#guard zipCase colT injective_colT srcT

/-! ### `tensorMapSum` -/

#guard sumCase (Layout.id h(7))
#guard sumCase (s1 4 15 3 3)
#guard sumCase srcT
#guard sumCase colT

/-! ### `tensorMapMax` -/

#guard maxCase (s1 1 4 2 1)
#guard maxCase (Layout.id h(5))
#guard maxCase (s1 5 20 3 3)

/-! ### Instances -/

example : ComplexTensorKernelOps (Buffer Complex64) Complex64 := inferInstance
example : LawfulComplexTensorKernelOps (Buffer Complex64) Complex64 := inferInstance
noncomputable example : LawfulComplexTensorKernelOps (Array ℂ) ℂ := inferInstance

end NumLean.Tests.ComplexTensorKernelLayouts
