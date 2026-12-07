/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.IndirectLemmas
public import NumLean
public meta import NumLean
public import NumLean.Storage.HasFlatRepr.Instances
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.Gather

instance : HasDefaultFlatRepr Nat (Array Nat) where

/-- The tables of the maps below, with 32-bit words (`IndexArray.ofArray` chooses the width from the largest entry). -/
def nonAffineTable : IndexArray 3 := IndexArray.ofArray #[4, 1, 3]
def pairTable : IndexArray 2 := IndexArray.ofArray #[2, 0]

@[simp] theorem nonAffineTable_get (i : Fin 3) : nonAffineTable[i] = #[4, 1, 3][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[4, 1, 3] i

@[simp] theorem pairTable_get (i : Fin 2) : pairTable[i] = #[2, 0][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[2, 0] i

def nonAffineMap : LookupMap 3 5 := ⟨nonAffineTable, fun i => by fin_cases i <;> simp⟩

def pairMap : LookupMap 2 3 := ⟨pairTable, fun i => by fin_cases i <;> simp⟩

/-- The same table with 64-bit words (`IndexArray.ofBuffer`, no copy) and with `Nat` words (`IndexArray.ofFn` with a
bound above `2 ^ 64`). -/
def nonAffineTable64 : IndexArray 3 := IndexArray.ofBuffer (Buffer.ofArray #[4, 1, 3] : Buffer UInt64) (by simp)

def nonAffineTableNat : IndexArray 3 :=
  IndexArray.ofFn (2 ^ 70) (fun i => #[4, 1, 3][i.1]'i.2) (fun i => by
    fin_cases i <;> simp)

@[simp] theorem nonAffineTable64_get (i : Fin 3) : nonAffineTable64[i] = #[4, 1, 3][i.1]'i.2 := by
  fin_cases i <;> simp [nonAffineTable64]

@[simp] theorem nonAffineTableNat_get (i : Fin 3) : nonAffineTableNat[i] = #[4, 1, 3][i.1]'i.2 := by
  simp [nonAffineTableNat]

def nonAffineMap64 : LookupMap 3 5 := ⟨nonAffineTable64, fun i => by fin_cases i <;> simp⟩
def nonAffineMapNat : LookupMap 3 5 := ⟨nonAffineTableNat, fun i => by fin_cases i <;> simp⟩

def scalars : Tensor Nat (Fin 5) := Tensor.ofVector #v[10, 20, 30, 40, 50]
def pairs : Tensor (Nat × Nat) (Fin 3) := Tensor.ofFn fun i => (10 * (i.val + 1), 10 * (i.val + 1) + 1)

/-- A lookup map can select elements in an order no affine view can express. -/
example : (Tensor.gather scalars nonAffineMap)[(0 : Fin 3)] = scalars[nonAffineMap.get 0] := by
  exact Tensor.Lemmas.getElem_gather scalars nonAffineMap 0

example : (Tensor.gather scalars nonAffineMap)[(1 : Fin 3)] = scalars[nonAffineMap.get 1] := by
  exact Tensor.Lemmas.getElem_gather scalars nonAffineMap 1

/-- The width of the table is not seen: the 32-bit, 64-bit and `Nat` tables with the same entries give the same
gather. -/
theorem gather_table64 : Tensor.gather scalars nonAffineMap64 = Tensor.gather scalars nonAffineMap :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_gather, Tensor.Lemmas.getElem_gather]
    congr 1
    refine Fin.ext ?_
    simp only [Tensor.Lemmas.LookupMap.get_val]
    fin_cases i <;> simp [nonAffineMap64, nonAffineMap]

theorem gather_tableNat : Tensor.gather scalars nonAffineMapNat = Tensor.gather scalars nonAffineMap :=
  Tensor.Lemmas.ext fun i => by
    rw [Tensor.Lemmas.getElem_gather, Tensor.Lemmas.getElem_gather]
    congr 1
    refine Fin.ext ?_
    simp only [Tensor.Lemmas.LookupMap.get_val]
    fin_cases i <;> simp [nonAffineMapNat, nonAffineMap]

/-- A lookup map checked from a table: the checked form is `some` when the entries are below the length. -/
example : (LookupMap.mk? 5 nonAffineTable).isSome := by
  rw [Tensor.Lemmas.LookupMap.mk?_eq_some nonAffineTable (nonAffineMap.bounded)]
  rfl

/-- The gather through the composition of two maps is the gather through the first, then the second. -/
example (i : Fin 2) : (Tensor.gather scalars (nonAffineMap.comp pairMap))[i] =
    (Tensor.gather (Tensor.gather scalars nonAffineMap) pairMap)[i] := by
  simp [Tensor.Lemmas.LookupMap.get_comp]

/-- Gathering keeps both scalar components of each packed product element contiguous. -/
example : (Tensor.gather pairs pairMap)[(0 : Fin 2)] = pairs[pairMap.get 0] := by
  exact Tensor.Lemmas.getElem_gather pairs pairMap 0

example : (Tensor.gather pairs pairMap)[(1 : Fin 2)] = pairs[pairMap.get 1] := by
  exact Tensor.Lemmas.getElem_gather pairs pairMap 1


/-! ### `View.extract` at run time

`View.extract` is `implemented_by` a `USize`-stride gather (`ArrayType.layoutGatherImpl`: a
`Tensor.walk1` over the layout that pushes each row onto a result allocated with its final
capacity, or one `copyRange` for a contiguous view). These `#guard`s run that gather on packed
storage and compare it with the layout read off element by element: the identity view, a
transposed view and a strided view, on `Buffer Float`, on `Buffer Complex64` and on `Float × Float`
elements (two components per element, so the stride of the component axis is not the last stride
of the index layout). -/

/-- `x` agrees with `f` on every index. -/
def agrees {X : Type} {Ks K nX} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    {a b : Nat} (x : Tensor X (Fin a × Fin b)) (f : Fin a → Fin b → X) (eq : X → X → Bool) :
    Bool :=
  (List.finRange a).all fun i => (List.finRange b).all fun j => eq x[(i, j)] (f i j)

/-- `10 * i + j` as a `Float`. -/
def entry (i j : Nat) : Float := 10.0 * i.toFloat + j.toFloat

def mat : Tensor Float (Fin 3 × Fin 4) := Tensor.ofFn fun p => entry p.1.val p.2.val

def big : Tensor Float (Fin 6 × Fin 10) := Tensor.ofFn fun p => entry p.1.val p.2.val

def idView : View Float (Fin 3 × Fin 4) (Fin 3 × Fin 4) := mat.mkView (Layout.id h(3, 4))

/-- The transpose of `mat`: `(j, i) ↦ mat (i, j)`. -/
def transposeView : View Float (Fin 4 × Fin 3) (Fin 3 × Fin 4) :=
  mat.mkView (Layout.swap h(4) h(3))

/-- Rows `1, 3` and columns `2, 4, 6` of `big`: `(i, j) ↦ big (1 + 2 i, 2 + 2 j)`. -/
def stridedLayout : Layout h(2, 3) h(6, 10) :=
  (FinHTupleMap.strided1D 1 2 (by omega) : FinHTupleMap h(2) h(6)).pair
    (FinHTupleMap.strided1D 2 2 (by omega) : FinHTupleMap h(3) h(10))

def stridedView : View Float (Fin 2 × Fin 3) (Fin 6 × Fin 10) := big.mkView stridedLayout

#guard agrees idView.extract (fun i j => entry i.val j.val) (· == ·)
#guard agrees transposeView.extract (fun j i => entry i.val j.val) (· == ·)
#guard agrees stridedView.extract (fun i j => entry (1 + 2 * i.val) (2 + 2 * j.val)) (· == ·)

-- The extracted tensor is a fresh tensor of the right size.
#guard ArrayType.size transposeView.extract.data == 12
#guard ArrayType.size stridedView.extract.data == 6

-- Extracting twice is the identity on the values.
#guard agrees ((transposeView.extract).mkView (Layout.id h(4, 3)) :
    View Float (Fin 4 × Fin 3) (Fin 4 × Fin 3)).extract
  (fun j i => entry i.val j.val) (· == ·)

/-- `Complex64` elements: two doubles per element. -/
def cplx (i j : Nat) : Complex64 := ⟨entry i j, -entry j i⟩

def cbig : Tensor Complex64 (Fin 6 × Fin 10) := Tensor.ofFn fun p => cplx p.1.val p.2.val

def cstridedView : View Complex64 (Fin 2 × Fin 3) (Fin 6 × Fin 10) := cbig.mkView stridedLayout

def ctransposeView : View Complex64 (Fin 10 × Fin 6) (Fin 6 × Fin 10) :=
  cbig.mkView (Layout.swap h(10) h(6))

#guard agrees cstridedView.extract (fun i j => cplx (1 + 2 * i.val) (2 + 2 * j.val))
  (fun a b => a.re == b.re && a.im == b.im)
#guard agrees ctransposeView.extract (fun j i => cplx i.val j.val)
  (fun a b => a.re == b.re && a.im == b.im)

-- Pair elements (`nX = 2`): the component axis is the last axis of the flat layout. The default
-- storage comes from the library instance for products.

def pbig : Tensor (Float × Float) (Fin 6 × Fin 10) :=
  Tensor.ofFn fun p => (entry p.1.val p.2.val, entry p.2.val p.1.val)

def pstridedView : View (Float × Float) (Fin 2 × Fin 3) (Fin 6 × Fin 10) :=
  pbig.mkView stridedLayout

def ptransposeView : View (Float × Float) (Fin 10 × Fin 6) (Fin 6 × Fin 10) :=
  pbig.mkView (Layout.swap h(10) h(6))

#guard agrees pstridedView.extract
  (fun i j => (entry (1 + 2 * i.val) (2 + 2 * j.val), entry (2 + 2 * j.val) (1 + 2 * i.val)))
  (fun a b => a.1 == b.1 && a.2 == b.2)
#guard agrees ptransposeView.extract (fun j i => (entry i.val j.val, entry j.val i.val))
  (fun a b => a.1 == b.1 && a.2 == b.2)

/-- `gather` through `LookupMap.ofFn` is bit-equal to `Tensor.ofFn fun i => x[f i]`. -/
def gatherF : Fin 4 → Fin 3 := fun i => ⟨(2 * i.1) % 3, by omega⟩
def gatherX : Float64^[3] := ⊞[0.1, -0.0, 7.5]

#guard (Tensor.gather gatherX (LookupMap.ofFn gatherF)).toVector.toArray.map Float.toBits ==
  (Tensor.ofFn fun i : Fin 4 => gatherX[gatherF i] : Float64^[4]).toVector.toArray.map Float.toBits

#synth HasDefaultFlatRepr (Float64 × Float64) (Buffer Float64)

def pairT : Tensor (Float64 × Float64) (Fin 3) :=
  Tensor.ofFn fun i => ((i.val.toFloat + 0.1 : Float64), (-0.0 : Float64) - i.val.toFloat)

#guard (List.finRange 3).all fun i =>
  pairT[i].1.toBits == ((i.val.toFloat + 0.1 : Float64)).toBits &&
  pairT[i].2.toBits == ((-0.0 : Float64) - i.val.toFloat).toBits

def nestedT : Tensor (Float64^[2] × Float64) (Fin 3) :=
  Tensor.ofFn fun i => (⊞[i.val.toFloat, 0.5 * i.val.toFloat], (-0.0 : Float64) - i.val.toFloat)

#guard (List.finRange 3).all fun i =>
  nestedT[i].1[(0 : Fin 2)].toBits == (i.val.toFloat : Float64).toBits &&
  nestedT[i].1[(1 : Fin 2)].toBits == (0.5 * i.val.toFloat : Float64).toBits &&
  nestedT[i].2.toBits == ((-0.0 : Float64) - i.val.toFloat).toBits

end NumLean.Tests.Gather
