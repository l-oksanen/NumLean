module

public import NumLean.Interfaces.Algebra.RCLike
public import NumLean.Interfaces.Module
public import NumLean.Interfaces.Algebra.Axpy
public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Algebra.VMul
public import NumLean.Interfaces.TensorAlgebra

@[expose] public section

namespace NumLean.Tensor

open Tensor TensorRingOps

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

instance instZero [Zero K] : Zero (Tensor X I) :=
  ⟨{ data := ArrayType.replicate (nI * nX) 0, size_data := ArrayType.size_replicate .. }⟩

theorem zero_def [Zero K] :
    (0 : Tensor X I) =
      { data := ArrayType.replicate (nI * nX) 0, size_data := ArrayType.size_replicate .. } := rfl

@[simp]
theorem flatEquiv_zero [Zero K] : flatEquiv (0 : Tensor X I) = (0 : Fin (nI * nX) → K) := by
  funext k; simp [zero_def]

instance instOne [One K] : One (Tensor X I) :=
  ⟨{ data := ArrayType.replicate (nI * nX) 1, size_data := ArrayType.size_replicate .. }⟩

theorem one_def [One K] :
    (1 : Tensor X I) =
      { data := ArrayType.replicate (nI * nX) 1, size_data := ArrayType.size_replicate .. } := rfl

section Ring

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

instance instAdd : Add (Tensor X I) := ⟨fun x y =>
  let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
  -- we on purpose reverse the order of `x` and `y`
  -- `tensorAxpy` mutates the second argument if it can, but in expressions like
  -- `x₁ + x₂ + x₃ + x₄` the left operand is usually temporary thus mutable. This is because
  -- that expression is associated as `((x₁ + x₂) + x₃) + x₄` by default
  ofFlat (tensorAxpy (1 : K) y.flat map x.flat map hmap)⟩

theorem add_def (x y : Tensor X I) :
    x + y =
      let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
      let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
      ofFlat (tensorAxpy (1 : K) y.flat map x.flat map hmap) := rfl

instance instSub : Sub (Tensor X I) := ⟨fun x y =>
  let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
  ofFlat (tensorAxpy (-1 : K) y.flat map x.flat map hmap)⟩

theorem sub_def (x y : Tensor X I) :
    x - y =
      let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
      let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
      ofFlat (tensorAxpy (-1 : K) y.flat map x.flat map hmap) := rfl

instance instSMul : SMul K (Tensor X I) := ⟨fun s x =>
  let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
  ofFlat (tensorScal s x.flat map hmap)⟩

theorem smul_def (s : K) (x : Tensor X I) :
    s • x =
      let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
      let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
      ofFlat (tensorScal s x.flat map hmap) := rfl

instance instAxpy : Axpy K (Tensor X I) := ⟨fun a x y =>
  let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
  let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
  ofFlat (tensorAxpy a x.flat map y.flat map hmap)⟩

theorem axpy_def (a : K) (x y : Tensor X I) :
    Axpy.axpy a x y =
      let map : Layout h(nI * nX) h(nI * nX) := Layout.id h(nI * nX)
      let hmap : map.Injective := by simpa [map] using FinHTupleMap.injective_id h(nI * nX)
      ofFlat (tensorAxpy a x.flat map y.flat map hmap) := rfl

instance instAxpyNat : Axpy ℕ (Tensor X I) := ⟨fun n x y => Axpy.axpy (n : K) x y⟩

instance instAxpyInt : Axpy ℤ (Tensor X I) := ⟨fun n x y => Axpy.axpy (n : K) x y⟩

instance instNeg : Neg (Tensor X I) :=
  ⟨fun x => (-1 : K) • x⟩

theorem neg_def (x : Tensor X I) :
    -x = (-1 : K) • x := rfl

instance instAddMonoidOps : AddMonoidOps (Tensor X I) where
  nsmul n x := (n : K) • x

instance instAddGroupOps : AddGroupOps (Tensor X I) where
  zsmul n x := (n : K) • x

end Ring


section RCOps

/- `ROps R` comes first because `RCOps R K` takes its `FieldOps R`. Instance search still fixes
`R` from `K` first: `R` is an `outParam` of `RCOps`, and the `ROps R` goal waits for it. -/
variable {R : Type} [HasDefaultFlatRepr K Ks] [ROps R] [RCOps R K] [TensorRingOps Ks K]

/-- `rnorm x = sqrt (re ⟪x, x⟫)` with the computable sesquilinear `Inner K (Tensor X I)` (`dot`,
`VMul.lean`; `⟪x, x⟫` is real and nonnegative) and the real part `RCOps.re`; the square root is the
real scalar's `ROps.sqrt`. The single source of the tensor norm: the Mathlib norm is
`toReal (rnorm x)` (`Data/Tensor/Algebra/Lawful.lean`). -/
instance instRNorm : RNorm (Tensor X I) R where
  rnorm x := ROps.sqrt (RCOps.re (K := K) (inner K x x))

theorem rnorm_def (x : Tensor X I) :
    RNorm.rnorm x = ROps.sqrt (RCOps.re (K := K) (x.dot (R := K) x)) := rfl

instance instNormedAddMonoidOps : NormedAddMonoidOps R (Tensor X I) where

instance instNormedAddGroupOps : NormedAddGroupOps R (Tensor X I) where

end RCOps

end NumLean.Tensor
