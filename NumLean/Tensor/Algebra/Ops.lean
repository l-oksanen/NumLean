module

public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import NumLean.Algebra.Module
public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Algebra.Products
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas

/-!
# Entry-wise tensor operations

`0`, `1`, `+`, `-`, `•`, `-·`, `axpy` on `Tensor X I`, computed on the flat storage through the
`TensorRingOps` kernels of the storage scalar `K` (`zero_def`, `add_def`, …), the operation classes
`AddMonoidOps`, `AddGroupOps`, `NormedAddMonoidOps`, `NormedAddGroupOps`, and the norm
`rnorm x = sqrt (re ⟪x, x⟫)` (`rnorm_def`). The normed instances are in `Tensor/Algebra/Normed.lean`.

`Tensor X I` is a module: in exact arithmetic (`[LawfulRingOps K] [LawfulTensorRingOps Ks K]`;
`[CommRing K]` for `Module`), `Tensor/Algebra/Module.lean` builds, with the entry laws
(`getElem_add`, `getElem_smul`, …):
* `instLawfulModuleOps : LawfulModuleOps K (Tensor X I)`
* `instLawfulAxpy : LawfulAxpy K (Tensor X I)`
* `instLawfulAddMonoidOps : LawfulAddMonoidOps (Tensor X I)`
* `instLawfulAddGroupOps : LawfulAddGroupOps (Tensor X I)`
* `instAddMonoid : AddCommMonoid (Tensor X I)`
* `instAddCommGroup : AddCommGroup (Tensor X I)`
* `instModule : Module K (Tensor X I)`
-/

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

/-- `x + y` is `tensorAxpy 1 y x`: the left operand `x` is the output, updated in place when its
storage is exclusive. The order of the operands is reversed on purpose: `x₁ + x₂ + x₃` associates
as `(x₁ + x₂) + x₃`, so the left operand is usually a temporary. A shared operand is copied first
(one allocation). -/
instance instAdd : Add (Tensor X I) := ⟨fun x y =>
  ofFlat (tensorAxpy (1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
    (Layout.injective_id _))⟩

theorem add_def (x y : Tensor X I) :
    x + y =
      ofFlat (tensorAxpy (1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
        (Layout.injective_id _)) := rfl

/-- `x - y` is `tensorAxpy (-1) y x`: like `x + y`, the left operand `x` is the output, updated in
place when its storage is exclusive; a shared operand is copied first (one allocation). -/
instance instSub : Sub (Tensor X I) := ⟨fun x y =>
  ofFlat (tensorAxpy (-1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
    (Layout.injective_id _))⟩

theorem sub_def (x y : Tensor X I) :
    x - y =
      ofFlat (tensorAxpy (-1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
        (Layout.injective_id _)) := rfl

/-- `a • x` is `tensorScal a x`: it updates `x` in place when its storage is exclusive; a shared `x`
is copied first (one allocation). -/
instance instSMul : SMul K (Tensor X I) := ⟨fun s x =>
  ofFlat (tensorScal s x.flat (Layout.id h(nI * nX)) (Layout.injective_id _))⟩

theorem smul_def (s : K) (x : Tensor X I) :
    s • x =
      ofFlat (tensorScal s x.flat (Layout.id h(nI * nX)) (Layout.injective_id _)) := rfl

/-- `Axpy.axpy a x y` is `tensorAxpy a x y`: it updates `y` in place when its storage is exclusive
(`x` is only read); a shared `y` is copied first (one allocation). -/
instance instAxpy : Axpy K (Tensor X I) := ⟨fun a x y =>
  ofFlat (tensorAxpy a x.flat (Layout.id h(nI * nX)) y.flat (Layout.id h(nI * nX))
    (Layout.injective_id _))⟩

theorem axpy_def (a : K) (x y : Tensor X I) :
    Axpy.axpy a x y =
      ofFlat (tensorAxpy a x.flat (Layout.id h(nI * nX)) y.flat (Layout.id h(nI * nX))
        (Layout.injective_id _)) := rfl

instance instAxpyNat : Axpy ℕ (Tensor X I) := ⟨fun n x y => Axpy.axpy (n : K) x y⟩

instance instAxpyInt : Axpy ℤ (Tensor X I) := ⟨fun n x y => Axpy.axpy (n : K) x y⟩

/-- `-x` is `(-1) • x`, so it updates `x` in place when its storage is exclusive; a shared `x` is
copied first (one allocation). -/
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
`Products.lean`; `⟪x, x⟫` is real and nonnegative) and the real part `RCOps.re`; the square root is the
real scalar's `ROps.sqrt`. The single source of the tensor norm: the Mathlib norm is
`toReal (rnorm x)` (`Tensor/Algebra/Normed.lean`). -/
instance instRNorm : RNorm (Tensor X I) R where
  rnorm x := ROps.sqrt (RCOps.re (K := K) (inner K x x))

theorem rnorm_def (x : Tensor X I) :
    RNorm.rnorm x = ROps.sqrt (RCOps.re (K := K) (x.dot (R := K) x)) := rfl

instance instNormedAddMonoidOps : NormedAddMonoidOps R (Tensor X I) where

instance instNormedAddGroupOps : NormedAddGroupOps R (Tensor X I) where

end RCOps

end NumLean.Tensor
