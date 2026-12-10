/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import NumLean.Algebra.Module
public import NumLean.Algebra.Bridge.Algebra
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.LinAlg
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Tensor.Internal.RealAction
public import NumLean.Interface.Host.Internal.Complex64.RealAction

/-!
# Entry-wise tensor operations

`0`, `1`, `+`, `-`, `•`, `-·`, `axpy` on `Tensor X I`, computed on the flat storage through the
`TensorRingOps` kernels of the storage scalar `K`, the operation classes
`AddMonoidOps`, `AddGroupOps`, `NormedAddMonoidOps`, `NormedAddGroupOps`, and the norm
`rnormSq x = re ⟪x, x⟫`, `rnorm x = sqrt (rnormSq x)`. The definitional
equations (`zero_def`, `add_def`, …, `rnormSq_def`, `rnorm_def`) are in `Tensor/Algebra/OpsLemmas.lean`, in the
namespace `Tensor.Lemmas`. The normed instances are in `Tensor/Algebra/Normed.lean`.

The real action on complex tensors (here): `instSMulReal`, `instAxpyReal`, `instInnerReal` on tensors
stored in `Buffer K` for a complex pair `K` over `R`, and the `Complex64` versions `instSMulRealComplex64`,
`instAxpyRealComplex64`, `instInnerRealComplex64`.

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

open NumLean.Tensor.Lemmas

open Tensor TensorRingOps

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

instance instZero [Zero K] : Zero (Tensor X I) :=
  ⟨{ data := ArrayType.replicate (nI * nX) 0, size_data := ArrayType.size_replicate .. }⟩

instance instOne [One K] : One (Tensor X I) :=
  ⟨{ data := ArrayType.replicate (nI * nX) 1, size_data := ArrayType.size_replicate .. }⟩

section Ring

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

/-- `x + y` is `tensorAxpy 1 y x`: the left operand `x` is the output, updated in place when its
storage is exclusive. The order of the operands is reversed on purpose: `x₁ + x₂ + x₃` associates
as `(x₁ + x₂) + x₃`, so the left operand is usually a temporary. A shared operand is copied first
(one allocation). -/
instance instAdd : Add (Tensor X I) := ⟨fun x y =>
  ofFlat (tensorAxpy (1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
    (Layout.Lemmas.injective_id _))⟩

/-- `x - y` is `tensorAxpy (-1) y x`: like `x + y`, the left operand `x` is the output, updated in
place when its storage is exclusive; a shared operand is copied first (one allocation). -/
instance instSub : Sub (Tensor X I) := ⟨fun x y =>
  ofFlat (tensorAxpy (-1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
    (Layout.Lemmas.injective_id _))⟩

/-- `a • x` is `tensorScal a x`: it updates `x` in place when its storage is exclusive; a shared `x`
is copied first (one allocation). -/
instance instSMul : SMul K (Tensor X I) := ⟨fun s x =>
  ofFlat (tensorScal s x.flat (Layout.id h(nI * nX)) (Layout.Lemmas.injective_id _))⟩

/-- `Axpy.axpy a x y` is `tensorAxpy a x y`: it updates `y` in place when its storage is exclusive
(`x` is only read); a shared `y` is copied first (one allocation). -/
instance instAxpy : Axpy K (Tensor X I) := ⟨fun a x y =>
  ofFlat (tensorAxpy a x.flat (Layout.id h(nI * nX)) y.flat (Layout.id h(nI * nX))
    (Layout.Lemmas.injective_id _))⟩

instance instAxpyNat : Axpy ℕ (Tensor X I) := ⟨fun n x y => Axpy.axpy (n : K) x y⟩

instance instAxpyInt : Axpy ℤ (Tensor X I) := ⟨fun n x y => Axpy.axpy (n : K) x y⟩

/-- `-x` is `(-1) • x`, so it updates `x` in place when its storage is exclusive; a shared `x` is
copied first (one allocation). -/
instance instNeg : Neg (Tensor X I) :=
  ⟨fun x => (-1 : K) • x⟩

instance instAddMonoidOps : AddMonoidOps (Tensor X I) where
  nsmul n x := (n : K) • x

instance instAddGroupOps : AddGroupOps (Tensor X I) where
  zsmul n x := (n : K) • x

end Ring

section RCOps

/- `ROps R` comes first because `RCOps R K` takes its `FieldOps R`. Instance search still fixes
`R` from `K` first: `R` is an `outParam` of `RCOps`, and the `ROps R` goal waits for it. -/
variable {R : Type} [HasDefaultFlatRepr K Ks] [ROps R] [RCOps R K] [TensorRingOps Ks K]

/-- `rnormSq x = re ⟪x, x⟫` and `rnorm x = sqrt (rnormSq x)` with the computable sesquilinear
`Inner K (Tensor X I)` (`dot`, `Products.lean`; `⟪x, x⟫` is real and nonnegative) and the real part
`RCOps.re`; the square root is the real scalar's `ROps.sqrt`. At the float scalars `⟪x, x⟫` is the
compiled `dot` kernel of `TensorRingOps.tensorDot`, so both run one kernel. The single source of the tensor norm: the Mathlib norm is
`toReal (rnorm x)` (`Tensor/Algebra/Normed.lean`). -/
instance instRNorm : RNorm (Tensor X I) R where
  rnormSq x := RCOps.re (K := K) (inner K x x)
  rnorm x := ROps.sqrt (RCOps.re (K := K) (inner K x x))

instance instNormedAddMonoidOps : NormedAddMonoidOps R (Tensor X I) where

instance instNormedAddGroupOps : NormedAddGroupOps R (Tensor X I) where

end RCOps

end NumLean.Tensor

namespace NumLean.Tensor

/-! ### The real action on complex tensors

`SMul R`, `Axpy R` and `Inner R` on every tensor stored in `Buffer K` for a complex pair `K` over its
real scalar `R` (`Complex64` over `Float64`, `Complex32` over `Float32`), at low priority, and the
`Complex64` versions, chosen first. The loops are `Tensor.Internal.realScal`, `realAxpy`,
`realInner` (`Tensor/Internal/RealAction.lean`); the code of the `Complex64` versions of `SMul` and `Axpy` is the
dispatch to the compiled kernels, attached by `@[csimp]` in `Kernel/Host/CsimpSwaps.lean`. -/

section RealAction

variable {X : Type u} {I : Type v} {R K : Type} {nK nX nI : Nat} [ByteRepr K nK] [NeZero nK]
  [HasDefaultFlatRepr X (Buffer K)] [HasFlatRepr X (Buffer K) nX] [IndexType I nI]
  [FieldOps R] [RCOps R K] [ComplexPairOps R K]

/-- `r • x` scales every real component of the interleaved data by `r`. Low priority, so the
`Complex64` instance (`instSMulRealComplex64`) is chosen at `Buffer Complex64`. Like
`Tensor.instSMul`, it updates `x` in place when its storage is exclusive; a shared `x` is copied
first (one allocation). -/
instance (priority := low) instSMulReal : SMul R (Tensor X I) :=
  ⟨Internal.realScal⟩

/-- `axpy a x y = y + a • x`; like `Tensor.instAxpy` it updates `y` in place when its storage is
exclusive (`x` is only read); a shared `y` is copied first (one allocation). -/
instance (priority := low) instAxpyReal : Axpy R (Tensor X I) :=
  ⟨Internal.realAxpy⟩

/-- The real part of the sesquilinear complex `dot`: `∑ re x * re y + im x * im y`. -/
instance (priority := low) instInnerReal : Inner R (Tensor X I) :=
  ⟨Internal.realInner⟩

end RealAction

section RealActionComplex64

variable {X : Type u} {I : Type v} {nX nI : Nat}
  [HasDefaultFlatRepr X (Buffer Complex64)] [HasFlatRepr X (Buffer Complex64) nX] [IndexType I nI]

/-- `Tensor.instSMulReal` at `Buffer Complex64`. Its code is `Complex64.smulRealCode` (`@[csimp]`). -/
instance instSMulRealComplex64 : SMul Float64 (Tensor X I) :=
  ⟨Complex64.realScal⟩

/-- `Tensor.instAxpyReal` at `Buffer Complex64`; it mutates `y` when it can. Its code is `Complex64.axpyRealCode`
(`@[csimp]`). -/
instance instAxpyRealComplex64 : Axpy Float64 (Tensor X I) :=
  ⟨Complex64.realAxpy⟩

/-- `Tensor.instInnerReal` at `Buffer Complex64`. -/
instance instInnerRealComplex64 : Inner Float64 (Tensor X I) :=
  ⟨Complex64.realInner⟩

end RealActionComplex64

end NumLean.Tensor
