/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.Ops

/-!
# Lemmas of the entry-wise tensor operations

The definitional equations of the operations of `Tensor/Algebra/Ops.lean`, in the namespace
`NumLean.Tensor.Lemmas`: `zero_def`, `one_def`, `add_def`, `sub_def`, `smul_def`, `axpy_def`,
`neg_def`, `rnormSq_def`, `rnorm_def`, and `flatEquiv_zero`.
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

open Tensor TensorRingOps

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

theorem zero_def [Zero K] :
    (0 : Tensor X I) =
      { data := ArrayType.replicate (nI * nX) 0, size_data := ArrayType.size_replicate .. } := rfl

@[simp]
theorem flatEquiv_zero [Zero K] : flatEquiv (0 : Tensor X I) = (0 : Fin (nI * nX) → K) := by
  funext k; simp [zero_def]

theorem one_def [One K] :
    (1 : Tensor X I) =
      { data := ArrayType.replicate (nI * nX) 1, size_data := ArrayType.size_replicate .. } := rfl

section Ring

variable [HasDefaultFlatRepr K Ks] [RingOps K] [Star K] [TensorRingOps Ks K]

theorem add_def (x y : Tensor X I) :
    x + y =
      ofFlat (tensorAxpy (1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
        (Layout.Lemmas.injective_id _)) := rfl

theorem sub_def (x y : Tensor X I) :
    x - y =
      ofFlat (tensorAxpy (-1 : K) y.flat (Layout.id h(nI * nX)) x.flat (Layout.id h(nI * nX))
        (Layout.Lemmas.injective_id _)) := rfl

theorem smul_def (s : K) (x : Tensor X I) :
    s • x =
      ofFlat (tensorScal s x.flat (Layout.id h(nI * nX)) (Layout.Lemmas.injective_id _)) := rfl

theorem axpy_def (a : K) (x y : Tensor X I) :
    Axpy.axpy a x y =
      ofFlat (tensorAxpy a x.flat (Layout.id h(nI * nX)) y.flat (Layout.id h(nI * nX))
        (Layout.Lemmas.injective_id _)) := rfl

theorem neg_def (x : Tensor X I) :
    -x = (-1 : K) • x := rfl

end Ring

section RCOps

/- `ROps R` comes first because `RCOps R K` takes its `FieldOps R`. Instance search still fixes
`R` from `K` first: `R` is an `outParam` of `RCOps`, and the `ROps R` goal waits for it. -/
variable {R : Type} [HasDefaultFlatRepr K Ks] [ROps R] [RCOps R K] [TensorRingOps Ks K]

theorem rnormSq_def (x : Tensor X I) :
    RNorm.rnormSq x = RCOps.re (K := K) (x.dot (R := K) x) := rfl

theorem rnorm_def (x : Tensor X I) :
    RNorm.rnorm x = ROps.sqrt (RCOps.re (K := K) (x.dot (R := K) x)) := rfl

end RCOps

end NumLean.Tensor.Lemmas
