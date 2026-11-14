module

public import NumLean.Rounding.Interface
public import NumLean.Rounding.ComplexInterface
public import NumLean.Rounding.ScalarLemmas

@[expose] public section

/-!
# Lemmas on the kernel bounds of `TensorRingOps`

`tensorDot_id_error_le` for the classes `LawfulRoundingTensorRingOps` (`NumLean/Rounding/Interface.lean`)
and `LawfulRoundingComplexTensorRingOps` (`NumLean/Rounding/ComplexInterface.lean`): the
`tensorDot_error_le` bound at the identity layouts of two vectors, with the sums over `Fin N`.
-/

namespace NumLean

open Tensor IndexType

namespace LawfulRoundingTensorRingOps

variable {Ks : Type} {R : Type} [ROps R] [ToReal R] [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
  [TensorRingOps Ks R] [LawfulRoundingTensorRingOps Ks R]

/-- `tensorDot_error_le` at the identity layouts of two vectors `Tensor R (Fin N)`, with sums over
`Fin N` of the entries:
`|fl(Σ xₖ yₖ) - Σ xₖ yₖ| ≤ γ N Σ |xₖ yₖ| + loopUnderflow u η N`. -/
theorem tensorDot_id_error_le {N : Nat} (xs ys : Tensor R (Fin N)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    let p := fun k : Fin N => toReal xs[k] * toReal ys[k]
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ k : Fin N, p k| ≤ γ N * ∑ k : Fin N, |p k| + Rounding.loopUnderflow u η N := by
  intro u η γ s p hfin hn
  have hnum : (h(N) : Shape _).numel = N := by simp
  have hd := tensorDot_error_le (Ks := Ks) (R := R) xs (Layout.id h(N)) ys (Layout.id h(N))
    hfin (by rwa [hnum])
  simp only at hd
  rw [Tensor.sum_id_atLayout xs ys fun a b => toReal a * toReal b,
    Tensor.sum_id_atLayout xs ys fun a b => |toReal a * toReal b|, hnum] at hd
  exact hd

end LawfulRoundingTensorRingOps

namespace LawfulRoundingComplexTensorRingOps

variable {Ks : Type} {K : Type} {R : outParam Type} [ROps R] [ToReal R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] [LawfulRoundingComplexTensorRingOps Ks K]

/-- `tensorDot_error_le` at the identity layouts of two vectors `Tensor K (Fin N)`, with sums over
`Fin N` of the entries: `‖fl(Σ conj xₖ yₖ) - Σ conj x̃ₖ ỹₖ‖ ≤ √2 γ(N+1) Σ ‖x̃ₖ‖ ‖ỹₖ‖ + cdotAbsErr R N`,
where `z̃ = RCOps.toComplex z`. -/
theorem tensorDot_id_error_le {N : Nat} (xs ys : Tensor K (Fin N)) :
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    let x' := fun k : Fin N => RCOps.toComplex xs[k]
    let y' := fun k : Fin N => RCOps.toComplex ys[k]
    RCOps.IsFinite s → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex s - ∑ k : Fin N, (starRingEnd ℂ) (x' k) * y' k‖ ≤
      Real.sqrt 2 * γ (N + 1) * ∑ k : Fin N, ‖x' k‖ * ‖y' k‖ + cdotAbsErr R N := by
  intro u γ s x' y' hfin hn
  have hnum : (h(N) : Shape _).numel = N := by simp
  have hd := tensorDot_error_le (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    hfin (by rwa [hnum])
  simp only at hd
  rw [Tensor.sum_id_atLayout xs ys fun a b =>
        (starRingEnd ℂ) (RCOps.toComplex a) * RCOps.toComplex b,
    Tensor.sum_id_atLayout xs ys fun a b => ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖,
    hnum] at hd
  exact hd

end LawfulRoundingComplexTensorRingOps

end NumLean
