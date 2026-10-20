module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import NumLean.Interfaces.Algebra.Ring.Basic

@[expose] public section

namespace NumLean
namespace Interfaces
namespace Algebra

/-- Field operations. Decimal literals are a field (`OfScientific K` parent) so that generic code
uses the type's own literals (for `Float` the fast ones of `NumLean.Data.Scalars.FastLiterals`)
instead of Mathlib's `NNRatCast.toOfScientific`, which builds a `Rat` (with a gcd) and casts it. The
default is Mathlib's instance itself, so at Mathlib fields (ℝ, ℂ) the two agree definitionally;
`LawfulFieldOps.ofScientific_def` relates them in general. -/
@[hierarchy_graph algebra_ops]
class FieldOps (K : Type u) extends RingOps K, GroupOps K, NNRatCast K, RatCast K, OfScientific K where
  nnqsmul : ℚ≥0 → K → K
  qsmul : ℚ → K → K
  ofScientific m s e := @OfScientific.ofScientific K NNRatCast.toOfScientific m s e

-- above Mathlib's `NNRatCast.toOfScientific` (priority 1000), so that literals in generic code do
-- not depend on the order of declarations
attribute [instance 1100] FieldOps.toOfScientific

instance [inst : FieldOps K] : SMul ℚ≥0 K := ⟨inst.nnqsmul⟩
instance [inst : FieldOps K] : SMul ℚ K := ⟨inst.qsmul⟩

@[hierarchy_graph algebra_lawful]
class LawfulFieldOps (K : Type u) [FieldOps K] : Prop extends LawfulRingOps K where
  div_eq_mul_inv : ∀ a b : K, a / b = a * b⁻¹
  zpow_zero : ∀ a : K, GroupOps.zpow 0 a = 1
  zpow_succ : ∀ (n : Nat) (a : K), GroupOps.zpow (Int.ofNat n.succ) a =
    GroupOps.zpow (Int.ofNat n) a * a
  zpow_neg : ∀ (n : Nat) (a : K), GroupOps.zpow (Int.negSucc n) a =
    (GroupOps.zpow (Int.ofNat n.succ) a)⁻¹
  exists_pair_ne : ∃ x y : K, x ≠ y
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : K)⁻¹ = 0
  nnratCast_def : ∀ q : ℚ≥0, (NNRat.cast q : K) = Nat.cast q.num / Nat.cast q.den
  nnqsmul_def : ∀ (q : ℚ≥0) (a : K), FieldOps.nnqsmul q a = NNRat.cast q * a
  ratCast_def : ∀ q : ℚ, (Rat.cast q : K) = Int.cast q.num / Nat.cast q.den
  qsmul_def : ∀ (q : ℚ) (a : K), FieldOps.qsmul q a = Rat.cast q * a
  /-- Decimal literals are the casts of their rationals (Mathlib's `NNRatCast.toOfScientific`). -/
  ofScientific_def : ∀ (m : Nat) (s : Bool) (e : Nat),
    (OfScientific.ofScientific m s e : K) = @OfScientific.ofScientific K NNRatCast.toOfScientific m s e := by
    intros; rfl

end Algebra
end Interfaces
end NumLean
