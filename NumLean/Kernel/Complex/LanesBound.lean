module

public import NumLean.Kernel.Complex.Lib.Lanes
public import NumLean.Kernel.Ring.ReduceBound
public import NumLean.Rounding.Scalar

/-!
# The error of a complex lane reduction: the values and the invariant

The complex lane reductions (`Complex/Lib/Lanes.lean`) compute on pairs, part by part: the real part of a sum
of lanes added by the halving tree is the real tree of the real parts of the lanes. So the error of each part is
the error of a real padded reduction (`Ring/ReduceBound.lean`), and the bound of the norm follows from the bounds
of the two parts.

* `Cx.toC p`: **the complex number a pair represents**, `toReal (re p) + toReal (im p) i`;
* `Cx.Finite p`: both parts are finite;
* `Cx.ProdBound u κ m s S T`: **the invariant of a part of a sum of `m` unfused complex products**, computed `s`,
  exact `S`, with `T` the sum of the absolute values of the two real products of every term:
  `|s - S| ≤ γ (m + 1) T + loopUnderflow u κ m`, and all of them `0` when there is no product. A part of one
  product errs by `γ 2 T + κ` (`LawfulRoundingRCOps.re_mul_error_le`, with `κ = 2 (1 + u) η`), and an addition of
  the tree or of a lane adds one rounding: the family is kept by additions
  (`Cx.Internal.ProdBound.addClosed`, `Complex/Internal/LanesBound.lean`).

The theorems are listed in `Complex/LanesBoundLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx

open NumLean.Tensor NumLean.Rounding

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The complex number a pair represents**: `toReal (re p) + toReal (im p) i`. -/
noncomputable def toC [ToReal R] (p : SmallTensor R h(2)) : ℂ := ⟨toReal (re p), toReal (im p)⟩

/-- Both parts of the pair are finite. -/
def Finite (p : SmallTensor R h(2)) : Prop := ROps.IsFinite (re p) ∧ ROps.IsFinite (im p)

/-- The invariant of a part `s` of a computed sum of `m` unfused complex products, with the exact value `S` and
the sum `T` of the absolute values of the real products: `|s - S| ≤ γ (m + 1) T + (1 + γ (m - 1)) m κ` (whenever
`(m + 1) u < 1`), `|S| ≤ T`, and with no product all three are `0`. -/
def ProdBound (u κ : ℝ) (m : ℕ) (s S T : ℝ) : Prop :=
  (m = 0 → s = 0 ∧ S = 0 ∧ T = 0) ∧ |S| ≤ T ∧
    (GammaValid u (m + 1) → |s - S| ≤ gamma u (m + 1) * T + loopUnderflow u κ m)

end NumLean.KernelLang.Cx
