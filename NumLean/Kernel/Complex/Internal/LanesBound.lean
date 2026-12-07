/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Lanes
public import NumLean.Kernel.Ring.Internal.Reduce
public import NumLean.Rounding.Scalar
public import NumLean.Mathlib.Algebra.Star.StarIf
public import NumLean.Rounding.Internal.ComplexLoopBounds
public import NumLean.Kernel.Ring.Internal.ReduceBound
public import NumLean.Rounding.ScalarLemmas

/-!
# The error of a complex lane reduction

The complex lane reductions (`Complex/Lib/Lanes.lean`) compute on pairs, part by part: the real part of a sum of
lanes added by the halving tree is the real tree of the real parts of the lanes. So the error of each part is the
error of a real padded reduction (`Ring/Internal/ReduceBound.lean`), and the bound of the norm follows from the
bounds of the two parts. The values and the invariant (proof helpers, in the namespace `Cx`):

* `Cx.toC p`: **the complex number a pair represents**, `toReal (re p) + toReal (im p) i`;
* `Cx.Finite p`: both parts are finite;
* `Cx.ProdBound u κ m s S T`: **the invariant of a part of a sum of `m` unfused complex products**, computed `s`,
  exact `S`, with `T` the sum of the absolute values of the two real products of every term:
  `|s - S| ≤ γ (m + 1) T + loopUnderflow u κ m`, and all of them `0` when there is no product. A part of one
  product errs by `γ 2 T + κ` (`LawfulRoundingRCOps.re_mul_error_le`, with `κ = 2 (1 + u) η`), and an addition of
  the tree or of a lane adds one rounding: the family is kept by additions.

The theorems, in the namespace `Cx.Internal`, for a real scalar with `LawfulRoundingROps` where adding a zero is
exact (`AddZeroExact`); the bounds of the rounding law of `Cx.tensorRingOpsLanes`
(`Complex/Internal/LanesRounding.lean`) are built from the last ones:

* `ProdBound.add`, `ProdBound.addClosed`: the invariant of a part of a sum of unfused complex products is kept
  by additions;
* `re_laneAdd`, …, `im_laneMulAdd`, `re_reduce2`, `im_reduce2`: the parts of the lanes and of the two launches
  are the real lanes and the real two launches (`real2`) of the parts;
* `real2_bound`: the real two launches keep a family of invariants (`Reduce.Internal.groups_bound` for an
  abstract second stage);
* `mul_re_leaf`, `mul_im_leaf`: a part of one product `op(x) * y` has the invariant of one product;
* `toComplex_ofPair`, `isFinite_ofPair`, `toC_toPair`: pairs and scalars;
* `reduce2_sum_error_le`: **the two launches of a sum** of `n` pairs err, in norm, by at most
  `γ (n - 1) Σ ‖rdᵢ‖`, for every number of groups; `tree_sum_error_le`: the same for one tree (one group);
  `reduceL_sum_error_le`: the same for `reduceL` (one launch for one group, else two);
* `reduce2_dot_error_le`: **the two launches of a sum of `n` products** `op(xᵢ) * yᵢ` (unfused) err by at most
  `√2 γ (n + 1) Σ ‖xᵢ‖ ‖yᵢ‖ + cdotAbsErr R n`, for a complex scalar that computes on pairs with
  `LawfulRoundingRCOps`; `tree_dot_error_le`: the same bound for one tree over the lanes of the `n` products (a
  row of a matrix-vector product); `reduceL_dot_error_le`: the same for `reduceL`;
* `norm_affine_mul_error_le_of_approx`, `norm_scaled_mul_error_le_of_approx`: `α * D + β * y` and `α * D` for a
  computed `D` within that bound of `S` (any summation order).
-/

@[expose] public section

namespace NumLean.KernelLang.Cx

section Values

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

end Values

end NumLean.KernelLang.Cx

namespace NumLean.KernelLang.Cx.Internal

open NumLean.Tensor NumLean.Rounding NumLean.LawfulRoundingROps

variable {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R] {Rt : {r : Rank} → Shape r → Type}
  [SmallTensorOps R Rt]

/-! ### The invariant of a sum of products -/

/-- No product. -/
theorem ProdBound.zero {u κ : ℝ} : ProdBound u κ 0 0 0 0 :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, by simp, fun _ => by simp [loopUnderflow]⟩

/-- **An addition keeps the invariant of a part of a sum of unfused products**: the counts add. A product went
through its two roundings, those of the later products of its lane and those of the additions above; with
`m₁, m₂ ≥ 1` products on the two sides that is at most `m₁ + m₂ + 1`. -/
theorem ProdBound.add {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 ≤ κ) {m₁ m₂ : ℕ} {s₁ s₂ s S₁ S₂ T₁ T₂ : ℝ}
    (h₁ : ProdBound u κ m₁ s₁ S₁ T₁) (h₂ : ProdBound u κ m₂ s₂ S₂ T₂)
    (hs : |s - (s₁ + s₂)| ≤ u * |s₁ + s₂|) (hz₁ : s₁ = 0 → s = s₂) (hz₂ : s₂ = 0 → s = s₁) :
    ProdBound u κ (m₁ + m₂) s (S₁ + S₂) (T₁ + T₂) := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · obtain ⟨rfl, rfl, rfl⟩ := h₁.1 rfl
    rw [hz₁ rfl]
    simpa using h₂
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · obtain ⟨rfl, rfl, rfl⟩ := h₂.1 rfl
    rw [hz₂ rfl]
    simpa using h₁
  refine ⟨fun h => absurd h (by omega), (abs_add_le _ _).trans (add_le_add h₁.2.1 h₂.2.1), fun hv => ?_⟩
  have hT₁ : 0 ≤ T₁ := (abs_nonneg _).trans h₁.2.1
  have hT₂ : 0 ≤ T₂ := (abs_nonneg _).trans h₂.2.1
  have side : ∀ {m : ℕ} {a A T : ℝ}, 0 < m → m + 1 ≤ m₁ + m₂ → 0 ≤ T → ProdBound u κ m a A T →
      |a - A| ≤ gamma u (m + 1) * T + loopUnderflow u κ m ∧
      u * T + (1 + u) * (gamma u (m + 1) * T + loopUnderflow u κ m)
        ≤ gamma u (m₁ + m₂ + 1) * T + (1 + gamma u (m₁ + m₂ - 1)) * m * κ := by
    intro m a A T hm hle hT h
    have hvm2 : GammaValid u (m + 1 + 1) := hv.mono hu (by omega)
    have hvm1 : GammaValid u (m + 1) := hvm2.mono hu (Nat.le_succ _)
    have hvm : GammaValid u m := hvm1.mono hu (Nat.le_succ m)
    have hvM : GammaValid u (m₁ + m₂ - 1) := hv.mono hu (by omega)
    refine ⟨h.2.2 hvm1, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have g1 := gamma_succ hu hvm2
    have g2 := gamma_succ hu hvm
    have g3 : gamma u (j + 1 + 1 + 1) ≤ gamma u (m₁ + m₂ + 1) := gamma_mono hu (by omega) hv
    have g4 : gamma u (j + 1) ≤ gamma u (m₁ + m₂ - 1) := gamma_mono hu (by omega) hvM
    have hmκ : 0 ≤ ((j + 1 : ℕ) : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκ
    have c1 : u * T + (1 + u) * (gamma u (j + 1 + 1) * T) ≤ gamma u (m₁ + m₂ + 1) * T := by
      have : u * T + (1 + u) * (gamma u (j + 1 + 1) * T) = ((1 + gamma u (j + 1 + 1)) * (1 + u) - 1) * T := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (g1.trans g3) hT
    have c2 : (1 + u) * loopUnderflow u κ (j + 1) ≤ (1 + gamma u (m₁ + m₂ - 1)) * ((j + 1 : ℕ) : ℝ) * κ := by
      unfold loopUnderflow
      rw [Nat.add_sub_cancel]
      have e1 : (1 + u) * ((1 + gamma u j) * ((j + 1 : ℕ) : ℝ) * κ)
          = ((1 + gamma u j) * (1 + u)) * (((j + 1 : ℕ) : ℝ) * κ) := by ring
      have e2 : (1 + gamma u (m₁ + m₂ - 1)) * ((j + 1 : ℕ) : ℝ) * κ
          = (1 + gamma u (m₁ + m₂ - 1)) * (((j + 1 : ℕ) : ℝ) * κ) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) hmκ
    linarith
  obtain ⟨e₁, b₁⟩ := side hm₁ (by omega) hT₁ h₁
  obtain ⟨e₂, b₂⟩ := side hm₂ (by omega) hT₂ h₂
  have hab : |s₁ + s₂| ≤ T₁ + T₂ + (gamma u (m₁ + 1) * T₁ + loopUnderflow u κ m₁)
      + (gamma u (m₂ + 1) * T₂ + loopUnderflow u κ m₂) := by
    have h3 := abs_add_le (s₁ - S₁ + (s₂ - S₂)) (S₁ + S₂)
    have h4 := abs_add_le (s₁ - S₁) (s₂ - S₂)
    have h5 := abs_add_le S₁ S₂
    rw [show s₁ - S₁ + (s₂ - S₂) + (S₁ + S₂) = s₁ + s₂ by ring] at h3
    linarith [h₁.2.1, h₂.2.1]
  have h6 := abs_add_le (s - (s₁ + s₂)) ((s₁ - S₁) + (s₂ - S₂))
  have h7 := abs_add_le (s₁ - S₁) (s₂ - S₂)
  rw [show s - (s₁ + s₂) + (s₁ - S₁ + (s₂ - S₂)) = s - (S₁ + S₂) by ring] at h6
  have h8 := hs.trans (mul_le_mul_of_nonneg_left hab hu)
  unfold loopUnderflow at b₁ b₂ e₁ e₂ h8 ⊢
  push_cast
  linarith

/-- The invariants of a part of a sum of unfused products are kept by additions. -/
theorem ProdBound.addClosed {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 ≤ κ) : Reduce.Internal.AddClosed u (ProdBound u κ) :=
  ⟨ProdBound.zero, fun h₁ h₂ hs hz₁ hz₂ => ProdBound.add hu hκ h₁ h₂ hs hz₁ hz₂⟩

/-! ### The parts of the lanes and of the two launches -/

omit [ToReal R] [LawfulRoundingROps R] in
/-- The real part of a loop of `Cx.add` is the real loop of the real parts. -/
theorem re_forLoop_add (f : Int → SmallTensor R h(2)) (lo : Int) (a : SmallTensor R h(2)) : ∀ n : ℕ,
    re (forLoop lo n (fun i acc => add acc (f i)) a) = forLoop lo n (fun i acc => acc + re (f i)) (re a)
  | 0 => rfl
  | n + 1 => by
    rw [KernelLang.Lemmas.forLoop_succ, KernelLang.Lemmas.forLoop_succ, add, Lemmas.re_mk, re_forLoop_add f lo a n]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The imaginary part of a loop of `Cx.add` is the real loop of the imaginary parts. -/
theorem im_forLoop_add (f : Int → SmallTensor R h(2)) (lo : Int) (a : SmallTensor R h(2)) : ∀ n : ℕ,
    im (forLoop lo n (fun i acc => add acc (f i)) a) = forLoop lo n (fun i acc => acc + im (f i)) (im a)
  | 0 => rfl
  | n + 1 => by
    rw [KernelLang.Lemmas.forLoop_succ, KernelLang.Lemmas.forLoop_succ, add, Lemmas.im_mk, im_forLoop_add f lo a n]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The real part of the zero pair. -/
theorem re_zero : re (0 : SmallTensor R h(2)) = 0 := by rw [Lemmas.zero_eq, Lemmas.re_mk]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The imaginary part of the zero pair. -/
theorem im_zero : im (0 : SmallTensor R h(2)) = 0 := by rw [Lemmas.zero_eq, Lemmas.im_mk]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The real part of a lane of a sum is the real lane of the real parts. -/
theorem re_laneAdd (rd : Int → SmallTensor R h(2)) (n P p : Int) :
    re (laneAdd rd n P p) = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + re (rd (p + i * P))) 0 := by
  unfold laneAdd
  rw [re_forLoop_add (fun i => rd (p + i * P)), re_zero]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The imaginary part of a lane of a sum is the real lane of the imaginary parts. -/
theorem im_laneAdd (rd : Int → SmallTensor R h(2)) (n P p : Int) :
    im (laneAdd rd n P p) = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + im (rd (p + i * P))) 0 := by
  unfold laneAdd
  rw [im_forLoop_add (fun i => rd (p + i * P)), im_zero]

omit [ToReal R] [LawfulRoundingROps R] in
/-- A lane of a sum of products is the lane of the sum of the products. -/
theorem laneMulAdd_eq_laneAdd (a b : Int → SmallTensor R h(2)) (n P p : Int) :
    laneMulAdd a b n P p = laneAdd (fun e => mul (a e) (b e)) n P p := rfl

/-- **The two launches of a real reduction, as a function of the lane values**: the tree over the lanes of one
group that add the values of the `G` groups, each the tree over its `2 ^ 8` lanes. What each part of
`Cx.reduce2` is (`re_reduce2`, `im_reduce2`). -/
def real2 (G : ℕ) (lane : ℕ → R) : R :=
  Reduce.tree 8 (fun v => forLoop 0 (Reduce.laneCount (G : Int) ((2 ^ 8 : ℕ) : Int) (v : Int))
    (fun i acc => acc + Reduce.tree 8 (fun w => lane (((v : Int) + i * ((2 ^ 8 : ℕ) : Int)).toNat * 2 ^ 8 + w)) 8 0)
    0) 8 0

omit [ToReal R] [LawfulRoundingROps R] in
/-- The real part of the two launches on pairs is the two launches of the real parts of the lanes. -/
theorem re_reduce2 (G : ℕ) (lane : ℕ → SmallTensor R h(2)) :
    re (reduce2 G lane) = real2 G (fun p => re (lane p)) := by
  unfold reduce2 real2
  rw [Internal.re_tree]
  simp only [re_laneAdd, Internal.re_tree]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The imaginary part of the two launches on pairs is the two launches of the imaginary parts of the lanes. -/
theorem im_reduce2 (G : ℕ) (lane : ℕ → SmallTensor R h(2)) :
    im (reduce2 G lane) = real2 G (fun p => im (lane p)) := by
  unfold reduce2 real2
  rw [Internal.im_tree]
  simp only [im_laneAdd, Internal.im_tree]

/-- **The two launches of a real reduction keep a family of invariants**: lanes with the invariant of their
entries give the result the invariant of the `n` entries (`Reduce.Internal.groups_bound`, for the second stage
as a function). -/
theorem real2_bound {P : ℕ → ℝ → ℝ → ℝ → Prop} (h0 : AddZeroExact R)
    (hP : Reduce.Internal.AddClosed (unitRoundoff R) P) {G : ℕ} (hG : 0 < G) (n : ℕ) (lane : ℕ → R) (c : Int → ℕ) (τS τT : Int → ℝ)
    (hlane : ∀ p, p < G * 2 ^ 8 → ROps.IsFinite (lane p) →
      P (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)),
          c ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int)))
        (toReal (lane p))
        (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)),
          τS ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int)))
        (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)),
          τT ((p : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))))
    (hfin : ROps.IsFinite (real2 G lane)) :
    P (∑ i ∈ Finset.range n, c (i : Int)) (toReal (real2 G lane))
      (∑ i ∈ Finset.range n, τS (i : Int)) (∑ i ∈ Finset.range n, τT (i : Int)) := by
  let c2 : Int → ℕ := fun z => ∑ v ∈ Finset.range (2 ^ 8),
      ∑ k ∈ Finset.range (Reduce.laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((z.toNat * 2 ^ 8 + v : ℕ) : Int)),
        c (((z.toNat * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
  let S2 : Int → ℝ := fun z => ∑ v ∈ Finset.range (2 ^ 8),
      ∑ k ∈ Finset.range (Reduce.laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((z.toNat * 2 ^ 8 + v : ℕ) : Int)),
        τS (((z.toNat * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
  let T2 : Int → ℝ := fun z => ∑ v ∈ Finset.range (2 ^ 8),
      ∑ k ∈ Finset.range (Reduce.laneCount (n : Int) ((G * 2 ^ 8 : ℕ) : Int) ((z.toNat * 2 ^ 8 + v : ℕ) : Int)),
        τT (((z.toNat * 2 ^ 8 + v : ℕ) : Int) + (k : Int) * ((G * 2 ^ 8 : ℕ) : Int))
  let rd : Int → R := fun e => Reduce.tree 8 (fun w => lane (e.toNat * 2 ^ 8 + w)) 8 0
  have leaf : ∀ e : ℕ, e < G → ROps.IsFinite (rd (e : Int)) → P (c2 e) (toReal (rd (e : Int))) (S2 e) (T2 e) := by
    intro e he hfe
    simp only [rd, c2, S2, T2, Int.toNat_natCast] at hfe ⊢
    refine Reduce.Internal.tree_bound_sum h0 hP 8 _ _ _ _ (fun v hv hfv => hlane (e * 2 ^ 8 + v) ?_ hfv) hfe
    have h1 : (e + 1) * 2 ^ 8 ≤ G * 2 ^ 8 := Nat.mul_le_mul_right _ (by omega)
    omega
  have key := Reduce.Internal.lanes_tree_bound h0 hP G 8
    (fun v => forLoop 0 (Reduce.laneCount (G : Int) ((2 ^ 8 : ℕ) : Int) (v : Int))
      (fun i acc => acc + rd ((v : Int) + i * ((2 ^ 8 : ℕ) : Int))) 0) c2 S2 T2
    (fun v hv hfv => Reduce.Internal.laneLoop_bound h0 hP G (2 ^ 8) v hv rd c2 S2 T2 leaf hfv) hfin
  simp only [c2, S2, T2, Int.toNat_natCast] at key
  rw [Reduce.Internal.sum_groups_lanes_nat c n G hG, Reduce.Internal.sum_groups_lanes τS n G hG,
    Reduce.Internal.sum_groups_lanes τT n G hG] at key
  exact key

/-! ### From the parts to the norm -/

/-- A sum over `Finset.range n` is the sum of the list of its terms. -/
theorem sum_range_eq_list_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n : ℕ,
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_eq_list_sum f n, List.range_succ, List.map_append, List.sum_append]
    simp

omit [ROps R] [LawfulRoundingROps R] in
/-- The real part of the complex number of a pair. -/
theorem toC_re (p : SmallTensor R h(2)) : (toC p).re = toReal (re p) := rfl

omit [ROps R] [LawfulRoundingROps R] in
/-- The imaginary part of the complex number of a pair. -/
theorem toC_im (p : SmallTensor R h(2)) : (toC p).im = toReal (im p) := rfl

/-- **The two launches of a complex sum**: `‖fl(Σ rdᵢ) - Σ rdᵢ‖ ≤ γ (n - 1) Σ ‖rdᵢ‖` over the `n` entries, for
every number of groups. -/
theorem reduce2_sum_error_le (h0 : AddZeroExact R) {G : ℕ} (hG : 0 < G) (n : ℕ) (rd : Int → SmallTensor R h(2))
    (hfin : Finite (reduce2 G fun p => laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)))
    (hn : GammaValid (unitRoundoff R) (n - 1)) :
    ‖toC (reduce2 G fun p => laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int))
        - ∑ i ∈ Finset.range n, toC (rd (i : Int))‖
      ≤ gamma (unitRoundoff R) (n - 1) * ∑ i ∈ Finset.range n, ‖toC (rd (i : Int))‖ := by
  have hu := unitRoundoff_nonneg (R := R)
  obtain ⟨hre, him⟩ := hfin
  rw [re_reduce2] at hre
  rw [im_reduce2] at him
  have part : ∀ (pr : SmallTensor R h(2) → R),
      (∀ (n P p : Int), pr (laneAdd rd n P p)
        = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + pr (rd (p + i * P))) 0) →
      ROps.IsFinite (real2 G fun p => pr (laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int))) →
      |toReal (real2 G fun p => pr (laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)))
          - ∑ i ∈ Finset.range n, toReal (pr (rd (i : Int)))|
        ≤ gamma (unitRoundoff R) (n - 1) * ∑ i ∈ Finset.range n, |toReal (pr (rd (i : Int)))| := by
    intro pr hpr hf
    have key := real2_bound h0 (Reduce.Internal.SumBound.addClosed hu) hG n
      (fun p => pr (laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int))) (fun _ => 1)
      (fun e => toReal (pr (rd e))) (fun e => |toReal (pr (rd e))|)
      (fun p hp hfp => by
        simp only [hpr] at hfp ⊢
        exact Reduce.Internal.laneLoop_bound h0 (Reduce.Internal.SumBound.addClosed hu) n (G * 2 ^ 8) p hp
          (fun e => pr (rd e)) (fun _ => 1) (fun e => toReal (pr (rd e))) (fun e => |toReal (pr (rd e))|)
          (fun e _ _ => Reduce.Internal.SumBound.leaf _) hfp) hf
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at key
    exact key.2.2 hn
  have e1 := part re (re_laneAdd rd) hre
  have e2 := part im (im_laneAdd rd) him
  rw [← re_reduce2] at e1
  rw [← im_reduce2] at e2
  rw [sum_range_eq_list_sum, sum_range_eq_list_sum] at e1 e2 ⊢
  refine Complex.norm_le_mul_list_sum_norm_of_abs_le _ (gamma_nonneg hu hn) (List.range n)
    (fun i => toC (rd (i : Int))) ?_ ?_
  · simpa [Complex.re_list_sum, toC_re] using e1
  · simpa [Complex.im_list_sum, toC_im] using e2

/-- **One tree over the lanes of a complex sum** (one group of `2 ^ lg` lanes): `‖fl(Σ rdᵢ) - Σ rdᵢ‖ ≤
γ (n - 1) Σ ‖rdᵢ‖` over the `n` entries. -/
theorem tree_sum_error_le (h0 : AddZeroExact R) (n lg : ℕ) (rd : Int → SmallTensor R h(2))
    (hfin : Finite (tree lg (fun v => laneAdd rd (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)) lg 0))
    (hn : GammaValid (unitRoundoff R) (n - 1)) :
    ‖toC (tree lg (fun v => laneAdd rd (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)) lg 0)
        - ∑ i ∈ Finset.range n, toC (rd (i : Int))‖
      ≤ gamma (unitRoundoff R) (n - 1) * ∑ i ∈ Finset.range n, ‖toC (rd (i : Int))‖ := by
  have hu := unitRoundoff_nonneg (R := R)
  obtain ⟨hre, him⟩ := hfin
  rw [Internal.re_tree] at hre
  rw [Internal.im_tree] at him
  have part : ∀ (pr : SmallTensor R h(2) → R),
      (∀ (n P p : Int), pr (laneAdd rd n P p)
        = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + pr (rd (p + i * P))) 0) →
      ROps.IsFinite (Reduce.tree lg (fun v => pr (laneAdd rd (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int))) lg 0) →
      |toReal (Reduce.tree lg (fun v => pr (laneAdd rd (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int))) lg 0)
          - ∑ i ∈ Finset.range n, toReal (pr (rd (i : Int)))|
        ≤ gamma (unitRoundoff R) (n - 1) * ∑ i ∈ Finset.range n, |toReal (pr (rd (i : Int)))| := by
    intro pr hpr hf
    have key := Reduce.Internal.lanes_tree_bound h0 (Reduce.Internal.SumBound.addClosed hu) n lg
      (fun v => pr (laneAdd rd (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int))) (fun _ => 1)
      (fun e => toReal (pr (rd e))) (fun e => |toReal (pr (rd e))|)
      (fun v hv hfv => by
        simp only [hpr] at hfv ⊢
        exact Reduce.Internal.laneLoop_bound h0 (Reduce.Internal.SumBound.addClosed hu) n (2 ^ lg) v hv
          (fun e => pr (rd e)) (fun _ => 1) (fun e => toReal (pr (rd e))) (fun e => |toReal (pr (rd e))|)
          (fun e _ _ => Reduce.Internal.SumBound.leaf _) hfv) hf
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at key
    exact key.2.2 hn
  have e1 := part re (re_laneAdd rd) (by simpa only [re_laneAdd] using hre)
  have e2 := part im (im_laneAdd rd) (by simpa only [im_laneAdd] using him)
  rw [← Internal.re_tree] at e1
  rw [← Internal.im_tree] at e2
  rw [sum_range_eq_list_sum, sum_range_eq_list_sum] at e1 e2 ⊢
  refine Complex.norm_le_mul_list_sum_norm_of_abs_le _ (gamma_nonneg hu hn) (List.range n)
    (fun i => toC (rd (i : Int))) ?_ ?_
  · simpa [Complex.re_list_sum, toC_re] using e1
  · simpa [Complex.im_list_sum, toC_im] using e2

/-- **The launches of a complex sum** (`reduceL`: one tree for one group, else the two launches):
`‖fl(Σ rdᵢ) - Σ rdᵢ‖ ≤ γ (n - 1) Σ ‖rdᵢ‖` over the `n` entries, for every number of groups. -/
theorem reduceL_sum_error_le (h0 : AddZeroExact R) {G : ℕ} (hG : 0 < G) (n : ℕ) (rd : Int → SmallTensor R h(2))
    (hfin : Finite (reduceL G fun p => laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)))
    (hn : GammaValid (unitRoundoff R) (n - 1)) :
    ‖toC (reduceL G fun p => laneAdd rd (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int))
        - ∑ i ∈ Finset.range n, toC (rd (i : Int))‖
      ≤ gamma (unitRoundoff R) (n - 1) * ∑ i ∈ Finset.range n, ‖toC (rd (i : Int))‖ := by
  by_cases h1 : G = 1
  · subst h1
    simp only [reduceL, ↓reduceIte, Nat.one_mul] at hfin ⊢
    exact tree_sum_error_le h0 n 8 rd hfin hn
  · simp only [reduceL, h1, ↓reduceIte] at hfin ⊢
    exact reduce2_sum_error_le h0 hG n rd hfin hn

/-! ### One product -/

section Product

omit [ToReal R] [LawfulRoundingROps R] in
/-- The real part of a product of pairs is the real part of the product of their scalars. -/
theorem re_mul_eq (K : Type) [RCOps R K] [ComplexPairArith R K] (p q : SmallTensor R h(2)) : re (mul p q) = RCOps.re ((ofPair p : K) * ofPair q) := by
  rw [← Lemmas.ofPair_mul, ofPair, RCOps.re_make]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The imaginary part of a product of pairs is the imaginary part of the product of their scalars. -/
theorem im_mul_eq (K : Type) [RCOps R K] [ComplexPairArith R K] (p q : SmallTensor R h(2)) : im (mul p q) = RCOps.im ((ofPair p : K) * ofPair q) := by
  rw [← Lemmas.ofPair_mul, ofPair, ComplexPairOps.im_make]

/-- The complex number of a pair that is conjugated or not, when its imaginary part is finite. -/
theorem toC_conjIf (c : Bool) (p : SmallTensor R h(2)) (h : ROps.IsFinite (im p)) :
    toC (conjIf c p) = starIf c (toC p) := by
  cases c
  · rfl
  · apply Complex.ext
    · show toReal (re (conj p)) = _
      rw [conj, Lemmas.re_mk]
      rfl
    · show toReal (im (conj p)) = _
      rw [conj, Lemmas.im_mk, toReal_neg h]
      rfl

/-- A conjugated pair with a finite imaginary part has the imaginary part of the pair finite. -/
theorem isFinite_im_of_conjIf (c : Bool) (p : SmallTensor R h(2)) (h : ROps.IsFinite (im (conjIf c p))) :
    ROps.IsFinite (im p) := by
  cases c
  · exact h
  · have h' : ROps.IsFinite (im (conj p)) := h
    rwa [conj, Lemmas.im_mk, isFinite_neg] at h'

/-- **The real part of one product `op(x) * y` has the invariant of one product**, against the real part of
`starIf c (toC x) * toC y`. -/
theorem mul_re_leaf (K : Type) [RCOps R K] [LawfulRoundingRCOps K] [ComplexPairArith R K] (c : Bool) (x y : SmallTensor R h(2)) (hf : ROps.IsFinite (re (mul (conjIf c x) y))) :
    ProdBound (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) 1
      (toReal (re (mul (conjIf c x) y))) (starIf c (toC x) * toC y).re
      (|(toC x).re * (toC y).re| + |(toC x).im * (toC y).im|) := by
  rw [re_mul_eq K] at hf ⊢
  have hfx := (LawfulRoundingRCOps.isFinite_of_isFinite_re_mul _ _ hf).1.2
  rw [ofPair, ComplexPairOps.im_make] at hfx
  have hx := toC_conjIf c x (isFinite_im_of_conjIf c x hfx)
  have key := LawfulRoundingRCOps.re_mul_error_le (ofPair (conjIf c x) : K) (ofPair y) hf
  have hr : ∀ p : SmallTensor R h(2), RCOps.re (ofPair p : K) = re p := fun p => RCOps.re_make _ _
  have hi : ∀ p : SmallTensor R h(2), RCOps.im (ofPair p : K) = im p := fun p => ComplexPairOps.im_make _ _
  simp only [hr, hi] at key
  have e : (starIf c (toC x) * toC y).re
      = toReal (re (conjIf c x)) * toReal (re y) - toReal (im (conjIf c x)) * toReal (im y) := by
    rw [← hx, Complex.mul_re]; rfl
  have t : |(toC x).re * (toC y).re| + |(toC x).im * (toC y).im|
      = |toReal (re (conjIf c x)) * toReal (re y)| + |toReal (im (conjIf c x)) * toReal (im y)| := by
    have h1 : toReal (re (conjIf c x)) = (starIf c (toC x)).re := by rw [← hx]; rfl
    have h2 : toReal (im (conjIf c x)) = (starIf c (toC x)).im := by rw [← hx]; rfl
    rw [h1, h2]
    cases c <;> simp [toC_re, toC_im]
  rw [e, t]
  refine ⟨fun h => absurd h (by omega), abs_sub _ _, fun _ => ?_⟩
  simpa [loopUnderflow, gamma] using key

/-- **The imaginary part of one product `op(x) * y` has the invariant of one product**, against the imaginary
part of `starIf c (toC x) * toC y`. -/
theorem mul_im_leaf (K : Type) [RCOps R K] [LawfulRoundingRCOps K] [ComplexPairArith R K] (c : Bool) (x y : SmallTensor R h(2)) (hf : ROps.IsFinite (im (mul (conjIf c x) y))) :
    ProdBound (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) 1
      (toReal (im (mul (conjIf c x) y))) (starIf c (toC x) * toC y).im
      (|(toC x).re * (toC y).im| + |(toC x).im * (toC y).re|) := by
  rw [im_mul_eq K] at hf ⊢
  have hfx := (LawfulRoundingRCOps.isFinite_of_isFinite_im_mul _ _ hf).1.2
  rw [ofPair, ComplexPairOps.im_make] at hfx
  have hx := toC_conjIf c x (isFinite_im_of_conjIf c x hfx)
  have key := LawfulRoundingRCOps.im_mul_error_le (ofPair (conjIf c x) : K) (ofPair y) hf
  have hr : ∀ p : SmallTensor R h(2), RCOps.re (ofPair p : K) = re p := fun p => RCOps.re_make _ _
  have hi : ∀ p : SmallTensor R h(2), RCOps.im (ofPair p : K) = im p := fun p => ComplexPairOps.im_make _ _
  simp only [hr, hi] at key
  have e : (starIf c (toC x) * toC y).im
      = toReal (re (conjIf c x)) * toReal (im y) + toReal (im (conjIf c x)) * toReal (re y) := by
    rw [← hx, Complex.mul_im]; rfl
  have t : |(toC x).re * (toC y).im| + |(toC x).im * (toC y).re|
      = |toReal (re (conjIf c x)) * toReal (im y)| + |toReal (im (conjIf c x)) * toReal (re y)| := by
    have h1 : toReal (re (conjIf c x)) = (starIf c (toC x)).re := by rw [← hx]; rfl
    have h2 : toReal (im (conjIf c x)) = (starIf c (toC x)).im := by rw [← hx]; rfl
    rw [h1, h2]
    cases c <;> simp [toC_re, toC_im]
  rw [e, t]
  refine ⟨fun h => absurd h (by omega), abs_add_le _ _, fun _ => ?_⟩
  simpa [loopUnderflow, gamma] using key

/-- **From the two parts of a sum of `n` products to the norm**: parts within
`γ (n + 1) Σ (|a c| + |b d|) + loopUnderflow` of the parts of `Σ op(xᵢ) yᵢ` give the bound of the class. -/
theorem norm_of_prod_parts (n : ℕ) (c : Bool) (x y : Int → SmallTensor R h(2)) (z : ℂ)
    (hn : GammaValid (unitRoundoff R) (n + 2))
    (hre : |z.re - ∑ i ∈ Finset.range n, (starIf c (toC (x (i : Int))) * toC (y (i : Int))).re|
      ≤ gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n,
          (|(toC (x (i : Int))).re * (toC (y (i : Int))).re| + |(toC (x (i : Int))).im * (toC (y (i : Int))).im|)
        + loopUnderflow (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) n)
    (him : |z.im - ∑ i ∈ Finset.range n, (starIf c (toC (x (i : Int))) * toC (y (i : Int))).im|
      ≤ gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n,
          (|(toC (x (i : Int))).re * (toC (y (i : Int))).im| + |(toC (x (i : Int))).im * (toC (y (i : Int))).re|)
        + loopUnderflow (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) n) :
    ‖z - ∑ i ∈ Finset.range n, starIf c (toC (x (i : Int))) * toC (y (i : Int))‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n, ‖toC (x (i : Int))‖ * ‖toC (y (i : Int))‖
        + cdotAbsErr R n := by
  unfold cdotAbsErr
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  have hn1 : GammaValid (unitRoundoff R) (n + 1) := hn.mono hu (by omega)
  have hn0 : GammaValid (unitRoundoff R) (n - 1) := hn.mono hu (by omega)
  have hK : 0 ≤ 2 * (1 + unitRoundoff R) * underflowBound R := by positivity
  have hγ := gamma_nonneg hu hn1
  set D := loopUnderflow (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) n
  have hD : 0 ≤ D := loopUnderflow_nonneg hu hK hn0
  set T := ∑ i ∈ Finset.range n, ‖toC (x (i : Int))‖ * ‖toC (y (i : Int))‖
  have hT1 : ∑ i ∈ Finset.range n,
      (|(toC (x (i : Int))).re * (toC (y (i : Int))).re| + |(toC (x (i : Int))).im * (toC (y (i : Int))).im|) ≤ T :=
    Finset.sum_le_sum fun i _ =>
      Complex.abs_mul_add_abs_mul_le_norm_mul_norm (toC (x i)).re (toC (x i)).im (toC (y i)).re (toC (y i)).im
  have hT2 : ∑ i ∈ Finset.range n,
      (|(toC (x (i : Int))).re * (toC (y (i : Int))).im| + |(toC (x (i : Int))).im * (toC (y (i : Int))).re|) ≤ T :=
    Finset.sum_le_sum fun i _ => by
      have hswap : ‖(⟨(toC (y i)).im, (toC (y i)).re⟩ : ℂ)‖ = ‖toC (y (i : Int))‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, add_comm]
      rw [← hswap]
      exact Complex.abs_mul_add_abs_mul_le_norm_mul_norm (toC (x i)).re (toC (x i)).im (toC (y i)).im (toC (y i)).re
  have hP0 : 0 ≤ ∑ i ∈ Finset.range n,
      (|(toC (x (i : Int))).re * (toC (y (i : Int))).re| + |(toC (x (i : Int))).im * (toC (y (i : Int))).im|) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hQ0 : 0 ≤ ∑ i ∈ Finset.range n,
      (|(toC (x (i : Int))).re * (toC (y (i : Int))).im| + |(toC (x (i : Int))).im * (toC (y (i : Int))).re|) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hcn := Complex.norm_le_norm_add_norm_of_abs_le
    (z - ∑ i ∈ Finset.range n, starIf c (toC (x (i : Int))) * toC (y (i : Int)))
    (gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n,
      (|(toC (x (i : Int))).re * (toC (y (i : Int))).re| + |(toC (x (i : Int))).im * (toC (y (i : Int))).im|))
    (gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n,
      (|(toC (x (i : Int))).re * (toC (y (i : Int))).im| + |(toC (x (i : Int))).im * (toC (y (i : Int))).re|))
    D D (by positivity) (by positivity) hD hD
    (by rw [Complex.sub_re, Complex.re_sum]; exact hre)
    (by rw [Complex.sub_im, Complex.im_sum]; exact him)
  refine hcn.trans ?_
  rw [Complex.norm_mk_self hD]
  gcongr
  exact Complex.norm_mk_mul_le_sqrt_two_mul hγ hP0 hQ0 hT1 hT2

/-- The lane of a part of a sum of products `op(xₑ) * yₑ` has the invariant of its products. -/
theorem lane_prod_bound (h0 : AddZeroExact R) (c : Bool) (x y : Int → SmallTensor R h(2))
    (pr : SmallTensor R h(2) → R) (S T : Int → ℝ)
    (hpr : ∀ (a b : Int → SmallTensor R h(2)) (n P p : Int), pr (laneMulAdd a b n P p)
      = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + pr (mul (a (p + i * P)) (b (p + i * P)))) 0)
    (hleaf : ∀ e : Int, ROps.IsFinite (pr (mul (conjIf c (x e)) (y e))) →
      ProdBound (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R) 1
        (toReal (pr (mul (conjIf c (x e)) (y e)))) (S e) (T e))
    (n PP p : ℕ) (hp : p < PP)
    (hf : ROps.IsFinite (pr (laneMulAdd (fun e => conjIf c (x e)) y (n : Int) (PP : Int) (p : Int)))) :
    ProdBound (unitRoundoff R) (2 * (1 + unitRoundoff R) * underflowBound R)
      (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) (PP : Int) (p : Int)),
        (fun _ : Int => 1) ((p : Int) + (k : Int) * (PP : Int)))
      (toReal (pr (laneMulAdd (fun e => conjIf c (x e)) y (n : Int) (PP : Int) (p : Int))))
      (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) (PP : Int) (p : Int)), S ((p : Int) + (k : Int) * (PP : Int)))
      (∑ k ∈ Finset.range (Reduce.laneCount (n : Int) (PP : Int) (p : Int)), T ((p : Int) + (k : Int) * (PP : Int))) := by
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  rw [hpr] at hf ⊢
  exact Reduce.Internal.laneLoop_bound h0 (ProdBound.addClosed hu (by positivity)) n PP p hp
    (fun e => pr (mul (conjIf c (x e)) (y e))) (fun _ => 1) S T (fun e _ hfe => hleaf e hfe) hf

omit [ToReal R] [LawfulRoundingROps R] in
/-- The real part of a lane of a sum of products is the real lane of the real parts of the products. -/
theorem re_laneMulAdd (a b : Int → SmallTensor R h(2)) (n P p : Int) : re (laneMulAdd a b n P p)
    = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + re (mul (a (p + i * P)) (b (p + i * P)))) 0 := by
  rw [laneMulAdd_eq_laneAdd, re_laneAdd]

omit [ToReal R] [LawfulRoundingROps R] in
/-- The imaginary part of a lane of a sum of products is the real lane of the imaginary parts of the products. -/
theorem im_laneMulAdd (a b : Int → SmallTensor R h(2)) (n P p : Int) : im (laneMulAdd a b n P p)
    = forLoop 0 (Reduce.laneCount n P p) (fun i acc => acc + im (mul (a (p + i * P)) (b (p + i * P)))) 0 := by
  rw [laneMulAdd_eq_laneAdd, im_laneAdd]

end Product

/-- **The two launches of a complex sum of products** `op(xᵢ) * yᵢ` (`op` conjugates when `c` is set):
`‖fl(Σ op(xᵢ) yᵢ) - Σ op(xᵢ) yᵢ‖ ≤ √2 γ (n + 1) Σ ‖xᵢ‖ ‖yᵢ‖ + cdotAbsErr R n`, for every number of groups. `K`
is a complex scalar over `R` that computes on pairs: its rounding law of a product is what is used. -/
theorem reduce2_dot_error_le (K : Type) [RCOps R K] [LawfulRoundingRCOps K] [ComplexPairArith R K]
    (h0 : AddZeroExact R) {G : ℕ} (hG : 0 < G) (n : ℕ) (c : Bool) (x y : Int → SmallTensor R h(2))
    (hfin : Finite (reduce2 G fun p =>
      laneMulAdd (fun e => conjIf c (x e)) y (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    ‖toC (reduce2 G fun p => laneMulAdd (fun e => conjIf c (x e)) y (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int))
        - ∑ i ∈ Finset.range n, starIf c (toC (x (i : Int))) * toC (y (i : Int))‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n, ‖toC (x (i : Int))‖ * ‖toC (y (i : Int))‖
        + cdotAbsErr R n := by
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  have hκ : 0 ≤ 2 * (1 + unitRoundoff R) * underflowBound R := by positivity
  have hn1 : GammaValid (unitRoundoff R) (n + 1) := hn.mono hu (by omega)
  obtain ⟨hre, him⟩ := hfin
  rw [re_reduce2] at hre
  rw [im_reduce2] at him
  have e1 := real2_bound h0 (ProdBound.addClosed hu hκ) hG n _ (fun _ => 1)
    (fun e : Int => (starIf c (toC (x e)) * toC (y e)).re)
    (fun e : Int => |(toC (x e)).re * (toC (y e)).re| + |(toC (x e)).im * (toC (y e)).im|)
    (fun p hp hfp => lane_prod_bound h0 c x y re _ _ re_laneMulAdd
      (fun e hfe => mul_re_leaf K c (x e) (y e) hfe) n (G * 2 ^ 8) p hp hfp) hre
  have e2 := real2_bound h0 (ProdBound.addClosed hu hκ) hG n _ (fun _ => 1)
    (fun e : Int => (starIf c (toC (x e)) * toC (y e)).im)
    (fun e : Int => |(toC (x e)).re * (toC (y e)).im| + |(toC (x e)).im * (toC (y e)).re|)
    (fun p hp hfp => lane_prod_bound h0 c x y im _ _ im_laneMulAdd
      (fun e hfe => mul_im_leaf K c (x e) (y e) hfe) n (G * 2 ^ 8) p hp hfp) him
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at e1 e2
  rw [← re_reduce2] at e1
  rw [← im_reduce2] at e2
  exact norm_of_prod_parts n c x y _ hn (e1.2.2 hn1) (e2.2.2 hn1)

/-- **One tree over the lanes of a complex sum of products** (a row of a matrix-vector product): the lanes
`v, v + L, …` (`L = 2 ^ lg`) of the `n` products `op(xᵢ) * yᵢ`:
`‖fl(Σ op(xᵢ) yᵢ) - Σ op(xᵢ) yᵢ‖ ≤ √2 γ (n + 1) Σ ‖xᵢ‖ ‖yᵢ‖ + cdotAbsErr R n`. -/
theorem tree_dot_error_le (K : Type) [RCOps R K] [LawfulRoundingRCOps K] [ComplexPairArith R K]
    (h0 : AddZeroExact R) (n lg : ℕ) (c : Bool) (x y : Int → SmallTensor R h(2))
    (hfin : Finite (tree lg (fun v =>
      laneMulAdd (fun e => conjIf c (x e)) y (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)) lg 0))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    ‖toC (tree lg (fun v => laneMulAdd (fun e => conjIf c (x e)) y (n : Int) ((2 ^ lg : ℕ) : Int) (v : Int)) lg 0)
        - ∑ i ∈ Finset.range n, starIf c (toC (x (i : Int))) * toC (y (i : Int))‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n, ‖toC (x (i : Int))‖ * ‖toC (y (i : Int))‖
        + cdotAbsErr R n := by
  have hu := unitRoundoff_nonneg (R := R)
  have hη := underflowBound_nonneg (R := R)
  have hκ : 0 ≤ 2 * (1 + unitRoundoff R) * underflowBound R := by positivity
  have hn1 : GammaValid (unitRoundoff R) (n + 1) := hn.mono hu (by omega)
  obtain ⟨hre, him⟩ := hfin
  rw [Internal.re_tree] at hre
  rw [Internal.im_tree] at him
  have e1 := Reduce.Internal.lanes_tree_bound h0 (ProdBound.addClosed hu hκ) n lg _ (fun _ => 1)
    (fun e : Int => (starIf c (toC (x e)) * toC (y e)).re)
    (fun e : Int => |(toC (x e)).re * (toC (y e)).re| + |(toC (x e)).im * (toC (y e)).im|)
    (fun v hv hfv => lane_prod_bound h0 c x y re _ _ re_laneMulAdd
      (fun e hfe => mul_re_leaf K c (x e) (y e) hfe) n (2 ^ lg) v hv hfv) hre
  have e2 := Reduce.Internal.lanes_tree_bound h0 (ProdBound.addClosed hu hκ) n lg _ (fun _ => 1)
    (fun e : Int => (starIf c (toC (x e)) * toC (y e)).im)
    (fun e : Int => |(toC (x e)).re * (toC (y e)).im| + |(toC (x e)).im * (toC (y e)).re|)
    (fun v hv hfv => lane_prod_bound h0 c x y im _ _ im_laneMulAdd
      (fun e hfe => mul_im_leaf K c (x e) (y e) hfe) n (2 ^ lg) v hv hfv) him
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at e1 e2
  rw [← Internal.re_tree] at e1
  rw [← Internal.im_tree] at e2
  exact norm_of_prod_parts n c x y _ hn (e1.2.2 hn1) (e2.2.2 hn1)

/-- **The launches of a complex sum of products** (`reduceL`: one tree for one group, else the two launches):
the bound of `reduce2_dot_error_le`, for every number of groups. -/
theorem reduceL_dot_error_le (K : Type) [RCOps R K] [LawfulRoundingRCOps K] [ComplexPairArith R K]
    (h0 : AddZeroExact R) {G : ℕ} (hG : 0 < G) (n : ℕ) (c : Bool) (x y : Int → SmallTensor R h(2))
    (hfin : Finite (reduceL G fun p =>
      laneMulAdd (fun e => conjIf c (x e)) y (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int)))
    (hn : GammaValid (unitRoundoff R) (n + 2)) :
    ‖toC (reduceL G fun p => laneMulAdd (fun e => conjIf c (x e)) y (n : Int) ((G * 2 ^ 8 : ℕ) : Int) (p : Int))
        - ∑ i ∈ Finset.range n, starIf c (toC (x (i : Int))) * toC (y (i : Int))‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (n + 1) * ∑ i ∈ Finset.range n, ‖toC (x (i : Int))‖ * ‖toC (y (i : Int))‖
        + cdotAbsErr R n := by
  by_cases h1 : G = 1
  · subst h1
    simp only [reduceL, ↓reduceIte, Nat.one_mul] at hfin ⊢
    exact tree_dot_error_le K h0 n 8 c x y hfin hn
  · simp only [reduceL, h1, ↓reduceIte] at hfin ⊢
    exact reduce2_dot_error_le K h0 hG n c x y hfin hn

section Scalar

variable {K : Type} [RCOps R K] [LawfulRoundingRCOps K]

/-- `⌜z⌝` is the complex value `RCOps.toComplex z` of a scalar `z`. -/
local notation:max "⌜" z "⌝" => RCOps.toComplex z

omit [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The complex value of the scalar of a pair is the complex number of the pair. -/
theorem toComplex_ofPair [ComplexPairOps R K] (p : SmallTensor R h(2)) : RCOps.toComplex (ofPair p : K) = toC p := by
  unfold RCOps.toComplex ofPair toC
  rw [RCOps.re_make, ComplexPairOps.im_make]

omit [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The scalar of a pair is finite when the parts of the pair are. -/
theorem isFinite_ofPair [ComplexPairOps R K] (p : SmallTensor R h(2)) : RCOps.IsFinite (ofPair p : K) ↔ Finite p := by
  unfold RCOps.IsFinite ofPair Finite
  rw [RCOps.re_make, ComplexPairOps.im_make]

omit [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
/-- The complex number of the pair of a scalar is its complex value. -/
theorem toC_toPair (z : K) : toC (toPair z : SmallTensor R h(2)) = RCOps.toComplex z := by
  unfold RCOps.toComplex toC
  rw [Lemmas.re_toPair, Lemmas.im_toPair]

open NumLean.LawfulRoundingRCOps in
/-- `α * D` for an approximate `D`: `‖fl(α D) - α S‖ ≤ μ ‖α‖ (T + E) + κ + ‖α‖ E`, where `E` is the error bound of
`D`. -/
theorem norm_scaled_approx_error_le (D al : K) (S : ℂ) (T E : ℝ) (hST : ‖S‖ ≤ T)
    (hD : RCOps.IsFinite D → ‖⌜D⌝ - S‖ ≤ E) (hfin : RCOps.IsFinite (al * D))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    ‖⌜al * D⌝ - ⌜al⌝ * S‖ ≤ cmulRelErr R * ‖⌜al⌝‖ * (T + E) + cmulAbsErr R + ‖⌜al⌝‖ * E := by
  have hDE : ‖⌜D⌝ - S‖ ≤ E := hD (isFinite_of_isFinite_re_mul al D hfin.1).2
  refine (norm_mul_error_le_of_approx_right D al S hDE hfin hu2).trans ?_
  have hμ : 0 ≤ cmulRelErr R := cmulRelErr_nonneg hu2
  gcongr

open NumLean.LawfulRoundingRCOps in
/-- **`α * D + β * y` for a computed `D` that approximates `S`** within the bound of a sum of `N` complex products
(`‖D - S‖ ≤ √2 γ (N + 1) T + cdotAbsErr R N` when `D` is finite, with `‖S‖ ≤ T`): the bound of
`LawfulRoundingComplexTensorRingOps.tensorGemv_error_le`. `norm_affine_foldl_mul_error_le` for any summation
order. -/
theorem norm_affine_mul_error_le_of_approx (D al be y : K) (S : ℂ) (T : ℝ) (N : ℕ) (hST : ‖S‖ ≤ T)
    (hD : RCOps.IsFinite D → ‖RCOps.toComplex D - S‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (N + 1) * T + cdotAbsErr R N)
    (hfin : RCOps.IsFinite (al * D + be * y)) (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let γ := gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖RCOps.toComplex (al * D + be * y) - (RCOps.toComplex al * S + RCOps.toComplex be * RCOps.toComplex y)‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖RCOps.toComplex al‖ * T +
        ((1 + u) * (1 + μ) - 1) * ‖RCOps.toComplex be‖ * ‖RCOps.toComplex y‖ +
        (1 + u) * ((1 + μ) * ‖RCOps.toComplex al‖ * cdotAbsErr R N + 2 * κ) := by
  intro u γ μ κ
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg
  have hu2 : GammaValid u 2 := GammaValid.mono hu (by omega) hn
  have hfin' := hfin
  obtain ⟨hre, him⟩ := hfin'
  rw [LawfulRoundingRCOps.re_add] at hre
  rw [LawfulRoundingRCOps.im_add] at him
  have ⟨hre1, hre2⟩ := LawfulRoundingROps.isFinite_add hre
  have ⟨him1, him2⟩ := LawfulRoundingROps.isFinite_add him
  have h1 := norm_scaled_approx_error_le D al S T _ hST hD ⟨hre1, him1⟩ hu2
  have h2 : ‖⌜be * y⌝ - ⌜be⌝ * ⌜y⌝‖ ≤ μ * ‖⌜be⌝‖ * ‖⌜y⌝‖ + κ :=
    norm_mul_error_le be y ⟨hre2, him2⟩ hu2
  have h3 : ‖⌜al * D + be * y⌝ - (⌜al⌝ * S + ⌜be⌝ * ⌜y⌝)‖ ≤
      (1 + u) * (‖⌜al * D⌝ - ⌜al⌝ * S‖ + ‖⌜be * y⌝ - ⌜be⌝ * ⌜y⌝‖) + u * ‖⌜al⌝ * S + ⌜be⌝ * ⌜y⌝‖ :=
    norm_add_error_le_of_approx (al * D) (be * y) (⌜al⌝ * S) (⌜be⌝ * ⌜y⌝) hfin
  have h4 : ‖⌜al⌝ * S + ⌜be⌝ * ⌜y⌝‖ ≤ ‖⌜al⌝‖ * T + ‖⌜be⌝‖ * ‖⌜y⌝‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  refine h3.trans ?_
  have hm2 := mul_le_mul_of_nonneg_left h4 hu
  have hm3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith : 0 ≤ 1 + u)
  simp only [u, γ, μ, κ] at hm2 hm3 ⊢
  linarith

open NumLean.LawfulRoundingRCOps in
/-- **`α * D` for a computed `D` that approximates `S`** within the bound of a sum of `N` complex products: the
bound of `LawfulRoundingComplexTensorRingOps.tensorGemvNew_error_le`. `norm_scaled_foldl_mul_error_le` for any
summation order. -/
theorem norm_scaled_mul_error_le_of_approx (D al : K) (S : ℂ) (T : ℝ) (N : ℕ) (hST : ‖S‖ ≤ T)
    (hD : RCOps.IsFinite D → ‖RCOps.toComplex D - S‖
      ≤ Real.sqrt 2 * gamma (unitRoundoff R) (N + 1) * T + cdotAbsErr R N)
    (hfin : RCOps.IsFinite (al * D)) (hn : GammaValid (unitRoundoff R) (N + 2)) :
    let u := unitRoundoff R
    let γ := gamma u
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖RCOps.toComplex (al * D) - RCOps.toComplex al * S‖ ≤
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖RCOps.toComplex al‖ * T +
        (1 + u) * ((1 + μ) * ‖RCOps.toComplex al‖ * cdotAbsErr R N + 2 * κ) := by
  intro u γ μ κ
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg
  have hu2 : GammaValid u 2 := GammaValid.mono hu (by omega) hn
  have hn1 : GammaValid u (N + 1) := GammaValid.mono hu (by omega) hn
  have hn0 : GammaValid u (N - 1) := GammaValid.mono hu (by omega) hn
  have hμ : 0 ≤ μ := cmulRelErr_nonneg hu2
  have hκ : 0 ≤ κ := cmulAbsErr_nonneg
  have hγ : 0 ≤ γ (N + 1) := gamma_nonneg hu hn1
  have hDn : 0 ≤ cdotAbsErr R N := cdotAbsErr_nonneg hn0
  have hT : 0 ≤ T := (norm_nonneg S).trans hST
  have h1 := norm_scaled_approx_error_le D al S T _ hST hD hfin hu2
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have key :
      ((1 + u) * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) - 1) * ‖⌜al⌝‖ * T +
          (1 + u) * ((1 + μ) * ‖⌜al⌝‖ * cdotAbsErr R N + 2 * κ) -
        (μ * ‖⌜al⌝‖ * (T + (Real.sqrt 2 * γ (N + 1) * T + cdotAbsErr R N)) + κ +
          ‖⌜al⌝‖ * (Real.sqrt 2 * γ (N + 1) * T + cdotAbsErr R N)) =
      u * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) * ‖⌜al⌝‖ * T +
        u * (1 + μ) * ‖⌜al⌝‖ * cdotAbsErr R N + (1 + 2 * u) * κ := by
    ring
  have : 0 ≤ u * (1 + μ) * (1 + Real.sqrt 2 * γ (N + 1)) * ‖⌜al⌝‖ * T +
      u * (1 + μ) * ‖⌜al⌝‖ * cdotAbsErr R N + (1 + 2 * u) * κ := by
    positivity
  simp only [u, γ, μ, κ] at h1 key this ⊢
  linarith

end Scalar

end NumLean.KernelLang.Cx.Internal
