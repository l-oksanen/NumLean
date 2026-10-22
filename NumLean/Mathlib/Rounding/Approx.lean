module

public import NumLean.Mathlib.Rounding.SumOrders
@[expose] public section

/-!
# Composing error bounds

Error propagation through one more rounded operation when an operand is already approximate,
and summation of approximate terms in any order (`SumTree.eval_error_le_of_approx`).
-/

namespace NumLean.Rounding


variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

/-- `â + b` with `|â - x| ≤ E`. -/
theorem add_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (a + b)) :
    |toReal (a + b) - (x + toReal b)| ≤ (1 + u) * E + u * |x + toReal b| := by
  have h1 := hR.add_error_le h
  have hu := hR.u_nonneg
  have h2 : |toReal a + toReal b| ≤ |x + toReal b| + E := by
    have := abs_add_le (toReal a - x) (x + toReal b)
    rw [show toReal a - x + (x + toReal b) = toReal a + toReal b by ring] at this
    linarith
  have h3 := abs_add_le (toReal (a + b) - (toReal a + toReal b)) (toReal a - x)
  rw [show toReal (a + b) - (toReal a + toReal b) + (toReal a - x) = toReal (a + b) - (x + toReal b)
    by ring] at h3
  nlinarith

/-- `b + â` with `|â - x| ≤ E`. -/
theorem add_error_le_of_approx_right (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (b + a)) :
    |toReal (b + a) - (toReal b + x)| ≤ (1 + u) * E + u * |toReal b + x| := by
  have h1 := hR.add_error_le h
  have hu := hR.u_nonneg
  have h2 : |toReal b + toReal a| ≤ |toReal b + x| + E := by
    have := abs_add_le (toReal a - x) (toReal b + x)
    rw [show toReal a - x + (toReal b + x) = toReal b + toReal a by ring] at this
    linarith
  have h3 := abs_add_le (toReal (b + a) - (toReal b + toReal a)) (toReal a - x)
  rw [show toReal (b + a) - (toReal b + toReal a) + (toReal a - x) = toReal (b + a) - (toReal b + x)
    by ring] at h3
  nlinarith

/-- `â * b` with `|â - x| ≤ E`. -/
theorem mul_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (a * b)) :
    |toReal (a * b) - x * toReal b| ≤ (1 + u) * |toReal b| * E + u * |x * toReal b| + η := by
  have h1 := hR.mul_error_le h
  have hu := hR.u_nonneg
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  have hd : |toReal a * toReal b - x * toReal b| ≤ |toReal b| * E := by
    rw [← sub_mul, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have h2 : |toReal a * toReal b| ≤ |x * toReal b| + |toReal b| * E := by
    have := abs_add_le (toReal a * toReal b - x * toReal b) (x * toReal b)
    rw [show toReal a * toReal b - x * toReal b + x * toReal b = toReal a * toReal b by ring] at this
    linarith
  have h3 := abs_add_le (toReal (a * b) - toReal a * toReal b) (toReal a * toReal b - x * toReal b)
  rw [show toReal (a * b) - toReal a * toReal b + (toReal a * toReal b - x * toReal b)
    = toReal (a * b) - x * toReal b by ring] at h3
  have : u * |toReal a * toReal b| ≤ u * (|x * toReal b| + |toReal b| * E) :=
    mul_le_mul_of_nonneg_left h2 hu
  nlinarith [abs_nonneg (toReal b)]

/-- `b * â` with `|â - x| ≤ E`. -/
theorem mul_error_le_of_approx_right (hR : IsRoundingModel toReal IsFinite u η)
    {a b : R} {x E : ℝ} (ha : |toReal a - x| ≤ E) (h : IsFinite (b * a)) :
    |toReal (b * a) - toReal b * x| ≤ (1 + u) * |toReal b| * E + u * |toReal b * x| + η := by
  have h1 := hR.mul_error_le h
  have hu := hR.u_nonneg
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  have hd : |toReal b * toReal a - toReal b * x| ≤ |toReal b| * E := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have h2 : |toReal b * toReal a| ≤ |toReal b * x| + |toReal b| * E := by
    have := abs_add_le (toReal b * toReal a - toReal b * x) (toReal b * x)
    rw [show toReal b * toReal a - toReal b * x + toReal b * x = toReal b * toReal a by ring] at this
    linarith
  have h3 := abs_add_le (toReal (b * a) - toReal b * toReal a) (toReal b * toReal a - toReal b * x)
  rw [show toReal (b * a) - toReal b * toReal a + (toReal b * toReal a - toReal b * x)
    = toReal (b * a) - toReal b * x by ring] at h3
  have : u * |toReal b * toReal a| ≤ u * (|toReal b * x| + |toReal b| * E) :=
    mul_le_mul_of_nonneg_left h2 hu
  nlinarith [abs_nonneg (toReal b)]

/-- One more `α * â + β * y` step on an approximate `â`. -/
theorem affine_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {α β a y : R} {x E : ℝ} (ha : |toReal a - x| ≤ E)
    (hfin : IsFinite (α * a + β * y)) :
    |toReal (α * a + β * y) - (toReal α * x + toReal β * toReal y)|
      ≤ (1 + u) ^ 2 * |toReal α| * E
        + ((1 + u) ^ 2 - 1) * (|toReal α * x| + |toReal β * toReal y|) + 2 * (1 + u) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  have hE : 0 ≤ E := le_trans (abs_nonneg _) ha
  obtain ⟨hp, hq⟩ := hR.isFinite_add hfin
  have ep := mul_error_le_of_approx_right hR ha hp
  have eq := hR.mul_error_le hq
  -- p + q with both approximate
  have hr := hR.add_error_le hfin
  set p := toReal (α * a); set q := toReal (β * y)
  set A := toReal α * x; set B := toReal β * toReal y
  have hpq : |p + q| ≤ |A| + |B| + ((1 + u) * |toReal α| * E + u * |A| + η)
      + (u * |B| + η) := by
    have := abs_add_le (p - A) (q - B); have := abs_add_le (p - A + (q - B)) (A + B)
    have := abs_add_le A B
    rw [show p - A + (q - B) + (A + B) = p + q by ring] at *
    linarith
  have htot : |toReal (α * a + β * y) - (A + B)|
      ≤ |toReal (α * a + β * y) - (p + q)| + |p - A| + |q - B| := by
    have := abs_add_le (toReal (α * a + β * y) - (p + q)) ((p - A) + (q - B))
    have := abs_add_le (p - A) (q - B)
    rw [show toReal (α * a + β * y) - (p + q) + (p - A + (q - B))
      = toReal (α * a + β * y) - (A + B) by ring] at *
    linarith
  have hA : |A| ≤ |A| := le_rfl
  have : u * |p + q| ≤ u * (|A| + |B| + ((1 + u) * |toReal α| * E + u * |A| + η)
      + (u * |B| + η)) := mul_le_mul_of_nonneg_left hpq hu
  nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg (toReal α), mul_nonneg (abs_nonneg (toReal α)) hE]

namespace SumTree

variable {α : Type*}

/-- **Summing approximate terms in any order.** Leaves are computed values `f a` approximating
`g a` within `ε a`. -/
theorem eval_error_le_of_approx (hR : IsRoundingModel toReal IsFinite u η)
    {f : α → R} (g ε : α → ℝ) (t : SumTree α)
    (hleaf : t.All fun a => IsFinite (f a) → |toReal (f a) - g a| ≤ ε a)
    (hfin : IsFinite (t.eval f)) (hd : (t.depth : ℝ) * u < 1) :
    |toReal (t.eval f) - t.sumLeaves g|
      ≤ gamma (u) t.depth * t.sumLeaves (fun a => |g a| + ε a) + t.sumLeaves ε := by
  have hu := hR.u_nonneg
  have hγ := gamma_nonneg hu hd
  have hleaf' : t.All fun a => |toReal (f a) - g a| ≤ ε a :=
    by
      have := all_isFinite hR hfin
      induction t with
      | leaf a => exact hleaf this
      | node l r ihl ihr =>
        obtain ⟨hl, hr⟩ := hR.isFinite_add hfin
        exact ⟨ihl hleaf.1 hl (natCast_mul_lt_one_of_le hu (by simp [depth]; omega) hd)
            (gamma_nonneg hu (natCast_mul_lt_one_of_le hu (by simp [depth]; omega) hd)) this.1,
          ihr hleaf.2 hr (natCast_mul_lt_one_of_le hu (by simp [depth]; omega) hd)
            (gamma_nonneg hu (natCast_mul_lt_one_of_le hu (by simp [depth]; omega) hd)) this.2⟩
  have hsum := eval_error_le hR t hfin hd
  have hdiff : |t.sumLeaves (fun a => toReal (f a)) - t.sumLeaves g| ≤ t.sumLeaves ε := by
    rw [← sumLeaves_sub]
    exact (abs_sumLeaves_le _ t).trans (sumLeaves_mono hleaf')
  have habs : t.sumLeaves (fun a => |toReal (f a)|) ≤ t.sumLeaves (fun a => |g a| + ε a) := by
    refine sumLeaves_mono (hleaf'.imp fun a h => ?_)
    have := abs_sub_abs_le_abs_sub (toReal (f a)) (g a)
    linarith
  calc |toReal (t.eval f) - t.sumLeaves g|
      ≤ |toReal (t.eval f) - t.sumLeaves (fun a => toReal (f a))|
          + |t.sumLeaves (fun a => toReal (f a)) - t.sumLeaves g| := abs_sub_le _ _ _
    _ ≤ gamma (u) t.depth * t.sumLeaves (fun a => |g a| + ε a) + t.sumLeaves ε := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left habs hγ)

end SumTree

/-- `fl(fl(pq) - fl(rs))` (the real part of a complex product): error at most
`γ₂ (|pq| + |rs|) + 2 (1 + u) η`. -/
theorem IsRoundingModel.mul_sub_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {p q r s : R} (h : IsFinite (p * q - r * s)) (hu2 : (2 : ℝ) * u < 1) :
    |toReal (p * q - r * s) - (toReal p * toReal q - toReal r * toReal s)|
      ≤ gamma u 2 * (|toReal p * toReal q| + |toReal r * toReal s|) + 2 * (1 + u) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  obtain ⟨h1, h2⟩ := hR.isFinite_sub h
  have e1 := hR.mul_error_le h1
  have e2 := hR.mul_error_le h2
  have e3 := hR.sub_error_le h
  have hγ := gamma_add_two (k := 0) hu (by simpa using hu2)
  simp only [gamma_zero, add_zero, mul_one, zero_add] at hγ
  set A := toReal p * toReal q
  set B := toReal r * toReal s
  set F := toReal (p * q)
  set G := toReal (r * s)
  have t1 : |F - G| ≤ |A| + |B| + (u * |A| + η) + (u * |B| + η) := by
    have := abs_sub (F - A) (G - B)
    have := abs_sub_le F A G
    calc |F - G| = |(F - A) - (G - B) + (A - B)| := by ring_nf
      _ ≤ |F - A| + |G - B| + (|A| + |B|) := by
          refine (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
      _ ≤ _ := by linarith
  have t2 : |toReal (p * q - r * s) - (A - B)| ≤
      u * |F - G| + (u * |A| + η) + (u * |B| + η) := by
    calc |toReal (p * q - r * s) - (A - B)|
        = |(toReal (p * q - r * s) - (F - G)) + ((F - A) - (G - B))| := by ring_nf
      _ ≤ |toReal (p * q - r * s) - (F - G)| + (|F - A| + |G - B|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ _ := by linarith
  have t3 : u * |F - G| ≤ u * (|A| + |B| + (u * |A| + η) + (u * |B| + η)) :=
    mul_le_mul_of_nonneg_left t1 hu
  have c1 : ((1 + u) ^ 2 - 1) * (|A| + |B|) ≤ gamma u 2 * (|A| + |B|) :=
    mul_le_mul_of_nonneg_right hγ (by positivity)
  nlinarith [abs_nonneg A, abs_nonneg B]

/-- `fl(fl(pq) + fl(rs))` (the imaginary part of a complex product): error at most
`γ₂ (|pq| + |rs|) + 2 (1 + u) η`. -/
theorem IsRoundingModel.mul_add_mul_error_le (hR : IsRoundingModel toReal IsFinite u η)
    {p q r s : R} (h : IsFinite (p * q + r * s)) (hu2 : (2 : ℝ) * u < 1) :
    |toReal (p * q + r * s) - (toReal p * toReal q + toReal r * toReal s)|
      ≤ gamma u 2 * (|toReal p * toReal q| + |toReal r * toReal s|) + 2 * (1 + u) * η := by
  have hu := hR.u_nonneg
  have hη := hR.η_nonneg
  obtain ⟨h1, h2⟩ := hR.isFinite_add h
  have e1 := hR.mul_error_le h1
  have e2 := hR.mul_error_le h2
  have e3 := hR.add_error_le h
  have hγ := gamma_add_two (k := 0) hu (by simpa using hu2)
  simp only [gamma_zero, add_zero, mul_one, zero_add] at hγ
  set A := toReal p * toReal q
  set B := toReal r * toReal s
  set F := toReal (p * q)
  set G := toReal (r * s)
  have t1 : |F + G| ≤ |A| + |B| + (u * |A| + η) + (u * |B| + η) := by
    calc |F + G| = |(F - A) + (G - B) + (A + B)| := by ring_nf
      _ ≤ |F - A| + |G - B| + (|A| + |B|) :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ _ := by linarith
  have t2 : |toReal (p * q + r * s) - (A + B)| ≤
      u * |F + G| + (u * |A| + η) + (u * |B| + η) := by
    calc |toReal (p * q + r * s) - (A + B)|
        = |(toReal (p * q + r * s) - (F + G)) + ((F - A) + (G - B))| := by ring_nf
      _ ≤ |toReal (p * q + r * s) - (F + G)| + (|F - A| + |G - B|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by linarith
  have t3 : u * |F + G| ≤ u * (|A| + |B| + (u * |A| + η) + (u * |B| + η)) :=
    mul_le_mul_of_nonneg_left t1 hu
  have c1 : ((1 + u) ^ 2 - 1) * (|A| + |B|) ≤ gamma u 2 * (|A| + |B|) :=
    mul_le_mul_of_nonneg_right hγ (by positivity)
  nlinarith [abs_nonneg A, abs_nonneg B]


end NumLean.Rounding
