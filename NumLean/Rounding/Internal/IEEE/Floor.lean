module

public import NumLean.Rounding.Internal.IEEE.OfScientific
public import Init.Data.Float.Model.Unpacked.Round
public import Mathlib.Data.Rat.Floor
public import NumLean.Mathlib.Data.Int.Abs
public import NumLean.Mathlib.Data.Int.Floor
@[expose] public section

/-!
# `floor`, `ceil` and `round` in `Float.Model` are exact

This file defines the model functions `UnpackedFloat.floorInt`/`ceilInt`/`roundInt` and the IEEE 754
`roundToIntegral*` operations `floorToIntegral`, `ceilToIntegral`, `roundToIntegral`, in any
`Format`, and proves them exact. `floorInt`/`ceilInt`/`roundInt` are the integer floor, ceiling and round-half-away-from-zero of `toReal x`, for every `x` (`toReal` is `0`
off the finite values, and so are the integers).

The IEEE `roundToIntegral*` operations `floorToIntegral`, `ceilToIntegral` and `roundToIntegral`
are exact too, for canonical `x`: the result is canonical, finite exactly when `x` is, has the real
value `⌊toReal x⌋` (resp. `⌈toReal x⌉`, the rounded value), and survives `pack` and `unpack`. A
float with exponent `e < 0` has `|toReal x| < 2^(p-1)`, so its integer part has at most `p`
significant bits and `normalize` does not round.

`unpack_pack_ofNat`: a natural number below `2^p` converts exactly (`ofNat`) and survives `pack`
and `unpack`, if the exponent `0` fits.

The fractional part is exact for `x ≥ 0`: `toReal (sub spec x (floorToIntegral spec x)) =
toReal x - ⌊toReal x⌋` (`toReal_sub_floorToIntegral`).
-/

namespace Float.Model.UnpackedFloat

variable {spec : Format}

/-! ## The model functions -/

/-- The integer floor `⌊x⌋` of an unpacked float; `0` for zero, `±∞` and `NaN`. -/
def floorInt : UnpackedFloat → Int
  | .finite s m e _ =>
    if 0 ≤ e then s.apply m * 2 ^ e.toNat else s.apply m / (2 ^ (-e).toNat : Nat)
  | _ => 0

/-- The integer ceiling `⌈x⌉` of an unpacked float; `0` for zero, `±∞` and `NaN`. -/
def ceilInt : UnpackedFloat → Int
  | .finite s m e _ =>
    if 0 ≤ e then s.apply m * 2 ^ e.toNat else -(-s.apply m / (2 ^ (-e).toNat : Nat))
  | _ => 0

/-- The integer nearest to an unpacked float, ties away from zero (C `round`); `0` for zero, `±∞`
and `NaN`. -/
def roundInt : UnpackedFloat → Int
  | .finite s m e _ =>
    if 0 ≤ e then s.apply m * 2 ^ e.toNat
    else s.apply ((2 * m + 2 ^ (-e).toNat) / 2 ^ ((-e).toNat + 1))
  | _ => 0

/-- IEEE 754 `roundToIntegral` towards `-∞`. A finite float with a non-negative exponent is already
integral and is returned unchanged; a zero result keeps the sign of the argument. Zero, infinities
and `NaN` are returned unchanged. -/
def floorToIntegral (spec : Format) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else normalize spec x.floorInt 0 s
  | x => x

/-- IEEE 754 `roundToIntegral` towards `+∞`; see `floorToIntegral`. -/
def ceilToIntegral (spec : Format) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else normalize spec x.ceilInt 0 s
  | x => x

/-- IEEE 754 `roundToIntegral` to nearest, ties away from zero; see `floorToIntegral`. -/
def roundToIntegral (spec : Format) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else normalize spec x.roundInt 0 s
  | x => x

/-! ## The integer functions -/

private theorem toReal_finite_nonneg_exp (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) (he : 0 ≤ e) :
    toReal (.finite s m e hm) = ((s.apply m * 2 ^ e.toNat : ℤ) : ℝ) := by
  simp only [toReal]; push_cast [Sign.cast_apply]
  rw [← zpow_natCast, Int.toNat_of_nonneg he]

private theorem toReal_finite_neg_exp (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) (he : ¬0 ≤ e) :
    toReal (.finite s m e hm) = (s.apply m : ℝ) / ((2 ^ (-e).toNat : ℕ) : ℝ) := by
  simp only [toReal]; rw [Sign.cast_apply]; push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, div_eq_mul_inv, inv_inv]

theorem floorInt_eq_floor (x : UnpackedFloat) : x.floorInt = ⌊toReal x⌋ := by
  cases x with
  | infinity => simp [floorInt, toReal]
  | notANumber => simp [floorInt, toReal]
  | zero => simp [floorInt, toReal]
  | finite s m e hm =>
    simp only [floorInt]
    split_ifs with he
    · rw [toReal_finite_nonneg_exp s m e hm he, Int.floor_intCast]
    · rw [toReal_finite_neg_exp s m e hm he, Int.floor_div_natCast, Int.floor_intCast]

theorem ceilInt_eq_ceil (x : UnpackedFloat) : x.ceilInt = ⌈toReal x⌉ := by
  cases x with
  | infinity => simp [ceilInt, toReal]
  | notANumber => simp [ceilInt, toReal]
  | zero => simp [ceilInt, toReal]
  | finite s m e hm =>
    simp only [ceilInt]
    split_ifs with he
    · rw [toReal_finite_nonneg_exp s m e hm he, Int.ceil_intCast]
    · have hc : ∀ v : ℝ, ⌈v⌉ = -⌊-v⌋ := fun v => by rw [Int.floor_neg, neg_neg]
      rw [toReal_finite_neg_exp s m e hm he, hc, ← neg_div,
        show -(s.apply m : ℝ) = ((-s.apply m : ℤ) : ℝ) by push_cast; rfl, Int.floor_div_natCast, Int.floor_intCast]

theorem roundInt_eq (x : UnpackedFloat) :
    (x.roundInt : ℝ) =
      if 0 ≤ toReal x then (⌊toReal x + 1 / 2⌋ : ℝ) else -(⌊-toReal x + 1 / 2⌋ : ℝ) := by
  cases x with
  | infinity => simp [roundInt, toReal]; norm_num [Int.floor_eq_iff]
  | notANumber => simp [roundInt, toReal]; norm_num [Int.floor_eq_iff]
  | zero => simp [roundInt, toReal]; norm_num [Int.floor_eq_iff]
  | finite s m e hm =>
    simp only [roundInt]
    by_cases he : 0 ≤ e
    · simp only [he, ↓reduceIte]; rw [toReal_finite_nonneg_exp s m e hm he]
      set N := s.apply m * 2 ^ e.toNat
      split_ifs
      · rw [Int.floor_intCast_add_half]
      · rw [show -(N : ℝ) = ((-N : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast_add_half]; push_cast
        ring
    · simp only [he, ↓reduceIte]; rw [toReal_finite_neg_exp s m e hm he]
      set d := 2 ^ (-e).toNat
      have hd : (0 : ℝ) < d := by positivity
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have key : ⌊(m : ℝ) / d + 1 / 2⌋ = (((2 * m + d) / 2 ^ ((-e).toNat + 1) : ℕ) : ℤ) := by
        have : (m : ℝ) / d + 1 / 2 = ((2 * m + d : ℕ) : ℤ) / ((2 ^ ((-e).toNat + 1) : ℕ) : ℝ) := by
          push_cast [d]; rw [pow_succ]; field_simp
        rw [this, Int.floor_div_natCast, Int.floor_intCast, Int.natCast_div]
      have hA : ((2 * (m : ℤ) + 2 ^ (-e).toNat) / 2 ^ ((-e).toNat + 1) : ℤ)
          = (((2 * m + d) / 2 ^ ((-e).toNat + 1) : ℕ) : ℤ) := by
        push_cast [d]; rfl
      cases s
      · have hv : ¬ (0 ≤ (Sign.apply .negative m : ℝ) / ((d : ℕ) : ℝ)) := by
          rw [Sign.cast_apply, not_le]; simp only [Sign.toReal]
          rw [neg_one_mul, neg_div, neg_lt_zero]; positivity
        simp only [hv, ↓reduceIte]; rw [Sign.cast_apply]
        simp only [Sign.toReal, neg_one_mul, neg_div, neg_neg, Sign.apply, hA, Int.cast_neg]
        rw [key, Int.cast_natCast]
      · have hv : 0 ≤ (Sign.apply .positive m : ℝ) / ((d : ℕ) : ℝ) := by
          rw [Sign.cast_apply]; simp [Sign.toReal]; positivity
        simp only [hv, ↓reduceIte]; rw [Sign.cast_apply]
        simp only [Sign.toReal, one_mul, Sign.apply, hA]
        rw [key, Int.cast_natCast]

/-! ## `normalize` of an integer is exact -/

/-- Normalizing an integer of at most `p` significant bits at exponent `0` is exact. -/
theorem toReal_normalize_zero (M : ℤ) (zs : Sign) (hb : M.natAbs.log2 + 1 ≤ spec.mantissaBits) :
    toReal (UnpackedFloat.normalize spec M 0 zs) = M := by
  have hlt : M.natAbs < 2 ^ spec.mantissaBits := by
    rcases Nat.eq_zero_or_pos M.natAbs with h | h
    · rw [h]; positivity
    · exact lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hb)
  rw [toReal_normalize_of_natAbs_lt M 0 zs (le_of_lt (Format.minExponent_neg spec)) hlt]; simp

theorem FitsExponentRange.mono {e e' : ℤ} (h : e ≤ e') (h' : FitsExponentRange spec e') :
    FitsExponentRange spec e := by
  unfold FitsExponentRange at *; omega

private theorem two_pow_pred_lt (spec : Format) :
    ((2 ^ (spec.mantissaBits - 1) : ℕ) : ℝ) < 2 ^ spec.mantissaBits := by
  have := Format.two_le_mantissaBits spec
  exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- A canonical finite float with a positive exponent has absolute value at least `2^p`. -/
private theorem exponent_nonpos_of_toReal_lt {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (hc : IsCanonical spec (.finite s m e hm))
    (hv : |toReal (.finite s m e hm)| < 2 ^ spec.mantissaBits) : e ≤ 0 := by
  by_contra he
  replace he : 0 < e := not_le.mp he
  obtain ⟨hmin, hmp, hlow⟩ := hc
  have hneg := Format.minExponent_neg spec
  have hl : 2 ^ (spec.mantissaBits - 1) ≤ m := by
    rcases hlow with h | h
    · exact h
    · omega
  have h1 : ((2 ^ (spec.mantissaBits - 1) : ℕ) : ℝ) ≤ m := by exact_mod_cast hl
  have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : |toReal (.finite s m e hm)| = m * 2 ^ e := by
    simp only [toReal, abs_mul, Sign.abs_toReal, one_mul, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  rw [h3] at hv
  push_cast at h1
  have hpow : (2 : ℝ) ^ spec.mantissaBits = 2 * 2 ^ (spec.mantissaBits - 1) := by
    rw [← pow_succ']
    congr 1
    have := Format.two_le_mantissaBits spec
    omega
  have : (0 : ℝ) < 2 ^ (spec.mantissaBits - 1) := by positivity
  nlinarith

/-- Normalizing an integer of absolute value at most `2^(p-1)` at exponent `0` gives a canonical
finite float with that value, which `pack` and `unpack` preserve if the exponent `0` fits. -/
theorem normalize_zero_facts (M : ℤ) (zs : Sign)
    (hM : |(M : ℝ)| ≤ ((2 ^ (spec.mantissaBits - 1) : ℕ) : ℝ)) :
    IsCanonical spec (UnpackedFloat.normalize spec M 0 zs) ∧
    (UnpackedFloat.normalize spec M 0 zs).IsFinite ∧
    toReal (UnpackedFloat.normalize spec M 0 zs) = M ∧
    (FitsExponentRange spec 0 →
      unpack spec (pack spec (UnpackedFloat.normalize spec M 0 zs)) =
        UnpackedFloat.normalize spec M 0 zs) := by
  have hp := Format.two_le_mantissaBits spec
  have hb : M.natAbs.log2 + 1 ≤ spec.mantissaBits := by
    have hle : M.natAbs ≤ 2 ^ (spec.mantissaBits - 1) := by
      have : ((M.natAbs : ℕ) : ℝ) ≤ ((2 ^ (spec.mantissaBits - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact hM
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos M.natAbs with h0 | hpos
    · rw [h0]; simp; omega
    · have := (Nat.log2_lt hpos.ne').mpr
        (lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) (by omega : spec.mantissaBits - 1 < spec.mantissaBits)))
      omega
  have hval := toReal_normalize_zero (spec := spec) M zs hb
  have hmin : spec.minExponent ≤ 0 := le_of_lt (Format.minExponent_neg spec)
  refine ⟨normalize_isCanonical M 0 zs hmin, isFinite_normalize M 0 zs, hval, fun h0 => ?_⟩
  have hcan := normalize_isCanonical (spec := spec) M 0 zs hmin
  have hfin := isFinite_normalize (spec := spec) M 0 zs
  generalize hr : UnpackedFloat.normalize spec M 0 zs = r at hcan hval hfin
  cases r with
  | infinity => simp [IsFinite, isFinite] at hfin
  | notANumber => simp [IsFinite, isFinite] at hfin
  | zero => exact unpack_pack_zero _
  | finite s' m' t hm' =>
    have he : t ≤ 0 := by
      refine exponent_nonpos_of_toReal_lt hcan ?_
      rw [hval]
      exact lt_of_le_of_lt hM (two_pow_pred_lt spec)
    exact unpack_pack_finite_of_fitsExponentRange hcan (FitsExponentRange.mono he h0)

/-- A natural number below `2^p` is converted exactly, and `pack` and `unpack` preserve the result
if the exponent `0` fits. -/
theorem unpack_pack_ofNat (n : ℕ) (hn : n < 2 ^ spec.mantissaBits)
    (h0 : FitsExponentRange spec 0) :
    unpack spec (pack spec (UnpackedFloat.ofNat spec n)) = UnpackedFloat.ofNat spec n := by
  have hcan := ofNat_isCanonical (spec := spec) n
  have hfin := isFinite_ofNat (spec := spec) n
  have hval : toReal (UnpackedFloat.ofNat spec n) = n := by
    refine toReal_ofNat n ?_
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; have := Format.two_le_mantissaBits spec; simp; omega
    · exact (Nat.log2_lt h.ne').mpr hn
  generalize hr : UnpackedFloat.ofNat spec n = r at hcan hval hfin
  cases r with
  | infinity => simp [IsFinite, isFinite] at hfin
  | notANumber => simp [IsFinite, isFinite] at hfin
  | zero => exact unpack_pack_zero _
  | finite s m t hm =>
    have he : t ≤ 0 := by
      refine exponent_nonpos_of_toReal_lt hcan ?_
      rw [hval, Nat.abs_cast]
      exact_mod_cast hn
    exact unpack_pack_finite_of_fitsExponentRange hcan (FitsExponentRange.mono he h0)

/-! ## `roundToIntegral` is exact -/

/-- The common shape of `floorToIntegral`, `ceilToIntegral` and `roundToIntegral`. -/
private def viaInt (spec : Format) (f : UnpackedFloat → ℤ) : UnpackedFloat → UnpackedFloat
  | x@(.finite s _ e _) => if 0 ≤ e then x else UnpackedFloat.normalize spec (f x) 0 s
  | x => x

private theorem viaInt_of_nonneg {f : UnpackedFloat → ℤ} {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (he : 0 ≤ e) : viaInt spec f (.finite s m e hm) = .finite s m e hm := by
  simp [viaInt, he]

private theorem viaInt_of_neg {f : UnpackedFloat → ℤ} {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (he : ¬0 ≤ e) : viaInt spec f (.finite s m e hm) =
      UnpackedFloat.normalize spec (f (.finite s m e hm)) 0 s := by
  simp [viaInt, he]

private theorem floorToIntegral_eq_viaInt : floorToIntegral spec = viaInt spec floorInt := by
  funext x; cases x <;> rfl

private theorem ceilToIntegral_eq_viaInt : ceilToIntegral spec = viaInt spec ceilInt := by
  funext x; cases x <;> rfl

private theorem roundToIntegral_eq_viaInt : roundToIntegral spec = viaInt spec roundInt := by
  funext x; cases x <;> rfl

/-- What `viaInt f` needs from `f`: it is an exact real function `G` of the value, which fixes
integers and does not leave `[-N, N]` for arguments in `(-N, N)`. -/
private structure IntSpec (f : UnpackedFloat → ℤ) (G : ℝ → ℝ) : Prop where
  fG : ∀ x, (f x : ℝ) = G (toReal x)
  gInt : ∀ n : ℤ, G n = n
  gBound : ∀ (N : ℕ) (v : ℝ), |v| < N → |G v| ≤ N

private theorem intSpec_floor : IntSpec floorInt (fun v => (⌊v⌋ : ℝ)) where
  fG x := by rw [floorInt_eq_floor]
  gInt n := by simp
  gBound N v hv := by
    rw [abs_lt] at hv
    exact Int.abs_intCast_le_natCast _ N (by linarith [Int.floor_le v]) (by linarith [Int.lt_floor_add_one v])

private theorem intSpec_ceil : IntSpec ceilInt (fun v => (⌈v⌉ : ℝ)) where
  fG x := by rw [ceilInt_eq_ceil]
  gInt n := by simp
  gBound N v hv := by
    rw [abs_lt] at hv
    exact Int.abs_intCast_le_natCast _ N (by linarith [Int.ceil_lt_add_one v]) (by linarith [Int.le_ceil v])

private theorem intSpec_round : IntSpec roundInt
    (fun v => if 0 ≤ v then (⌊v + 1 / 2⌋ : ℝ) else -(⌊-v + 1 / 2⌋ : ℝ)) where
  fG x := roundInt_eq x
  gInt n := by
    rcases le_or_gt 0 (n : ℝ) with h | h
    · simp only [h, ↓reduceIte]; rw [Int.floor_intCast_add_half]
    · simp only [not_le.mpr h, ↓reduceIte]
      rw [show -(n : ℝ) = ((-n : ℤ) : ℝ) by push_cast; rfl, Int.floor_intCast_add_half]; push_cast; ring
  gBound N v hv := by
    rw [abs_lt] at hv
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases le_or_gt 0 v with h | h
    · simp only [h, ↓reduceIte]
      exact Int.abs_intCast_le_natCast _ N (by linarith [Int.floor_le (v + 1 / 2)])
        (by linarith [Int.lt_floor_add_one (v + 1 / 2)])
    · simp only [not_le.mpr h, ↓reduceIte]
      have := Int.abs_intCast_le_natCast (-⌊-v + 1 / 2⌋) N
        (by push_cast; linarith [Int.lt_floor_add_one (-v + 1 / 2)])
        (by push_cast; linarith [Int.floor_le (-v + 1 / 2)])
      push_cast at this; exact this

/-- A canonical float with a negative exponent has `|x| < 2^(p-1)`. -/
private theorem abs_toReal_lt_of_neg_exp {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (hc : IsCanonical spec (.finite s m e hm)) (he : e < 0) :
    |toReal (.finite s m e hm)| < ((2 ^ (spec.mantissaBits - 1) : ℕ) : ℝ) := by
  obtain ⟨_, hmp, _⟩ := hc
  have hp := Format.two_le_mantissaBits spec
  have h1 : (m : ℝ) < 2 ^ spec.mantissaBits := by exact_mod_cast hmp
  have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : |toReal (.finite s m e hm)| = m * 2 ^ e := by
    simp only [toReal, abs_mul, Sign.abs_toReal, one_mul, Nat.abs_cast,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  rw [h3]
  have h4 : (2 : ℝ) ^ spec.mantissaBits = 2 * 2 ^ (spec.mantissaBits - 1) := by
    rw [← pow_succ']; congr 1; omega
  push_cast
  rw [zpow_neg_one] at h2
  have : (0 : ℝ) < 2 ^ e := by positivity
  nlinarith

private theorem viaInt_isCanonical {f G} (h : IntSpec f G) (x : UnpackedFloat)
    (hx : IsCanonical spec x) : IsCanonical spec (viaInt spec f x) := by
  cases x with
  | finite s m e hm =>
    by_cases he : 0 ≤ e
    · rw [viaInt_of_nonneg he]; exact hx
    · rw [viaInt_of_neg he]
      have hb := (h.fG (.finite s m e hm)) ▸ h.gBound _ _ (abs_toReal_lt_of_neg_exp hx (by omega))
      exact (normalize_zero_facts _ _ hb).1
  | _ => exact trivial

private theorem isFinite_viaInt {f G} (_h : IntSpec f G) (x : UnpackedFloat)
    (hx : IsCanonical spec x) : (viaInt spec f x).IsFinite ↔ x.IsFinite := by
  cases x with
  | finite s m e hm =>
    by_cases he : 0 ≤ e
    · rw [viaInt_of_nonneg he]
    · rw [viaInt_of_neg he]; exact iff_of_true (isFinite_normalize _ _ _) rfl
  | _ => rfl

private theorem toReal_viaInt {f G} (h : IntSpec f G) (x : UnpackedFloat)
    (hx : IsCanonical spec x) : toReal (viaInt spec f x) = G (toReal x) := by
  have hG0 : G 0 = 0 := by simpa using h.gInt 0
  cases x with
  | finite s m e hm =>
    by_cases he : 0 ≤ e
    · rw [viaInt_of_nonneg he, toReal_finite_nonneg_exp s m e hm he, h.gInt]
    · rw [viaInt_of_neg he]
      have hb := (h.fG (.finite s m e hm)) ▸ h.gBound _ _ (abs_toReal_lt_of_neg_exp hx (by omega))
      rw [(normalize_zero_facts _ _ hb).2.2.1, h.fG]
  | _ => simp [viaInt, toReal, hG0]

private theorem unpack_pack_viaInt {f G} (h : IntSpec f G) (x : UnpackedFloat)
    (hx : IsCanonical spec x) (h0 : FitsExponentRange spec 0)
    (hrt : unpack spec (pack spec x) = x) :
    unpack spec (pack spec (viaInt spec f x)) = viaInt spec f x := by
  cases x with
  | finite s m e hm =>
    by_cases he : 0 ≤ e
    · rw [viaInt_of_nonneg he]; exact hrt
    · rw [viaInt_of_neg he]
      have hb := (h.fG (.finite s m e hm)) ▸ h.gBound _ _ (abs_toReal_lt_of_neg_exp hx (by omega))
      exact (normalize_zero_facts _ _ hb).2.2.2 h0
  | _ => exact hrt

/-! ### The public statements

`unpack_pack_*` needs `FitsExponentRange spec 0` (integers of `p` bits are in range; it holds for
`binary32` and `binary64`, see `fitsExponentRange_zero_iff`) and that `x` itself survives
`pack` and `unpack`. -/

theorem floorToIntegral_isCanonical (x : UnpackedFloat) (hx : IsCanonical spec x) :
    IsCanonical spec (floorToIntegral spec x) := by
  rw [floorToIntegral_eq_viaInt]; exact viaInt_isCanonical intSpec_floor x hx

theorem isFinite_floorToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x) :
    (floorToIntegral spec x).IsFinite ↔ x.IsFinite := by
  rw [floorToIntegral_eq_viaInt]; exact isFinite_viaInt intSpec_floor x hx

theorem toReal_floorToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x) :
    toReal (floorToIntegral spec x) = ⌊toReal x⌋ := by
  rw [floorToIntegral_eq_viaInt]; exact toReal_viaInt intSpec_floor x hx

theorem unpack_pack_floorToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x)
    (h0 : FitsExponentRange spec 0) (hrt : unpack spec (pack spec x) = x) :
    unpack spec (pack spec (floorToIntegral spec x)) = floorToIntegral spec x := by
  rw [floorToIntegral_eq_viaInt]; exact unpack_pack_viaInt intSpec_floor x hx h0 hrt

theorem ceilToIntegral_isCanonical (x : UnpackedFloat) (hx : IsCanonical spec x) :
    IsCanonical spec (ceilToIntegral spec x) := by
  rw [ceilToIntegral_eq_viaInt]; exact viaInt_isCanonical intSpec_ceil x hx

theorem isFinite_ceilToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x) :
    (ceilToIntegral spec x).IsFinite ↔ x.IsFinite := by
  rw [ceilToIntegral_eq_viaInt]; exact isFinite_viaInt intSpec_ceil x hx

theorem toReal_ceilToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x) :
    toReal (ceilToIntegral spec x) = ⌈toReal x⌉ := by
  rw [ceilToIntegral_eq_viaInt]; exact toReal_viaInt intSpec_ceil x hx

theorem unpack_pack_ceilToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x)
    (h0 : FitsExponentRange spec 0) (hrt : unpack spec (pack spec x) = x) :
    unpack spec (pack spec (ceilToIntegral spec x)) = ceilToIntegral spec x := by
  rw [ceilToIntegral_eq_viaInt]; exact unpack_pack_viaInt intSpec_ceil x hx h0 hrt

theorem roundToIntegral_isCanonical (x : UnpackedFloat) (hx : IsCanonical spec x) :
    IsCanonical spec (roundToIntegral spec x) := by
  rw [roundToIntegral_eq_viaInt]; exact viaInt_isCanonical intSpec_round x hx

theorem isFinite_roundToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x) :
    (roundToIntegral spec x).IsFinite ↔ x.IsFinite := by
  rw [roundToIntegral_eq_viaInt]; exact isFinite_viaInt intSpec_round x hx

theorem toReal_roundToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x) :
    toReal (roundToIntegral spec x) =
      if 0 ≤ toReal x then (⌊toReal x + 1 / 2⌋ : ℝ) else -(⌊-toReal x + 1 / 2⌋ : ℝ) := by
  rw [roundToIntegral_eq_viaInt]; exact toReal_viaInt intSpec_round x hx

theorem unpack_pack_roundToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x)
    (h0 : FitsExponentRange spec 0) (hrt : unpack spec (pack spec x) = x) :
    unpack spec (pack spec (roundToIntegral spec x)) = roundToIntegral spec x := by
  rw [roundToIntegral_eq_viaInt]; exact unpack_pack_viaInt intSpec_round x hx h0 hrt

/-! ## The fractional part `x - ⌊x⌋` is exact for `x ≥ 0`

For `x ≥ 1` both `x` and `⌊x⌋ ≥ 1` have exponents above `-p`, so `x - ⌊x⌋ < 1` is below `2^p`
units of the smaller exponent and `sub` does not round (`toReal_sub_finite_of_abs_lt`). For
`x < 1` the floor is a zero and `sub` returns `x`. For negative `x` the statement is false:
`-2⁻⁶⁰ - ⌊-2⁻⁶⁰⌋ = 1 - 2⁻⁶⁰` rounds to `1` in `binary64`. -/

private theorem abs_toReal_finite (s : Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    |toReal (.finite s m e hm)| = m * 2 ^ e := by
  simp only [toReal, abs_mul, Sign.abs_toReal, one_mul, Nat.abs_cast,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]

/-- A canonical float of absolute value at least `1` has an exponent above `-p`. -/
private theorem neg_mantissaBits_lt_of_one_le_abs {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (hc : IsCanonical spec (.finite s m e hm)) (h : 1 ≤ |toReal (.finite s m e hm)|) :
    -(spec.mantissaBits : ℤ) < e := by
  by_contra hle
  have h1 : (m : ℝ) < 2 ^ spec.mantissaBits := by exact_mod_cast hc.2.1
  have h2 : (2 : ℝ) ^ ((spec.mantissaBits : ℤ) + e) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast] at h2
  rw [abs_toReal_finite] at h
  have : (m : ℝ) * 2 ^ e < 2 ^ spec.mantissaBits * 2 ^ e :=
    mul_lt_mul_of_pos_right h1 (by positivity)
  linarith

theorem toReal_sub_floorToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x)
    (hf : x.IsFinite) (h0 : 0 ≤ toReal x) :
    toReal (sub spec x (floorToIntegral spec x)) = toReal x - ⌊toReal x⌋ := by
  have hrc := floorToIntegral_isCanonical x hx
  have hrf : (floorToIntegral spec x).IsFinite := (isFinite_floorToIntegral x hx).2 hf
  have hrv := toReal_floorToIntegral x hx
  generalize floorToIntegral spec x = r at hrc hrf hrv ⊢
  cases x with
  | infinity => simp [IsFinite, isFinite] at hf
  | notANumber => simp [IsFinite, isFinite] at hf
  | zero s =>
    cases r with
    | infinity => simp [IsFinite, isFinite] at hrf
    | notANumber => simp [IsFinite, isFinite] at hrf
    | zero s' => simp only [UnpackedFloat.sub]; split <;> simp [toReal]
    | finite s' m' e' hm' =>
      simp only [UnpackedFloat.sub]; rw [← hrv]; simp [toReal, Sign.toReal_neg]
  | finite s m e hm =>
    cases r with
    | infinity => simp [IsFinite, isFinite] at hrf
    | notANumber => simp [IsFinite, isFinite] at hrf
    | zero s' => simp only [UnpackedFloat.sub]; rw [← hrv]; simp [toReal]
    | finite s' m' e' hm' =>
      rw [toReal_sub_finite_of_abs_lt hx hrc, hrv]
      set v := toReal (.finite s m e hm)
      have hF0 : (⌊v⌋ : ℝ) ≠ 0 := by
        rw [← hrv]; intro h
        have := abs_toReal_finite s' m' e' hm'
        rw [h, abs_zero] at this
        have : (0 : ℝ) < m' * 2 ^ e' := by positivity
        linarith
      have hF1 : (1 : ℝ) ≤ ⌊v⌋ := by
        have : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
        have : ⌊v⌋ ≠ 0 := fun h => hF0 (by rw [h]; simp)
        exact_mod_cast (show (1 : ℤ) ≤ ⌊v⌋ by omega)
      have he' := neg_mantissaBits_lt_of_one_le_abs hrc
        (by rw [hrv, abs_of_pos (by linarith)]; exact hF1)
      have he := neg_mantissaBits_lt_of_one_le_abs hx
        (by rw [abs_of_nonneg h0]; linarith [Int.floor_le v])
      have hpow : (1 : ℝ) ≤ 2 ^ ((spec.mantissaBits : ℤ) + min e e') :=
        one_le_zpow₀ (by norm_num) (by omega)
      rw [abs_of_nonneg (by linarith [Int.floor_le v])]
      linarith [Int.lt_floor_add_one v]

/-- `x - floorToIntegral x` is finite for finite `x`. -/
theorem isFinite_sub_floorToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x)
    (hf : x.IsFinite) : (sub spec x (floorToIntegral spec x)).IsFinite := by
  have hrf : (floorToIntegral spec x).IsFinite := (isFinite_floorToIntegral x hx).2 hf
  generalize floorToIntegral spec x = r at hrf ⊢
  cases x with
  | infinity => simp [IsFinite, isFinite] at hf
  | notANumber => simp [IsFinite, isFinite] at hf
  | zero s =>
    cases r with
    | infinity => simp [IsFinite, isFinite] at hrf
    | notANumber => simp [IsFinite, isFinite] at hrf
    | zero s' => simp only [UnpackedFloat.sub]; split <;> rfl
    | finite s' m' e' hm' => rfl
  | finite s m e hm =>
    cases r with
    | infinity => simp [IsFinite, isFinite] at hrf
    | notANumber => simp [IsFinite, isFinite] at hrf
    | zero s' => rfl
    | finite s' m' e' hm' => exact isFinite_normalize _ _ _

/-- `x - ⌊x⌋` does not overflow on `pack`, for `x ≥ 0`: it is below `1`, so its exponent is
non-positive. -/
theorem unpack_pack_sub_floorToIntegral (x : UnpackedFloat) (hx : IsCanonical spec x)
    (hf : x.IsFinite) (h0 : 0 ≤ toReal x) (hfit : FitsExponentRange spec 0) :
    unpack spec (pack spec (sub spec x (floorToIntegral spec x))) =
      sub spec x (floorToIntegral spec x) := by
  have hrc := sub_isCanonical x _ hx (floorToIntegral_isCanonical x hx)
  have hrf := isFinite_sub_floorToIntegral x hx hf
  have hv := toReal_sub_floorToIntegral x hx hf h0
  have hlo : 0 ≤ toReal x - ⌊toReal x⌋ := by linarith [Int.floor_le (toReal x)]
  have hhi : toReal x - ⌊toReal x⌋ < 1 := by linarith [Int.lt_floor_add_one (toReal x)]
  generalize sub spec x (floorToIntegral spec x) = r at hrc hrf hv
  rw [← hv] at hlo hhi
  cases r with
  | infinity => simp [IsFinite, isFinite] at hrf
  | notANumber => simp [IsFinite, isFinite] at hrf
  | zero s => exact unpack_pack_zero s
  | finite s m e hm =>
    apply unpack_pack_finite_of_fitsExponentRange hrc
    refine FitsExponentRange.mono ?_ hfit
    by_contra hpos
    have hpos : 0 < e := by omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have he1 : (1 : ℝ) ≤ 2 ^ e := one_le_zpow₀ (by norm_num) hpos.le
    have hmpos : (0 : ℝ) < m * 2 ^ e := by positivity
    cases s with
    | negative => simp only [toReal, Sign.toReal] at hlo; linarith
    | positive =>
      simp only [toReal, Sign.toReal, one_mul] at hhi
      nlinarith


/-! ## Truncation to an integer (core's `roundToInt`)

Core's `UnpackedFloat.toUInt64`, which `Float.toUInt64` unfolds to, truncates toward zero
(`roundToInt`). For a positive float that is `floorInt`. -/

theorem ExtendedMantissa.mantissa_shiftRight (em : ExtendedMantissa) (n : ℕ) :
    (em >>> n).mantissa = em.mantissa / 2 ^ n := by
  induction n with
  | zero => rw [pow_zero, Nat.div_one]; rfl
  | succ n ih =>
    show (ExtendedMantissa.shiftRightOne ((em >>> n))).mantissa = _
    change (em >>> n).mantissa / 2 = _
    rw [ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- Truncation of a positive float is its floor. -/
theorem roundToInt_positive (m : ℕ) (e : ℤ) (hm : 0 < m) :
    roundToInt .positive m e = (UnpackedFloat.finite .positive m e hm).floorInt := by
  unfold roundToInt decreaseExponent shiftToExponent
  simp only [ExtendedMantissa.ofMantissaAndAccuracy]
  rw [ExtendedMantissa.mantissa_shiftRight]
  simp only [UnpackedFloat.floorInt, Sign.apply]
  by_cases he : 0 ≤ e
  · simp only [he, ↓reduceIte, Nat.shiftLeft_eq]
    have h1 : (e - ((e - 0).toNat : ℤ)) = 0 := by omega
    rw [h1]
    simp
  · simp only [he, ↓reduceIte]
    have h1 : (e - 0).toNat = 0 := by omega
    have h2 : (0 - (e - ((0 : ℕ) : ℤ))).toNat = (-e).toNat := by omega
    rw [h1, h2]
    simp [Nat.shiftLeft_eq]


/-- For `1 ≤ x < 2⁶³`, core's truncation `UnpackedFloat.toUInt64` is `⌊x⌋`. -/
theorem toNat_toUInt64_eq_floor (x : UnpackedFloat) (h1 : 1 ≤ toReal x)
    (h2 : toReal x < 2 ^ 63) : x.toUInt64.toNat = (⌊toReal x⌋).toNat := by
  have hfl : 1 ≤ ⌊toReal x⌋ := Int.le_floor.mpr (by simpa using h1)
  have hfl2 : ⌊toReal x⌋ < 2 ^ 63 := Int.floor_lt.mpr (by exact_mod_cast h2)
  cases x with
  | infinity => simp [toReal] at h1; norm_num at h1
  | notANumber => simp [toReal] at h1; norm_num at h1
  | zero => simp [toReal] at h1; norm_num at h1
  | finite s m e hm =>
    cases s with
    | negative =>
      exfalso
      have : (0 : ℝ) < m * 2 ^ e := by positivity
      simp only [toReal, Sign.toReal] at h1
      linarith
    | positive =>
      have hr : roundToInt .positive m e = ⌊toReal (.finite .positive m e hm)⌋ := by
        rw [roundToInt_positive m e hm, floorInt_eq_floor]
      show (UInt64.ofNatClamp (roundToInt .positive m e).toNat).toNat = _
      rw [hr]
      have hlt : (⌊toReal (UnpackedFloat.finite .positive m e hm)⌋).toNat < UInt64.size := by
        have : ((⌊toReal (UnpackedFloat.finite .positive m e hm)⌋).toNat : ℤ) < 2 ^ 63 := by
          rw [Int.toNat_of_nonneg (by omega)]; exact hfl2
        have : (⌊toReal (UnpackedFloat.finite .positive m e hm)⌋).toNat < 2 ^ 63 := by
          exact_mod_cast this
        show _ < 2 ^ 64
        omega
      exact UInt64.toNat_ofNatClamp_of_lt hlt

end Float.Model.UnpackedFloat

namespace NumLean.IEEEBinary

/-- The cell index `⌊x⌋` clamped to `[0, n]`, written once for every IEEE binary type: `NaN` and
`-∞` give `0`, `+∞` gives `n`.

Fast path without `Int` or the model: `NaN` or `x < 1` gives `0`; for `1 ≤ x < 2⁶³` the truncation
`toUInt64` is the floor; beyond that `floorInt` is exact (and `+∞`, not finite, gives `n`).

It takes the format primitives as arguments, and not `[ROps F]` or `[IEEEBinary F]`: the `ROps`
instances of `Float64` and `Float32` set their field `cellIndex` from it, and `IEEEBinary F`
requires `ROps F`. The comparisons are the order instances that core gives the float types. The
field `IEEEBinary.cellIndex_def` says that `ROps.cellIndex` is this body, and holds by `rfl`. -/
@[inline] def cellIndex {F : Type} [LE F] [LT F] [OfNat F 1] [DecidableLE F] [DecidableLT F]
    (toUInt64 : F → UInt64) (isFinite : F → Bool) (floorInt : F → Int) (two63 : F)
    (x : F) (n : Nat) : Fin (n + 1) :=
  if 1 ≤ x then
    if x < two63 then ⟨min (toUInt64 x).toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else if isFinite x then ⟨min (floorInt x).toNat n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else ⟨n, Nat.lt_succ_self n⟩
  else ⟨0, Nat.succ_pos n⟩

end NumLean.IEEEBinary
