module

public import NumLean.Kernel.IR.Interval
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Intervals contain the values

`Range.Itv.Mem x i` (`x` lies in `i`) and, for every operation of `IR/Interval.lean`, the theorem that the
interval of the operation contains its value (`Range.Lemmas.Itv.mem_add`, …, `Range.Lemmas.mem_ibin`).
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Range

/-- `x` lies in the interval. -/
def Itv.Mem (x : Int) (i : Itv) : Prop := i.lo ≤ x ∧ x ≤ i.hi

theorem Lemmas.Itv.mem_point (n : Int) : Itv.Mem n (.point n) := ⟨Int.le_refl _, Int.le_refl _⟩

theorem Lemmas.Itv.mem_neg {x : Int} {a : Itv} (h : Itv.Mem x a) : Itv.Mem (-x) a.neg := by
  simp only [Itv.Mem, Itv.neg] at *; omega

theorem Lemmas.Itv.mem_add {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) : Itv.Mem (x + y) (a.add b) := by
  simp only [Itv.Mem, Itv.add] at *; omega

theorem Lemmas.Itv.mem_sub {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) : Itv.Mem (x - y) (a.sub b) := by
  simp only [Itv.Mem, Itv.sub] at *; omega

theorem Lemmas.Itv.mem_join_left {x : Int} {a b : Itv} (hx : Itv.Mem x a) : Itv.Mem x (a.join b) := by
  simp only [Itv.Mem, Itv.join] at *; omega

theorem Lemmas.Itv.mem_join_right {x : Int} {a b : Itv} (hx : Itv.Mem x b) : Itv.Mem x (a.join b) := by
  simp only [Itv.Mem, Itv.join] at *; omega

theorem Lemmas.Itv.mem_imin {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) :
    Itv.Mem (if y < x then y else x) (a.imin b) := by
  simp only [Itv.Mem, Itv.imin] at *; split <;> omega

theorem Lemmas.Itv.mem_imax {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) :
    Itv.Mem (if x < y then y else x) (a.imax b) := by
  simp only [Itv.Mem, Itv.imax] at *; split <;> omega

/-- A product lies between the least and the greatest product of the end points. -/
theorem Lemmas.Itv.mem_mul {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) : Itv.Mem (x * y) (a.mul b) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [Itv.Mem, Itv.mul]
  -- `x * y` is between `x * b.lo` and `x * b.hi` (in some order), and each of those between two corner products
  constructor
  · rcases Int.le_total 0 x with h | h
    · have h1 : x * b.lo ≤ x * y := Int.mul_le_mul_of_nonneg_left hy1 h
      rcases Int.le_total 0 b.lo with hb | hb
      · have : a.lo * b.lo ≤ x * b.lo := Int.mul_le_mul_of_nonneg_right hx1 hb
        omega
      · have : a.hi * b.lo ≤ x * b.lo := Int.mul_le_mul_of_nonpos_right hx2 hb
        omega
    · have h1 : x * b.hi ≤ x * y := Int.mul_le_mul_of_nonpos_left h hy2
      rcases Int.le_total 0 b.hi with hb | hb
      · have : a.lo * b.hi ≤ x * b.hi := Int.mul_le_mul_of_nonneg_right hx1 hb
        omega
      · have : a.hi * b.hi ≤ x * b.hi := Int.mul_le_mul_of_nonpos_right hx2 hb
        omega
  · rcases Int.le_total 0 x with h | h
    · have h1 : x * y ≤ x * b.hi := Int.mul_le_mul_of_nonneg_left hy2 h
      rcases Int.le_total 0 b.hi with hb | hb
      · have : x * b.hi ≤ a.hi * b.hi := Int.mul_le_mul_of_nonneg_right hx2 hb
        omega
      · have : x * b.hi ≤ a.lo * b.hi := Int.mul_le_mul_of_nonpos_right hx1 hb
        omega
    · have h1 : x * y ≤ x * b.lo := Int.mul_le_mul_of_nonpos_left h hy1
      rcases Int.le_total 0 b.lo with hb | hb
      · have : x * b.lo ≤ a.hi * b.lo := Int.mul_le_mul_of_nonneg_right hx2 hb
        omega
      · have : x * b.lo ≤ a.lo * b.lo := Int.mul_le_mul_of_nonpos_right hx1 hb
        omega

/-- A value whose magnitude is at most the dividend's lies in `divMod`. -/
theorem Lemmas.Itv.mem_divMod {x z : Int} {a : Itv} (hx : Itv.Mem x a) (hz : z.natAbs ≤ x.natAbs) : Itv.Mem z a.divMod := by
  simp only [Itv.Mem, Itv.divMod] at *; omega

theorem Lemmas.natAbs_tdiv_le (x y : Int) : (x.tdiv y).natAbs ≤ x.natAbs := by
  rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _

theorem Lemmas.natAbs_tmod_le (x y : Int) : (x.tmod y).natAbs ≤ x.natAbs := by
  rw [Int.natAbs_tmod]; exact Nat.mod_le _ _

/-- The quotient lies in `Itv.div`. -/
theorem Lemmas.Itv.mem_div {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) :
    Itv.Mem (x.tdiv y) (a.div b) := by
  unfold Itv.div
  split
  · rename_i hc
    simp only [Itv.Mem] at hx hy ⊢
    have hx0 : 0 ≤ x := by omega
    have hy0 : 0 < y := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hx0]
    obtain ⟨xn, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    obtain ⟨yn, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hy0)
    obtain ⟨al, hal⟩ := Int.eq_ofNat_of_zero_le hc.1
    obtain ⟨ah, hah⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a.hi by omega)
    obtain ⟨bl, hbl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hc.2)
    obtain ⟨bh, hbh⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b.hi by omega)
    have h1 : al / bh ≤ xn / yn := Nat.div_le_div (by omega) (by omega) (by omega)
    have h2 : xn / yn ≤ ah / bl := Nat.div_le_div (by omega) (by omega) (by omega)
    rw [hal, hah, hbl, hbh]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · exact Lemmas.Itv.mem_divMod hx (Lemmas.natAbs_tdiv_le x y)

/-- The remainder lies in `Itv.mod`. -/
theorem Lemmas.Itv.mem_mod {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) :
    Itv.Mem (x.tmod y) (a.mod b) := by
  unfold Itv.mod
  split
  · rename_i hc
    simp only [Itv.Mem] at hx hy
    have hx0 : 0 ≤ x := by omega
    have hy0 : 0 < y := by omega
    rw [Int.tmod_eq_emod_of_nonneg hx0]
    split
    · rename_i hp
      have ex : x = a.lo := by omega
      have ey : y = b.lo := by omega
      rw [ex, ey]
      exact Lemmas.Itv.mem_point _
    · simp only [Itv.Mem]
      have h1 := Int.emod_nonneg x (show y ≠ 0 by omega)
      have h2 := Int.emod_lt_of_pos x hy0
      have h3 : x % y ≤ x := by
        obtain ⟨xn, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
        obtain ⟨yn, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hy0)
        exact_mod_cast Nat.mod_le xn yn
      exact ⟨h1, by omega⟩
  · exact Lemmas.Itv.mem_divMod hx (Lemmas.natAbs_tmod_le x y)

/-- The interval of a binary operation contains its value. -/
theorem Lemmas.mem_ibin (op : IBin) {x y : Int} {a b : Itv} (hx : Itv.Mem x a) (hy : Itv.Mem y b) :
    Itv.Mem (op.eval x y) (ibin op a b) := by
  cases op with
  | add => exact Lemmas.Itv.mem_add hx hy
  | sub => exact Lemmas.Itv.mem_sub hx hy
  | mul => exact Lemmas.Itv.mem_mul hx hy
  | div => exact Lemmas.Itv.mem_div hx hy
  | mod => exact Lemmas.Itv.mem_mod hx hy
  | min => exact Lemmas.Itv.mem_imin hx hy
  | max => exact Lemmas.Itv.mem_imax hx hy

end Range

end NumLean.KernelLang
