module

public import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.Machine.PolyLemmas
public import NumLean.Kernel.Machine.Internal.Locals
public import NumLean.Kernel.Machine.Internal.AbsEnv
public import NumLean.Kernel.IR.IntervalLemmas

/-!
# Soundness of the bound of a kernel: values, the accumulator, environments

The domain of the soundness proof of `Machine/Bound.lean` (the theorem is `Kernel.Lemmas.evalGroupW_eq_evalGroup`,
`Machine/BoundLemmas.lean`), in the namespace `Bound.Lemmas`:

* `Bound.BV.Mem ν x v`: the value `x` is described by `v` for the numbers `ν`: its magnitude is at most the value
  of the polynomial, it is the atom when `v` says so, at most the quotient when `v` says so, and in the literal
  interval when `v` has one; with one lemma per operation (`mem_add`, …, `mem_ibin`, `mem_loopVar`);
* the accumulator only grows (`Bound.Acc.le`), and when the last one is good (`Bound.Good`: nothing unknown, the
  hull at most `M`) every integer on the way has magnitude at most `M`;
* `Bound.EnvOK`: the abstract environment describes the locals (`EnvOK.get`, `EnvOK.set`, `EnvOK.of_entails`,
  `EnvOK.join_left`, …), and `Bound.ValOK` for one value;
* `forLoop_inv_idx`: two loops whose iterations agree where an invariant holds.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Bound

variable (ν : Atom → Nat)

/-! ### Values -/

/-- The value `x` is described by `v` for the numbers `ν` of the launch. -/
def BV.Mem (x : Int) (v : BV) : Prop :=
  x.natAbs ≤ v.p.eval ν ∧ (∀ t, v.exact = some t → x.natAbs = ν t) ∧
    (∀ num t, v.quot = some (num, t) → x.natAbs ≤ num.eval ν / ν t) ∧ (∀ i, v.lit = some i → Range.Itv.Mem x i)

/-- A value whose magnitude is at most the value of a polynomial is described by that bound. -/
theorem Lemmas.mem_ofPoly {x : Int} {p : Poly} (h : x.natAbs ≤ p.eval ν) : BV.Mem ν x (.ofPoly p) :=
  ⟨h, fun _ h => by simp [BV.ofPoly] at h, fun _ _ h => by simp [BV.ofPoly] at h, fun _ h => by simp [BV.ofPoly] at h⟩

/-- A value of an interval is at most the magnitude of the interval. -/
theorem Lemmas.natAbs_le_mag {x : Int} {i : Range.Itv} (h : Range.Itv.Mem x i) : x.natAbs ≤ i.mag := by
  have h1 := h.1; have h2 := h.2
  unfold Range.Itv.mag; omega

/-- A value of an interval is described by the interval. -/
theorem Lemmas.mem_ofItv {x : Int} {i : Range.Itv} (h : Range.Itv.Mem x i) : BV.Mem ν x (.ofItv i) := by
  refine ⟨?_, fun _ h => by simp [BV.ofItv] at h, fun _ _ h => by simp [BV.ofItv] at h, fun j hj => ?_⟩
  · show x.natAbs ≤ (Poly.const i.mag).eval ν
    rw [Lemmas.Poly.eval_const]; exact Lemmas.natAbs_le_mag h
  · simp only [BV.ofItv, Option.some.injEq] at hj
    exact hj ▸ h

/-- A value described with a literal interval lies in it. -/
theorem Lemmas.mem_lit {x : Int} {v : BV} {i : Range.Itv} (hx : BV.Mem ν x v) (h : v.lit = some i) :
    Range.Itv.Mem x i := hx.2.2.2 i h

/-- A sum is described by the sum of the bounds. -/
theorem Lemmas.mem_add {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (x + y) (.ofPoly (a.p.add b.p)) := by
  refine Lemmas.mem_ofPoly ν ?_
  rw [Lemmas.Poly.eval_add]
  have := Int.natAbs_add_le x y
  have := hx.1; have := hy.1
  omega

/-- A difference is described by the sum of the bounds. -/
theorem Lemmas.mem_sub {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (x - y) (.ofPoly (a.p.add b.p)) := by
  refine Lemmas.mem_ofPoly ν ?_
  rw [Lemmas.Poly.eval_add]
  have := Int.natAbs_sub_le x y
  have := hx.1; have := hy.1
  omega

/-- The join describes what its left side describes. -/
theorem Lemmas.mem_join_left {x : Int} {a b : BV} (hx : BV.Mem ν x a) : BV.Mem ν x (a.join b) := by
  refine ⟨Nat.le_trans hx.1 (Lemmas.Poly.le_eval_cmax_left ν _ _), fun _ h => by simp [BV.join] at h,
    fun _ _ h => by simp [BV.join] at h, fun i hi => ?_⟩
  simp only [BV.join] at hi
  rcases ha : a.lit with _ | ia <;> rcases hb : b.lit with _ | ib <;> rw [ha, hb] at hi <;>
    simp only [Range.lift2, Option.some.injEq, reduceCtorEq] at hi
  exact hi ▸ Range.Lemmas.Itv.mem_join_left (hx.2.2.2 ia ha)

/-- The join describes what its right side describes. -/
theorem Lemmas.mem_join_right {x : Int} {a b : BV} (hx : BV.Mem ν x b) : BV.Mem ν x (a.join b) := by
  refine ⟨Nat.le_trans hx.1 (Lemmas.Poly.le_eval_cmax_right ν _ _), fun _ h => by simp [BV.join] at h,
    fun _ _ h => by simp [BV.join] at h, fun i hi => ?_⟩
  simp only [BV.join] at hi
  rcases ha : a.lit with _ | ia <;> rcases hb : b.lit with _ | ib <;> rw [ha, hb] at hi <;>
    simp only [Range.lift2, Option.some.injEq, reduceCtorEq] at hi
  exact hi ▸ Range.Lemmas.Itv.mem_join_right (hx.2.2.2 ib hb)

/-- A quotient by `t` times a value that is exactly `t` is bounded by the dividend. -/
theorem Lemmas.natAbs_mul_le_of_quot {x y : Int} {num : Poly} {t : Atom}
    (hx : x.natAbs ≤ num.eval ν / ν t) (hy : y.natAbs = ν t) : (x * y).natAbs ≤ num.eval ν := by
  rw [Int.natAbs_mul, hy]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hx) (Nat.div_mul_le_self _ _)

/-- A product is described by `BV.mul`: by the dividend when one factor is a quotient by the other, else by the
product of the bounds. -/
theorem Lemmas.mem_mul {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (x * y) (a.mul b) := by
  have hgen : BV.Mem ν (x * y) (.ofPoly (a.p.mul b.p)) := by
    refine Lemmas.mem_ofPoly ν ?_
    rw [Lemmas.Poly.eval_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul hx.1 hy.1
  unfold BV.mul
  split
  · rename_i num t t' hq he
    split
    · rename_i htt
      subst htt
      exact Lemmas.mem_ofPoly ν (Lemmas.natAbs_mul_le_of_quot ν (hx.2.2.1 num t hq) (hy.2.1 t he))
    · exact hgen
  · rename_i num t t' hq he _
    split
    · rename_i htt
      subst htt
      refine Lemmas.mem_ofPoly ν ?_
      rw [Int.mul_comm]
      exact Lemmas.natAbs_mul_le_of_quot ν (hy.2.2.1 num t hq) (hx.2.1 t he)
    · exact hgen
  · exact hgen

/-- A quotient (rounding toward zero) is described by `BV.div`: at most the dividend, and it keeps the dividend and
an exact divisor. -/
theorem Lemmas.mem_div {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (x.tdiv y) (a.div b) := by
  have h1 : (x.tdiv y).natAbs ≤ a.p.eval ν := Nat.le_trans (Range.Lemmas.natAbs_tdiv_le x y) hx.1
  unfold BV.div
  split
  · rename_i t he
    refine ⟨h1, fun _ h => by simp at h, fun num t' h => ?_, fun _ h => by simp at h⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Int.natAbs_tdiv, hy.2.1 t he]
    exact Nat.div_le_div_right hx.1
  · exact Lemmas.mem_ofPoly ν h1

/-- A remainder (rounding toward zero) is described by the bound of the dividend. -/
theorem Lemmas.mem_mod {x y : Int} {a : BV} (hx : BV.Mem ν x a) : BV.Mem ν (x.tmod y) (.ofPoly a.p) :=
  Lemmas.mem_ofPoly ν (Nat.le_trans (Range.Lemmas.natAbs_tmod_le x y) hx.1)

/-- A minimum is described by the join. -/
theorem Lemmas.mem_min {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (if y < x then y else x) (a.join b) := by
  split
  · exact Lemmas.mem_join_right ν hy
  · exact Lemmas.mem_join_left ν hx

/-- A maximum is described by the join. -/
theorem Lemmas.mem_max {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (if x < y then y else x) (a.join b) := by
  split
  · exact Lemmas.mem_join_right ν hy
  · exact Lemmas.mem_join_left ν hx

/-- The value of a binary integer operation is described by the bound from the magnitudes. -/
theorem Lemmas.mem_ibinMag (op : IBin) {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (op.eval x y) (ibinMag op a b) := by
  cases op with
  | add => exact Lemmas.mem_add ν hx hy
  | sub => exact Lemmas.mem_sub ν hx hy
  | mul => exact Lemmas.mem_mul ν hx hy
  | div => exact Lemmas.mem_div ν hx hy
  | mod => exact Lemmas.mem_mod ν hx
  | min => exact Lemmas.mem_min ν hx hy
  | max => exact Lemmas.mem_max ν hx hy

/-- The value of a binary integer operation is described by `Bound.ibin`. -/
theorem Lemmas.mem_ibin (op : IBin) {x y : Int} {a b : BV} (hx : BV.Mem ν x a) (hy : BV.Mem ν y b) :
    BV.Mem ν (op.eval x y) (ibin op a b) := by
  unfold ibin
  split
  · rename_i i j hi hj
    exact Lemmas.mem_ofItv ν (Range.Lemmas.mem_ibin op (hx.2.2.2 i hi) (hy.2.2.2 j hj))
  · exact Lemmas.mem_ibinMag ν op hx hy

/-- The negation is described by `BV.neg`. -/
theorem Lemmas.mem_neg {x : Int} {a : BV} (hx : BV.Mem ν x a) : BV.Mem ν (-x) a.neg := by
  refine ⟨?_, fun t ht => ?_, fun num t ht => ?_, fun i hi => ?_⟩
  · rw [Int.natAbs_neg]; exact hx.1
  · rw [Int.natAbs_neg]; exact hx.2.1 t ht
  · rw [Int.natAbs_neg]; exact hx.2.2.1 num t ht
  · simp only [BV.neg] at hi
    rcases ha : a.lit with _ | ia <;> rw [ha] at hi <;> simp only [Option.map_none, Option.map_some,
      Option.some.injEq, reduceCtorEq] at hi
    exact hi ▸ Range.Lemmas.Itv.mem_neg (hx.2.2.2 ia ha)

/-- The loop variable of `for i in [lo:hi]` is described by `loopVar`. -/
theorem Lemmas.mem_loopVar {l h i : Int} {L H : BV} (hl : BV.Mem ν l L) (hh : BV.Mem ν h H) (h1 : l ≤ i)
    (h2 : i < h) : ∀ v, loopVar (some L) (some H) = some v → BV.Mem ν i v := by
  intro v hv
  simp only [loopVar, Option.some.injEq] at hv
  subst hv
  have hi : i.natAbs ≤ max l.natAbs h.natAbs := by omega
  refine ⟨Nat.le_trans hi (Nat.max_le.mpr ⟨Nat.le_trans hl.1 (Lemmas.Poly.le_eval_cmax_left ν _ _),
    Nat.le_trans hh.1 (Lemmas.Poly.le_eval_cmax_right ν _ _)⟩), fun _ h => by simp at h, fun num t hq => ?_,
    fun j hj => ?_⟩
  -- from `0` the variable is below `hi`
  · by_cases he : L.p.terms.isEmpty
    · simp only [he, ↓reduceIte] at hq
      have hl0 : l = 0 := by
        have := hl.1
        have e : L.p.eval ν = 0 := by
          unfold Poly.eval Poly.evalTerms
          rw [List.isEmpty_iff.mp he]; rfl
        omega
      have := hh.2.2.1 num t hq
      omega
    · simp [he] at hq
  -- between literal intervals
  · dsimp only at hj
    rcases hL : L.lit with _ | iL <;> rcases hH : H.lit with _ | iH <;> rw [hL, hH] at hj <;>
      simp only [Option.some.injEq, reduceCtorEq] at hj
    subst hj
    have h3 := (hl.2.2.2 iL hL).1
    have h4 := (hh.2.2.2 iH hH).2
    exact ⟨by show iL.lo ≤ i; omega, by show i ≤ iH.hi - 1; omega⟩

/-! ### The accumulator -/

/-- `b` has seen everything `a` has. -/
def Acc.le (a b : Acc) : Prop := (b.ok = true → a.ok = true) ∧ a.hull.eval ν ≤ b.hull.eval ν

/-- An accumulator has seen what it has seen. -/
theorem Lemmas.Acc.le_refl (a : Acc) : a.le ν a := ⟨id, Nat.le_refl _⟩

/-- `Acc.le` is transitive. -/
theorem Lemmas.Acc.le_trans {a b c : Acc} (h1 : a.le ν b) (h2 : b.le ν c) : a.le ν c :=
  ⟨fun h => h1.1 (h2.1 h), Nat.le_trans h1.2 h2.2⟩

/-- Noting one more integer only grows the accumulator. -/
theorem Lemmas.Acc.le_note (a : Acc) (r : Option BV) : a.le ν (a.note r) := by
  cases r with
  | none => exact ⟨fun h => by simp [Acc.note] at h, Nat.le_refl _⟩
  | some v => exact ⟨id, Lemmas.Poly.le_eval_cmax_left ν _ _⟩

/-- Nothing unknown was seen, and every integer seen has magnitude at most `M`. -/
def Good (M : Nat) (a : Acc) : Prop := a.ok = true ∧ a.hull.eval ν ≤ M

/-- An accumulator below a good one is good. -/
theorem Lemmas.Good.of_le {M : Nat} {a b : Acc} (g : Good ν M b) (h : a.le ν b) : Good ν M a :=
  ⟨h.1 g.1, Nat.le_trans h.2 g.2⟩

/-- When the accumulator after noting an integer is good, the integer had a bound, of value at most `M`. -/
theorem Lemmas.Good.of_note {M : Nat} {a : Acc} {r : Option BV} (g : Good ν M (a.note r)) :
    ∃ v, r = some v ∧ v.p.eval ν ≤ M := by
  cases r with
  | none => exact absurd g.1 (by simp [Acc.note])
  | some v => exact ⟨v, rfl, Nat.le_trans (Lemmas.Poly.le_eval_cmax_right ν _ _) g.2⟩

/-! ### Environments and the numbers of a launch -/

section Env

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- For an `int`: a returned bound describes the value. For a small array of integers: every component. -/
def ValOK : (τ : Ty) → Option BV → τ.denote R → Prop
  | .int, r, x => ∀ v, r = some v → BV.Mem ν (x : Int) v
  | .iarr s, r, x => ∀ v, r = some v → ∀ k : Fin s.numel, BV.Mem ν ((x : SmallTensor Int s).getFlat k) v
  | .real, _, _ => True
  | .bool, _, _ => True
  | .arr _, _, _ => True
  | .uint _, _, _ => True

/-- The abstract environment describes the concrete one: `AbsEnv.EnvOK` (`Internal/AbsEnv.lean`, with the lemmas
`AbsEnv.Lemmas.EnvOK.get`, `cons`, `set`, `setNone`, …) for `ValOK`. -/
abbrev EnvOK (Γ : List Ty) (ρa : AEnv) (ρ : Env R Γ) : Prop := AbsEnv.EnvOK (ValOK ν (R := R)) Γ ρa ρ

/-- Nothing known of a value is always right. -/
theorem Lemmas.ValOK.none (τ : Ty) (x : τ.denote R) : ValOK ν τ none x := by
  cases τ <;> first | trivial | exact fun v hv => absurd hv (by simp)

/-- A bound that describes whatever another one describes. -/
theorem Lemmas.ValOK.map {σ : Ty} {a b : BV} {x : σ.denote R} (hab : ∀ y : Int, BV.Mem ν y a → BV.Mem ν y b)
    (h : ValOK ν σ (some a) x) : ValOK ν σ (some b) x := by
  cases σ with
  | int => intro v hv; cases hv; exact hab _ (h a rfl)
  | iarr s => intro v hv; cases hv; exact fun k => hab _ (h a rfl k)
  | real => trivial
  | bool => trivial
  | arr _ => trivial
  | uint _ => trivial

/-- The join describes whatever its left side describes. -/
theorem Lemmas.ValOK.join_left {σ : Ty} {a b : Option BV} {x : σ.denote R} (h : ValOK ν σ a x) :
    ValOK ν σ (lift2 BV.join a b) x := by
  cases a <;> cases b <;>
    first | exact Lemmas.ValOK.none ν σ x | exact Lemmas.ValOK.map ν (fun _ hy => Lemmas.mem_join_left ν hy) h

/-- The join describes whatever its right side describes. -/
theorem Lemmas.ValOK.join_right {σ : Ty} {a b : Option BV} {x : σ.denote R} (h : ValOK ν σ b x) :
    ValOK ν σ (lift2 BV.join a b) x := by
  cases a <;> cases b <;>
    first | exact Lemmas.ValOK.none ν σ x | exact Lemmas.ValOK.map ν (fun _ hy => Lemmas.mem_join_right ν hy) h

/-- What a bound claims follows from a bound that passes the test of `entails` against it. -/
theorem Lemmas.mem_of_entails {x : Int} {a o : BV} (hx : BV.Mem ν x a)
    (h1 : (a.p.le o.p && o.exact.isNone && o.quot.isNone && litLe a.lit o.lit) = true) : BV.Mem ν x o := by
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h1
  refine ⟨Nat.le_trans hx.1 (Lemmas.Poly.eval_le_of_le ν _ _ h1.1.1.1),
    fun t ht => by rw [h1.1.1.2] at ht; simp at ht, fun num t ht => by rw [h1.1.2] at ht; simp at ht, fun i hi => ?_⟩
  have h2 := h1.2
  rw [hi] at h2
  rcases ha : a.lit with _ | ia <;> rw [ha] at h2 <;> simp only [litLe, Bool.and_eq_true, decide_eq_true_eq,
    Bool.false_eq_true] at h2
  have := hx.2.2.2 ia ha
  exact ⟨Int.le_trans h2.1 this.1, Int.le_trans this.2 h2.2⟩

/-- What `old` claims follows from `new`. -/
theorem Lemmas.EnvOK.of_entails : {Γ : List Ty} → (new old : AEnv) → (ρ : Env R Γ) → entails new old = true →
    EnvOK ν Γ new ρ → EnvOK ν Γ old ρ
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, [], ρ, _, _ => AbsEnv.Lemmas.EnvOK.nil ρ
  | σ :: _, [], o :: os, ρ, he, h => by
    simp only [entails, Bool.and_eq_true] at he
    refine ⟨fun r hr => ?_, Lemmas.EnvOK.of_entails [] os ρ.2 he.2 h.2⟩
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    cases o with
    | none => exact Lemmas.ValOK.none ν σ ρ.1
    | some v => simp at he
  | σ :: _, n :: ns, o :: os, ρ, he, h => by
    simp only [entails, Bool.and_eq_true] at he
    refine ⟨fun r hr => ?_, Lemmas.EnvOK.of_entails ns os ρ.2 he.2 h.2⟩
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    cases o with
    | none => exact Lemmas.ValOK.none ν σ ρ.1
    | some ov =>
      cases n with
      | none => simp at he
      | some nv => exact Lemmas.ValOK.map ν (fun _ hy => Lemmas.mem_of_entails ν hy he.1) (h.1 _ rfl)

/-- The join describes whatever its left side describes. -/
theorem Lemmas.EnvOK.join_left : {Γ : List Ty} → (a b : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ a ρ →
    EnvOK ν Γ (joinEnv a b) ρ
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, ρ, _ => AbsEnv.Lemmas.EnvOK.nil ρ
  | _ :: _, _ :: _, [], ρ, _ => AbsEnv.Lemmas.EnvOK.nil ρ
  | _ :: _, x :: xs, _ :: ys, ρ, h =>
    AbsEnv.Lemmas.EnvOK.cons (Lemmas.ValOK.join_left ν (h.1 x rfl)) (Lemmas.EnvOK.join_left xs ys ρ.2 h.2)

/-- The join describes whatever its right side describes. -/
theorem Lemmas.EnvOK.join_right : {Γ : List Ty} → (a b : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ b ρ →
    EnvOK ν Γ (joinEnv a b) ρ
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, ρ, _ => AbsEnv.Lemmas.EnvOK.nil ρ
  | _ :: _, _ :: _, [], ρ, _ => AbsEnv.Lemmas.EnvOK.nil ρ
  | _ :: _, _ :: xs, y :: ys, ρ, h =>
    AbsEnv.Lemmas.EnvOK.cons (Lemmas.ValOK.join_right ν (h.1 y rfl)) (Lemmas.EnvOK.join_right xs ys ρ.2 h.2)

/-! ### The `int` value at a position, and counters -/

/-- An `int` local with a bound is described by it, by its position. -/
theorem Lemmas.EnvOK.intAt_mem : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → (j : Nat) → EnvOK ν Γ ρa ρ →
    isIntAt Γ j = true → (v : BV) → ρa.getD j none = some v → BV.Mem ν (ρ.intAt j) v
  | [], _, _, _, _, hi, _, _ => by simp [isIntAt] at hi
  | σ :: Γ, ρa, ρ, 0, h, hi, v, hv => by
    cases σ <;> simp only [isIntAt, Bool.false_eq_true] at hi
    exact h.1 _ (AbsEnv.Lemmas.getD_zero_eq_head hv) v rfl
  | σ :: Γ, ρa, ρ, j + 1, h, hi, v, hv => by
    have hi' : isIntAt Γ j = true := by cases σ <;> exact hi
    have := Lemmas.EnvOK.intAt_mem ρa.tail ρ.2 j h.2 hi' v (by rw [← AbsEnv.Lemmas.getD_succ_eq_tail]; exact hv)
    rw [Env.Lemmas.intAt_succ]
    exact this

/-- What is known of a local after forgetting another one is what was known of it. -/
theorem Lemmas.getD_set_none {ρa : AEnv} {j j' : Nat} {v : BV} (h : (ρa.set j none).getD j' none = some v) :
    ρa.getD j' none = some v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
  split at h
  · split at h <;> simp at h
  · exact h

/-- **A forgotten bound may be claimed again** when the local is an `int` that it describes. -/
theorem Lemmas.EnvOK.of_setNone : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → (j : Nat) →
    EnvOK ν Γ (ρa.set j none) ρ →
    (∀ v, ρa.getD j none = some v → isIntAt Γ j = true ∧ BV.Mem ν (ρ.intAt j) v) → EnvOK ν Γ ρa ρ
  | [], _, _, _, _, _ => trivial
  | σ :: Γ, [], ρ, j, _, _ => AbsEnv.Lemmas.EnvOK.nil ρ
  | σ :: Γ, a :: as, ρ, 0, h, hcnd => by
    refine ⟨fun r hr => ?_, h.2⟩
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    rcases a with _ | v
    · exact Lemmas.ValOK.none ν σ ρ.1
    · obtain ⟨hi, hm⟩ := hcnd v rfl
      cases σ <;> simp only [isIntAt, Bool.false_eq_true] at hi
      intro w hw
      simp only [Option.some.injEq] at hw
      exact hw ▸ hm
  | σ :: Γ, a :: as, ρ, j + 1, h, hcnd => by
    refine ⟨h.1, Lemmas.EnvOK.of_setNone as ρ.2 j ?_ (fun v hv => ?_)⟩
    · have h2 := h.2
      simpa using h2
    · obtain ⟨hi, hm⟩ := hcnd v (by simpa using hv)
      rw [Env.Lemmas.intAt_succ] at hm
      exact ⟨by cases σ <;> exact hi, hm⟩

/-- **The bounds of counters may be claimed** when each is an `int` that its bound describes. -/
theorem Lemmas.EnvOK.of_dropCounters {Γ : List Ty} (ρ : Env R Γ) (cs : List (Nat × Poly)) :
    ∀ ρa : AEnv, EnvOK ν Γ (dropCounters cs ρa) ρ →
      (∀ jd ∈ cs, ∀ v, ρa.getD jd.1 none = some v → isIntAt Γ jd.1 = true ∧ BV.Mem ν (ρ.intAt jd.1) v) →
      EnvOK ν Γ ρa ρ := by
  induction cs with
  | nil => intro ρa h _; exact h
  | cons jd cs ih =>
    intro ρa h hcnd
    have h1 := ih (ρa.set jd.1 none) h (fun jd' hjd' v hv =>
      hcnd jd' (List.mem_cons_of_mem _ hjd') v (Lemmas.getD_set_none hv))
    exact Lemmas.EnvOK.of_setNone ν ρa ρ jd.1 h1 (hcnd jd List.mem_cons_self)

/-- The number of iterations of a loop is at most `tripBound` of the bounds of its ends. -/
theorem Lemmas.toNat_le_tripBound {l h : Int} {L H : BV} (hl : BV.Mem ν l L) (hh : BV.Mem ν h H) :
    (h - l).toNat ≤ (tripBound (some L) (some H)).eval ν := by
  unfold tripBound
  dsimp only
  split
  · rename_i i j hi hj
    rw [Lemmas.Poly.eval_const]
    have h1 := (hl.2.2.2 i hi).1
    have h2 := (hh.2.2.2 j hj).2
    omega
  · rw [Lemmas.Poly.eval_add]
    have h1 := hl.1; have h2 := hh.1
    omega

/-- **The bounds claimed in a loop with counters hold** at the start of the iteration number `k`, when the other
bounds hold and every counter is within `init + k * step`: the claimed bound of a counter is at least
`init + trips * step`. -/
theorem Lemmas.EnvOK.of_counters {Γ : List Ty} (ρa ρh : AEnv) (cs : List (Nat × Poly)) (T : Poly) (a : Env R Γ)
    (k : Nat) (hk : k ≤ T.eval ν)
    (hcs : ∀ jd ∈ cs, isIntAt Γ jd.1 = true ∧ counterOK T jd.2 (ρa.getD jd.1 none) (ρh.getD jd.1 none) = true)
    (hx : EnvOK ν Γ (dropCounters cs ρh) a)
    (hJ : ∀ jd ∈ cs, ∀ v0, ρa.getD jd.1 none = some v0 → (a.intAt jd.1).natAbs ≤ v0.p.eval ν + k * jd.2.eval ν) :
    EnvOK ν Γ ρh a := by
  refine Lemmas.EnvOK.of_dropCounters ν a cs ρh hx (fun jd hjd v hv => ?_)
  obtain ⟨hi, hok⟩ := hcs jd hjd
  refine ⟨hi, ?_⟩
  rcases h0 : ρa.getD jd.1 none with _ | v0
  · rw [h0] at hok; simp [counterOK] at hok
  · rw [h0, hv] at hok
    simp only [counterOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
    have h1 := hJ jd hjd v0 h0
    have h2 := Lemmas.Poly.eval_le_of_le ν _ _ hok.2
    rw [Lemmas.Poly.eval_add, Lemmas.Poly.eval_mul] at h2
    have h3 : k * jd.2.eval ν ≤ T.eval ν * jd.2.eval ν := Nat.mul_le_mul_right _ hk
    exact ⟨by omega, fun t ht => by rw [hok.1.1.1] at ht; simp at ht,
      fun num t ht => by rw [hok.1.1.2] at ht; simp at ht, fun i hi' => by rw [hok.1.2] at hi'; simp at hi'⟩

end Env

/-- **Two loops whose iterations agree where an invariant of the iteration number holds** compute the same, and
the invariant of the last number holds after them. -/
theorem Lemmas.forLoop_inv_idx {α : Type} (J : Nat → α → Prop) (l : Int) (f g : Int → α → α) (cnt : Nat)
    (h : ∀ k, k < cnt → ∀ a, J k a → f (l + k) a = g (l + k) a ∧ J (k + 1) (g (l + k) a)) (a0 : α) (h0 : J 0 a0) :
    forLoop l cnt f a0 = forLoop l cnt g a0 ∧ J cnt (forLoop l cnt g a0) :=
  KernelLang.Lemmas.forLoop_inv_count (fun k b => forLoop l k f a0 = b ∧ J k b) l cnt g a0 ⟨rfl, h0⟩
    fun k b hk hb => by
      obtain ⟨e, j⟩ := h k hk b hb.2
      exact ⟨by rw [KernelLang.Lemmas.forLoop_succ, hb.1, e], j⟩

end Bound

end NumLean.KernelLang
