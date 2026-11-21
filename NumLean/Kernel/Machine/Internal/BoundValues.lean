module

public import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.Machine.PolyLemmas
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
* `forLoop_inv`: two loops whose iterations agree where an invariant holds.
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

/-- What the abstract environment says about the innermost local: an `int` with a bound is described by it, and
so is every component of a small array of integers with a bound. -/
def HeadOK : (σ : Ty) → Option (Option BV) → σ.denote R → Prop
  | .int, h, x => ∀ v, h = some (some v) → BV.Mem ν (x : Int) v
  | .iarr s, h, x => ∀ v, h = some (some v) → ∀ k : Fin s.numel, BV.Mem ν ((x : SmallTensor Int s).getFlat k) v
  | .real, _, _ => True
  | .bool, _, _ => True
  | .arr _, _, _ => True
  | .uint _, _, _ => True

/-- The abstract environment describes the concrete one. -/
def EnvOK : (Γ : List Ty) → AEnv → Env R Γ → Prop
  | [], _, _ => True
  | σ :: Γ, ρa, ρ => HeadOK ν σ ρa.head? ρ.1 ∧ EnvOK Γ ρa.tail ρ.2

/-- What is known of the innermost local, as the head of the abstract environment. -/
theorem Lemmas.getD_zero_eq_head {ρa : AEnv} {v : BV} (h : ρa.getD 0 none = some v) : ρa.head? = some (some v) := by
  cases ρa <;> simp_all

/-- What is known of an outer local is in the tail of the abstract environment. -/
theorem Lemmas.getD_succ_eq_tail (ρa : AEnv) (j : Nat) : ρa.getD (j + 1) none = ρa.tail.getD j none := by
  cases ρa <;> simp

/-- An `int` local is described by its bound. -/
theorem Lemmas.EnvOK.get : {Γ : List Ty} → (x : Var Γ .int) → (ρa : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ ρa ρ →
    (v : BV) → ρa.getD x.idx none = some v → BV.Mem ν (ρ.get x : Int) v
  | _, .here, _, _, h, v, hv => h.1 v (Lemmas.getD_zero_eq_head hv)
  | _, .there x, ρa, ρ, h, v, hv =>
    Lemmas.EnvOK.get x ρa.tail ρ.2 h.2 v (by rw [← Lemmas.getD_succ_eq_tail]; exact hv)

/-- Every component of a local small array of integers is described by its bound. -/
theorem Lemmas.EnvOK.getArr : {Γ : List Ty} → {q : Rank} → {s : Shape q} → (x : Var Γ (.iarr s)) → (ρa : AEnv) →
    (ρ : Env R Γ) → EnvOK ν Γ ρa ρ → (v : BV) → ρa.getD x.idx none = some v →
    ∀ k : Fin s.numel, BV.Mem ν ((ρ.get x : SmallTensor Int s).getFlat k) v
  | _, _, _, .here, _, _, h, v, hv => h.1 v (Lemmas.getD_zero_eq_head hv)
  | _, _, _, .there x, ρa, ρ, h, v, hv =>
    Lemmas.EnvOK.getArr x ρa.tail ρ.2 h.2 v (by rw [← Lemmas.getD_succ_eq_tail]; exact hv)

/-- For an `int`: a returned bound describes the value. For a small array of integers: every component. -/
def ValOK : (τ : Ty) → Option BV → τ.denote R → Prop
  | .int, r, x => ∀ v, r = some v → BV.Mem ν (x : Int) v
  | .iarr s, r, x => ∀ v, r = some v → ∀ k : Fin s.numel, BV.Mem ν ((x : SmallTensor Int s).getFlat k) v
  | .real, _, _ => True
  | .bool, _, _ => True
  | .arr _, _, _ => True
  | .uint _, _, _ => True

/-- A described value is a described innermost local. -/
theorem Lemmas.HeadOK.of_valOK {σ : Ty} {r : Option BV} {x : σ.denote R} (h : ValOK ν σ r x) :
    HeadOK ν σ (some r) x := by
  cases σ with
  | int =>
    intro v hv
    simp only [Option.some.injEq] at hv
    exact h v hv
  | real => trivial
  | bool => trivial
  | arr n => trivial
  | uint b => trivial
  | iarr s =>
    intro v hv
    simp only [Option.some.injEq] at hv
    exact h v hv

/-- Nothing known of a value is always right. -/
theorem Lemmas.ValOK.none (τ : Ty) (x : τ.denote R) : ValOK ν τ none x := by
  cases τ <;> first | trivial | exact fun v hv => absurd hv (by simp)

/-- A new innermost local. -/
theorem Lemmas.EnvOK.cons {σ : Ty} {Γ : List Ty} {ρa : AEnv} {ρ : Env R Γ} {r : Option BV} {x : σ.denote R}
    (hx : ValOK ν σ r x) (h : EnvOK ν Γ ρa ρ) : EnvOK ν (σ :: Γ) (r :: ρa) (x, ρ) :=
  ⟨Lemmas.HeadOK.of_valOK ν hx, h⟩

/-- Nothing known about a local is always right. -/
theorem Lemmas.HeadOK.none (σ : Ty) (x : σ.denote R) (h : Option (Option BV)) (hh : ∀ v, h ≠ some (some v)) :
    HeadOK ν σ h x := by
  cases σ <;> first | trivial | exact fun v hv => absurd hv (hh v)

/-- An assignment: the abstract and the concrete environment are updated together. -/
theorem Lemmas.EnvOK.set : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → (ρa : AEnv) → (ρ : Env R Γ) →
    EnvOK ν Γ ρa ρ → (r : Option BV) → (y : τ.denote R) → ValOK ν τ r y → EnvOK ν Γ (setAt ρa x.idx r) (ρ.set x y)
  | _, _, .here, ρa, ρ, h, r, y, hy => by
    cases ρa with
    | nil => exact ⟨Lemmas.HeadOK.none ν _ _ _ (by simp [setAt, Var.idx]), h.2⟩
    | cons a as => exact ⟨Lemmas.HeadOK.of_valOK ν hy, h.2⟩
  | _, _, .there x, ρa, ρ, h, r, y, hy => by
    cases ρa with
    | nil =>
      refine ⟨Lemmas.HeadOK.none ν _ _ _ (by simp [setAt, Var.idx]), ?_⟩
      have := Lemmas.EnvOK.set x [] ρ.2 h.2 r y hy
      show EnvOK ν _ (([] : AEnv).set (x.idx + 1) r).tail (Env.set x y ρ.2)
      simpa [setAt] using this
    | cons a as =>
      refine ⟨h.1, ?_⟩
      have := Lemmas.EnvOK.set x as ρ.2 h.2 r y hy
      show EnvOK ν _ ((a :: as).set (x.idx + 1) r).tail (Env.set x y ρ.2)
      simpa [setAt] using this

/-- Knowing nothing about a local is always right. -/
theorem Lemmas.EnvOK.setNone : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → (j : Nat) →
    EnvOK ν Γ ρa ρ → EnvOK ν Γ (setAt ρa j none) ρ
  | [], _, _, _, _ => trivial
  | σ :: Γ, ρa, ρ, j, h => by
    cases ρa with
    | nil => simpa [setAt] using h
    | cons a as =>
      cases j with
      | zero => exact ⟨Lemmas.HeadOK.none ν _ _ _ (by simp [setAt]), h.2⟩
      | succ j =>
        refine ⟨h.1, ?_⟩
        have := Lemmas.EnvOK.setNone as ρ.2 j h.2
        simpa [setAt] using this

/-- Forgetting what is known of some locals is always right. -/
theorem Lemmas.EnvOK.havoc {Γ : List Ty} (ρ : Env R Γ) (l : List Nat) :
    ∀ ρa : AEnv, EnvOK ν Γ ρa ρ → EnvOK ν Γ (l.foldl (fun ρ j => setAt ρ j none) ρa) ρ := by
  induction l with
  | nil => intro ρa h; exact h
  | cons j l ih => intro ρa h; exact ih _ (Lemmas.EnvOK.setNone ν ρa ρ j h)

/-- A vector local may change freely: the abstract environment says nothing about it. -/
theorem Lemmas.EnvOK.setVec : {Γ : List Ty} → {r : Rank} → {s : Shape r} → (x : Var Γ (.arr s)) → (ρa : AEnv) →
    (ρ : Env R Γ) → EnvOK ν Γ ρa ρ → (y : SmallTensor R s) → EnvOK ν Γ ρa (ρ.set x y)
  | _, _, _, .here, _, _, h, _ => ⟨trivial, h.2⟩
  | _, _, _, .there x, ρa, ρ, h, y => ⟨h.1, Lemmas.EnvOK.setVec x ρa.tail ρ.2 h.2 y⟩

/-- An abstract environment that knows nothing describes every environment. -/
theorem Lemmas.EnvOK.nil : {Γ : List Ty} → (ρ : Env R Γ) → EnvOK ν Γ [] ρ
  | [], _ => trivial
  | σ :: _, ρ => ⟨Lemmas.HeadOK.none ν _ _ _ (by simp), Lemmas.EnvOK.nil ρ.2⟩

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
  | σ :: Γ, new, old, ρ, he, h => by
    cases old with
    | nil => exact Lemmas.EnvOK.nil ν ρ
    | cons o os =>
      cases new with
      | nil =>
        simp only [entails, Bool.and_eq_true] at he
        refine ⟨Lemmas.HeadOK.none ν _ _ _ ?_, Lemmas.EnvOK.of_entails [] os ρ.2 he.2 h.2⟩
        intro v hv
        simp only [List.head?_cons, Option.some.injEq] at hv
        rw [hv] at he
        simp at he
      | cons a as =>
        simp only [entails, Bool.and_eq_true] at he
        refine ⟨?_, Lemmas.EnvOK.of_entails as os ρ.2 he.2 h.2⟩
        cases σ with
        | int =>
          intro v hv
          simp only [List.head?_cons, Option.some.injEq] at hv
          subst hv
          cases a with
          | none => simp at he
          | some x => exact Lemmas.mem_of_entails ν (h.1 x rfl) he.1
        | real => trivial
        | bool => trivial
        | arr n => trivial
        | uint b => trivial
        | iarr s =>
          intro v hv
          simp only [List.head?_cons, Option.some.injEq] at hv
          subst hv
          cases a with
          | none => simp at he
          | some x => exact fun k => Lemmas.mem_of_entails ν (h.1 x rfl k) he.1

/-- The join describes whatever its left side describes. -/
theorem Lemmas.EnvOK.join_left : {Γ : List Ty} → (a b : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ a ρ →
    EnvOK ν Γ (joinEnv a b) ρ
  | [], _, _, _, _ => trivial
  | σ :: Γ, a, b, ρ, h => by
    cases a with
    | nil => exact Lemmas.EnvOK.nil ν ρ
    | cons x xs =>
      cases b with
      | nil => exact Lemmas.EnvOK.nil ν ρ
      | cons y ys =>
        refine ⟨?_, Lemmas.EnvOK.join_left xs ys ρ.2 h.2⟩
        cases σ with
        | int =>
          intro v hv
          simp only [joinEnv, List.head?_cons, Option.some.injEq] at hv
          cases x with
          | none => simp [lift2] at hv
          | some vx =>
            cases y with
            | none => simp [lift2] at hv
            | some vy =>
              simp only [lift2, Option.some.injEq] at hv
              exact hv ▸ Lemmas.mem_join_left ν (h.1 vx rfl)
        | real => trivial
        | bool => trivial
        | arr n => trivial
        | uint b => trivial
        | iarr s =>
          intro v hv
          simp only [joinEnv, List.head?_cons, Option.some.injEq] at hv
          cases x with
          | none => simp [lift2] at hv
          | some vx =>
            cases y with
            | none => simp [lift2] at hv
            | some vy =>
              simp only [lift2, Option.some.injEq] at hv
              exact fun k => hv ▸ Lemmas.mem_join_left ν (h.1 vx rfl k)

/-- The join describes whatever its right side describes. -/
theorem Lemmas.EnvOK.join_right : {Γ : List Ty} → (a b : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ b ρ →
    EnvOK ν Γ (joinEnv a b) ρ
  | [], _, _, _, _ => trivial
  | σ :: Γ, a, b, ρ, h => by
    cases a with
    | nil => exact Lemmas.EnvOK.nil ν ρ
    | cons x xs =>
      cases b with
      | nil => exact Lemmas.EnvOK.nil ν ρ
      | cons y ys =>
        refine ⟨?_, Lemmas.EnvOK.join_right xs ys ρ.2 h.2⟩
        cases σ with
        | int =>
          intro v hv
          simp only [joinEnv, List.head?_cons, Option.some.injEq] at hv
          cases x with
          | none => simp [lift2] at hv
          | some vx =>
            cases y with
            | none => simp [lift2] at hv
            | some vy =>
              simp only [lift2, Option.some.injEq] at hv
              exact hv ▸ Lemmas.mem_join_right ν (h.1 vy rfl)
        | real => trivial
        | bool => trivial
        | arr n => trivial
        | uint b => trivial
        | iarr s =>
          intro v hv
          simp only [joinEnv, List.head?_cons, Option.some.injEq] at hv
          cases x with
          | none => simp [lift2] at hv
          | some vx =>
            cases y with
            | none => simp [lift2] at hv
            | some vy =>
              simp only [lift2, Option.some.injEq] at hv
              exact fun k => hv ▸ Lemmas.mem_join_right ν (h.1 vy rfl k)

/-! ### The `int` value at a position, and counters -/

/-- The `int` at a later position of an environment is the one of its tail. -/
theorem Lemmas.intAt_succ {σ : Ty} {Γ : List Ty} (ρ : Env R (σ :: Γ)) (j : Nat) :
    ρ.intAt (j + 1) = Env.intAt ρ.2 j := by
  cases σ <;> rfl

/-- The `int` at the position of an `int` variable is its value. -/
theorem Lemmas.intAt_idx : {Γ : List Ty} → (x : Var Γ .int) → (ρ : Env R Γ) → ρ.intAt x.idx = ρ.get x
  | _, .here, _ => rfl
  | σ :: _, .there x, ρ => by
    have := Lemmas.intAt_idx x ρ.2
    cases σ <;> exact this

/-- A component of a small array changes no `int` value. -/
theorem Lemmas.intAt_set_arr : {Γ : List Ty} → {r : Rank} → {sh : Shape r} → (x : Var Γ (.arr sh)) →
    (y : SmallTensor R sh) → (ρ : Env R Γ) → (j : Nat) → (ρ.set x y).intAt j = ρ.intAt j
  | _ :: _, _, _, .here, _, _, j => by cases j <;> rfl
  | σ :: _, _, _, .there x, y, ρ, j => by
    cases j with
    | zero => cases σ <;> rfl
    | succ j =>
      have := Lemmas.intAt_set_arr x y ρ.2 j
      cases σ <;> exact this

/-- An assignment changes the `int` value at the position of its variable only. -/
theorem Lemmas.intAt_set : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → (y : τ.denote R) → (ρ : Env R Γ) → (j : Nat) →
    j ≠ x.idx → (ρ.set x y).intAt j = ρ.intAt j
  | σ :: _, _, .here, _, _, j, h => by
    cases j with
    | zero => exact absurd rfl h
    | succ j => cases σ <;> rfl
  | σ :: _, _, .there x, y, ρ, j, h => by
    cases j with
    | zero => cases σ <;> rfl
    | succ j =>
      have := Lemmas.intAt_set x y ρ.2 j (by simpa [Var.idx] using h)
      cases σ <;> exact this

/-- An assignment to an `int` variable sets the `int` value at its position. -/
theorem Lemmas.intAt_set_self : {Γ : List Ty} → (x : Var Γ .int) → (y : Int) → (ρ : Env R Γ) →
    (ρ.set x y).intAt x.idx = y
  | _ :: _, .here, _, _ => rfl
  | σ :: _, .there x, y, ρ => by
    have := Lemmas.intAt_set_self x y ρ.2
    cases σ <;> exact this

/-- An `int` local with a bound is described by it, by its position. -/
theorem Lemmas.EnvOK.intAt_mem : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → (j : Nat) → EnvOK ν Γ ρa ρ →
    isIntAt Γ j = true → (v : BV) → ρa.getD j none = some v → BV.Mem ν (ρ.intAt j) v
  | [], _, _, _, _, hi, _, _ => by simp [isIntAt] at hi
  | σ :: Γ, ρa, ρ, 0, h, hi, v, hv => by
    cases σ <;> simp only [isIntAt, Bool.false_eq_true] at hi
    exact h.1 v (Lemmas.getD_zero_eq_head hv)
  | σ :: Γ, ρa, ρ, j + 1, h, hi, v, hv => by
    have hi' : isIntAt Γ j = true := by cases σ <;> exact hi
    have := Lemmas.EnvOK.intAt_mem ρa.tail ρ.2 j h.2 hi' v (by rw [← Lemmas.getD_succ_eq_tail]; exact hv)
    rw [Lemmas.intAt_succ]
    exact this

/-- What is known of a local after forgetting another one is what was known of it. -/
theorem Lemmas.getD_setAt_none {ρa : AEnv} {j j' : Nat} {v : BV} (h : (setAt ρa j none).getD j' none = some v) :
    ρa.getD j' none = some v := by
  simp only [setAt, List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
  split at h
  · split at h <;> simp at h
  · exact h

/-- **A forgotten bound may be claimed again** when the local is an `int` that it describes. -/
theorem Lemmas.EnvOK.of_setNone : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → (j : Nat) →
    EnvOK ν Γ (setAt ρa j none) ρ →
    (∀ v, ρa.getD j none = some v → isIntAt Γ j = true ∧ BV.Mem ν (ρ.intAt j) v) → EnvOK ν Γ ρa ρ
  | [], _, _, _, _, _ => trivial
  | σ :: Γ, [], ρ, j, _, _ => Lemmas.EnvOK.nil ν ρ
  | σ :: Γ, a :: as, ρ, 0, h, hcnd => by
    refine ⟨?_, h.2⟩
    rcases a with _ | v
    · exact Lemmas.HeadOK.none ν _ _ _ (by simp)
    · obtain ⟨hi, hm⟩ := hcnd v rfl
      cases σ <;> simp only [isIntAt, Bool.false_eq_true] at hi
      intro w hw
      simp only [List.head?_cons, Option.some.injEq] at hw
      exact hw ▸ hm
  | σ :: Γ, a :: as, ρ, j + 1, h, hcnd => by
    refine ⟨h.1, Lemmas.EnvOK.of_setNone as ρ.2 j ?_ (fun v hv => ?_)⟩
    · have h2 := h.2
      simpa [setAt] using h2
    · obtain ⟨hi, hm⟩ := hcnd v (by simpa using hv)
      rw [Lemmas.intAt_succ] at hm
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
    have h1 := ih (setAt ρa jd.1 none) h (fun jd' hjd' v hv =>
      hcnd jd' (List.mem_cons_of_mem _ hjd') v (Lemmas.getD_setAt_none hv))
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
theorem Lemmas.forLoop_inv_idx {α : Type} (J : Nat → α → Prop) (l : Int) (f g : Int → α → α) :
    ∀ (cnt : Nat), (∀ k, k < cnt → ∀ a, J k a → f (l + k) a = g (l + k) a ∧ J (k + 1) (g (l + k) a)) → ∀ a0, J 0 a0 →
      forLoop l cnt f a0 = forLoop l cnt g a0 ∧ J cnt (forLoop l cnt g a0) := by
  intro cnt
  induction cnt with
  | zero => intro _ a0 h0; exact ⟨rfl, h0⟩
  | succ n ih =>
    intro h a0 h0
    obtain ⟨e, j⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) a0 h0
    obtain ⟨e', j'⟩ := h n (Nat.lt_succ_self n) _ j
    rw [KernelLang.Lemmas.forLoop_succ, KernelLang.Lemmas.forLoop_succ, e]
    exact ⟨e', j'⟩

/-- **Two loops whose iterations agree where an invariant holds** compute the same, and the invariant holds
after them: `f` and `g` agree at the index `l + k` on every state that satisfies `J`, and `g` keeps `J`. -/
theorem Lemmas.forLoop_inv {α : Type} (J : α → Prop) (l : Int) (f g : Int → α → α) :
    ∀ (cnt : Nat), (∀ k, k < cnt → ∀ a, J a → f (l + k) a = g (l + k) a ∧ J (g (l + k) a)) → ∀ a0, J a0 →
      forLoop l cnt f a0 = forLoop l cnt g a0 ∧ J (forLoop l cnt g a0) := by
  intro cnt
  induction cnt with
  | zero => intro _ a0 h0; exact ⟨rfl, h0⟩
  | succ n ih =>
    intro h a0 h0
    obtain ⟨e, j⟩ := ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) a0 h0
    obtain ⟨e', j'⟩ := h n (Nat.lt_succ_self n) _ j
    rw [KernelLang.Lemmas.forLoop_succ, KernelLang.Lemmas.forLoop_succ, e]
    exact ⟨e', j'⟩

end Bound

end NumLean.KernelLang
