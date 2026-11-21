module

public import NumLean.Kernel.Machine.Internal.InBoundsValues
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Soundness of the conditions of a launch: symbolic atoms

A bound of the walk (`Machine/InBounds.lean`) may mention the value of a local (`Bound.Atom.loc`) or the index of
the running group (`Bound.Atom.gix`). The numbers `ν` of the soundness proof therefore depend on the work item:
they are the numbers of the launch, with the values of the locals of the environment at the atoms `loc`. This
file is what the proof needs when the environment changes, in the namespace `SBound.Lemmas`.

* `SPoly.eval_congr`: a polynomial has the same value for two `ν` that agree on its atoms; `holds_restrict`,
  `EnvOK.restrict`, `factsOK_restrict`: bounds restricted to some atoms (`SV.restrict`) hold for every `ν'` that
  agrees with `ν` on these atoms; `good_congr`: the conditions of a launch do not see the symbolic atoms;
* `SBound.LocOK ν Γ ρ`: the atoms `loc` are the values of the `int` locals of `ρ`; `SBound.reloc ν ρ`: `ν` with
  the atoms `loc` read from `ρ`; `SBound.OffLoc ν ν'`: `ν'` is `ν` but for the atoms `loc`;
* `reloc_tail`, `reloc_of_frame`: the atoms on which `reloc ν ρ'` is `ν`, when a local is added and when `ρ'` is
  `ρ` but for some locals;
* `intAt_eval`: **a statement changes only the locals it assigns** (`Bound.assigned`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace SBound

open NumLean.KernelLang.Bound (Atom Mono Poly)
open NumLean.KernelLang.Bound.Poly (evalTerms mval)

/-! ### Two valuations that agree on some atoms -/

section Congr

variable {ν ν' : Atom → Nat} {f : Atom → Bool} (hf : ∀ a, f a = true → ν' a = ν a)

include hf

/-- A monomial has the same value for two valuations that agree on its atoms. -/
theorem Lemmas.mval_congr : ∀ m : Mono, m.all f = true → mval ν' m = mval ν m
  | [], _ => rfl
  | a :: m, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    have ih := Lemmas.mval_congr m h.2
    simp only [mval, List.map_cons, List.prod_cons] at ih ⊢
    rw [hf a h.1, ih]

/-- A list of terms has the same value for two valuations that agree on its atoms. -/
theorem Lemmas.evalTerms_congr : ∀ t : List (Mono × Nat), t.all (fun t => t.1.all f) = true →
    evalTerms ν' t = evalTerms ν t
  | [], _ => rfl
  | x :: t, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [Bound.Lemmas.Poly.evalTerms_cons, Bound.Lemmas.Poly.evalTerms_cons, Lemmas.mval_congr hf x.1 h.1,
      Lemmas.evalTerms_congr t h.2]

/-- **A polynomial has the same value for two valuations that agree on its atoms.** -/
theorem Lemmas.SPoly.eval_congr {p : SPoly} (hp : p.allAtoms f = true) : p.eval ν' = p.eval ν := by
  simp only [SPoly.allAtoms, Bool.and_eq_true] at hp
  simp only [SPoly.eval, Poly.eval, Lemmas.evalTerms_congr hf _ hp.1, Lemmas.evalTerms_congr hf _ hp.2]

/-- The bounds with only atoms on which two valuations agree hold for one when the bounds hold for the other. -/
theorem Lemmas.holds_restrict {v : SV} {x : Int} (hx : v.Holds ν x) : (v.restrict f).Holds ν' x := by
  refine ⟨fun l hl => ?_, fun h hh => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hl
    rw [Lemmas.SPoly.eval_congr hf h2]
    exact hx.1 l h1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hh
    rw [Lemmas.SPoly.eval_congr hf h2]
    exact hx.2.1 h h1
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    rw [Bool.and_eq_true] at h2
    rw [Lemmas.SPoly.eval_congr hf h2.1, Lemmas.SPoly.eval_congr hf h2.2]
    exact hx.2.2 p h1

/-- Bounds with only atoms on which two valuations agree hold for one when they hold for the other. -/
theorem Lemmas.holds_restrict' {v : SV} {x : Int} (hx : (v.restrict f).Holds ν x) : (v.restrict f).Holds ν' x := by
  refine ⟨fun l hl => ?_, fun h hh => ?_, fun p hp => ?_⟩
  · rw [Lemmas.SPoly.eval_congr hf (List.mem_filter.mp hl).2]
    exact hx.1 l hl
  · rw [Lemmas.SPoly.eval_congr hf (List.mem_filter.mp hh).2]
    exact hx.2.1 h hh
  · have h2 := (List.mem_filter.mp hp).2
    rw [Bool.and_eq_true] at h2
    rw [Lemmas.SPoly.eval_congr hf h2.1, Lemmas.SPoly.eval_congr hf h2.2]
    exact hx.2.2 p hp

section Env

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- Restricted bounds of a value that are right for one valuation are right for the other. -/
theorem Lemmas.SValOK.restrict' {τ : Ty} {r : Option SV} {x : τ.denote R}
    (h : SValOK ν τ (r.map (SV.restrict f)) x) : SValOK ν' τ (r.map (SV.restrict f)) x := by
  cases τ with
  | int =>
    intro v hv
    cases r with
    | none => simp at hv
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hv
      subst hv
      exact Lemmas.holds_restrict' hf (h _ rfl)
  | real => trivial
  | bool => trivial
  | arr _ => trivial
  | uint _ => trivial
  | iarr _ => trivial

/-- **A restricted environment that describes the locals for one valuation describes them for the other.** -/
theorem Lemmas.EnvOK.restrict' : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ (restrictEnv f ρa) ρ →
    EnvOK ν' Γ (restrictEnv f ρa) ρ
  | [], _, _, _ => trivial
  | σ :: Γ, ρa, ρ, h => by
    refine ⟨fun r hr => ?_, ?_⟩
    · cases ρa with
      | nil => simp [restrictEnv] at hr
      | cons a as =>
        simp only [restrictEnv, List.map_cons, List.head?_cons, Option.some.injEq] at hr
        subst hr
        exact Lemmas.SValOK.restrict' hf (h.1 _ (by simp [restrictEnv]))
    · have h2 : EnvOK ν Γ (restrictEnv f ρa.tail) ρ.2 := by
        have := h.2
        simpa [restrictEnv, List.map_tail] using this
      have := Lemmas.EnvOK.restrict' ρa.tail ρ.2 h2
      simpa [restrictEnv, List.map_tail] using this

/-- Restricted bounds of a value are right for the other valuation. -/
theorem Lemmas.SValOK.restrict {τ : Ty} {r : Option SV} {x : τ.denote R} (h : SValOK ν τ r x) :
    SValOK ν' τ (r.map (SV.restrict f)) x := by
  cases τ with
  | int =>
    intro v hv
    cases r with
    | none => simp at hv
    | some w =>
      simp only [Option.map_some, Option.some.injEq] at hv
      subst hv
      exact Lemmas.holds_restrict hf (h w rfl)
  | real => trivial
  | bool => trivial
  | arr _ => trivial
  | uint _ => trivial
  | iarr _ => trivial

/-- **A restricted environment describes the locals for the other valuation.** -/
theorem Lemmas.EnvOK.restrict : {Γ : List Ty} → (ρa : AEnv) → (ρ : Env R Γ) → EnvOK ν Γ ρa ρ →
    EnvOK ν' Γ (restrictEnv f ρa) ρ
  | [], _, _, _ => trivial
  | σ :: Γ, ρa, ρ, h => by
    refine ⟨fun r hr => ?_, ?_⟩
    · cases ρa with
      | nil => simp [restrictEnv] at hr
      | cons a as =>
        simp only [restrictEnv, List.map_cons, List.head?_cons, Option.some.injEq] at hr
        subst hr
        exact Lemmas.SValOK.restrict hf (h.1 a (by simp))
    · have := Lemmas.EnvOK.restrict ρa.tail ρ.2 h.2
      simpa [restrictEnv, List.map_tail] using this

variable {S : Sig}

/-- Restricted facts hold for the other valuation. -/
theorem Lemmas.factsOK_restrict {c : Ctx R S} {Γ : List Ty} {ρ : Env R Γ} {F : Facts} (hF : FactsOK ν c ρ F) :
    FactsOK ν' c ρ (restrictFacts f F) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact Lemmas.holds_restrict hf (hF q hq)

end Env

end Congr

/-- **A condition of a launch does not see the symbolic atoms**: it holds for two valuations that agree on the
atoms that are not symbolic. -/
theorem Lemmas.cond_holds_congr {ν ν' : Atom → Nat} (pos epos : Nat → Bool) (hs : ∀ a, a.isSym = false → ν' a = ν a)
    (c : Cond) : c.holds ν' pos epos = c.holds ν pos epos := by
  cases c with
  | any alts =>
    simp only [Cond.holds]
    congr 1
    funext p
    cases hl : p.launch with
    | false => rfl
    | true =>
      rw [Lemmas.SPoly.eval_congr (f := fun a => !a.isSym) (fun a ha => hs a (by simpa using ha)) hl]
  | param j => rfl
  | elems b => rfl

/-- A good state is good for every valuation with the same atoms that are not symbolic. -/
theorem Lemmas.good_congr {ν ν' : Atom → Nat} (pos epos : Nat → Bool) (hs : ∀ a, a.isSym = false → ν' a = ν a)
    {s : St} (g : s.Good ν pos epos) : s.Good ν' pos epos :=
  ⟨g.1, fun c hc => by rw [Lemmas.cond_holds_congr pos epos hs]; exact g.2 c hc⟩

/-! ### The values of the locals -/

/-- `ν'` is `ν` but for the values of the locals. -/
def OffLoc (ν ν' : Atom → Nat) : Prop := ∀ a, a.isLoc = false → ν' a = ν a

/-- `OffLoc` is reflexive. -/
theorem Lemmas.OffLoc.refl (ν : Atom → Nat) : OffLoc ν ν := fun _ _ => rfl

/-- `OffLoc` is transitive. -/
theorem Lemmas.OffLoc.trans {ν ν' ν'' : Atom → Nat} (h : OffLoc ν ν') (h' : OffLoc ν' ν'') : OffLoc ν ν'' :=
  fun a ha => (h' a ha).trans (h a ha)

/-- An atom that is not symbolic is not the value of a local. -/
theorem Lemmas.isLoc_of_isSym {a : Atom} (h : a.isSym = false) : a.isLoc = false := by
  cases a <;> first | rfl | simp [Atom.isSym] at h

/-- A good state is good for the valuation with other values of the locals. -/
theorem Lemmas.good_offLoc {ν ν' : Atom → Nat} (pos epos : Nat → Bool) (h : OffLoc ν ν') {s : St}
    (g : s.Good ν pos epos) : s.Good ν' pos epos :=
  Lemmas.good_congr pos epos (fun a ha => h a (Lemmas.isLoc_of_isSym ha)) g

section Loc

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The atoms `loc` are the values of the locals**: the atom of the level `l` is the value of the `int` local
at that level of `ρ` when it is not negative (its natural part in general). The level of the local at the
position `j` of `Γ` is `Γ.length - 1 - j`. -/
def LocOK (ν : Atom → Nat) (Γ : List Ty) (ρ : Env R Γ) : Prop :=
  ∀ l, l < Γ.length → ν (.loc l) = (ρ.intAt (Γ.length - 1 - l)).toNat

/-- The valuation `ν` with the atoms `loc` of the locals of `ρ` read from `ρ`. -/
def reloc (ν : Atom → Nat) {Γ : List Ty} (ρ : Env R Γ) : Atom → Nat
  | .loc l => if l < Γ.length then (ρ.intAt (Γ.length - 1 - l)).toNat else ν (.loc l)
  | a => ν a

variable {ν : Atom → Nat} {Γ : List Ty}

/-- `reloc ν ρ` is `ν` but for the values of the locals. -/
theorem Lemmas.offLoc_reloc (ν : Atom → Nat) (ρ : Env R Γ) : OffLoc ν (reloc ν ρ) := by
  intro a ha
  cases a <;> first | rfl | simp [Atom.isLoc] at ha

/-- The atoms `loc` of `reloc ν ρ` are the values of the locals of `ρ`. -/
theorem Lemmas.locOK_reloc (ν : Atom → Nat) (ρ : Env R Γ) : LocOK (reloc ν ρ) Γ ρ := fun l hl => by
  simp [reloc, hl]

/-- A valuation whose atoms `loc` are the values of the locals of `ρ` is `reloc ν ρ`. -/
theorem Lemmas.reloc_eq_self {ρ : Env R Γ} (h : LocOK ν Γ ρ) : reloc ν ρ = ν := by
  funext a
  cases a <;> try rfl
  case loc l =>
    show (if l < Γ.length then _ else _) = _
    split
    · rename_i hl; exact (h l hl).symm
    · rfl

/-- Reading the locals twice is reading them from the last environment. -/
theorem Lemmas.reloc_reloc (ν : Atom → Nat) (ρ1 ρ2 : Env R Γ) : reloc (reloc ν ρ1) ρ2 = reloc ν ρ2 := by
  funext a
  cases a <;> try rfl
  case loc l =>
    show (if l < Γ.length then _ else reloc ν ρ1 (.loc l)) = (if l < Γ.length then _ else _)
    split
    · rfl
    · rename_i hl; simp [reloc, hl]

/-- The `int` at a later position of an environment is the one of its tail. -/
theorem Lemmas.intAt_succ {σ : Ty} (ρ : Env R (σ :: Γ)) (j : Nat) : ρ.intAt (j + 1) = Env.intAt ρ.2 j := by
  cases σ <;> rfl

/-- **With one more local**, the valuation read from the environment is, off the atom of the new local, the one
read from its tail. -/
theorem Lemmas.reloc_tail (ν : Atom → Nat) {σ : Ty} (ρ : Env R (σ :: Γ)) :
    ∀ a, notLocIn [Γ.length] a = true → reloc ν ρ a = reloc ν ρ.2 a := by
  intro a ha
  cases a <;> try rfl
  case loc l =>
    have hne : l ≠ Γ.length := by simpa [notLocIn] using ha
    show (if l < (σ :: Γ).length then (ρ.intAt ((σ :: Γ).length - 1 - l)).toNat else ν (.loc l))
      = (if l < Γ.length then ((Env.intAt ρ.2 (Γ.length - 1 - l))).toNat else ν (.loc l))
    by_cases hl : l < Γ.length
    · have e : (σ :: Γ).length - 1 - l = (Γ.length - 1 - l) + 1 := by simp only [List.length_cons]; omega
      rw [ite_eq_left hl, ite_eq_left (by simp only [List.length_cons]; omega), e, Lemmas.intAt_succ]
    · rw [ite_eq_right hl, ite_eq_right (by simp only [List.length_cons]; omega)]

/-- **After a change of some locals**, the valuation read from the new environment is `ν` off the atoms of the
locals that changed: `ρ'` has the `int` values of `ρ` but at the positions `js`. -/
theorem Lemmas.reloc_of_frame {ρ ρ' : Env R Γ} (h : LocOK ν Γ ρ) (js : List Nat)
    (hfr : ∀ j, j ∉ js → ρ'.intAt j = ρ.intAt j) :
    ∀ a, notLocIn (levels Γ.length js) a = true → reloc ν ρ' a = ν a := by
  intro a ha
  cases a <;> try rfl
  case loc l =>
    have hnl : l ∉ levels Γ.length js := by simpa [notLocIn] using ha
    show (if l < Γ.length then _ else _) = _
    split
    · rename_i hl
      have hj : Γ.length - 1 - l ∉ js := fun hm =>
        hnl (List.mem_map.mpr ⟨_, hm, by omega⟩)
      rw [hfr _ hj, h l hl]
    · rfl

/-- The atoms other than the values of the locals at the levels `l :: ls`. -/
theorem Lemmas.notLocIn_cons {l : Nat} {ls : List Nat} {a : Atom} (h : notLocIn (l :: ls) a = true) :
    notLocIn [l] a = true ∧ notLocIn ls a = true := by
  cases a <;> try exact ⟨rfl, rfl⟩
  case loc k =>
    simp only [notLocIn, List.contains_cons, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_nil, Bool.or_false] at h ⊢
    exact ⟨h.1, h.2⟩

/-- An environment with the same `int` values gives the same valuation. -/
theorem Lemmas.reloc_congr (ν : Atom → Nat) {ρ ρ' : Env R Γ} (h : ∀ j, ρ'.intAt j = ρ.intAt j) :
    reloc ν ρ' = reloc ν ρ := by
  funext a
  cases a <;> try rfl
  case loc l =>
    show (if l < Γ.length then _ else _) = (if l < Γ.length then _ else _)
    rw [h]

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

/-- The position of a variable is one of its context. -/
theorem Lemmas.idx_lt : {Γ : List Ty} → {τ : Ty} → (x : Var Γ τ) → x.idx < Γ.length
  | _ :: _, _, .here => Nat.succ_pos _
  | _ :: _, _, .there x => Nat.succ_lt_succ (Lemmas.idx_lt x)

end Loc

section Frame

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- A position that the tail of a statement under one more local does not assign. -/
theorem Lemmas.succ_not_mem_assigned {l : List Nat} {j : Nat}
    (h : j ∉ l.filterMap fun j => if j = 0 then none else some (j - 1)) : j + 1 ∉ l := fun hm =>
  h (List.mem_filterMap.mpr ⟨j + 1, hm, by simp⟩)

/-- **A statement changes only the locals it assigns**: the `int` value at a position that is not one of
`Bound.assigned` is the same after the statement. -/
theorem Lemmas.intAt_eval (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (j : Nat), j ∉ Bound.assigned s → (s.eval c ρ).intAt j = ρ.intAt j := by
  induction s with
  | skip => intro ρ j _; rfl
  | seq a b iha ihb =>
    intro ρ j h
    simp only [Bound.assigned, List.mem_append, not_or] at h
    show (b.eval c (a.eval c ρ)).intAt j = _
    rw [ihb _ j h.2, iha ρ j h.1]
  | assign v e =>
    intro ρ j h
    simp only [Bound.assigned, List.mem_singleton] at h
    exact Lemmas.intAt_set v _ ρ j h
  | setComp v k e =>
    intro ρ j h
    simp only [Bound.assigned, List.mem_singleton] at h
    exact Lemmas.intAt_set v _ ρ j h
  | letMut e rest ih =>
    intro ρ j h
    have := ih (e.eval c ρ, ρ) (j + 1) (Lemmas.succ_not_mem_assigned h)
    rw [Lemmas.intAt_succ, Lemmas.intAt_succ] at this
    exact this
  | ite k t e iht ihe =>
    intro ρ j h
    simp only [Bound.assigned, List.mem_append, not_or] at h
    show (bif k.eval c ρ then t.eval c ρ else e.eval c ρ).intAt j = _
    cases k.eval c ρ
    · exact ihe ρ j h.2
    · exact iht ρ j h.1
  | forRange lo hi body ih =>
    intro ρ j h
    have h' := Lemmas.succ_not_mem_assigned h
    show (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat (fun i ρ => (body.eval c (i, ρ)).2) ρ).intAt j = _
    generalize (hi.eval c ρ - lo.eval c ρ).toNat = n
    induction n with
    | zero => rfl
    | succ n ihn =>
      rw [KernelLang.Lemmas.forLoop_succ]
      have := ih ((lo.eval c ρ + (n : Int) : Int), forLoop (lo.eval c ρ) n (fun i ρ => (body.eval c (i, ρ)).2) ρ)
        (j + 1) h'
      rw [Lemmas.intAt_succ, Lemmas.intAt_succ] at this
      rw [this, ihn]
  | store b i e => intro ρ j _; rfl

/-- The body of a statement under one more local changes only the outer locals it assigns. -/
theorem Lemmas.intAt_eval_tail (c : Ctx R S) {Γ : List Ty} {σ : Ty} (s : Stmt S (σ :: Γ)) (ρ : Env R (σ :: Γ))
    (j : Nat) (h : j ∉ (Bound.assigned s).filterMap fun j => if j = 0 then none else some (j - 1)) :
    Env.intAt (s.eval c ρ).2 j = Env.intAt ρ.2 j := by
  have := Lemmas.intAt_eval c s ρ (j + 1) (Lemmas.succ_not_mem_assigned h)
  rw [Lemmas.intAt_succ, Lemmas.intAt_succ] at this
  exact this

end Frame

end SBound

end NumLean.KernelLang
