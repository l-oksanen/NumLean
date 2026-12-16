/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.PolyLemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Ring

/-!
# The value of signed polynomials

The lemmas of `InBounds.SPoly` (`Machine/Poly.lean`), in the namespace `InBounds.Lemmas.SPoly`:

* the value of a polynomial with integer coefficients under `norm`, `+`, `-`, `*`, a literal and an atom; what
  `nonneg`, `le`, `lit?` and `divLit` say about the value;
* `InBounds.Coh ν`: the atoms of products and quotients (`Bound.Atom.mul`, `Bound.Atom.cdiv`) have the values of
  the products and the quotients; `Lemmas.SPoly.quotBound_sound`: the bound of a quotient by a polynomial.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace InBounds

open NumLean.KernelLang.Bound (Atom Mono Poly)
open NumLean.KernelLang.Bound.Poly (evalTerms mval)

variable (ν : Atom → Nat)

/-! ### Signed polynomials -/

/-- Removing the common part of every monomial from both lists keeps the difference of the values. -/
theorem Lemmas.evalTerms_cancel (p q : List (Mono × Nat)) :
    ((evalTerms ν (cancelTerms p q).1 : Nat) : Int) - (evalTerms ν (cancelTerms p q).2 : Nat) =
      (evalTerms ν p : Nat) - (evalTerms ν q : Nat) := by
  fun_induction cancelTerms p q
  · simp
  · simp
  · rename_i ih
    simp only [Bound.Lemmas.Poly.evalTerms_cons] at ih ⊢
    split_ifs with h1 h2 h2
    · omega
    · simp only [Bound.Lemmas.Poly.evalTerms_cons]
      push_cast [Nat.cast_sub (Nat.le_of_lt h1)]
      linarith [ih]
    · simp only [Bound.Lemmas.Poly.evalTerms_cons]
      push_cast [Nat.cast_sub (Nat.le_of_lt h2)]
      linarith [ih]
    · rename_i c _ _ c' _ _
      have hc : c = c' := by omega
      subst hc
      push_cast
      linarith [ih]
  · rename_i ih
    simp only [Bound.Lemmas.Poly.evalTerms_cons] at ih ⊢
    push_cast at ih ⊢
    linarith [ih]
  · rename_i ih
    simp only [Bound.Lemmas.Poly.evalTerms_cons] at ih ⊢
    push_cast at ih ⊢
    linarith [ih]

namespace Lemmas.SPoly

/-- Normalising keeps the value. -/
theorem eval_norm (p : SPoly) : p.norm.eval ν = p.eval ν := by
  simp only [SPoly.norm, SPoly.eval, Poly.eval]
  exact Lemmas.evalTerms_cancel ν _ _

/-- The value of a sum. -/
theorem eval_add (p q : SPoly) : (p.add q).eval ν = p.eval ν + q.eval ν := by
  rw [SPoly.add, eval_norm]
  simp only [SPoly.eval, Bound.Lemmas.Poly.eval_add]
  push_cast
  ring

/-- The value of a negation. -/
theorem eval_neg' (p : SPoly) : p.neg'.eval ν = -p.eval ν := by
  simp only [SPoly.neg', SPoly.eval]
  ring

/-- The value of a difference. -/
theorem eval_sub (p q : SPoly) : (p.sub q).eval ν = p.eval ν - q.eval ν := by
  rw [SPoly.sub, eval_add, eval_neg']
  ring

/-- The value of a product. -/
theorem eval_mul (p q : SPoly) : (p.mul q).eval ν = p.eval ν * q.eval ν := by
  rw [SPoly.mul, eval_norm]
  simp only [SPoly.eval, Bound.Lemmas.Poly.eval_add, Bound.Lemmas.Poly.eval_mul]
  push_cast
  ring

/-- The polynomial without terms is zero. -/
theorem eval_empty : (⟨[]⟩ : Poly).eval ν = 0 := rfl

/-- The value of a literal. -/
theorem eval_const (c : Int) : (SPoly.const c).eval ν = c := by
  unfold SPoly.const
  split
  · simp only [SPoly.eval, Bound.Lemmas.Poly.eval_const, eval_empty]
    omega
  · simp only [SPoly.eval, Bound.Lemmas.Poly.eval_const, eval_empty]
    omega

/-- The value of an atom. -/
theorem eval_atom (a : Atom) : (SPoly.atom a).eval ν = ν a := by
  simp only [SPoly.atom, SPoly.eval, Bound.Lemmas.Poly.eval_atom, eval_empty]
  omega

/-- A polynomial without subtracted terms is non-negative. -/
theorem nonneg_sound (p : SPoly) (h : p.nonneg = true) : 0 ≤ p.eval ν := by
  have h0 : p.neg.terms = [] := by simpa [SPoly.nonneg] using h
  have h1 : p.neg.eval ν = 0 := by simp [Poly.eval, h0, evalTerms]
  simp only [SPoly.eval, h1]
  omega

/-- `le` implies the order of the values. -/
theorem le_sound (p q : SPoly) (h : p.le q = true) : p.eval ν ≤ q.eval ν := by
  have := Bound.Lemmas.Poly.eval_le_of_le ν _ _ h
  rw [Bound.Lemmas.Poly.eval_add, Bound.Lemmas.Poly.eval_add] at this
  unfold SPoly.eval
  omega

/-- A polynomial that is a literal has that value. -/
theorem lit?_sound (p : SPoly) (c : Int) (h : p.lit? = some c) : p.eval ν = c := by
  unfold SPoly.lit? at h
  split at h
  · simp_all [SPoly.eval, Poly.eval, evalTerms]
  · rename_i c' hp hn
    simp_all [SPoly.eval, Poly.eval, evalTerms, mval]
  · rename_i c' hp hn
    simp_all [SPoly.eval, Poly.eval, evalTerms, mval]
  · simp at h

/-- The quotient by a non-negative literal of a non-negative integer below `p` is at most `divLit c p`. -/
theorem divLit_sound (p : SPoly) {c x : Int} (hx : 0 ≤ x) (hp : x ≤ p.eval ν) :
    x.tdiv c ≤ (p.divLit c).eval ν := by
  unfold SPoly.divLit
  split
  · rename_i m hm
    split
    · rename_i hc
      rw [eval_const, lit?_sound ν p m hm] at *
      rw [Int.tdiv_eq_ediv_of_nonneg hx, Int.tdiv_eq_ediv_of_nonneg (Int.le_trans hx hp)]
      exact Int.ediv_le_ediv hc hp
    · exact Int.le_trans (Int.tdiv_le_self c hx) hp
  · exact Int.le_trans (Int.tdiv_le_self c hx) hp

end Lemmas.SPoly

/-- **The numbers of the products and of the quotients are what their atoms say** (`Atom.mul`, `Atom.cdiv`), for
atoms that are not symbolic. -/
def Coh : Prop :=
  (∀ a b : Atom, a.isSym = false → b.isSym = false → ν (.mul a b) = ν a * ν b) ∧
    ∀ a c : Atom, a.isSym = false → c.isSym = false → ν (.cdiv a c) = (ν a - 1) / ν c + 1

namespace Lemmas.SPoly

/-- The atom of a product of atoms that are not symbolic is not symbolic and has the value of the product. -/
theorem prodAtom_spec (hν : Coh ν) : ∀ (a : Atom) (m : Mono), (a :: m).all (fun a => !a.isSym) = true →
    (SPoly.prodAtom a m).isSym = false ∧ ν (SPoly.prodAtom a m) = mval ν (a :: m)
  | a, [], h => by
    have ha : a.isSym = false := by simpa using h
    exact ⟨ha, by simp [SPoly.prodAtom, mval]⟩
  | a, b :: m, h => by
    have h' : a.isSym = false ∧ (b :: m).all (fun a => !a.isSym) = true := by
      rw [List.all_cons] at h
      simpa using h
    have ih := prodAtom_spec hν b m h'.2
    refine ⟨rfl, ?_⟩
    rw [SPoly.prodAtom, hν.1 a _ h'.1 ih.1, ih.2]
    simp [mval]

/-- A polynomial that is a product of atoms has the value of the product, and the atoms are not symbolic. -/
theorem mono?_sound {p : SPoly} {a : Atom} {m : Mono} (h : p.mono? = some (a, m)) :
    (a :: m).all (fun a => !a.isSym) = true ∧ p.eval ν = (mval ν (a :: m) : Nat) := by
  unfold SPoly.mono? at h
  split at h
  · rename_i a' m' hp hn
    split at h
    · rename_i hall
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hall, by simp [SPoly.eval, Poly.eval, hp, hn, evalTerms]⟩
    · simp at h
  · simp at h

/-- **The quotient by `d` of a non-negative integer that is at most `h` is at most `quotBound h d`.** -/
theorem quotBound_sound (hν : Coh ν) {h d q : SPoly} (hq : SPoly.quotBound h d = some q) {x : Int} (hx : 0 ≤ x)
    (hxh : x ≤ h.eval ν) : x.tdiv (d.eval ν) ≤ q.eval ν := by
  unfold SPoly.quotBound at hq
  split at hq
  · rename_i a m c m' h1 h2
    injection hq with hq
    subst hq
    have s1 := mono?_sound ν h1
    have s2 := mono?_sound ν h2
    have p1 := prodAtom_spec ν hν a m s1.1
    have p2 := prodAtom_spec ν hν c m' s2.1
    have e1 := s1.2
    rw [eval_add, eval_const] at e1
    rw [eval_sub, eval_atom, eval_const, hν.2 _ _ p1.1 p2.1, p1.2, p2.2, s2.2]
    generalize mval ν (a :: m) = A at *
    generalize mval ν (c :: m') = C at *
    rw [Int.tdiv_eq_ediv_of_nonneg hx]
    have hA : 1 ≤ A := by omega
    have e : (((A - 1) / C + 1 : Nat) : Int) = ((A : Int) - 1) / (C : Int) + 1 := by
      push_cast [Nat.cast_sub hA]
      rfl
    rw [e]
    have : x / (C : Int) ≤ ((A : Int) - 1) / (C : Int) := by
      by_cases hC : C = 0
      · subst hC; simp
      · exact Int.ediv_le_ediv (by omega) (by omega)
    omega
  · simp at hq

end Lemmas.SPoly

/-- A non-negative literal times the quotient by it of a non-negative integer is at most the integer. -/
theorem Lemmas.mul_tdiv_le {x c : Int} (hx : 0 ≤ x) (hc : 0 ≤ c) : c * x.tdiv c ≤ x := by
  rw [Int.tdiv_eq_ediv_of_nonneg hx]
  by_cases h0 : c = 0
  · subst h0; simpa using hx
  · exact Int.mul_ediv_self_le h0

end InBounds

end NumLean.KernelLang
