/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Test
public import NumLean.Kernel.Machine.CallsPreLemmas

/-!
# The test of a launch: the proofs

The proofs of `Host/TestLemmas.lean`: the numbers that the test of a launch reads without lists are the numbers
`Kernel.atoms` of the launch (`Host.Internal.atom_eq`), its polynomial and its conditions are evaluated to
`Bound.Poly.eval` and `Kernel.condsHold` (`polyVal_eq`, `condsOK_eq`), and a verdict that runs the C means that
`Kernel.launchWidth` and `Kernel.launchInBounds` accept the launch (`test_sound`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The view of a buffer has its number of elements. -/
theorem Internal.view_size : {τ : Ty} → (b : AnyBuf R τ) → b.view.size = b.size
  | _, .scalar _ _ => rfl
  | _, .array _ _ => rfl
  | _, .ints .. => rfl
  | _, .u32s .. => rfl
  | _, .u64s .. => rfl

/-- The view of a buffer has its extents. -/
theorem Internal.view_dims : {τ : Ty} → (b : AnyBuf R τ) → b.view.dims = b.dims
  | _, .scalar _ _ => rfl
  | _, .array _ _ => rfl
  | _, .ints .. => rfl
  | _, .u32s .. => rfl
  | _, .u64s .. => rfl

omit [ROps R] in
/-- `bufMag` is the magnitude of the proved range. -/
theorem Internal.bufMag_eq : {τ : Ty} → (b : AnyBuf R τ) → (b.erange.map Range.Itv.mag).getD 0 = bufMag b
  | _, .scalar _ _ => rfl
  | _, .array _ _ => rfl
  | _, .ints .. => rfl
  | _, .u32s .. => rfl
  | _, .u64s .. => rfl

omit [ROps R] in
/-- `bufNonneg` is the sign of the proved range. -/
theorem Internal.bufNonneg_eq : {τ : Ty} → (b : AnyBuf R τ) →
    (b.erange.map fun r => decide (0 ≤ r.lo)).getD false = bufNonneg b
  | _, .scalar _ _ => rfl
  | _, .array _ _ => rfl
  | _, .ints .. => rfl
  | _, .u32s .. => rfl
  | _, .u64s .. => rfl

/-- `insSize` is the size of the view. -/
theorem Internal.insSize_eq : (Γ : List Ty) → (ins : Ins R Γ) → (b : Nat) →
    Bufs.sizeAt (Ins.views Γ ins) b = insSize Γ ins b
  | [], _, _ => rfl
  | _ :: _, ins, 0 => Internal.view_size ins.1
  | _ :: Γ, ins, b + 1 => Internal.insSize_eq Γ ins.2 b

/-- `insDim` is the extent of the view. -/
theorem Internal.insDim_eq : (Γ : List Ty) → (ins : Ins R Γ) → (b a : Nat) →
    Bufs.dimAt (Ins.views Γ ins) b a = insDim Γ ins b a
  | [], _, _, _ => rfl
  | _ :: _, ins, 0, a => by
    show (ins.1.view).dims.getD a 1 = ins.1.dims.getD a 1
    rw [Internal.view_dims]
  | _ :: Γ, ins, b + 1, a => Internal.insDim_eq Γ ins.2 b a

omit [ROps R] in
/-- `insMag` is the entry of `Ins.emags`. -/
theorem Internal.insMag_eq : (Γ : List Ty) → (ins : Ins R Γ) → (b : Nat) →
    (Ins.emags Γ ins).getD b 0 = insMag Γ ins b
  | [], _, _ => rfl
  | _ :: _, ins, 0 => Internal.bufMag_eq ins.1
  | _ :: Γ, ins, b + 1 => Internal.insMag_eq Γ ins.2 b

omit [ROps R] in
/-- `insNonneg` is the entry of `Ins.enonneg`. -/
theorem Internal.insNonneg_eq : (Γ : List Ty) → (ins : Ins R Γ) → (b : Nat) →
    (Ins.enonneg Γ ins).getD b false = insNonneg Γ ins b
  | [], _, _ => rfl
  | _ :: _, ins, 0 => Internal.bufNonneg_eq ins.1
  | _ :: Γ, ins, b + 1 => Internal.insNonneg_eq Γ ins.2 b

/-- The entries of `osizes`. -/
theorem Internal.osizes_getD (o n j : Nat) : (osizes o n).getD j 0 = if j = o then n else 0 := by
  unfold osizes
  induction o generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp
  | succ o ih =>
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j =>
      have := ih j
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ, Nat.add_right_cancel_iff]
      exact this

/-- The numbers read without lists are `Kernel.atoms` of the launch. -/
theorem Internal.atom_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o n : Nat) :
    atom k params ins gdims (axesSize gdims) o n =
      k.atoms params (Ins.views k.sig.bufs ins) gdims (osizes o n) (Ins.emags k.sig.bufs ins) := by
  funext a
  induction a with
  | groups => rfl
  | gdim j => rfl
  | gaxis0 r => rfl
  | size b => exact (Internal.insSize_eq _ ins b).symm
  | dim b a => exact (Internal.insDim_eq _ ins b a).symm
  | osize j => exact (Internal.osizes_getD o n j).symm
  | param j => rfl
  | erange b => exact (Internal.insMag_eq _ ins b).symm
  | loc l => rfl
  | gix r k => rfl
  | mul a b iha ihb => simp only [atom, Kernel.atoms, iha, ihb]
  | cdiv a c iha ihc => simp only [atom, Kernel.atoms, iha, ihc, cdiv]

/-- `monoVal` of a monomial with a first atom. -/
theorem Internal.monoVal_cons (ν : Bound.Atom → Nat) (a : Bound.Atom) (m : Bound.Mono) :
    monoVal ν (a :: m) = ν a * monoVal ν m := by
  cases m <;> simp [monoVal]

/-- `monoVal` is the value of the monomial. -/
theorem Internal.monoVal_eq (ν : Bound.Atom → Nat) : (m : Bound.Mono) → monoVal ν m = Bound.Poly.mval ν m
  | [] => by simp [monoVal, Bound.Poly.mval]
  | a :: m => by
    rw [Internal.monoVal_cons, Internal.monoVal_eq ν m]
    simp [Bound.Poly.mval]

/-- `termVal` is the coefficient times the value of the monomial. -/
theorem Internal.termVal_eq (ν : Bound.Atom → Nat) (t : Bound.Mono × Nat) :
    termVal ν t = t.2 * Bound.Poly.mval ν t.1 := by
  obtain ⟨m, c⟩ := t
  cases m with
  | nil => simp [termVal, Bound.Poly.mval]
  | cons a m =>
    simp only [termVal, Internal.monoVal_eq]
    split <;> simp_all

/-- `polyVal` of a list of terms with a first term. -/
theorem Internal.polyVal_cons (ν : Bound.Atom → Nat) (t : Bound.Mono × Nat) (ts : List (Bound.Mono × Nat)) :
    polyVal ν (t :: ts) = termVal ν t + polyVal ν ts := by
  cases ts <;> simp [polyVal]

/-- `polyVal` is the value of the terms. -/
theorem Internal.polyVal_eq' (ν : Bound.Atom → Nat) : (ts : List (Bound.Mono × Nat)) →
    polyVal ν ts = Bound.Poly.evalTerms ν ts
  | [] => by simp [polyVal, Bound.Poly.evalTerms]
  | t :: ts => by
    rw [Internal.polyVal_cons, Internal.polyVal_eq' ν ts, Internal.termVal_eq]
    simp [Bound.Poly.evalTerms]

/-- `polyVal` is `Bound.Poly.eval`. -/
theorem Internal.polyVal_eq (ν : Bound.Atom → Nat) (p : Bound.Poly) : polyVal ν p.terms = p.eval ν :=
  Internal.polyVal_eq' ν p.terms

/-- `anyNonneg` of a list with a first polynomial. -/
theorem Internal.anyNonneg_cons (ν : Bound.Atom → Nat) (p : InBounds.SPoly) (ps : List InBounds.SPoly) :
    anyNonneg ν (p :: ps) = (Nat.ble (polyVal ν p.neg.terms) (polyVal ν p.pos.terms) || anyNonneg ν ps) := by
  cases ps <;> simp [anyNonneg]

/-- `anyNonneg` of the alternatives in the numbers of a launch is the condition `Cond.any`. -/
theorem Internal.anyNonneg_eq (ν : Bound.Atom → Nat) : (alts : List InBounds.SPoly) →
    anyNonneg ν (alts.filter InBounds.SPoly.launch) = alts.any fun p => p.launch && decide (0 ≤ p.eval ν)
  | [] => rfl
  | p :: ps => by
    rw [List.any_cons, ← Internal.anyNonneg_eq ν ps, List.filter_cons]
    cases hp : p.launch with
    | false => simp
    | true =>
      simp only [ite_true, Internal.anyNonneg_cons, Bool.true_and, Internal.polyVal_eq]
      congr 1
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
      unfold InBounds.SPoly.eval
      omega

omit [ROps R] in
/-- `condsOK` of a list with a first condition. -/
theorem Internal.condsOK_cons (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ)
    (c : InBounds.Cond) (cs : List InBounds.Cond) :
    condsOK ν ps params Γ ins (c :: cs) = (condOK ν ps params Γ ins c && condsOK ν ps params Γ ins cs) := by
  cases cs <;> simp [condsOK]

omit [ROps R] in
/-- `condsOK` of the conditions of a plan is every `Cond.holds`. -/
theorem Internal.condsOK_eq (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ) :
    (cs : List InBounds.Cond) →
    condsOK ν ps params Γ ins (cs.map condLaunch) =
      cs.all fun c => c.holds ν (fun j => decide (0 ≤ params.intAt j)) (fun b => (Ins.enonneg Γ ins).getD b false)
  | [] => rfl
  | .any alts :: cs => by
    rw [List.map_cons, condLaunch, Internal.condsOK_cons, Internal.condsOK_eq ν ps params Γ ins cs, List.all_cons,
      condOK, Internal.anyNonneg_eq]
    rfl
  | .param j :: cs => by
    show condsOK ν ps params Γ ins (.param j :: cs.map condLaunch) = _
    rw [Internal.condsOK_cons, Internal.condsOK_eq ν ps params Γ ins cs, List.all_cons]
    rfl
  | .elems b :: cs => by
    show condsOK ν ps params Γ ins (.elems b :: cs.map condLaunch) = _
    rw [Internal.condsOK_cons, Internal.condsOK_eq ν ps params Γ ins cs, List.all_cons, condOK,
      ← Internal.insNonneg_eq]
    rfl

omit [ROps R] in
/-- The flag from the conditions of a plan is the flag from the conditions of the kernel. -/
theorem Internal.conds_eq (ν : Bound.Atom → Nat) (ps : List Ty) (params : Env R ps) (Γ : List Ty) (ins : Ins R Γ)
    (cs? : Option (List InBounds.Cond)) :
    (match cs?.map (List.map condLaunch) with
      | none => false
      | some cs => condsOK ν ps params Γ ins cs) =
    (match cs? with
      | none => false
      | some cs =>
        cs.all fun c => c.holds ν (fun j => decide (0 ≤ params.intAt j)) (fun b => (Ins.enonneg Γ ins).getD b false)) := by
  cases cs? with
  | none => rfl
  | some cs => exact Internal.condsOK_eq ν ps params Γ ins cs

/-- The limit tested by a shift is the limit. -/
theorem Internal.below_iff (b s : Nat) : below b s = true ↔ b < 2 ^ s := by
  unfold below
  rw [beq_iff_eq, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos s))
    · exact h
  · exact Or.inr

/-- `below` as a decision. -/
theorem Internal.below_eq (b s : Nat) : below b s = decide (b < 2 ^ s) := by
  rw [Bool.eq_iff_iff, Internal.below_iff, decide_eq_true_eq]

/-- The elements of an output rounded up. -/
theorem Internal.elemsUp_eq (m wd : Nat) : elemsUp m wd = (m + wd - 1) / wd := by
  unfold elemsUp
  split
  · next h => subst h; simp
  · rfl

/-- The elements of an output rounded down. -/
theorem Internal.elemsDown_eq (m wd : Nat) : elemsDown m wd = m / wd := by
  unfold elemsDown
  split
  · next h => subst h; simp
  · rfl

/-- The verdict from the bound `B` of the integers, the scalars `m` of the output and the flag `A`. -/
theorem Internal.verdict_cases (B m : Nat) (A : Bool) (w : IntW)
    (h : (if (decide (B < 2 ^ 63) && decide (m < 2 ^ 63)) = true then
            (if (decide (B < 2 ^ 31) && decide (m < 2 ^ 31)) = true then (if A = true then Verdict.i32In else Verdict.i32)
             else (if A = true then Verdict.i64In else Verdict.i64))
          else Verdict.semantics).width? = some w) :
    (∃ w' : IntW, (if B < 2 ^ 31 then some IntW.i32 else if B < 2 ^ 63 then some IntW.i64 else none) = some w' ∧
      w'.limit ≤ w.limit) ∧ m < w.limit ∧
    ((if (decide (B < 2 ^ 63) && decide (m < 2 ^ 63)) = true then
            (if (decide (B < 2 ^ 31) && decide (m < 2 ^ 31)) = true then (if A = true then Verdict.i32In else Verdict.i32)
             else (if A = true then Verdict.i64In else Verdict.i64))
          else Verdict.semantics).allIn = true → A = true) := by
  have e63 : (2 : Nat) ^ 63 = 9223372036854775808 := by norm_num
  have e31 : (2 : Nat) ^ 31 = 2147483648 := by norm_num
  simp only [e63, e31] at h ⊢
  by_cases h1 : B < 9223372036854775808 <;> by_cases h2 : m < 9223372036854775808 <;>
    by_cases h3 : B < 2147483648 <;> by_cases h4 : m < 2147483648 <;>
    cases A <;> simp [h1, h2, h3, h4, Verdict.width?, Verdict.allIn] at h ⊢ <;> subst h <;>
    simp [IntW.limit] <;> omega

/-- A verdict that runs the C means that the launch passed every test. -/
theorem Internal.test_sound (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o m : Nat) (proved : Bool) (w : IntW) (h : ((Plan.of k).test k params ins gdims o m proved).width? = some w) :
    (proved = false → k.CallsPre params (Ins.views k.sig.bufs ins) gdims) ∧
    gridOK (Codegen.gridRank k) gdims = true ∧ storesOK k.sig.bufs ins = true ∧
    (∃ w' : IntW, k.launchWidth params ins gdims (osizes o ((m + (k.sig.outs.map Ty.width).getD o 1 - 1)
      / (k.sig.outs.map Ty.width).getD o 1)) = some w' ∧ w'.limit ≤ w.limit) ∧
    m < w.limit ∧
    (((Plan.of k).test k params ins gdims o m proved).allIn = true →
      k.launchInBounds params ins gdims (osizes o (m / (k.sig.outs.map Ty.width).getD o 1)) true = true) := by
  -- the first test: a kernel with a precondition and no proof runs the semantics
  have hpre : (k.hasPre && !proved) = false := by
    cases hq : (k.hasPre && !proved)
    · rfl
    · simp only [Plan.test, Plan.of, hq, ite_true] at h
      exact absurd h (by simp [Verdict.width?])
  refine ⟨fun hp => Kernel.Lemmas.callsPre_of_hasPre k (by simpa [hp] using hpre), ?_⟩
  by_cases hc : (gridOK (Codegen.gridRank k) gdims && storesOK k.sig.bufs ins) = true
  · have hc' := hc
    rw [Bool.and_eq_true] at hc'
    refine ⟨hc'.1, hc'.2, ?_⟩
    simp only [Plan.test, Plan.of, hpre, Bool.false_eq_true, ite_false, hc, ite_true, Internal.below_eq,
      Internal.elemsUp_eq, Internal.elemsDown_eq] at h ⊢
    simp only [Kernel.launchWidth, Kernel.width, Kernel.launchInBounds, Kernel.inBounds, Kernel.condsHold]
    cases hb : k.bound with
    | none =>
      rw [hb] at h
      exact absurd h (by simp [Verdict.width?])
    | some q =>
      rw [hb] at h
      simp only [Internal.atom_eq, Internal.polyVal_eq, Option.bind_some, Bound.width] at h ⊢
      generalize q.eval _ = B at h ⊢
      obtain ⟨hw, hm, hall⟩ := Internal.verdict_cases B m _ w h
      exact ⟨hw, hm, fun ha => (Internal.conds_eq _ _ _ _ _ _).symm.trans (hall ha)⟩
  · simp only [Plan.test, Plan.of, hpre, Bool.false_eq_true, ite_false, hc] at h
    exact absurd h (by simp [Verdict.width?])

end NumLean.KernelLang.Host
