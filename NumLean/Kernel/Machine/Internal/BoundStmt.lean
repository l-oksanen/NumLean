/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Internal.BoundExpr

/-!
# Soundness of the bound of a kernel: statements

In the namespace `Bound.Lemmas`, for `Bound.stmtBound` (`Machine/Bound.lean`):

* `stmt_le`: the accumulator grows along a statement;
* `intAt_eval`: a statement changes only the locals it assigns;
* `stmt_sound`: when the accumulator after a statement is good and the abstract environment describes the locals,
  the locals after the statement on the machine (`Stmt.evalW`) are the locals after it (`Stmt.eval`), and the
  abstract environment after it describes them;
* `writes_sound`: and the machine issues the stores of the statement (`Stmt.writesW`, `Stmt.writes`);
* `drift_sound`: a statement adds to an `int` local at most its `Bound.drift`.

The three are one induction (`stmt_all`): a loop needs the step of its counters in its body, and the step of a
sequence needs the bounds after its first statement.

A loop is handled with the invariant that the analysis chose and checked (`Bound.loopCheck`): but for the
counters it holds before the loop and is kept by an iteration, and a counter is within `init + k * step` at the
start of the iteration number `k`, so its claimed bound `init + trips * step` holds in every iteration; by
`forLoop_inv_idx` the two loops run the same iterations.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Bound

variable (ν : Atom → Nat)

section Le

variable {S : Sig} (c : Launch)

/-- An accumulator marked as not good has seen everything it had seen. -/
theorem Lemmas.Acc.le_fail (a : Acc) : a.le ν { a with ok := false } :=
  ⟨fun h => by simp at h, Nat.le_refl _⟩

/-- The accumulator only grows along a statement. -/
theorem Lemmas.stmt_le {Γ : List Ty} (s : Stmt S Γ) : ∀ (ρa : AEnv) (acc : Acc), acc.le ν (stmtBound c s ρa acc).2 := by
  induction s with
  | skip => intro ρa acc; exact Lemmas.Acc.le_refl ν _
  | seq a b iha ihb => intro ρa acc; exact Lemmas.Acc.le_trans ν (iha ρa acc) (ihb _ _)
  | assign v e => intro ρa acc; exact Lemmas.expr_le ν c ρa e acc
  | setComp v k e => intro ρa acc; exact Lemmas.Acc.le_trans ν (Lemmas.expr_le ν c ρa k acc) (Lemmas.expr_le ν c ρa e _)
  | letMut e rest ih => intro ρa acc; exact Lemmas.Acc.le_trans ν (Lemmas.expr_le ν c ρa e acc) (ih _ _)
  | ite k t e iht ihe =>
    intro ρa acc
    exact Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (Lemmas.expr_le ν c ρa k acc) (iht _ _)) (ihe _ _)
  | store b i e => intro ρa acc; exact Lemmas.Acc.le_trans ν (Lemmas.expr_le ν c ρa i acc) (Lemmas.expr_le ν c ρa e _)
  | forRange lo hi body ih =>
    intro ρa acc
    simp only [stmtBound]
    have base : ∀ (r : Option BV), acc.le ν ((exprBound c ρa hi (exprBound c ρa lo acc).2).2.note r) := fun r =>
      Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (Lemmas.expr_le ν c ρa lo acc) (Lemmas.expr_le ν c ρa hi _))
        (Lemmas.Acc.le_note ν _ r)
    split
    · exact Lemmas.Acc.le_trans ν (base _) (ih _ _)
    · exact Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (base _) (ih _ _)) (Lemmas.Acc.le_fail ν _)

end Le

/-! ### Statements -/

section StmtAll

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (c : Launch)
  (cx : Ctx R S) (hc : CtxOK ν c cx)

include hc in
/-- The bound of the magnitude of an expression analysed on its own holds. -/
theorem Lemmas.exprMag_sound {Γ : List Ty} (ρa : AEnv) (ρ : Env R Γ) (hρ : EnvOK ν Γ ρa ρ) (e : Expr S Γ .int)
    (D : Poly) (h : exprMag c ρa e = some D) (hp : e.CallsPre cx ρ) : (e.eval cx ρ : Int).natAbs ≤ D.eval ν := by
  unfold exprMag at h
  dsimp only at h
  split at h
  · rename_i hok
    have hs := (Lemmas.expr_sound ν c cx hc id ((exprBound c ρa e {}).2.hull.eval ν) (fun _ _ => rfl) ρa ρ hρ e {}).2
      ⟨hok, Nat.le_refl _⟩ hp
    rcases hr : (exprBound c ρa e {}).1 with _ | w
    · rw [hr] at h; simp at h
    · rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact h ▸ (hs.2 w hr).1
  · simp at h

omit [ROps R] in
/-- An expression that is the local at the index `j` has its value. -/
theorem Lemmas.eval_of_isVar [ROps R] {Γ : List Ty} (j : Nat) (a : Expr S Γ .int) (h : isVar j a = true) (ρ : Env R Γ) :
    (a.eval cx ρ : Int) = ρ.intAt j := by
  cases a <;> first
    | (rename_i v
       simp only [isVar, beq_iff_eq] at h
       subst h
       exact (Env.Lemmas.intAt_idx v ρ).symm)
    | exact absurd h (by simp [isVar])

include hc in
/-- **What an assignment adds to its variable** is within `incrOf`. -/
theorem Lemmas.incrOf_sound {Γ : List Ty} (ρa : AEnv) (ρ : Env R Γ) (hρ : EnvOK ν Γ ρa ρ) (v : Var Γ .int)
    (e : Expr S Γ .int) (D : Poly) (h : incrOf c ρa v.idx e = some D) (hp : e.CallsPre cx ρ) :
    ((ρ.set v (e.eval cx ρ)).intAt v.idx - ρ.intAt v.idx).natAbs ≤ D.eval ν := by
  rw [Env.Lemmas.intAt_set_self]
  unfold incrOf at h
  split at h
  · rename_i a b
    split at h
    · rename_i ha
      have h1 := Lemmas.exprMag_sound ν c cx hc ρa ρ hρ b D h hp.2
      have h2 := Lemmas.eval_of_isVar cx v.idx a ha ρ
      show (IBin.add.eval (a.eval cx ρ) (b.eval cx ρ) - ρ.intAt v.idx).natAbs ≤ _
      rw [h2]
      show (ρ.intAt v.idx + b.eval cx ρ - ρ.intAt v.idx).natAbs ≤ _
      omega
    · split at h
      · rename_i hb
        have h1 := Lemmas.exprMag_sound ν c cx hc ρa ρ hρ a D h hp.1
        have h2 := Lemmas.eval_of_isVar cx v.idx b hb ρ
        show (IBin.add.eval (a.eval cx ρ) (b.eval cx ρ) - ρ.intAt v.idx).natAbs ≤ _
        rw [h2]
        show (a.eval cx ρ + ρ.intAt v.idx - ρ.intAt v.idx).natAbs ≤ _
        omega
      · simp at h
  · rename_i a b
    split at h
    · rename_i ha
      have h1 := Lemmas.exprMag_sound ν c cx hc ρa ρ hρ b D h hp.2
      have h2 := Lemmas.eval_of_isVar cx v.idx a ha ρ
      show (IBin.sub.eval (a.eval cx ρ) (b.eval cx ρ) - ρ.intAt v.idx).natAbs ≤ _
      rw [h2]
      show (ρ.intAt v.idx - b.eval cx ρ - ρ.intAt v.idx).natAbs ≤ _
      omega
    · simp at h
  · simp at h

include hc in
/-- **Soundness for statements, with the step of a variable.** For every machine: when the accumulator after the
statement is good and the abstract environment describes the concrete one, the machine run is the exact run, the
machine issues the stores of the exact run, and the abstract environment after the statement describes the
environment after it; every call of the run satisfying its precondition. And the statement adds to the `int` local
at an index at most its `drift`, in magnitude. -/
theorem Lemmas.stmt_all {Γ : List Ty} (s : Stmt S Γ) :
    (∀ (nrm : Int → Int) (M : Nat), (∀ x : Int, x.natAbs ≤ M → nrm x = x) →
      ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
        s.CallsPre cx ρ →
        s.evalW nrm cx ρ = s.eval cx ρ ∧ s.writesW nrm cx ρ = s.writes cx ρ ∧
          EnvOK ν Γ (stmtBound c s ρa acc).1 (s.eval cx ρ)) ∧
    (∀ (j : Nat) (ρa : AEnv) (ρ : Env R Γ) (D : Poly), drift c s j ρa = some D → EnvOK ν Γ ρa ρ →
      s.CallsPre cx ρ → ((s.eval cx ρ).intAt j - ρ.intAt j).natAbs ≤ D.eval ν) := by
  induction s with
  | skip =>
    refine ⟨fun nrm M hn ρa ρ acc _ hρ _ => ⟨rfl, rfl, hρ⟩, fun j ρa ρ D _ _ _ => ?_⟩
    show (ρ.intAt j - ρ.intAt j).natAbs ≤ _
    omega
  | store b i e =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ⟨rfl, ?_, hρ⟩, fun j ρa ρ D _ _ _ => ?_⟩
    · simp only [stmtBound] at g
      obtain ⟨ei, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ i acc).2
        (Lemmas.Good.of_le ν g (Lemmas.expr_le ν c ρa e _)) hp.1
      obtain ⟨ee, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e _).2 g hp.2
      simp only [Stmt.writesW, Stmt.writes, ei, ee]
    · show (ρ.intAt j - ρ.intAt j).natAbs ≤ _
      omega
  | seq a b iha ihb =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ?_, fun j ρa ρ D hd hρ hp => ?_⟩
    · simp only [stmtBound] at g ⊢
      have ga := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c b _ _)
      obtain ⟨ea, wa, hρa⟩ := iha.1 nrm M hn ρa ρ acc ga hρ hp.1
      obtain ⟨eb, wb, hρb⟩ := ihb.1 nrm M hn _ (a.eval cx ρ) _ g hρa hp.2
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ea, wa, wb]
      exact ⟨eb, trivial, hρb⟩
    · simp only [drift] at hd
      split at hd
      · rename_i hok
        have hρa := (iha.1 id ((stmtBound c a ρa {}).2.hull.eval ν) (fun _ _ => rfl) ρa ρ {} ⟨hok, Nat.le_refl _⟩ hρ
          hp.1).2.2
        split at hd
        · rename_i x y hx hy
          simp only [Option.some.injEq] at hd
          subst hd
          have h1 := iha.2 j ρa ρ x hx hρ hp.1
          have h2 := ihb.2 j _ (a.eval cx ρ) y hy hρa hp.2
          rw [Lemmas.Poly.eval_add]
          show ((b.eval cx (a.eval cx ρ)).intAt j - ρ.intAt j).natAbs ≤ _
          omega
        · simp at hd
      · simp at hd
  | @assign Γ τ v e =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ?_, fun j ρa ρ D hd hρ hp => ?_⟩
    · simp only [stmtBound] at g ⊢
      obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2 g hp
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ee]
      exact ⟨trivial, trivial, AbsEnv.Lemmas.EnvOK.set v ρa ρ _ _ hint hρ⟩
    · by_cases hj : v.idx = j
      · subst hj
        cases τ with
        | int =>
          simp only [drift, ↓reduceIte] at hd
          exact Lemmas.incrOf_sound ν c cx hc ρa ρ hρ v e D hd hp
        | real => simp [drift] at hd
        | bool => simp [drift] at hd
        | arr n => simp [drift] at hd
        | uint b => simp [drift] at hd
        | iarr s => simp [drift] at hd
      · show ((ρ.set v (e.eval cx ρ)).intAt j - ρ.intAt j).natAbs ≤ _
        rw [Env.Lemmas.intAt_set v _ ρ j (fun h => hj h.symm)]
        omega
  | setComp v k e =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ?_, fun j ρa ρ D _ _ _ => ?_⟩
    · simp only [stmtBound] at g ⊢
      obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2
        (Lemmas.Good.of_le ν g (Lemmas.expr_le ν c ρa e _)) hp.1
      obtain ⟨ee, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e _).2 g hp.2
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ek, ee]
      exact ⟨trivial, trivial, AbsEnv.Lemmas.EnvOK.setFree v ρa ρ hρ _ fun _ => trivial⟩
    · show ((ρ.set v _).intAt j - ρ.intAt j).natAbs ≤ _
      rw [Env.Lemmas.intAt_set_arr]
      omega
  | letMut e rest ih =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ?_, fun j ρa ρ D hd hρ hp => ?_⟩
    · simp only [stmtBound] at g ⊢
      obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2
        (Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c rest _ _)) hp.1
      obtain ⟨er, wr, hρr⟩ := ih.1 nrm M hn _ (e.eval cx ρ, ρ) _ g (AbsEnv.Lemmas.EnvOK.cons hint hρ) hp.2
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ee, er, wr]
      exact ⟨trivial, trivial, hρr.2⟩
    · simp only [drift] at hd
      split at hd
      · rename_i hok
        have hint := ((Lemmas.expr_sound ν c cx hc id ((exprBound c ρa e {}).2.hull.eval ν) (fun _ _ => rfl) ρa ρ hρ e {}).2
          ⟨hok, Nat.le_refl _⟩ hp.1).2
        have h1 := ih.2 (j + 1) _ (e.eval cx ρ, ρ) D hd (AbsEnv.Lemmas.EnvOK.cons hint hρ) hp.2
        rw [Env.Lemmas.intAt_succ, Env.Lemmas.intAt_succ] at h1
        exact h1
      · simp at hd
  | ite k t e iht ihe =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ?_, fun j ρa ρ D hd hρ hp => ?_⟩
    · simp only [stmtBound] at g ⊢
      have gt := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c e ρa _)
      obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2
        (Lemmas.Good.of_le ν gt (Lemmas.stmt_le ν c t ρa _)) hp.1
      have hb := hp.2
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ek]
      -- only the branch that is taken: its calls are the ones the run performs
      cases hk : Expr.eval cx ρ k
      · rw [hk] at hb
        obtain ⟨ee, we, hρe⟩ := ihe.1 nrm M hn ρa ρ _ g hρ hb
        simp only [Bool.cond_false, ee, we]
        exact ⟨trivial, trivial, Lemmas.EnvOK.join_right ν _ _ _ hρe⟩
      · rw [hk] at hb
        obtain ⟨et, wt, hρt⟩ := iht.1 nrm M hn ρa ρ _ gt hρ hb
        simp only [Bool.cond_true, et, wt]
        exact ⟨trivial, trivial, Lemmas.EnvOK.join_left ν _ _ _ hρt⟩
    · simp only [drift] at hd
      split at hd
      · rename_i x y hx hy
        simp only [Option.some.injEq] at hd
        subst hd
        have h3 := Lemmas.Poly.le_eval_cmax_left ν x y
        have h4 := Lemmas.Poly.le_eval_cmax_right ν x y
        have hb := hp.2
        show ((bif k.eval cx ρ then t.eval cx ρ else e.eval cx ρ).intAt j - ρ.intAt j).natAbs ≤ _
        cases hk : k.eval cx ρ
        · rw [hk] at hb; exact Nat.le_trans (ihe.2 j ρa ρ y hy hρ hb) h4
        · rw [hk] at hb; exact Nat.le_trans (iht.2 j ρa ρ x hx hρ hb) h3
      · simp at hd
  | @forRange Γ elo ehi body ih =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ hp => ?_, fun j ρa ρ D hd hρ _ => ?_⟩
    · simp only [stmtBound] at g ⊢
      generalize loopInv (isIntAt Γ) _ _ _ ρa _ = li at g ⊢
      obtain ⟨ρh, cs⟩ := li
      dsimp only at g ⊢
      -- the checks passed, and the accumulator after the body is good
      split at g
      case isFalse => exact absurd g.1 (by simp)
      case isTrue hent =>
        have g3 := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c body _ _)
        obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g3
        have gh := Lemmas.Good.of_le ν g3 (Lemmas.Acc.le_note ν _ _)
        obtain ⟨hplo, hphi, hpbody⟩ := hp
        obtain ⟨el, hvl⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ elo acc).2
          (Lemmas.Good.of_le ν gh (Lemmas.expr_le ν c ρa ehi _)) hplo
        obtain ⟨eh, hvh⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ ehi _).2 gh hphi
        obtain ⟨L, hrl⟩ : ∃ L, (exprBound c ρa elo acc).1 = some L := by
          cases h : (exprBound c ρa elo acc).1 with
          | none => rw [h] at hw; simp [loopVar] at hw
          | some L => exact ⟨L, rfl⟩
        obtain ⟨H, hrh⟩ : ∃ H, (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 = some H := by
          cases h : (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 with
          | none => rw [hrl, h] at hw; simp [loopVar] at hw
          | some H => exact ⟨H, rfl⟩
        have hw2 : loopVar (some L) (some H) = some w := by rw [← hrl, ← hrh]; exact hw
        simp only [loopCheck, Bool.and_eq_true, List.all_eq_true] at hent
        obtain ⟨⟨hent1, hent2⟩, hcs⟩ := hent
        have htrip : (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat
            ≤ (tripBound (exprBound c ρa elo acc).1 (exprBound c ρa ehi (exprBound c ρa elo acc).2).1).eval ν := by
          rw [hrl, hrh]; exact Lemmas.toNat_le_tripBound ν (hvl L hrl) (hvh H hrh)
        -- the invariant of the iteration number `k`: the bounds but the counters, every counter within
        -- `init + k * step`, and the locals are those after `k` iterations (whose calls satisfy their
        -- preconditions)
        let J : Nat → Env R Γ → Prop := fun k a =>
          (EnvOK ν Γ (dropCounters cs ρh) a ∧ ∀ jd ∈ cs, ∀ v0, ρa.getD jd.1 none = some v0 →
            (a.intAt jd.1).natAbs ≤ v0.p.eval ν + k * jd.2.eval ν) ∧
          a = forLoop (Expr.eval cx ρ elo) k (fun i ρ' => (body.eval cx (i, ρ')).2) ρ
        have hJ0 : J 0 ρ := by
          refine ⟨⟨Lemmas.EnvOK.of_entails ν _ _ ρ hent1 hρ, fun jd hjd v0 hv0 => ?_⟩, rfl⟩
          have := (Lemmas.EnvOK.intAt_mem ν ρa ρ jd.1 hρ (hcs jd hjd).1.1 v0 hv0).1
          omega
        have hJh : ∀ k a, k ≤ (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat → J k a → EnvOK ν Γ ρh a :=
          fun k a hk hJ => Lemmas.EnvOK.of_counters ν ρa ρh cs _ a k (Nat.le_trans hk htrip)
            (fun jd hjd => ⟨(hcs jd hjd).1.1, (hcs jd hjd).1.2⟩) hJ.1.1 hJ.1.2
        -- one iteration
        have hiter : ∀ k a, k < (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat → J k a →
            nrm (Expr.eval cx ρ elo + (k : Int)) = Expr.eval cx ρ elo + (k : Int) ∧
            body.evalW nrm cx ((Expr.eval cx ρ elo + (k : Int) : Int), a)
              = body.eval cx ((Expr.eval cx ρ elo + (k : Int) : Int), a) ∧
            body.writesW nrm cx ((Expr.eval cx ρ elo + (k : Int) : Int), a)
              = body.writes cx ((Expr.eval cx ρ elo + (k : Int) : Int), a) ∧
            J (k + 1) (body.eval cx ((Expr.eval cx ρ elo + (k : Int) : Int), a)).2 := by
          intro k a hk hJ
          have hEh := hJh k a (Nat.le_of_lt hk) hJ
          have hm : BV.Mem ν (Expr.eval cx ρ elo + (k : Int)) w :=
            Lemmas.mem_loopVar ν (hvl L hrl) (hvh H hrh) (by omega) (by omega) w hw2
          have hk' := Lemmas.nrm_eq_of_mem ν nrm M hn hm hM
          have hio : ValOK ν (R := R) .int
              (loopVar (exprBound c ρa elo acc).1 (exprBound c ρa ehi (exprBound c ρa elo acc).2).1)
              (Expr.eval cx ρ elo + (k : Int) : Int) := by
            intro w' hw'
            rw [hw] at hw'
            simp only [Option.some.injEq] at hw'
            exact hw' ▸ hm
          have hE := AbsEnv.Lemmas.EnvOK.cons hio hEh
          have hpk : body.CallsPre cx ((Expr.eval cx ρ elo + (k : Int) : Int), a) := by
            rw [hJ.2]; exact hpbody k hk
          obtain ⟨eb, wb, hρb⟩ := ih.1 nrm M hn _ ((Expr.eval cx ρ elo + (k : Int) : Int), a) _ g hE hpk
          refine ⟨hk', eb, wb, ⟨Lemmas.EnvOK.of_entails ν _ _ _ hent2 hρb.2, fun jd hjd v0 hv0 => ?_⟩,
            by rw [Lemmas.forLoop_succ, ← hJ.2]⟩
          have hdr := (hcs jd hjd).2
          rcases hdD : drift c body (jd.1 + 1)
            (loopVar (exprBound c ρa elo acc).1 (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 :: ρh) with _ | D'
          · rw [hdD] at hdr; simp at hdr
          · rw [hdD] at hdr
            have h1 := ih.2 (jd.1 + 1) _ ((Expr.eval cx ρ elo + (k : Int) : Int), a) D' hdD hE hpk
            rw [Env.Lemmas.intAt_succ, Env.Lemmas.intAt_succ] at h1
            have h2 := Lemmas.Poly.eval_le_of_le ν _ _ hdr
            have h3 := hJ.1.2 jd hjd v0 hv0
            rw [Nat.succ_mul]
            have h1' : (Env.intAt (body.eval cx ((Expr.eval cx ρ elo + (k : Int) : Int), a)).2 jd.1 - a.intAt jd.1).natAbs
                ≤ D'.eval ν := h1
            omega
        simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, el, eh]
        have key := Lemmas.forLoop_inv_idx J (Expr.eval cx ρ elo)
          (fun i ρ' => (body.evalW nrm cx (nrm i, ρ')).2) (fun i ρ' => (body.eval cx (i, ρ')).2)
          (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat (fun k hk a hJ => by
            obtain ⟨hk', eb, _, hJ'⟩ := hiter k a hk hJ
            exact ⟨by show (body.evalW nrm cx (nrm _, a)).2 = _; rw [hk', eb], hJ'⟩) ρ hJ0
        have keyw := Lemmas.forLoop_inv_idx (fun k (st : Env R Γ × List (Write R S.outs)) => J k st.1)
          (Expr.eval cx ρ elo)
          (fun i (st : Env R Γ × List (Write R S.outs)) =>
            ((body.evalW nrm cx (nrm i, st.1)).2, st.2 ++ body.writesW nrm cx (nrm i, st.1)))
          (fun i (st : Env R Γ × List (Write R S.outs)) =>
            ((body.eval cx (i, st.1)).2, st.2 ++ body.writes cx (i, st.1)))
          (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat (fun k hk st hJ => by
            obtain ⟨hk', eb, wb, hJ'⟩ := hiter k st.1 hk hJ
            exact ⟨by
              show ((body.evalW nrm cx (nrm _, st.1)).2, st.2 ++ body.writesW nrm cx (nrm _, st.1)) = _
              rw [hk', eb, wb], hJ'⟩) (ρ, []) hJ0
        exact ⟨key.1, congrArg Prod.snd keyw.1, hJh _ _ (Nat.le_refl _) key.2⟩
    · simp only [drift] at hd
      split at hd
      · simp at hd
      · rename_i hnc
        have hn' : j ∉ Stmt.assigned (Stmt.forRange elo ehi body) := by
          intro hm
          simp only [Stmt.assigned, List.mem_filterMap] at hm
          obtain ⟨j', hj', hjj⟩ := hm
          split at hjj
          · simp at hjj
          · simp only [Option.some.injEq] at hjj
            have : j' = j + 1 := by omega
            exact hnc (by rw [← this]; exact List.elem_eq_true_of_mem hj')
        rw [Stmt.Lemmas.intAt_eval cx _ ρ j hn']
        omega

end StmtAll

section Stmt

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (c : Launch)
  (cx : Ctx R S) (hc : CtxOK ν c cx) (nrm : Int → Int) (M : Nat) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)

include hc hn in
/-- **Soundness for statements.** When the accumulator after the statement is good and the abstract environment
describes the concrete one, the machine run is the exact run, and the abstract environment after the statement
describes the environment after it. -/
theorem Lemmas.stmt_sound {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
      s.CallsPre cx ρ → s.evalW nrm cx ρ = s.eval cx ρ ∧ EnvOK ν Γ (stmtBound c s ρa acc).1 (s.eval cx ρ) :=
  fun ρa ρ acc g hρ hp =>
    have h := (Lemmas.stmt_all ν c cx hc s).1 nrm M hn ρa ρ acc g hρ hp
    ⟨h.1, h.2.2⟩

include hc hn in
/-- **Soundness for the stores a statement issues**: the machine issues the stores of the exact run. -/
theorem Lemmas.writes_sound {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
      s.CallsPre cx ρ → s.writesW nrm cx ρ = s.writes cx ρ :=
  fun ρa ρ acc g hρ hp => ((Lemmas.stmt_all ν c cx hc s).1 nrm M hn ρa ρ acc g hρ hp).2.1

include hc in
/-- **The step of a variable is sound**: a statement adds to the `int` local at the index `j` at most its
`drift`, in magnitude. -/
theorem Lemmas.drift_sound {Γ : List Ty} (s : Stmt S Γ) (j : Nat) (ρa : AEnv) (ρ : Env R Γ) (D : Poly)
    (hd : drift c s j ρa = some D) (hρ : EnvOK ν Γ ρa ρ) (hp : s.CallsPre cx ρ) :
    ((s.eval cx ρ).intAt j - ρ.intAt j).natAbs ≤ D.eval ν :=
  (Lemmas.stmt_all ν c cx hc s).2 j ρa ρ D hd hρ hp

end Stmt

end Bound

end NumLean.KernelLang
