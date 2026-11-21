module

public import NumLean.Kernel.Machine.Internal.BoundExpr

/-!
# Soundness of the bound of a kernel: statements

In the namespace `Bound.Lemmas`, for `Bound.stmtBound` (`Machine/Bound.lean`):

* `stmt_le`: the accumulator grows along a statement;
* `stmt_sound`: when the accumulator after a statement is good and the abstract environment describes the locals,
  the locals after the statement on the machine (`Stmt.evalW`) are the locals after it (`Stmt.eval`), and the
  abstract environment after it describes them;
* `writes_sound`: and the machine issues the stores of the statement (`Stmt.writesW`, `Stmt.writes`).

A loop is handled with the invariant that the analysis chose and checked (`Bound.entails`): it holds before the
loop and is kept by an iteration, so by `forLoop_inv` the two loops run the same iterations.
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

section Stmt

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (c : Launch)
  (cx : Ctx R S) (hc : CtxOK ν c cx) (nrm : Int → Int) (M : Nat) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)

include hc hn in
/-- **Soundness for statements.** When the accumulator after the statement is good and the abstract environment
describes the concrete one, the machine run is the exact run, and the abstract environment after the statement
describes the environment after it. -/
theorem Lemmas.stmt_sound {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
      s.evalW nrm cx ρ = s.eval cx ρ ∧ EnvOK ν Γ (stmtBound c s ρa acc).1 (s.eval cx ρ) := by
  induction s with
  | skip => intro ρa ρ acc _ hρ; exact ⟨rfl, hρ⟩
  | store b i e => intro ρa ρ acc _ hρ; exact ⟨rfl, hρ⟩
  | seq a b iha ihb =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g ⊢
    obtain ⟨ea, hρa⟩ := iha ρa ρ acc (Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c b _ _)) hρ
    obtain ⟨eb, hρb⟩ := ihb _ (a.eval cx ρ) _ g hρa
    simp only [Stmt.evalW, Stmt.eval, ea]
    exact ⟨eb, hρb⟩
  | assign v e =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g ⊢
    obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2 g
    simp only [Stmt.evalW, Stmt.eval, ee]
    exact ⟨trivial, Lemmas.EnvOK.set ν v ρa ρ hρ _ _ hint⟩
  | setComp v k e =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g ⊢
    obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2 (Lemmas.Good.of_le ν g (Lemmas.expr_le ν c ρa e _))
    obtain ⟨ee, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e _).2 g
    simp only [Stmt.evalW, Stmt.eval, ek, ee]
    exact ⟨trivial, Lemmas.EnvOK.setVec ν v ρa ρ hρ _⟩
  | letMut e rest ih =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g ⊢
    obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2 (Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c rest _ _))
    obtain ⟨er, hρr⟩ := ih _ (e.eval cx ρ, ρ) _ g (Lemmas.EnvOK.cons ν hint hρ)
    simp only [Stmt.evalW, Stmt.eval, ee, er]
    exact ⟨trivial, hρr.2⟩
  | ite k t e iht ihe =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g ⊢
    have gt := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c e ρa _)
    obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2 (Lemmas.Good.of_le ν gt (Lemmas.stmt_le ν c t ρa _))
    obtain ⟨et, hρt⟩ := iht ρa ρ _ gt hρ
    obtain ⟨ee, hρe⟩ := ihe ρa ρ _ g hρ
    simp only [Stmt.evalW, Stmt.eval, ek, et, ee]
    refine ⟨trivial, ?_⟩
    cases Expr.eval cx ρ k
    · exact Lemmas.EnvOK.join_right ν _ _ _ hρe
    · exact Lemmas.EnvOK.join_left ν _ _ _ hρt
  | forRange elo ehi body ih =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g ⊢
    -- the invariant check passed, and the accumulator after the body is good
    split at g
    case isFalse => exact absurd g.1 (by simp)
    case isTrue hent =>
      have g3 := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c body _ _)
      obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g3
      have gh := Lemmas.Good.of_le ν g3 (Lemmas.Acc.le_note ν _ _)
      obtain ⟨el, hvl⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ elo acc).2 (Lemmas.Good.of_le ν gh (Lemmas.expr_le ν c ρa ehi _))
      obtain ⟨eh, hvh⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ ehi _).2 gh
      obtain ⟨L, hrl⟩ : ∃ L, (exprBound c ρa elo acc).1 = some L := by
        cases h : (exprBound c ρa elo acc).1 with
        | none => rw [h] at hw; simp [loopVar] at hw
        | some L => exact ⟨L, rfl⟩
      obtain ⟨H, hrh⟩ : ∃ H, (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 = some H := by
        cases h : (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 with
        | none => rw [hrl, h] at hw; simp [loopVar] at hw
        | some H => exact ⟨H, rfl⟩
      have hw2 : loopVar (some L) (some H) = some w := by rw [← hrl, ← hrh]; exact hw
      -- the loop: the same bounds, and step by step the same states
      simp only [Stmt.evalW, Stmt.eval, el, eh]
      simp only [Bool.and_eq_true] at hent
      have hρh := Lemmas.EnvOK.of_entails ν _ _ ρ hent.1 hρ
      refine Lemmas.forLoop_inv (fun a => EnvOK ν _ _ a) _ _ _ _ (fun k hk a ha => ?_) ρ hρh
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
      obtain ⟨eb, hρb⟩ := ih _ ((Expr.eval cx ρ elo + (k : Int) : Int), a) _ g (Lemmas.EnvOK.cons ν hio ha)
      rw [hk', eb]
      exact ⟨rfl, Lemmas.EnvOK.of_entails ν _ _ _ hent.2 hρb.2⟩

end Stmt

/-! ### Stores -/

section Writes

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (c : Launch)
  (cx : Ctx R S) (hc : CtxOK ν c cx) (nrm : Int → Int) (M : Nat) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)

include hc hn in
/-- **Soundness for the stores a statement issues**: the machine issues the stores of the exact run. -/
theorem Lemmas.writes_sound {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
      s.writesW nrm cx ρ = s.writes cx ρ := by
  induction s with
  | skip => intro ρa ρ acc _ _; rfl
  | assign v e => intro ρa ρ acc _ _; rfl
  | setComp v k e => intro ρa ρ acc _ _; rfl
  | store b i e =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g
    obtain ⟨ei, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ i acc).2 (Lemmas.Good.of_le ν g (Lemmas.expr_le ν c ρa e _))
    obtain ⟨ee, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e _).2 g
    simp only [Stmt.writesW, Stmt.writes, ei, ee]
  | seq a b iha ihb =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g
    have ga := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c b _ _)
    obtain ⟨ea, hρa⟩ := Lemmas.stmt_sound ν c cx hc nrm M hn a ρa ρ acc ga hρ
    simp only [Stmt.writesW, Stmt.writes, ea, iha ρa ρ acc ga hρ, ihb _ (a.eval cx ρ) _ g hρa]
  | letMut e rest ih =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g
    obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2 (Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c rest _ _))
    simp only [Stmt.writesW, Stmt.writes, ee]
    exact ih _ (e.eval cx ρ, ρ) _ g (Lemmas.EnvOK.cons ν hint hρ)
  | ite k t e iht ihe =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g
    have gt := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c e ρa _)
    obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2 (Lemmas.Good.of_le ν gt (Lemmas.stmt_le ν c t ρa _))
    simp only [Stmt.writesW, Stmt.writes, ek, iht ρa ρ _ gt hρ, ihe ρa ρ _ g hρ]
  | forRange elo ehi body ih =>
    intro ρa ρ acc g hρ
    simp only [stmtBound] at g
    split at g
    case isFalse => exact absurd g.1 (by simp)
    case isTrue hent =>
      have g3 := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c body _ _)
      obtain ⟨w, hw, hM⟩ := Lemmas.Good.of_note ν g3
      have gh := Lemmas.Good.of_le ν g3 (Lemmas.Acc.le_note ν _ _)
      obtain ⟨el, hvl⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ elo acc).2 (Lemmas.Good.of_le ν gh (Lemmas.expr_le ν c ρa ehi _))
      obtain ⟨eh, hvh⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ ehi _).2 gh
      obtain ⟨L, hrl⟩ : ∃ L, (exprBound c ρa elo acc).1 = some L := by
        cases h : (exprBound c ρa elo acc).1 with
        | none => rw [h] at hw; simp [loopVar] at hw
        | some L => exact ⟨L, rfl⟩
      obtain ⟨H, hrh⟩ : ∃ H, (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 = some H := by
        cases h : (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 with
        | none => rw [hrl, h] at hw; simp [loopVar] at hw
        | some H => exact ⟨H, rfl⟩
      have hw2 : loopVar (some L) (some H) = some w := by rw [← hrl, ← hrh]; exact hw
      simp only [Stmt.writesW, Stmt.writes, el, eh]
      simp only [Bool.and_eq_true] at hent
      have hρh := Lemmas.EnvOK.of_entails ν _ _ ρ hent.1 hρ
      -- the loops over the pair (environment, stores so far): step by step the same pairs
      refine congrArg Prod.snd (Lemmas.forLoop_inv
        (fun (st : Env R _ × List (Write R S.outs)) => EnvOK ν _ _ st.1) _ _ _ _ (fun k hk st hst => ?_) (ρ, []) hρh).1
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
      obtain ⟨eb, hρb⟩ := Lemmas.stmt_sound ν c cx hc nrm M hn body _
        ((Expr.eval cx ρ elo + (k : Int) : Int), st.1) _ g (Lemmas.EnvOK.cons ν hio hst)
      have ew := ih _ ((Expr.eval cx ρ elo + (k : Int) : Int), st.1) _ g (Lemmas.EnvOK.cons ν hio hst)
      rw [hk', eb, ew]
      exact ⟨rfl, Lemmas.EnvOK.of_entails ν _ _ _ hent.2 hρb.2⟩

end Writes

end Bound

end NumLean.KernelLang
