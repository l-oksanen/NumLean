/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.WP

/-!
# The specifications of the statements: the long proofs

`Stmt.Internal.wp_eq`: the weakest precondition of a statement, unfolded (`Std.WP` does not expose
`PredTrans.apply`, so it is not `rfl` outside of `Std`).

`Stmt.Internal.spec_forRange`: the rule of the `for` loop. The statement with its docstring is the `@[spec]`
theorem `Stmt.Lemmas.spec_forRange` in `IR/WPLemmas.lean`.
-/

@[expose] public section

open Std.WP Lean.Order

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Stmt

variable {S : Sig} {Γ : List Ty} {Q : Unit → Assn S Γ} {eposts : EStack⟨⟩}

/-- The weakest precondition of a statement, unfolded: the proof of `Stmt.Lemmas.wp_stmt`. -/
theorem Internal.wp_eq (s : Stmt S Γ) (σ : St S Γ) :
    wp s Q eposts σ = Q () { σ with ρ := s.eval σ.c σ.ρ, ws := σ.ws ++ s.writes σ.c σ.ρ } := by
  rw [← WP.trans_apply_eq]
  exact congrFun (congrFun (congrFun PredTrans.apply_mk Q) eposts) σ

/-- The proof of `Stmt.Lemmas.spec_forRange`. -/
theorem Internal.spec_forRange (lo hi : Expr S Γ .int) (body : Stmt S (.int :: Γ)) (I : LoopInv S Γ)
    (step : ∀ l h i : Int, Triple body (fun σ' => σ'.ρ.1 = i ∧ l ≤ i ∧ i < h ∧ I l h i σ'.pop)
      (fun _ σ' => I l h (i + 1) σ'.pop) eposts)
    (hexit : ∀ l h σ, I l h (max l h) σ → Q () σ) :
    Triple (Stmt.forRange lo hi body)
      (fun σ => I (lo.eval σ.c σ.ρ) (hi.eval σ.c σ.ρ) (lo.eval σ.c σ.ρ) σ) Q eposts :=
  Triple.iff.mpr (fun σ hI => by
    let l : Int := lo.eval σ.c σ.ρ
    let h : Int := hi.eval σ.c σ.ρ
    -- the loop on the locals and the stores together
    let F := fun (i : Int) (st : Env σ.M.R Γ × List (Write σ.M.R S.outs)) =>
      ((body.eval σ.c (i, st.1)).2, st.2 ++ body.writes σ.c (i, st.1))
    have key : ∀ k : Nat, k ≤ (h - l).toNat →
        I l h (l + k) { σ with ρ := (forLoop l k F (σ.ρ, [])).1, ws := σ.ws ++ (forLoop l k F (σ.ρ, [])).2 } := by
      intro k
      induction k with
      | zero => intro _; simpa using hI
      | succ k ih =>
        intro hk
        rw [NumLean.KernelLang.Lemmas.forLoop_succ]
        have h1 := Triple.le_wp (step l h (l + k))
          ({ σ with ρ := ((l + k : Int), (forLoop l k F (σ.ρ, [])).1), ws := σ.ws ++ (forLoop l k F (σ.ρ, [])).2 } :
            St S (.int :: Γ))
          ⟨rfl, by omega, by omega, ih (by omega)⟩
        rw [Internal.wp_eq] at h1
        have e : l + ((k + 1 : Nat) : Int) = l + k + 1 := by omega
        rw [e]
        have h2 : I l h (l + k + 1)
            { σ with ρ := (body.eval σ.c ((l + k : Int), (forLoop l k F (σ.ρ, [])).1)).2,
                     ws := (σ.ws ++ (forLoop l k F (σ.ρ, [])).2) ++
                       body.writes σ.c ((l + k : Int), (forLoop l k F (σ.ρ, [])).1) } := h1
        rw [List.append_assoc] at h2
        exact h2
    have hmax : l + (((h - l).toNat : Nat) : Int) = max l h := by omega
    have fin := hexit l h _ (hmax ▸ key _ (Nat.le_refl _))
    rw [show (forLoop l (h - l).toNat F (σ.ρ, [])).1
        = forLoop l (h - l).toNat (fun i ρ => (body.eval σ.c (i, ρ)).2) σ.ρ from
      Stmt.Lemmas.writes_loop_fst l _ (fun i ρ => (body.eval σ.c (i, ρ)).2) (fun i ρ => body.writes σ.c (i, ρ)) σ.ρ []]
      at fin
    rw [Internal.wp_eq]
    exact fin)

end Stmt

end NumLean.KernelLang
