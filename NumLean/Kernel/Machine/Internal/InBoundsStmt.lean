module

public import NumLean.Kernel.Machine.Internal.InBoundsExpr
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Soundness of the conditions of a launch: statements

The walk over a statement (`SBound.stmtSV`, `Machine/InBounds.lean`) is sound: when the state after it is good,
the facts it was given hold and the bounds of the locals hold before it, then

* every load that the run of the statement performs is inside its buffer (`Stmt.GLoads`, with lazy guards or
  without, as the walk was run);
* every store it issues has its index inside the buffer it goes to, of the size the walk was given
  (`SBound.Cx.osize`);
* the bounds after it hold of the locals after it.

`SBound.Lemmas.stmt_good_before`, `SBound.Lemmas.stmt_sound`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace SBound

open NumLean.KernelLang.Bound (Atom Mono Poly)

variable (ν : Atom → Nat) (pos epos : Nat → Bool)

section Walk

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

variable (cx : Cx)

/-- **A good state after a statement is a good state before it.** -/
theorem Lemmas.stmt_good_before {Γ : List Ty} (st : Stmt S Γ) :
    ∀ (ρa : AEnv) (F : Facts) (s : St), ((stmtSV cx st ρa F s).2).Good ν pos epos → s.Good ν pos epos := by
  induction st with
  | skip => intro ρa F s g; exact g
  | seq a b iha ihb => intro ρa F s g; simp only [stmtSV] at g; exact iha _ _ _ (ihb _ _ _ g)
  | assign v e => intro ρa F s g; simp only [stmtSV] at g; exact Lemmas.expr_good_before ν pos epos cx ρa e F s g
  | setComp v k e =>
    intro ρa F s g; simp only [stmtSV] at g
    exact Lemmas.expr_good_before ν pos epos cx ρa k F s (Lemmas.expr_good_before ν pos epos cx ρa e F _ g)
  | letMut e rest ih =>
    intro ρa F s g; simp only [stmtSV] at g
    exact Lemmas.expr_good_before ν pos epos cx ρa e F s (ih _ _ _ g)
  | ite k t e iht ihe =>
    intro ρa F s g; simp only [stmtSV] at g
    split at g
    · exact Lemmas.expr_good_before ν pos epos cx ρa k F s (iht _ _ _ (ihe _ _ _ g))
    · exact (Lemmas.not_good_fail ν pos epos g).elim
  | forRange lo hi body ih =>
    intro ρa F s g; simp only [stmtSV] at g
    split at g
    · exact Lemmas.expr_good_before ν pos epos cx ρa lo F s
        (Lemmas.expr_good_before ν pos epos cx ρa hi F _ (ih _ _ _ g))
    · exact (Lemmas.not_good_fail ν pos epos g).elim
  | store b i e =>
    intro ρa F s g; simp only [stmtSV] at g
    exact Lemmas.expr_good_before ν pos epos cx ρa i F s
      (Lemmas.expr_good_before ν pos epos cx ρa e F _ (Lemmas.checkStore_good_before ν pos epos g))

variable {cx} {c : Ctx R S} (hc : CtxOK ν pos epos cx c)

omit [ROps R] in
/-- The bounds of the variable of a loop hold of every value it takes. -/
theorem Lemmas.sValOK_loopVar {rl rh : Option SV} {l h : Int} (hl : ∀ v, rl = some v → v.Holds ν l)
    (hh : ∀ v, rh = some v → v.Holds ν h) (j : Nat) (hj : j < (h - l).toNat) :
    SValOK ν (R := R) .int (loopVar rl rh) (l + (j : Int) : Int) := by
  intro w hw
  cases rl with
  | none => simp [loopVar] at hw
  | some L =>
    cases rh with
    | none => simp [loopVar] at hw
    | some H =>
      simp only [loopVar, Option.some.injEq] at hw
      subst hw
      have hL := hl L rfl
      have hH := hh H rfl
      refine Lemmas.holds_mk ν ?_ ?_
      · intro p hp
        have := hL.1 p hp
        omega
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        rw [Lemmas.SPoly.eval_sub, Lemmas.SPoly.eval_const]
        have := hH.2.1 q hq
        omega

include hc in
/-- **Soundness for statements.** When the state after the statement is good, and the facts and the bounds of the
variables hold before it, every load that the run of the statement performs is inside its buffer, the bounds
after it hold of the variables after it, and every store it issues is inside the buffer it goes to. -/
theorem Lemmas.stmt_sound {Γ : List Ty} (st : Stmt S Γ) :
    ∀ (ρa : AEnv) (ρ : Env R Γ) (F : Facts) (s : St) (ws : List (Write R S.outs)), EnvOK ν Γ ρa ρ →
      FactsOK ν c ρ F → ((stmtSV cx st ρa F s).2).Good ν pos epos →
      st.GLoads cx.lz (fun _ {_} b i => c.InBuf b i) c ρ ws ∧ EnvOK ν Γ (stmtSV cx st ρa F s).1 (st.eval c ρ) ∧
        ∀ w ∈ st.writes c ρ, 0 ≤ w.idx ∧ w.idx < (cx.osize w.target.idx).eval ν := by
  induction st with
  | skip => intro ρa ρ F s ws hρ hF g; exact ⟨trivial, hρ, fun w hw => absurd hw List.not_mem_nil⟩
  | seq a b iha ihb =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    have ga := Lemmas.stmt_good_before ν pos epos cx b _ _ _ g
    have ha := iha ρa ρ F s ws hρ hF ga
    have hFb : FactsOK ν c (a.eval c ρ) (if a.noAssign = true then F else []) := by
      split
      · rename_i hna; rw [Stmt.Lemmas.eval_of_noAssign c a hna ρ]; exact hF
      · exact Lemmas.factsOK_nil ν
    have hb := ihb _ _ _ _ (ws ++ a.writes c ρ) ha.2.1 hFb g
    refine ⟨⟨ha.1, hb.1⟩, hb.2.1, fun w hw => ?_⟩
    rcases List.mem_append.mp hw with hw | hw
    · exact ha.2.2 w hw
    · exact hb.2.2 w hw
  | assign v e =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    have he := Lemmas.expr_sound ν pos epos hc ρa ρ hρ e F s hF g
    exact ⟨he.1, Lemmas.EnvOK.set ν v ρa ρ _ _ (Lemmas.ValOK.sv ν c he.2) hρ, fun w hw => absurd hw List.not_mem_nil⟩
  | setComp v k e =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    have he := Lemmas.expr_sound ν pos epos hc ρa ρ hρ e F _ hF g
    have hk := Lemmas.expr_sound ν pos epos hc ρa ρ hρ k F s hF (Lemmas.expr_good_before ν pos epos cx ρa e F _ g)
    exact ⟨⟨hk.1, he.1⟩, Lemmas.EnvOK.setArr ν v ρa ρ hρ _, fun w hw => absurd hw List.not_mem_nil⟩
  | letMut e rest ih =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    have ge := Lemmas.stmt_good_before ν pos epos cx rest _ _ _ g
    have he := Lemmas.expr_sound ν pos epos hc ρa ρ hρ e F s hF ge
    have hr := ih _ (e.eval c ρ, ρ) _ _ ws (Lemmas.EnvOK.cons ν (Lemmas.ValOK.sv ν c he.2) hρ)
      (Lemmas.factsOK_shift ν _ hF) g
    exact ⟨⟨he.1, hr.1⟩, hr.2.1.2, hr.2.2⟩
  | ite k t e iht ihe =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    split at g
    case isFalse => exact (Lemmas.not_good_fail ν pos epos g).elim
    case isTrue hkeep =>
      simp only [Bool.and_eq_true] at hkeep
      have gt := Lemmas.stmt_good_before ν pos epos cx e _ _ _ g
      have gk := Lemmas.stmt_good_before ν pos epos cx t _ _ _ gt
      have hk := Lemmas.expr_sound ν pos epos hc ρa ρ hρ k F s hF gk
      cases hkv : k.eval c ρ with
      | true =>
        have ht := iht ρa ρ _ _ ws hρ (Lemmas.factsOK_append ν (hk.2.1 hkv) hF) gt
        refine ⟨⟨hk.1, ?_⟩, ?_, fun w hw => ?_⟩
        · rw [hkv]; exact ht.1
        · show EnvOK ν _ _ (bif k.eval c ρ then t.eval c ρ else e.eval c ρ)
          rw [hkv]; exact Lemmas.EnvOK.of_keeps ν _ _ _ hkeep.1 ht.2.1
        · have hw' : w ∈ (bif k.eval c ρ then t.writes c ρ else e.writes c ρ) := hw
          rw [hkv] at hw'
          exact ht.2.2 w hw'
      | false =>
        have he := ihe ρa ρ _ _ ws hρ (Lemmas.factsOK_append ν (hk.2.2 hkv) hF) g
        refine ⟨⟨hk.1, ?_⟩, ?_, fun w hw => ?_⟩
        · rw [hkv]; exact he.1
        · show EnvOK ν _ _ (bif k.eval c ρ then t.eval c ρ else e.eval c ρ)
          rw [hkv]; exact Lemmas.EnvOK.of_keeps ν _ _ _ hkeep.2 he.2.1
        · have hw' : w ∈ (bif k.eval c ρ then t.writes c ρ else e.writes c ρ) := hw
          rw [hkv] at hw'
          exact he.2.2 w hw'
  | forRange lo hi body ih =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    split at g
    case isFalse => exact (Lemmas.not_good_fail ν pos epos g).elim
    case isTrue hkeep =>
      have gh := Lemmas.stmt_good_before ν pos epos cx body _ _ _ g
      have gl := Lemmas.expr_good_before ν pos epos cx ρa hi F _ gh
      have hl := Lemmas.expr_sound ν pos epos hc ρa ρ hρ lo F s hF gl
      have hh := Lemmas.expr_sound ν pos epos hc ρa ρ hρ hi F _ hF gh
      -- the invariant: the bounds of the variables that the loop does not assign
      have hρh := Lemmas.EnvOK.forget ν ρa ρ
        ((Bound.assigned body).filterMap fun j => if j = 0 then none else some (j - 1)) hρ
      have step : ∀ (j : Nat), j < (hi.eval c ρ - lo.eval c ρ).toNat → ∀ (a : Env R _) (ws' : List (Write R S.outs)),
          EnvOK ν _ (forget ρa ((Bound.assigned body).filterMap fun j => if j = 0 then none else some (j - 1))) a →
          body.GLoads cx.lz (fun _ {_} b i => c.InBuf b i) c (lo.eval c ρ + (j : Int), a) ws' ∧
          EnvOK ν _ (forget ρa ((Bound.assigned body).filterMap fun j => if j = 0 then none else some (j - 1)))
            (body.eval c (lo.eval c ρ + (j : Int), a)).2 ∧
          ∀ w ∈ body.writes c (lo.eval c ρ + (j : Int), a), 0 ≤ w.idx ∧ w.idx < (cx.osize w.target.idx).eval ν := by
        intro j hj a ws' ha
        have hb := ih _ ((lo.eval c ρ + (j : Int) : Int), a) [] _ ws'
          (Lemmas.EnvOK.cons ν (Lemmas.sValOK_loopVar ν hl.2 hh.2 j hj) ha) (Lemmas.factsOK_nil ν) g
        exact ⟨hb.1, Lemmas.EnvOK.of_keeps ν _ _ _ hkeep hb.2.1.2, hb.2.2⟩
      -- the locals and the stores after `j` iterations
      have inv : ∀ j : Nat, j ≤ (hi.eval c ρ - lo.eval c ρ).toNat →
          EnvOK ν _ (forget ρa ((Bound.assigned body).filterMap fun j => if j = 0 then none else some (j - 1)))
            (forLoop (lo.eval c ρ) j (fun i (st : Env R _ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).1 ∧
          ∀ w ∈ (forLoop (lo.eval c ρ) j (fun i (st : Env R _ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).2,
            0 ≤ w.idx ∧ w.idx < (cx.osize w.target.idx).eval ν := by
        intro j
        induction j with
        | zero => intro _; exact ⟨hρh, fun w hw => absurd hw List.not_mem_nil⟩
        | succ j ihj =>
          intro hj
          rw [Lemmas.forLoop_succ]
          have hp := ihj (by omega)
          have hs := step j (by omega) _ [] hp.1
          refine ⟨hs.2.1, fun w hw => ?_⟩
          rcases List.mem_append.mp hw with hw | hw
          · exact hp.2 w hw
          · exact hs.2.2 w hw
      refine ⟨⟨hl.1, hh.1, fun j hj => (step j hj _ _ (inv j (by omega)).1).1⟩, ?_, ?_⟩
      · have e : (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat (fun i (st : Env R _ × List (Write R S.outs)) =>
              ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])).1
            = forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat (fun i ρ => (body.eval c (i, ρ)).2) ρ :=
          Lemmas.forLoop_map Prod.fst _ _ _ _ (fun _ _ => rfl) _
        show EnvOK ν _ _ (forLoop (lo.eval c ρ) (hi.eval c ρ - lo.eval c ρ).toNat (fun i ρ => (body.eval c (i, ρ)).2) ρ)
        rw [← e]
        exact (inv _ (Nat.le_refl _)).1
      · exact (inv _ (Nat.le_refl _)).2
  | store b i e =>
    intro ρa ρ F s ws hρ hF g
    simp only [stmtSV] at g ⊢
    have ge := Lemmas.checkStore_good_before ν pos epos g
    have he := Lemmas.expr_sound ν pos epos hc ρa ρ hρ e F _ hF ge
    have hi := Lemmas.expr_sound ν pos epos hc ρa ρ hρ i F s hF (Lemmas.expr_good_before ν pos epos cx ρa e F _ ge)
    have hs := Lemmas.checkStore_sound ν pos epos hi.2 g
    refine ⟨⟨hi.1, he.1⟩, hρ, fun w hw => ?_⟩
    simp only [Stmt.writes, List.mem_singleton] at hw
    subst hw
    exact hs

end Walk

end SBound

end NumLean.KernelLang
