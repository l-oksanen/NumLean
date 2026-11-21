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

/-! ### A statement changes only the locals it assigns -/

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

end Frame

/-! ### Statements -/

section StmtAll

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (c : Launch)
  (cx : Ctx R S) (hc : CtxOK ν c cx)

include hc in
/-- The bound of the magnitude of an expression analysed on its own holds. -/
theorem Lemmas.exprMag_sound {Γ : List Ty} (ρa : AEnv) (ρ : Env R Γ) (hρ : EnvOK ν Γ ρa ρ) (e : Expr S Γ .int)
    (D : Poly) (h : exprMag c ρa e = some D) : (e.eval cx ρ : Int).natAbs ≤ D.eval ν := by
  unfold exprMag at h
  dsimp only at h
  split at h
  · rename_i hok
    have hs := (Lemmas.expr_sound ν c cx hc id ((exprBound c ρa e {}).2.hull.eval ν) (fun _ _ => rfl) ρa ρ hρ e {}).2
      ⟨hok, Nat.le_refl _⟩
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
       exact (Lemmas.intAt_idx v ρ).symm)
    | exact absurd h (by simp [isVar])

include hc in
/-- **What an assignment adds to its variable** is within `incrOf`. -/
theorem Lemmas.incrOf_sound {Γ : List Ty} (ρa : AEnv) (ρ : Env R Γ) (hρ : EnvOK ν Γ ρa ρ) (v : Var Γ .int)
    (e : Expr S Γ .int) (D : Poly) (h : incrOf c ρa v.idx e = some D) :
    ((ρ.set v (e.eval cx ρ)).intAt v.idx - ρ.intAt v.idx).natAbs ≤ D.eval ν := by
  rw [Lemmas.intAt_set_self]
  unfold incrOf at h
  split at h
  · rename_i a b
    split at h
    · rename_i ha
      have h1 := Lemmas.exprMag_sound ν c cx hc ρa ρ hρ b D h
      have h2 := Lemmas.eval_of_isVar cx v.idx a ha ρ
      show (IBin.add.eval (a.eval cx ρ) (b.eval cx ρ) - ρ.intAt v.idx).natAbs ≤ _
      rw [h2]
      show (ρ.intAt v.idx + b.eval cx ρ - ρ.intAt v.idx).natAbs ≤ _
      omega
    · split at h
      · rename_i hb
        have h1 := Lemmas.exprMag_sound ν c cx hc ρa ρ hρ a D h
        have h2 := Lemmas.eval_of_isVar cx v.idx b hb ρ
        show (IBin.add.eval (a.eval cx ρ) (b.eval cx ρ) - ρ.intAt v.idx).natAbs ≤ _
        rw [h2]
        show (a.eval cx ρ + ρ.intAt v.idx - ρ.intAt v.idx).natAbs ≤ _
        omega
      · simp at h
  · rename_i a b
    split at h
    · rename_i ha
      have h1 := Lemmas.exprMag_sound ν c cx hc ρa ρ hρ b D h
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
environment after it. And the statement adds to the `int` local at an index at most its `drift`, in magnitude. -/
theorem Lemmas.stmt_all {Γ : List Ty} (s : Stmt S Γ) :
    (∀ (nrm : Int → Int) (M : Nat), (∀ x : Int, x.natAbs ≤ M → nrm x = x) →
      ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
        s.evalW nrm cx ρ = s.eval cx ρ ∧ s.writesW nrm cx ρ = s.writes cx ρ ∧
          EnvOK ν Γ (stmtBound c s ρa acc).1 (s.eval cx ρ)) ∧
    (∀ (j : Nat) (ρa : AEnv) (ρ : Env R Γ) (D : Poly), drift c s j ρa = some D → EnvOK ν Γ ρa ρ →
      ((s.eval cx ρ).intAt j - ρ.intAt j).natAbs ≤ D.eval ν) := by
  induction s with
  | skip =>
    refine ⟨fun nrm M hn ρa ρ acc _ hρ => ⟨rfl, rfl, hρ⟩, fun j ρa ρ D _ _ => ?_⟩
    show (ρ.intAt j - ρ.intAt j).natAbs ≤ _
    omega
  | store b i e =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ⟨rfl, ?_, hρ⟩, fun j ρa ρ D _ _ => ?_⟩
    · simp only [stmtBound] at g
      obtain ⟨ei, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ i acc).2 (Lemmas.Good.of_le ν g (Lemmas.expr_le ν c ρa e _))
      obtain ⟨ee, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e _).2 g
      simp only [Stmt.writesW, Stmt.writes, ei, ee]
    · show (ρ.intAt j - ρ.intAt j).natAbs ≤ _
      omega
  | seq a b iha ihb =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ?_, fun j ρa ρ D hd hρ => ?_⟩
    · simp only [stmtBound] at g ⊢
      have ga := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c b _ _)
      obtain ⟨ea, wa, hρa⟩ := iha.1 nrm M hn ρa ρ acc ga hρ
      obtain ⟨eb, wb, hρb⟩ := ihb.1 nrm M hn _ (a.eval cx ρ) _ g hρa
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ea, wa, wb]
      exact ⟨eb, trivial, hρb⟩
    · simp only [drift] at hd
      split at hd
      · rename_i hok
        have hρa := (iha.1 id ((stmtBound c a ρa {}).2.hull.eval ν) (fun _ _ => rfl) ρa ρ {} ⟨hok, Nat.le_refl _⟩ hρ).2.2
        split at hd
        · rename_i x y hx hy
          simp only [Option.some.injEq] at hd
          subst hd
          have h1 := iha.2 j ρa ρ x hx hρ
          have h2 := ihb.2 j _ (a.eval cx ρ) y hy hρa
          rw [Lemmas.Poly.eval_add]
          show ((b.eval cx (a.eval cx ρ)).intAt j - ρ.intAt j).natAbs ≤ _
          omega
        · simp at hd
      · simp at hd
  | @assign Γ τ v e =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ?_, fun j ρa ρ D hd hρ => ?_⟩
    · simp only [stmtBound] at g ⊢
      obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2 g
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ee]
      exact ⟨trivial, trivial, Lemmas.EnvOK.set ν v ρa ρ hρ _ _ hint⟩
    · by_cases hj : v.idx = j
      · subst hj
        cases τ with
        | int =>
          simp only [drift, ↓reduceIte] at hd
          exact Lemmas.incrOf_sound ν c cx hc ρa ρ hρ v e D hd
        | real => simp [drift] at hd
        | bool => simp [drift] at hd
        | arr n => simp [drift] at hd
        | uint b => simp [drift] at hd
        | iarr s => simp [drift] at hd
      · show ((ρ.set v (e.eval cx ρ)).intAt j - ρ.intAt j).natAbs ≤ _
        rw [Lemmas.intAt_set v _ ρ j (fun h => hj h.symm)]
        omega
  | setComp v k e =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ?_, fun j ρa ρ D _ _ => ?_⟩
    · simp only [stmtBound] at g ⊢
      obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2 (Lemmas.Good.of_le ν g (Lemmas.expr_le ν c ρa e _))
      obtain ⟨ee, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e _).2 g
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ek, ee]
      exact ⟨trivial, trivial, Lemmas.EnvOK.setVec ν v ρa ρ hρ _⟩
    · show ((ρ.set v _).intAt j - ρ.intAt j).natAbs ≤ _
      rw [Lemmas.intAt_set_arr]
      omega
  | letMut e rest ih =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ?_, fun j ρa ρ D hd hρ => ?_⟩
    · simp only [stmtBound] at g ⊢
      obtain ⟨ee, hint⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ e acc).2 (Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c rest _ _))
      obtain ⟨er, wr, hρr⟩ := ih.1 nrm M hn _ (e.eval cx ρ, ρ) _ g (Lemmas.EnvOK.cons ν hint hρ)
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ee, er, wr]
      exact ⟨trivial, trivial, hρr.2⟩
    · simp only [drift] at hd
      split at hd
      · rename_i hok
        have hint := ((Lemmas.expr_sound ν c cx hc id ((exprBound c ρa e {}).2.hull.eval ν) (fun _ _ => rfl) ρa ρ hρ e {}).2
          ⟨hok, Nat.le_refl _⟩).2
        have h1 := ih.2 (j + 1) _ (e.eval cx ρ, ρ) D hd (Lemmas.EnvOK.cons ν hint hρ)
        rw [Lemmas.intAt_succ, Lemmas.intAt_succ] at h1
        exact h1
      · simp at hd
  | ite k t e iht ihe =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ?_, fun j ρa ρ D hd hρ => ?_⟩
    · simp only [stmtBound] at g ⊢
      have gt := Lemmas.Good.of_le ν g (Lemmas.stmt_le ν c e ρa _)
      obtain ⟨ek, _⟩ := (Lemmas.expr_sound ν c cx hc nrm M hn ρa ρ hρ k acc).2 (Lemmas.Good.of_le ν gt (Lemmas.stmt_le ν c t ρa _))
      obtain ⟨et, wt, hρt⟩ := iht.1 nrm M hn ρa ρ _ gt hρ
      obtain ⟨ee, we, hρe⟩ := ihe.1 nrm M hn ρa ρ _ g hρ
      simp only [Stmt.evalW, Stmt.eval, Stmt.writesW, Stmt.writes, ek, et, ee, wt, we]
      refine ⟨trivial, trivial, ?_⟩
      cases Expr.eval cx ρ k
      · exact Lemmas.EnvOK.join_right ν _ _ _ hρe
      · exact Lemmas.EnvOK.join_left ν _ _ _ hρt
    · simp only [drift] at hd
      split at hd
      · rename_i x y hx hy
        simp only [Option.some.injEq] at hd
        subst hd
        have h1 := iht.2 j ρa ρ x hx hρ
        have h2 := ihe.2 j ρa ρ y hy hρ
        have h3 := Lemmas.Poly.le_eval_cmax_left ν x y
        have h4 := Lemmas.Poly.le_eval_cmax_right ν x y
        show ((bif k.eval cx ρ then t.eval cx ρ else e.eval cx ρ).intAt j - ρ.intAt j).natAbs ≤ _
        cases k.eval cx ρ
        · exact Nat.le_trans h2 h4
        · exact Nat.le_trans h1 h3
      · simp at hd
  | @forRange Γ elo ehi body ih =>
    refine ⟨fun nrm M hn ρa ρ acc g hρ => ?_, fun j ρa ρ D hd hρ => ?_⟩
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
        simp only [loopCheck, Bool.and_eq_true, List.all_eq_true] at hent
        obtain ⟨⟨hent1, hent2⟩, hcs⟩ := hent
        have htrip : (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat
            ≤ (tripBound (exprBound c ρa elo acc).1 (exprBound c ρa ehi (exprBound c ρa elo acc).2).1).eval ν := by
          rw [hrl, hrh]; exact Lemmas.toNat_le_tripBound ν (hvl L hrl) (hvh H hrh)
        -- the invariant of the iteration number `k`: the bounds but the counters, and every counter within
        -- `init + k * step`
        let J : Nat → Env R Γ → Prop := fun k a =>
          EnvOK ν Γ (dropCounters cs ρh) a ∧ ∀ jd ∈ cs, ∀ v0, ρa.getD jd.1 none = some v0 →
            (a.intAt jd.1).natAbs ≤ v0.p.eval ν + k * jd.2.eval ν
        have hJ0 : J 0 ρ := by
          refine ⟨Lemmas.EnvOK.of_entails ν _ _ ρ hent1 hρ, fun jd hjd v0 hv0 => ?_⟩
          have := (Lemmas.EnvOK.intAt_mem ν ρa ρ jd.1 hρ (hcs jd hjd).1.1 v0 hv0).1
          omega
        have hJh : ∀ k a, k ≤ (Expr.eval cx ρ ehi - Expr.eval cx ρ elo).toNat → J k a → EnvOK ν Γ ρh a :=
          fun k a hk hJ => Lemmas.EnvOK.of_counters ν ρa ρh cs _ a k (Nat.le_trans hk htrip)
            (fun jd hjd => ⟨(hcs jd hjd).1.1, (hcs jd hjd).1.2⟩) hJ.1 hJ.2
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
          have hE := Lemmas.EnvOK.cons ν hio hEh
          obtain ⟨eb, wb, hρb⟩ := ih.1 nrm M hn _ ((Expr.eval cx ρ elo + (k : Int) : Int), a) _ g hE
          refine ⟨hk', eb, wb, Lemmas.EnvOK.of_entails ν _ _ _ hent2 hρb.2, fun jd hjd v0 hv0 => ?_⟩
          have hdr := (hcs jd hjd).2
          rcases hdD : drift c body (jd.1 + 1)
            (loopVar (exprBound c ρa elo acc).1 (exprBound c ρa ehi (exprBound c ρa elo acc).2).1 :: ρh) with _ | D'
          · rw [hdD] at hdr; simp at hdr
          · rw [hdD] at hdr
            have h1 := ih.2 (jd.1 + 1) _ ((Expr.eval cx ρ elo + (k : Int) : Int), a) D' hdD hE
            rw [Lemmas.intAt_succ, Lemmas.intAt_succ] at h1
            have h2 := Lemmas.Poly.eval_le_of_le ν _ _ hdr
            have h3 := hJ.2 jd hjd v0 hv0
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
        have hn' : j ∉ Bound.assigned (Stmt.forRange elo ehi body) := by
          intro hm
          simp only [Bound.assigned, List.mem_filterMap] at hm
          obtain ⟨j', hj', hjj⟩ := hm
          split at hjj
          · simp at hjj
          · simp only [Option.some.injEq] at hjj
            have : j' = j + 1 := by omega
            exact hnc (by rw [← this]; exact List.elem_eq_true_of_mem hj')
        rw [Lemmas.intAt_eval cx _ ρ j hn']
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
      s.evalW nrm cx ρ = s.eval cx ρ ∧ EnvOK ν Γ (stmtBound c s ρa acc).1 (s.eval cx ρ) :=
  fun ρa ρ acc g hρ =>
    have h := (Lemmas.stmt_all ν c cx hc s).1 nrm M hn ρa ρ acc g hρ
    ⟨h.1, h.2.2⟩

include hc hn in
/-- **Soundness for the stores a statement issues**: the machine issues the stores of the exact run. -/
theorem Lemmas.writes_sound {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρa : AEnv) (ρ : Env R Γ) (acc : Acc), Good ν M (stmtBound c s ρa acc).2 → EnvOK ν Γ ρa ρ →
      s.writesW nrm cx ρ = s.writes cx ρ :=
  fun ρa ρ acc g hρ => ((Lemmas.stmt_all ν c cx hc s).1 nrm M hn ρa ρ acc g hρ).2.1

include hc in
/-- **The step of a variable is sound**: a statement adds to the `int` local at the index `j` at most its
`drift`, in magnitude. -/
theorem Lemmas.drift_sound {Γ : List Ty} (s : Stmt S Γ) (j : Nat) (ρa : AEnv) (ρ : Env R Γ) (D : Poly)
    (hd : drift c s j ρa = some D) (hρ : EnvOK ν Γ ρa ρ) :
    ((s.eval cx ρ).intAt j - ρ.intAt j).natAbs ≤ D.eval ν :=
  (Lemmas.stmt_all ν c cx hc s).2 j ρa ρ D hd hρ

end Stmt

end Bound

end NumLean.KernelLang
