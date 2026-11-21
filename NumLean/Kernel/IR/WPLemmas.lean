module

public import NumLean.Kernel.IR.WP

/-!
# The specifications of the statements, for `vcgen`

One `@[spec]` lemma per constructor of `Stmt`, in the namespace `Stmt.Lemmas`: `spec_skip`, `spec_assign`,
`spec_setComp`, `spec_seq`, `spec_ite`, `spec_letMut`, `spec_store` (a store does not change the locals) and
`spec_forRange`, **the rule of the `for` loop**: an invariant `I l h i` that holds at the entry with `i = l`, is kept
by the body for every index `l ≤ i < h`, and gives the postcondition at `i = max l h`.
-/

@[expose] public section

open Std.WP Lean.Order

set_option experimental.vcgen true

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Stmt.Lemmas

variable {S : Sig} {Γ : List Ty} {Q : Unit → Assn S Γ} {eposts : EStack⟨⟩}

@[spec] theorem spec_skip : Triple (Stmt.skip : Stmt S Γ) (Q ()) Q eposts :=
  Triple.iff.mpr (fun σ h => by
    show Q () { σ with ρ := σ.ρ, ws := σ.ws ++ [] }
    rw [List.append_nil]; exact h)

@[spec] theorem spec_assign {τ : Ty} (v : Var Γ τ) (e : Expr S Γ τ) :
    Triple (Stmt.assign v e) (fun σ => Q () { σ with ρ := σ.ρ.set v (e.eval σ.c σ.ρ) }) Q eposts :=
  Triple.iff.mpr (fun σ h => by
    show Q () { σ with ρ := σ.ρ.set v (e.eval σ.c σ.ρ), ws := σ.ws ++ [] }
    rw [List.append_nil]; exact h)

@[spec] theorem spec_setComp {r : Rank} {s : Shape r} (v : Var Γ (.arr s)) (k : Expr S Γ .int) (e : Expr S Γ .real) :
    Triple (Stmt.setComp v k e)
      (fun σ => Q () { σ with ρ := σ.ρ.set v (vset (σ.ρ.get v) (k.eval σ.c σ.ρ) (e.eval σ.c σ.ρ)) }) Q eposts :=
  Triple.iff.mpr (fun σ h => by
    show Q () { σ with ρ := σ.ρ.set v (vset (σ.ρ.get v) (k.eval σ.c σ.ρ) (e.eval σ.c σ.ρ)), ws := σ.ws ++ [] }
    rw [List.append_nil]; exact h)

/-- A store is issued: it does not change the locals. -/
@[spec] theorem spec_store {τ : Ty} (b : Var S.outs τ) (i : Expr S Γ .int) (e : Expr S Γ τ) :
    Triple (Stmt.store b i e : Stmt S Γ)
      (fun σ => Q () { σ with ws := σ.ws ++ [{ target := b, idx := i.eval σ.c σ.ρ, val := e.eval σ.c σ.ρ }] })
      Q eposts :=
  Triple.iff.mpr (fun _ h => h)

@[spec] theorem spec_seq (a b : Stmt S Γ) :
    Triple (Stmt.seq a b) (Std.WP.wp a (fun _ => Std.WP.wp b Q eposts) eposts) Q eposts :=
  Triple.iff.mpr (fun σ h => by
    show Q () { σ with ρ := b.eval σ.c (a.eval σ.c σ.ρ),
                       ws := σ.ws ++ (a.writes σ.c σ.ρ ++ b.writes σ.c (a.eval σ.c σ.ρ)) }
    rw [← List.append_assoc]; exact h)

@[spec] theorem spec_ite (k : Expr S Γ .bool) (t e : Stmt S Γ) :
    Triple (Stmt.ite k t e)
      (fun σ => bif k.eval σ.c σ.ρ then Std.WP.wp t Q eposts σ else Std.WP.wp e Q eposts σ) Q eposts :=
  Triple.iff.mpr (fun σ h => by
    show Q () { σ with ρ := bif k.eval σ.c σ.ρ then t.eval σ.c σ.ρ else e.eval σ.c σ.ρ,
                       ws := σ.ws ++ bif k.eval σ.c σ.ρ then t.writes σ.c σ.ρ else e.writes σ.c σ.ρ }
    cases hk : k.eval σ.c σ.ρ <;> rw [hk] at h <;> exact h)

@[spec] theorem spec_letMut {τ : Ty} (e : Expr S Γ τ) (rest : Stmt S (τ :: Γ)) :
    Triple (Stmt.letMut e rest)
      (fun σ => Std.WP.wp rest (fun _ σ' => Q () σ'.pop) eposts (σ.push (e.eval σ.c σ.ρ))) Q eposts :=
  Triple.iff.mpr (fun _ h => h)

/-- **The rule of the `for` loop.** With `l` and `h` the values of the bounds before the loop: the invariant
holds at the entry with the index `l`; the body keeps it, from the index `i` to `i + 1`, for `l ≤ i < h`; at the
index `max l h` it gives the postcondition. The invariant speaks about the locals and the stores issued so far. -/
@[spec] theorem spec_forRange (lo hi : Expr S Γ .int) (body : Stmt S (.int :: Γ)) (I : LoopInv S Γ)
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
    exact fin)

/-- The first statement of a staged loop, then the others. -/
theorem eval_writes_seqOf_cons {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    (c : Ctx R S) (s : Stmt S Γ) (l : List (Stmt S Γ)) (ρ : Env R Γ) :
    (Stmt.seqOf (s :: l)).eval c ρ = (Stmt.seqOf l).eval c (s.eval c ρ) ∧
    (Stmt.seqOf (s :: l)).writes c ρ = s.writes c ρ ++ (Stmt.seqOf l).writes c (s.eval c ρ) := by
  cases l with
  | nil => exact ⟨rfl, (List.append_nil _).symm⟩
  | cons t l => exact ⟨rfl, rfl⟩

/-- A staged loop over a list of statements, with an invariant by the number of statements done. -/
theorem triple_seqOf (I : Nat → Assn S Γ) :
    ∀ (l : List (Stmt S Γ)) (k : Nat),
      (∀ (j : Nat) (hj : j < l.length), Triple l[j] (I (k + j)) (fun _ => I (k + j + 1)) eposts) →
      (∀ σ, I (k + l.length) σ → Q () σ) → Triple (Stmt.seqOf l) (I k) Q eposts
  | [], k, _, hexit => Triple.iff.mpr (fun σ h => by
      show Q () { σ with ρ := σ.ρ, ws := σ.ws ++ [] }
      rw [List.append_nil]; exact hexit σ (by simpa using h))
  | s :: l, k, step, hexit => Triple.iff.mpr (fun σ h => by
      obtain ⟨e, w⟩ := eval_writes_seqOf_cons σ.c s l σ.ρ
      show Q () { σ with ρ := (Stmt.seqOf (s :: l)).eval σ.c σ.ρ, ws := σ.ws ++ (Stmt.seqOf (s :: l)).writes σ.c σ.ρ }
      rw [e, w, ← List.append_assoc]
      have h1 : I (k + 1) { σ with ρ := s.eval σ.c σ.ρ, ws := σ.ws ++ s.writes σ.c σ.ρ } :=
        Triple.le_wp (step 0 (Nat.zero_lt_succ _)) σ (by simpa using h)
      exact Triple.le_wp (triple_seqOf I l (k + 1)
        (fun j hj => by
          have := step (j + 1) (Nat.succ_lt_succ hj)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
        (fun σ' h' => hexit σ' (by simpa [Nat.add_assoc, Nat.add_comm 1] using h'))) _ h1)

/-- **The rule of the staged loop** `for% i in [0:n] do f i`: the invariant holds before the first statement with
the count `0`; the statement number `i` takes it from `i` to `i + 1`; at `n` it gives the postcondition. -/
@[spec] theorem spec_seqOf_ofFn {n : Nat} (f : Fin n → Stmt S Γ) (I : StagedInv S Γ)
    (step : ∀ i : Fin n, Triple (f i) (I i.val) (fun _ => I (i.val + 1)) eposts)
    (hexit : ∀ σ, I n σ → Q () σ) :
    Triple (Stmt.seqOf (List.ofFn f)) (I 0) Q eposts :=
  triple_seqOf I (List.ofFn f) 0
    (fun j hj => by
      have hj' : j < n := by simpa using hj
      have := step ⟨j, hj'⟩
      simpa using this)
    (fun σ h => hexit σ (by simpa using h))

/-- **The rule of the conditional, with a triple per branch**: for a goal whose precondition is known. (`spec_ite`
is the rule `vcgen` applies; it leaves the two weakest preconditions under the condition. This one is applied by
hand, `refine Stmt.Lemmas.triple_ite ?_ ?_`, and `vcgen` continues in each branch.) -/
theorem triple_ite (k : Expr S Γ .bool) (t e : Stmt S Γ) {P : Assn S Γ}
    (ht : Triple t (fun σ => k.eval σ.c σ.ρ = true ∧ P σ) Q eposts)
    (he : Triple e (fun σ => k.eval σ.c σ.ρ = false ∧ P σ) Q eposts) :
    Triple (Stmt.ite k t e) P Q eposts :=
  Triple.iff.mpr (fun σ hP => by
    show Q () { σ with ρ := bif k.eval σ.c σ.ρ then t.eval σ.c σ.ρ else e.eval σ.c σ.ρ,
                       ws := σ.ws ++ bif k.eval σ.c σ.ρ then t.writes σ.c σ.ρ else e.writes σ.c σ.ρ }
    cases hk : k.eval σ.c σ.ρ
    · exact Triple.le_wp he σ ⟨hk, hP⟩
    · exact Triple.le_wp ht σ ⟨hk, hP⟩)

/-- The weakest precondition of a statement, unfolded: for the places `vcgen` does not walk into (the branches of
a conditional). -/
theorem wp_stmt (s : Stmt S Γ) (σ : St S Γ) :
    Std.WP.wp s Q eposts σ = Q () { σ with ρ := s.eval σ.c σ.ρ, ws := σ.ws ++ s.writes σ.c σ.ρ } := rfl

/-- **From a triple to the semantics**: a triple about a statement says what `Stmt.eval` and `Stmt.writes` give,
in a model `R`, from locals `ρ` that satisfy its precondition. This is how a proof about a work-group program uses
`vcgen` for the code of one work item. -/
theorem of_triple {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {s : Stmt S Γ}
    {P : Assn S Γ} {Q : Unit → Assn S Γ} (h : Triple s P Q eposts) (c : Ctx R S) (ρ : Env R Γ)
    (hP : P { M := ⟨R, Rt⟩, c := c, ρ := ρ }) :
    Q () { M := ⟨R, Rt⟩, c := c, ρ := s.eval c ρ, ws := s.writes c ρ } := by
  have h1 : Q () { M := ⟨R, Rt⟩, c := c, ρ := s.eval c ρ, ws := [] ++ s.writes c ρ } :=
    Triple.le_wp h ({ M := ⟨R, Rt⟩, c := c, ρ := ρ } : St S Γ) hP
  rw [List.nil_append] at h1
  exact h1

/-- `of_triple` for assertions about one model and context (`St.at`): from the locals `ρ` with `P ρ []`, the
locals and the stores after the statement satisfy `Q`. -/
theorem of_triple_at {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {s : Stmt S Γ}
    {c : Ctx R S} {P Q : Env R Γ → List (Write R S.outs) → Prop}
    (h : Triple s (St.at c P) (fun _ => St.at c Q) eposts) {ρ : Env R Γ} (hP : P ρ []) :
    Q (s.eval c ρ) (s.writes c ρ) := by
  obtain ⟨ρ', ws', e, hQ⟩ := of_triple h c ρ ⟨ρ, [], rfl, hP⟩
  cases e
  exact hQ

/-- An assertion about one model and context, at a state of that model and context. -/
@[simp] theorem at_mk {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (c : Ctx R S)
    (φ : Env R Γ → List (Write R S.outs) → Prop) (ρ : Env R Γ) (ws : List (Write R S.outs)) :
    St.at c φ { M := ⟨R, Rt⟩, c := c, ρ := ρ, ws := ws } ↔ φ ρ ws :=
  ⟨fun ⟨_, _, e, h⟩ => by cases e; exact h, fun h => ⟨ρ, ws, rfl, h⟩⟩

end Stmt.Lemmas

end NumLean.KernelLang
