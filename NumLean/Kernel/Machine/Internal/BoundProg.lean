module

public import NumLean.Kernel.Machine.Internal.BoundStmt
public import NumLean.Kernel.Machine.IntLemmas
public import NumLean.Kernel.Run.Internal.GroupState

/-!
# Soundness of the bound of a kernel: programs and the launch

The proofs of `Machine/BoundLemmas.lean`: `Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_bound` (when the
polynomial `Kernel.bound` of a kernel, at the numbers of a launch, is at most `M`, and the machine integers hold
every integer of magnitude at most `M`, every group issues on the machine the stores of the semantics) and
`Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup` (the same from the test `Kernel.width`).

The proof lifts the theorems for the code of a work item (`Bound.Lemmas.stmt_sound`, `writes_sound`,
`expr_sound`) through the steps of a group (`Bound.Lemmas.prog_sound`): in a step every work item runs
`Stmt.evalW` on the shared arrays of the beginning of the step, which are the same on the machine by induction.
What is carried along: the abstract environment describes the private variables of **every** work item
(`Bound.EnvOK`), the counters of the loops of the group are described (`Bound.ParamsOK`), and the shared arrays
keep their sizes and extents (`Bound.ShOK`). `Bound.LaunchOK` says that the numbers of the launch are within what
the symbols of the analysis stand for; `Bound.Lemmas.ctxOK_w` and `ctxOK_u` turn it into `Bound.CtxOK` for the
code of a work item and for a uniform expression.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Atoms

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The size at the position of a buffer is the size of the buffer. -/
theorem Bufs.Lemmas.sizeAt_idx : {Γ : List Ty} → {τ : Ty} → (b : Var Γ τ) → (bufs : Bufs R Γ) →
    bufs.sizeAt b.idx = (bufs.get b).size
  | _, _, .here, _ => rfl
  | _, _, .there b, bufs => Bufs.Lemmas.sizeAt_idx b bufs.2

/-- The extent at the position of a buffer is the extent of the buffer. -/
theorem Bufs.Lemmas.dimAt_idx : {Γ : List Ty} → {τ : Ty} → (b : Var Γ τ) → (bufs : Bufs R Γ) → (a : Nat) →
    bufs.dimAt b.idx a = (bufs.get b).dims.getD a 1
  | _, _, .here, _, _ => rfl
  | _, _, .there b, bufs, a => Bufs.Lemmas.dimAt_idx b bufs.2 a

/-- The `int` at the position of an `int` variable is its value. -/
theorem Env.Lemmas.intAt_idx : {Γ : List Ty} → (x : Var Γ .int) → (ρ : Env R Γ) → ρ.intAt x.idx = ρ.get x
  | _, .here, _ => rfl
  | σ :: _, .there x, ρ => by
    have := Env.Lemmas.intAt_idx x ρ.2
    cases σ <;> exact this

/-- The bound of the `int` parameter at a position is its atom, exactly. -/
theorem Bound.Lemmas.paramBoundsFrom_getD : {Γ : List Ty} → (x : Var Γ .int) → (j : Nat) →
    (Bound.paramBoundsFrom j Γ).getD x.idx none = some (.ofAtom (.param (j + x.idx)))
  | _, .here, j => by simp [Bound.paramBoundsFrom, Var.idx]
  | σ :: _, .there x, j => by
    have := Bound.Lemmas.paramBoundsFrom_getD x (j + 1)
    cases σ <;> simpa [Bound.paramBoundsFrom, Var.idx, Nat.add_assoc, Nat.add_comm 1] using this

end Atoms

namespace Bound

variable (ν : Atom → Nat)

/-- A value whose magnitude is the number of an atom is described by that atom. -/
theorem Lemmas.mem_ofAtom {x : Int} {t : Atom} (h : x.natAbs = ν t) : BV.Mem ν x (.ofAtom t) := by
  refine ⟨?_, fun t' ht => ?_, fun _ _ ht => by simp [BV.ofAtom] at ht, fun _ ht => by simp [BV.ofAtom] at ht⟩
  · show _ ≤ (Poly.atom t).eval ν
    rw [Lemmas.Poly.eval_atom]; exact Nat.le_of_eq h
  · simp only [BV.ofAtom, Option.some.injEq] at ht
    exact ht ▸ h

/-! ### The shape of the shared arrays -/

section Shape

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The size at a position of two lists of buffers, one after the other. -/
theorem Lemmas.sizeAt_append : {Γ Δ : List Ty} → (sh : Bufs R Γ) → (bufs : Bufs R Δ) → (j : Nat) →
    (Bufs.append sh bufs).sizeAt j = if j < Γ.length then sh.sizeAt j else bufs.sizeAt (j - Γ.length)
  | [], _, _, _, _ => by simp [Bufs.append]
  | _ :: Γ, _, sh, bufs, 0 => by simp [Bufs.append, Bufs.sizeAt]
  | _ :: Γ, _, sh, bufs, j + 1 => by
    have := Lemmas.sizeAt_append sh.2 bufs j
    simp only [Bufs.append, Bufs.sizeAt, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    exact this

/-- The extent at a position of two lists of buffers, one after the other. -/
theorem Lemmas.dimAt_append : {Γ Δ : List Ty} → (sh : Bufs R Γ) → (bufs : Bufs R Δ) → (j a : Nat) →
    (Bufs.append sh bufs).dimAt j a = if j < Γ.length then sh.dimAt j a else bufs.dimAt (j - Γ.length) a
  | [], _, _, _, _, _ => by simp [Bufs.append]
  | _ :: Γ, _, sh, bufs, 0, a => by simp [Bufs.append, Bufs.dimAt]
  | _ :: Γ, _, sh, bufs, j + 1, a => by
    have := Lemmas.dimAt_append sh.2 bufs j a
    simp only [Bufs.append, Bufs.dimAt, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    exact this

/-- Replacing a view by one of the same size and extents changes no size and no extent. -/
theorem Lemmas.shape_set : {Γ : List Ty} → {τ : Ty} → (u : Var Γ τ) → (b : BufView R τ) → (sh : Bufs R Γ) →
    b.size = (sh.get u).size → b.dims = (sh.get u).dims →
    ∀ j, (Bufs.set u b sh).sizeAt j = sh.sizeAt j ∧ ∀ a, (Bufs.set u b sh).dimAt j a = sh.dimAt j a
  | _, _, .here, b, sh, hs, hd, 0 => ⟨hs, fun a => by show b.dims.getD a 1 = _; rw [hd]; rfl⟩
  | _, _, .here, _, _, _, _, _ + 1 => ⟨rfl, fun _ => rfl⟩
  | _, _, .there _, _, _, _, _, 0 => ⟨rfl, fun _ => rfl⟩
  | _, _, .there u, b, sh, hs, hd, j + 1 => Lemmas.shape_set u b sh.2 hs hd j

/-- A store changes neither the size nor the extents of a view. -/
theorem Lemmas.shape_write {τ : Ty} (b : BufView R τ) (i : Int) (x : τ.denote R) :
    (b.write i x).size = b.size ∧ (b.write i x).dims = b.dims := by
  unfold BufView.write
  split <;> exact ⟨rfl, rfl⟩

/-- The stores of a list change no size and no extent of the shared arrays. -/
theorem Lemmas.shape_applyShared {S : Sig} {shared : List Ty} :
    ∀ (ws : List (Write R (shared ++ S.outs))) (sh : Bufs R shared) (j : Nat),
      (Write.applyShared sh ws).sizeAt j = sh.sizeAt j ∧ ∀ a, (Write.applyShared sh ws).dimAt j a = sh.dimAt j a := by
  intro ws
  induction ws with
  | nil => intro sh j; exact ⟨rfl, fun _ => rfl⟩
  | cons w ws ih =>
    intro sh j
    cases hs : Var.split shared w.target with
    | inr u =>
      have e1 : Write.applyShared sh (w :: ws) = Write.applyShared sh ws := by simp only [Write.applyShared, hs]
      rw [e1]; exact ih sh j
    | inl u =>
      have e1 : Write.applyShared sh (w :: ws)
          = Write.applyShared (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) ws := by
        simp only [Write.applyShared, hs]
      rw [e1]
      have h1 := ih (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) j
      have h2 := Lemmas.shape_set u _ sh (Lemmas.shape_write _ w.idx w.val).1 (Lemmas.shape_write _ w.idx w.val).2 j
      exact ⟨h1.1.trans h2.1, fun a => (h1.2 a).trans (h2.2 a)⟩

/-- Computing the elements once changes no size and no extent. -/
theorem Lemmas.shape_freeze : {Γ : List Ty} → (sh : Bufs R Γ) → (j : Nat) →
    sh.freeze.sizeAt j = sh.sizeAt j ∧ ∀ a, sh.freeze.dimAt j a = sh.dimAt j a
  | [], _, _ => ⟨rfl, fun _ => rfl⟩
  | _ :: _, _, 0 => ⟨rfl, fun _ => rfl⟩
  | _ :: _, sh, j + 1 => Lemmas.shape_freeze sh.2 j

/-- **The shared arrays have the sizes of the kernel**, and one axis each. -/
def ShOK {shared : List Ty} (ssize : List Nat) (sh : Bufs R shared) : Prop :=
  ∀ j, j < shared.length → sh.sizeAt j = ssize.getD j 0 ∧ ∀ a, sh.dimAt j a = if a = 0 then ssize.getD j 0 else 1

/-- The shared arrays before the first step have the sizes of the kernel. -/
theorem Lemmas.ShOK.zerosN [ROps R] : (shared : List Ty) → (ssize : List Nat) →
    ShOK (R := R) ssize (Bufs.zerosN shared ssize)
  | [], _ => fun j hj => absurd hj (by simp)
  | τ :: Γ, ssize => by
    intro j hj
    cases j with
    | zero =>
      refine ⟨by cases ssize <;> rfl, fun a => ?_⟩
      show ([ssize.headD 0] : List Nat).getD a 1 = _
      cases a with
      | zero => cases ssize <;> rfl
      | succ a => simp
    | succ j =>
      have := Lemmas.ShOK.zerosN Γ ssize.tail j (by simpa using hj)
      cases ssize with
      | nil => simpa [Bufs.zerosN, Bufs.sizeAt, Bufs.dimAt] using this
      | cons s ss => simpa [Bufs.zerosN, Bufs.sizeAt, Bufs.dimAt] using this

end Shape

/-! ### Parameters, counters and the indices along the axes -/

section Params

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The bounds `bvs` describe the `int` values of the environment `ρ`, position by position. -/
def ParamsOK {Γ : List Ty} (bvs : List (Option BV)) (ρ : Env R Γ) : Prop :=
  ∀ (x : Var Γ .int) (v : BV), bvs.getD x.idx none = some v → BV.Mem ν (ρ.get x : Int) v

/-- The tail of described values is described by the tail of the bounds. -/
theorem Lemmas.ParamsOK.tail {σ : Ty} {Γ : List Ty} {o : Option BV} {bvs : List (Option BV)} {ρ : Env R (σ :: Γ)}
    (h : ParamsOK ν (o :: bvs) ρ) : ParamsOK ν bvs ρ.2 :=
  fun x v hv => h (.there x) v hv

/-- An `int` in front. -/
theorem Lemmas.ParamsOK.cons {Γ : List Ty} {o : Option BV} {bvs : List (Option BV)} {y : Int} {ρ : Env R Γ}
    (hy : ∀ v, o = some v → BV.Mem ν y v) (h : ParamsOK ν bvs ρ) :
    ParamsOK ν (Γ := .int :: Γ) (o :: bvs) (y, ρ) := by
  intro x v hv
  cases x with
  | here => exact hy v hv
  | there x => exact h x v hv

/-- Two environments one after the other. -/
theorem Lemmas.ParamsOK.append : {Γ Δ : List Ty} → (b1 b2 : List (Option BV)) → (ρ1 : Env R Γ) → (ρ2 : Env R Δ) →
    b1.length = Γ.length → ParamsOK ν b1 ρ1 → ParamsOK ν b2 ρ2 → ParamsOK ν (b1 ++ b2) (Env.append ρ1 ρ2)
  | [], _, b1, b2, _, ρ2, hl, _, h2 => by
    have : b1 = [] := List.length_eq_zero_iff.mp hl
    subst this
    exact h2
  | σ :: Γ, _, b1, b2, ρ1, ρ2, hl, h1, h2 => by
    cases b1 with
    | nil => simp at hl
    | cons o b1 =>
      have ht := Lemmas.ParamsOK.append b1 b2 ρ1.2 ρ2 (by simpa using hl) (Lemmas.ParamsOK.tail ν h1) h2
      intro x v hv
      cases x with
      | here => exact h1 .here v hv
      | there x => exact ht x v hv

/-- The parameters of a kernel are described by their atoms, when the atom `param j` is the magnitude of the
`int` parameter `j`. -/
theorem Lemmas.ParamsOK.paramBounds {Γ : List Ty} (ρ : Env R Γ)
    (hν : ∀ j, ν (.param j) = (ρ.intAt j).natAbs) : ParamsOK ν (paramBounds Γ) ρ := by
  intro x v hv
  unfold Bound.paramBounds at hv
  rw [Lemmas.paramBoundsFrom_getD x 0] at hv
  simp only [Option.some.injEq] at hv
  subst hv
  exact Lemmas.mem_ofAtom ν (by rw [hν, Nat.zero_add, Env.Lemmas.intAt_idx])

/-- A positive product of extents has positive extents. -/
theorem Lemmas.pos_of_axesSize_pos : (l : List Nat) → 0 < axesSize l → ∀ j, 0 < l.getD j 1
  | [], _, _ => by simp
  | [a], h, j => by
    cases j with
    | zero => simpa [axesSize] using h
    | succ j => simp
  | a :: b :: rest, h, j => by
    have h' : 0 < a * axesSize (b :: rest) := h
    cases j with
    | zero => simpa using Nat.pos_of_mul_pos_right h'
    | succ j => simpa using Lemmas.pos_of_axesSize_pos (b :: rest) (Nat.pos_of_mul_pos_left h') j

end Params

/-! ### What a work item sees -/

section Ctx

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-- The number of counters. -/
theorem Lemmas.counters_length : (d : Nat) → (counters d).length = d
  | 0 => rfl
  | d + 1 => by simp [counters, Lemmas.counters_length d]

omit [ROps R] in
/-- A buffer of two lists, one after the other, by the list its variable belongs to. -/
theorem Lemmas.get_append : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → (b : Var (Γ ++ Δ) τ) → (sh : Bufs R Γ) →
    (bufs : Bufs R Δ) →
    Bufs.get b (Bufs.append sh bufs) = match Var.split Γ b with
      | .inl u => Bufs.get u sh
      | .inr u => Bufs.get u bufs
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, .here, _, _ => rfl
  | _ :: Γ, _, _, .there b, sh, bufs => by
    have ih := Lemmas.get_append Γ b sh.2 bufs
    simp only [Var.split]
    cases hs : Var.split Γ b with
    | inl u => rw [hs] at ih; exact ih
    | inr u => rw [hs] at ih; exact ih

/-- The numbers of the launch, for the group `g` of a grid of `gdims` groups, are within what the symbols `c` of
the analysis stand for. -/
structure LaunchOK (c : Launch) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) :
    Prop where
  gid : BV.Mem ν (g : Int) c.gid
  gaxis : ∀ r k : Nat, BV.Mem ν ((axisIndex gdims g r k : Nat) : Int) (c.gaxis r k)
  odim : ∀ k : Nat, BV.Mem ν ((gdims.getD k 1 : Nat) : Int) (c.odim k)
  size : ∀ j : Nat, BV.Mem ν ((bufs.sizeAt j : Nat) : Int) (c.size j)
  dim : ∀ j a : Nat, BV.Mem ν ((bufs.dimAt j a : Nat) : Int) (c.dim j a)
  eload : ∀ (b : Var S.bufs .int) (v : BV), c.erange b.idx = some v →
    ∀ k : Int, BV.Mem ν ((bufs.get b).read k : Int) v
  param : ParamsOK ν c.iparams params

variable {ssize : List Nat} {lsize : Nat} {c : Launch} {gdims : List Nat} {params : Env R S.params}
  {bufs : Bufs R S.bufs} {g : Nat}

/-- **What a work item sees is described by the analysis of its code.** -/
theorem Lemmas.ctxOK_w (hL : LaunchOK ν c gdims params bufs g) {d : Nat}
    (ctr : List (Option BV)) (δ : Env R (counters d)) (hlen : ctr.length = d) (hctr : ParamsOK ν ctr δ)
    (sh : Bufs R shared) (hsh : ShOK ssize sh) (lid : Nat) (hlid : lid < lsize) :
    CtxOK ν (wlaunch shared ssize lsize c ctr) (wctx gdims params bufs g δ sh lid) := by
  refine ⟨hL.gid, hL.gaxis, fun b => ?_, fun b a => ?_, hL.odim, fun b p hp k => ?_, ?_⟩
  · show BV.Mem ν (((Bufs.get b (Bufs.append sh bufs)).size : Nat) : Int)
      (if b.idx < shared.length then .ofPoly (.const (ssize.getD b.idx 0)) else c.size (b.idx - shared.length))
    rw [← Bufs.Lemmas.sizeAt_idx, Lemmas.sizeAt_append]
    by_cases h : b.idx < shared.length
    · rw [ite_eq_left h, ite_eq_left h, (hsh _ h).1]
      exact Lemmas.mem_ofPoly ν (by rw [Lemmas.Poly.eval_const, Int.natAbs_natCast])
    · rw [ite_eq_right h, ite_eq_right h]
      exact hL.size _
  · show BV.Mem ν (((Bufs.get b (Bufs.append sh bufs)).dims.getD a 1 : Nat) : Int)
      (if b.idx < shared.length then .ofPoly (if a = 0 then .const (ssize.getD b.idx 0) else .const 1)
        else c.dim (b.idx - shared.length) a)
    rw [← Bufs.Lemmas.dimAt_idx, Lemmas.dimAt_append]
    by_cases h : b.idx < shared.length
    · rw [ite_eq_left h, ite_eq_left h, (hsh _ h).2 a]
      refine Lemmas.mem_ofPoly ν ?_
      rw [Int.natAbs_natCast]
      by_cases ha : a = 0
      · rw [ite_eq_left ha, ite_eq_left ha, Lemmas.Poly.eval_const]
      · rw [ite_eq_right ha, ite_eq_right ha, Lemmas.Poly.eval_const]
    · rw [ite_eq_right h, ite_eq_right h]
      exact hL.dim _ _
  · have hp' : (if b.idx < shared.length then none else c.erange (b.idx - shared.length)) = some p := hp
    show BV.Mem ν ((Bufs.get b (Bufs.append sh bufs)).read k : Int) p
    rw [Lemmas.get_append]
    have hidx := Var.Lemmas.split_idx shared b
    cases hs : Var.split shared b with
    | inl u =>
      rw [hs] at hidx
      rw [ite_eq_left hidx.2] at hp'
      exact absurd hp' (by simp)
    | inr u =>
      rw [hs] at hidx
      rw [ite_eq_right (by omega), show b.idx - shared.length = u.idx by omega] at hp'
      exact hL.eload u p hp' k
  · show ParamsOK ν (R := R) (Γ := .int :: (counters d ++ S.params))
      (some { p := .const lsize, lit := some ⟨0, (lsize : Int) - 1⟩ } :: (ctr ++ c.iparams))
      ((lid : Int), Env.append δ params)
    refine Lemmas.ParamsOK.cons ν (fun v hv => ?_)
      (Lemmas.ParamsOK.append ν ctr c.iparams δ params (by rw [hlen, Lemmas.counters_length]) hctr hL.param)
    simp only [Option.some.injEq] at hv
    subst hv
    refine ⟨?_, fun _ h => by simp at h, fun _ _ h => by simp at h, fun i hi => ?_⟩
    · show Int.natAbs (lid : Int) ≤ (Poly.const lsize).eval ν
      rw [Lemmas.Poly.eval_const, Int.natAbs_natCast]; omega
    · simp only [Option.some.injEq] at hi
      subst hi
      exact ⟨by show (0 : Int) ≤ (lid : Int); omega, by show (lid : Int) ≤ (lsize : Int) - 1; omega⟩

/-- **What a uniform expression sees is described by the analysis.** -/
theorem Lemmas.ctxOK_u (hL : LaunchOK ν c gdims params bufs g) {d : Nat}
    (ctr : List (Option BV)) (δ : Env R (counters d)) (hlen : ctr.length = d) (hctr : ParamsOK ν ctr δ) :
    CtxOK ν (ulaunch c ctr) (uctx gdims params bufs g δ) := by
  refine ⟨hL.gid, hL.gaxis, fun b => ?_, fun b a => ?_, hL.odim, fun b p hp k => hL.eload b p hp k, ?_⟩
  · show BV.Mem ν (((Bufs.get b bufs).size : Nat) : Int) (c.size b.idx)
    rw [← Bufs.Lemmas.sizeAt_idx]; exact hL.size _
  · show BV.Mem ν (((Bufs.get b bufs).dims.getD a 1 : Nat) : Int) (c.dim b.idx a)
    rw [← Bufs.Lemmas.dimAt_idx]; exact hL.dim _ _
  · show ParamsOK ν (R := R) (Γ := counters d ++ S.params) (ctr ++ c.iparams) (Env.append δ params)
    exact Lemmas.ParamsOK.append ν ctr c.iparams δ params (by rw [hlen, Lemmas.counters_length]) hctr hL.param

end Ctx

/-! ### Programs -/

section Prog

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}
  {ssize : List Nat} {lsize : Nat} {c : Launch}

/-- The accumulator only grows along a program. -/
theorem Lemmas.prog_le {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ (ctr : List (Option BV)) (ρa : AEnv) (acc : Acc), acc.le ν (w.bound ssize lsize c ctr ρa acc).2 := by
  induction w with
  | skip => intro ctr ρa acc; exact Lemmas.Acc.le_refl ν _
  | seq a b iha ihb => intro ctr ρa acc; exact Lemmas.Acc.le_trans ν (iha ctr ρa acc) (ihb _ _ _)
  | step s => intro ctr ρa acc; exact Lemmas.stmt_le ν _ s ρa acc
  | letMut e rest ih =>
    intro ctr ρa acc
    exact Lemmas.Acc.le_trans ν (Lemmas.expr_le ν _ ρa e acc) (ih _ _ _)
  | forRange lo hi body ih =>
    intro ctr ρa acc
    simp only [Prog.bound]
    have base : ∀ (r : Option BV), acc.le ν
        ((exprBound (ulaunch c ctr) [] hi (exprBound (ulaunch c ctr) [] lo acc).2).2.note r) := fun r =>
      Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (Lemmas.expr_le ν _ [] lo acc) (Lemmas.expr_le ν _ [] hi _))
        (Lemmas.Acc.le_note ν _ r)
    split
    · exact Lemmas.Acc.le_trans ν (base _) (ih _ _ _)
    · exact Lemmas.Acc.le_trans ν (Lemmas.Acc.le_trans ν (base _) (ih _ _ _)) (Lemmas.Acc.le_fail ν _)

variable {gdims : List Nat} {params : Env R S.params} {bufs : Bufs R S.bufs} {g : Nat}
  (hL : LaunchOK ν c gdims params bufs g)
  (nrm : Int → Int) (M : Nat) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)

include hL hn in
/-- **Soundness for programs.** When the accumulator after the program is good, the counters and the private
variables of every work item are described and the shared arrays have their sizes, the machine run of the group
is the exact run, and the same holds after it. -/
theorem Lemmas.prog_sound {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ (ctr : List (Option BV)) (δ : Env R (counters d)) (ρa : AEnv) (acc : Acc)
      (st : GroupState R shared S.outs lsize Γ),
      Good ν M (w.bound ssize lsize c ctr ρa acc).2 →
      ctr.length = d → ParamsOK ν ctr δ → ShOK ssize st.sh → (∀ lid : Fin lsize, EnvOK ν Γ ρa st.pv[lid]) →
      w.evalW nrm lsize gdims params bufs g δ st = w.eval lsize gdims params bufs g δ st ∧
      ShOK ssize (w.eval lsize gdims params bufs g δ st).sh ∧
      ∀ lid : Fin lsize, EnvOK ν Γ (w.bound ssize lsize c ctr ρa acc).1
        (w.eval lsize gdims params bufs g δ st).pv[lid] := by
  induction w with
  | skip => intro ctr δ ρa acc st _ _ _ hsh hρ; exact ⟨rfl, hsh, hρ⟩
  | seq a b iha ihb =>
    intro ctr δ ρa acc st gd hlen hctr hsh hρ
    simp only [Prog.bound] at gd ⊢
    obtain ⟨ea, hsha, hρa⟩ := iha ctr δ ρa acc st (Lemmas.Good.of_le ν gd (Lemmas.prog_le ν b _ _ _)) hlen hctr hsh hρ
    obtain ⟨eb, hshb, hρb⟩ := ihb ctr δ _ _ _ gd hlen hctr hsha hρa
    simp only [Prog.evalW, Prog.eval, ea]
    exact ⟨eb, hshb, hρb⟩
  | step s =>
    intro ctr δ ρa acc st gd hlen hctr hsh hρ
    simp only [Prog.bound] at gd ⊢
    have hc := fun lid : Fin lsize => Lemmas.ctxOK_w ν hL ctr δ hlen hctr st.sh hsh lid.val lid.isLt
    have hev : ∀ lid : Fin lsize, s.evalW nrm (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]
        = s.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] := fun lid =>
      (Lemmas.stmt_sound ν _ _ (hc lid) nrm M hn s ρa st.pv[lid] acc gd (hρ lid)).1
    have hwr : ∀ lid : Fin lsize, s.writesW nrm (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]
        = s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] := fun lid =>
      Lemmas.writes_sound ν _ _ (hc lid) nrm M hn s ρa st.pv[lid] acc gd (hρ lid)
    refine ⟨?_, ?_, fun lid => ?_⟩
    · simp only [Prog.evalW, Prog.eval, hev, hwr]
    · intro j hj
      have h0 := hsh j hj
      refine ⟨?_, fun a => ?_⟩
      · show (Bufs.freeze (List.foldl _ st.sh (List.finRange lsize))).sizeAt j = _
        rw [(Lemmas.shape_freeze _ j).1, Prog.Lemmas.foldl_applyShared, (Lemmas.shape_applyShared _ st.sh j).1]
        exact h0.1
      · show (Bufs.freeze (List.foldl _ st.sh (List.finRange lsize))).dimAt j a = _
        rw [(Lemmas.shape_freeze _ j).2 a, Prog.Lemmas.foldl_applyShared, (Lemmas.shape_applyShared _ st.sh j).2 a]
        exact h0.2 a
    · have := (Lemmas.stmt_sound ν _ _ (hc lid) nrm M hn s ρa st.pv[lid] acc gd (hρ lid)).2
      simpa [Prog.eval] using this
  | letMut e rest ih =>
    intro ctr δ ρa acc st gd hlen hctr hsh hρ
    simp only [Prog.bound] at gd ⊢
    have hc := fun lid : Fin lsize => Lemmas.ctxOK_w ν hL ctr δ hlen hctr st.sh hsh lid.val lid.isLt
    have ge := Lemmas.Good.of_le ν gd (Lemmas.prog_le ν rest _ _ _)
    have hee : ∀ lid : Fin lsize, e.evalW nrm (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]
        = e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] := fun lid =>
      ((Lemmas.expr_sound ν _ _ (hc lid) nrm M hn ρa st.pv[lid] (hρ lid) e acc).2 ge).1
    obtain ⟨er, hshr, hρr⟩ := ih ctr δ _ _
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
      gd hlen hctr hsh (fun lid => by
        have hv := ((Lemmas.expr_sound ν _ _ (hc lid) nrm M hn ρa st.pv[lid] (hρ lid) e acc).2 ge).2
        simpa using Lemmas.EnvOK.cons ν hv (hρ lid))
    refine ⟨?_, hshr, fun lid => ?_⟩
    · simp only [Prog.evalW, Prog.eval, hee, er]
    · have := (hρr lid).2
      simpa [Prog.eval] using this
  | forRange lo hi body ih =>
    intro ctr δ ρa acc st gd hlen hctr hsh hρ
    simp only [Prog.bound] at gd ⊢
    split at gd
    case isFalse => exact absurd gd.1 (by simp)
    case isTrue hent =>
      have hcu := Lemmas.ctxOK_u ν hL ctr δ hlen hctr
      have g3 := Lemmas.Good.of_le ν gd (Lemmas.prog_le ν body _ _ _)
      obtain ⟨wv, hw, hM⟩ := Lemmas.Good.of_note ν g3
      have gh := Lemmas.Good.of_le ν g3 (Lemmas.Acc.le_note ν _ _)
      obtain ⟨el, hvl⟩ := (Lemmas.expr_sound ν _ _ hcu nrm M hn (Γ := []) [] () trivial lo acc).2
        (Lemmas.Good.of_le ν gh (Lemmas.expr_le ν _ [] hi _))
      obtain ⟨eh, hvh⟩ := (Lemmas.expr_sound ν _ _ hcu nrm M hn (Γ := []) [] () trivial hi _).2 gh
      obtain ⟨L, hrl⟩ : ∃ L, (exprBound (ulaunch c ctr) [] lo acc).1 = some L := by
        cases h : (exprBound (ulaunch c ctr) [] lo acc).1 with
        | none => rw [h] at hw; simp [loopVar] at hw
        | some L => exact ⟨L, rfl⟩
      obtain ⟨H, hrh⟩ : ∃ H, (exprBound (ulaunch c ctr) [] hi (exprBound (ulaunch c ctr) [] lo acc).2).1 = some H := by
        cases h : (exprBound (ulaunch c ctr) [] hi (exprBound (ulaunch c ctr) [] lo acc).2).1 with
        | none => rw [hrl, h] at hw; simp [loopVar] at hw
        | some H => exact ⟨H, rfl⟩
      have hw2 : loopVar (some L) (some H) = some wv := by rw [← hrl, ← hrh]; exact hw
      simp only [Bool.and_eq_true] at hent
      simp only [Prog.evalW, Prog.eval, el, eh]
      -- the loop: step by step the same states, with the invariant of the analysis
      have key := Lemmas.forLoop_inv
        (fun (st' : GroupState R shared S.outs lsize _) => ShOK ssize st'.sh ∧ ∀ lid : Fin lsize, EnvOK ν _ _ st'.pv[lid])
        (Expr.eval (uctx gdims params bufs g δ) () lo)
        (fun i st' => body.evalW nrm lsize gdims params bufs g (nrm i, δ) st')
        (fun i st' => body.eval lsize gdims params bufs g (i, δ) st')
        ((Expr.eval (uctx gdims params bufs g δ) () hi - Expr.eval (uctx gdims params bufs g δ) () lo).toNat)
        (fun k hk st' hst' => ?_) st ⟨hsh, fun lid => Lemmas.EnvOK.of_entails ν _ _ _ hent.1 (hρ lid)⟩
      · exact ⟨key.1, key.2.1, key.2.2⟩
      · have hm : BV.Mem ν (Expr.eval (uctx gdims params bufs g δ) () lo + (k : Int)) wv :=
          Lemmas.mem_loopVar ν (hvl L hrl) (hvh H hrh) (by omega) (by omega) wv hw2
        have hk' := Lemmas.nrm_eq_of_mem ν nrm M hn hm hM
        obtain ⟨eb, hshb, hρb⟩ := ih (_ :: ctr) ((Expr.eval (uctx gdims params bufs g δ) () lo + (k : Int) : Int), δ)
          _ _ st' gd (by simp [hlen])
          (Lemmas.ParamsOK.cons ν (fun v hv => by rw [hw] at hv; simp only [Option.some.injEq] at hv; exact hv ▸ hm) hctr)
          hst'.1 hst'.2
        rw [hk']
        exact ⟨eb, hshb, fun lid => Lemmas.EnvOK.of_entails ν _ _ _ hent.2 (hρb lid)⟩

end Prog

/-! ### The launch -/

section Launch

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The indices along the axes of a position, as private variables: each is below the extent of its axis, when
the extents are positive. -/
theorem Lemmas.EnvOK.axisEnvFrom (dims : List Nat) (i : Nat) (hpos : ∀ j, 0 < dims.getD j 1) :
    ∀ (n j : Nat), EnvOK ν (R := R) (counters n)
      ((List.range' j n).map fun j =>
        some ({ p := .const (dims.getD j 1), lit := some ⟨0, (dims.getD j 1 : Int) - 1⟩ } : BV))
      (axisEnvFrom dims i n j)
  | 0, _ => trivial
  | n + 1, j => by
    have ih := Lemmas.EnvOK.axisEnvFrom dims i hpos n (j + 1)
    rw [List.range'_succ, List.map_cons]
    refine ⟨fun v hv => ?_, ih⟩
    simp only [List.head?_cons, Option.some.injEq] at hv
    subst hv
    have hlt := Nat.mod_lt (i / axesSize (dims.drop (j + 1))) (hpos j)
    refine ⟨?_, fun _ h => by simp at h, fun _ _ h => by simp at h, fun i' hi' => ?_⟩
    · show Int.natAbs ((_ : Nat) : Int) ≤ (Poly.const (dims.getD j 1)).eval ν
      rw [Int.natAbs_natCast, Lemmas.Poly.eval_const]
      omega
    · simp only [Option.some.injEq] at hi'
      subst hi'
      exact ⟨by show (0 : Int) ≤ ((_ : Nat) : Int); omega,
        by show (((i / axesSize (dims.drop (j + 1))) % dims.getD j 1 : Nat) : Int) ≤ (dims.getD j 1 : Int) - 1; omega⟩

/-- The test of a launch accepts a width only when the polynomial is below the limit of the width. -/
theorem Lemmas.lt_limit_of_width {p : Poly} {w : IntW} (h : width p ν = some w) : p.eval ν < w.limit := by
  simp only [width] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    assumption
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      assumption
    · exact absurd h (by simp)

end Launch

end Bound

section Kernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The numbers of a launch of a kernel are what its atoms stand for: for a group of the grid, and elements of
the integer buffers within the magnitudes given. -/
theorem Kernel.Lemmas.Internal.launchOK (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (g : Nat) (hg : g < axesSize gdims) :
    Bound.LaunchOK (k.atoms params bufs gdims osizes eranges) k.launch gdims params bufs g := by
  have hgpos : ∀ j, 0 < gdims.getD j 1 := Bound.Lemmas.pos_of_axesSize_pos gdims (by omega)
  refine ⟨?_, fun r a => ?_, fun a => ?_, fun j => ?_, fun j a => ?_, fun b p hp x => ?_, ?_⟩
  · refine Bound.Lemmas.mem_ofPoly _ ?_
    rw [Bound.Lemmas.Poly.eval_atom, Int.natAbs_natCast]; exact Nat.le_of_lt hg
  · show Bound.BV.Mem _ ((axisIndex gdims g r a : Nat) : Int)
      (if a = 0 then Bound.BV.ofPoly (.atom (.gaxis0 r)) else { p := Bound.Poly.atom (.gdim a), lit := none })
    unfold axisIndex
    by_cases ha : a = 0
    · rw [ite_eq_left ha, ite_eq_left ha]
      refine Bound.Lemmas.mem_ofPoly _ ?_
      rw [Bound.Lemmas.Poly.eval_atom, Int.natAbs_natCast]
      subst ha
      exact Nat.le_succ_of_le (Nat.div_le_div_right (by omega))
    · rw [ite_eq_right ha, ite_eq_right ha]
      refine Bound.Lemmas.mem_ofPoly _ ?_
      rw [Bound.Lemmas.Poly.eval_atom, Int.natAbs_natCast]
      exact Nat.le_of_lt (Nat.mod_lt _ (hgpos a))
  · exact Bound.Lemmas.mem_ofAtom _ (Int.natAbs_natCast _)
  · exact Bound.Lemmas.mem_ofAtom _ (Int.natAbs_natCast _)
  · exact Bound.Lemmas.mem_ofAtom _ (Int.natAbs_natCast _)
  · have hp' : some (Bound.BV.ofPoly (.atom (.erange b.idx))) = some p := hp
    simp only [Option.some.injEq] at hp'
    subst hp'
    refine Bound.Lemmas.mem_ofPoly _ ?_
    rw [Bound.Lemmas.Poly.eval_atom]
    exact he b x
  · exact Bound.Lemmas.ParamsOK.paramBounds _ params fun j => rfl

/-- **Soundness of the analysis for any description of the launch.** Let `p` be the bound of the kernel for the
numbers `c` (`Kernel.boundIn`), and let the launch be within what `c` stands for at the numbers `ν`
(`Bound.LaunchOK`). If `p` at `ν` is at most `M`, and the machine integers hold every integer of magnitude at most
`M`, the group issues on the machine exactly the stores of the semantics. -/
theorem Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundIn (k : Kernel) (c : Bound.Launch)
    (scalars : List Bound.Poly) (p : Bound.Poly) (hp : k.boundIn c scalars = some p) (ν : Bound.Atom → Nat)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (nrm : Int → Int) (M : Nat)
    (g : Nat) (hL : Bound.LaunchOK ν c gdims params bufs g)
    (hM : p.eval ν ≤ M) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x) :
    k.evalGroupW nrm params bufs gdims g = k.evalGroup params bufs gdims g := by
  simp only [Kernel.boundIn, Bound.Acc.poly] at hp
  split at hp
  case isFalse => exact absurd hp (by simp)
  case isTrue hok =>
    simp only [Option.some.injEq] at hp
    refine congrArg GroupState.out (Bound.Lemmas.prog_sound ν hL nrm M hn
      k.body [] () _ _ k.initState ⟨hok, hp ▸ hM⟩ rfl (fun x => nomatch x) (Bound.Lemmas.ShOK.zerosN _ _)
      fun lid => ?_).1
    have hlpos : ∀ j, 0 < k.laxes.getD j 1 :=
      Bound.Lemmas.pos_of_axesSize_pos k.laxes (Nat.lt_of_le_of_lt (Nat.zero_le _) lid.isLt)
    have := Bound.Lemmas.EnvOK.axisEnvFrom (R := R) ν k.laxes lid.val hlpos k.laxes.length 0
    rw [← List.range_eq_range'] at this
    simpa [Kernel.initState, axisEnv] using this

/-- **Soundness of `Kernel.bound`.** Let `p` be the polynomial of the kernel, and take any launch over a grid of
`gdims` groups. If `p` at the numbers of the launch (`Kernel.atoms`) is at most `M`, and the machine integers hold
every integer of magnitude at most `M` (`nrm` is the identity on them), then every group issues on the machine
exactly the stores of the semantics with unbounded integers. The elements of the integer buffers must be within
the magnitudes the launch was given (`he`). -/
theorem Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_bound (k : Kernel) (p : Bound.Poly)
    (hp : k.bound = some p) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (nrm : Int → Int) (M : Nat)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hM : p.eval (k.atoms params bufs gdims osizes eranges) ≤ M) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)
    (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW nrm params bufs gdims g = k.evalGroup params bufs gdims g :=
  Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundIn k _ _ p hp _ params bufs gdims nrm M g
    (Kernel.Lemmas.Internal.launchOK k params bufs gdims osizes eranges he g hg) hM hn

/-- **The test of a launch is sound**: when `Kernel.width` gives the width `w` for a launch, every group of the
launch issues with machine integers of that width exactly the stores of the semantics. -/
theorem Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hw : k.width params bufs gdims osizes eranges = some w) (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW w.wrap params bufs gdims g = k.evalGroup params bufs gdims g := by
  unfold Kernel.width at hw
  cases hb : k.bound with
  | none => rw [hb] at hw; exact absurd hw (by simp)
  | some p =>
    rw [hb] at hw
    have hlt := Bound.Lemmas.lt_limit_of_width _ (show Bound.width p _ = some w from hw)
    exact Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_bound k p hb params bufs gdims osizes eranges _
      (w.limit - 1) he (by omega) (fun x hx => IntW.Lemmas.wrap_eq_of_natAbs_lt w x (by omega)) g hg

end Kernel

/-! ### The analysis of one launch -/

section At

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] in
/-- The literal interval of the `int` parameter at a position is its value. -/
theorem Bound.Lemmas.paramLits_getD : {Γ : List Ty} → (x : Var Γ .int) → (ρ : Env R Γ) →
    (Bound.paramLits ρ).getD x.idx none = some (.ofItv (.point (ρ.get x)))
  | _, .here, _ => rfl
  | σ :: _, .there x, ρ => by
    have := Bound.Lemmas.paramLits_getD x ρ.2
    cases σ <;> exact this

/-- **The numbers of one launch are what `Kernel.launchAt` says**, for a group of the grid and elements of the
buffers of integers within the intervals given; for any numbers `ν` (the description has no atom). -/
theorem Kernel.Lemmas.Internal.launchOK_at (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (eitvs : List (Option Range.Itv)) (ν : Bound.Atom → Nat)
    (he : ∀ (b : Var k.sig.bufs .int) (i : Range.Itv), eitvs.getD b.idx none = some i →
      ∀ x : Int, Range.Itv.Mem ((bufs.get b).read x : Int) i)
    (g : Nat) (hg : g < axesSize gdims) :
    Bound.LaunchOK ν (k.launchAt params bufs gdims eitvs) gdims params bufs g := by
  have hgpos : ∀ j, 0 < gdims.getD j 1 := Bound.Lemmas.pos_of_axesSize_pos gdims (by omega)
  refine ⟨?_, fun r a => ?_, fun a => ?_, fun j => ?_, fun j a => ?_, fun b v hv x => ?_, ?_⟩
  · exact Bound.Lemmas.mem_ofItv ν ⟨by show (0 : Int) ≤ (g : Int); omega,
      by show (g : Int) ≤ (axesSize gdims : Int) - 1; omega⟩
  · show Bound.BV.Mem ν ((axisIndex gdims g r a : Nat) : Int)
      (if a = 0 then Bound.BV.ofItv ⟨0, (((axesSize gdims - 1) / axisStride gdims r 0 : Nat) : Int)⟩
        else { p := (Bound.BV.ofItv (.point (gdims.getD a 1 : Nat))).p, lit := some ⟨0, (gdims.getD a 1 : Int) - 1⟩ })
    unfold axisIndex
    by_cases ha : a = 0
    · rw [ite_eq_left ha, ite_eq_left ha]
      subst ha
      have h1 : g / axisStride gdims r 0 ≤ (axesSize gdims - 1) / axisStride gdims r 0 :=
        Nat.div_le_div_right (by omega)
      exact Bound.Lemmas.mem_ofItv ν ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr h1⟩
    · rw [ite_eq_right ha, ite_eq_right ha]
      have hlt := Nat.mod_lt (g / axisStride gdims r a) (hgpos a)
      refine ⟨?_, fun _ h => by simp at h, fun _ _ h => by simp at h, fun i hi => ?_⟩
      · show Int.natAbs ((_ : Nat) : Int) ≤ (Bound.Poly.const (Range.Itv.point ((gdims.getD a 1 : Nat) : Int)).mag).eval ν
        rw [Int.natAbs_natCast, Bound.Lemmas.Poly.eval_const]
        simp only [Range.Itv.mag, Range.Itv.point, Int.natAbs_natCast, Nat.max_self]
        omega
      · simp only [Option.some.injEq] at hi
        subst hi
        exact ⟨by show (0 : Int) ≤ ((_ : Nat) : Int); omega,
          by show (((g / axisStride gdims r a) % gdims.getD a 1 : Nat) : Int) ≤ (gdims.getD a 1 : Int) - 1; omega⟩
  · exact Bound.Lemmas.mem_ofItv ν (Range.Lemmas.Itv.mem_point _)
  · exact Bound.Lemmas.mem_ofItv ν (Range.Lemmas.Itv.mem_point _)
  · exact Bound.Lemmas.mem_ofItv ν (Range.Lemmas.Itv.mem_point _)
  · have hv' : (eitvs.getD b.idx none).map Bound.BV.ofItv = some v := hv
    rcases hi : eitvs.getD b.idx none with _ | i
    · rw [hi] at hv'; exact absurd hv' (by simp)
    · rw [hi] at hv'
      simp only [Option.map_some, Option.some.injEq] at hv'
      exact hv' ▸ Bound.Lemmas.mem_ofItv ν (he b i hi x)
  · intro x v hv
    have hv' : (Bound.paramLits params).getD x.idx none = some v := hv
    rw [Bound.Lemmas.paramLits_getD] at hv'
    simp only [Option.some.injEq] at hv'
    exact hv' ▸ Bound.Lemmas.mem_ofItv ν (Range.Lemmas.Itv.mem_point _)

/-- **Soundness of `Kernel.boundAt`**: when the bound `m` of a launch is at most `M`, and the machine integers
hold every integer of magnitude at most `M`, every group of the launch issues on the machine exactly the stores of
the semantics. -/
theorem Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundAt (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes : List Nat) (eitvs : List (Option Range.Itv)) (m : Nat)
    (hm : k.boundAt params bufs gdims osizes eitvs = some m) (nrm : Int → Int) (M : Nat)
    (he : ∀ (b : Var k.sig.bufs .int) (i : Range.Itv), eitvs.getD b.idx none = some i →
      ∀ x : Int, Range.Itv.Mem ((bufs.get b).read x : Int) i)
    (hM : m ≤ M) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x) (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW nrm params bufs gdims g = k.evalGroup params bufs gdims g := by
  unfold Kernel.boundAt at hm
  rcases hp : k.boundIn (k.launchAt params bufs gdims eitvs)
      (k.scalars (.const (axesSize gdims)) (fun j => .const (bufs.sizeAt j)) (fun j => .const (osizes.getD j 0)))
    with _ | p
  · rw [hp] at hm; exact absurd hm (by simp)
  · rw [hp] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    exact Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundIn k _ _ p hp (fun _ => 0) params bufs gdims nrm M g
      (Kernel.Lemmas.Internal.launchOK_at k params bufs gdims eitvs _ he g hg) (hm ▸ hM) hn

/-- **The test of one launch is sound**: when `Kernel.widthAt` gives the width `w`, every group of the launch
issues with machine integers of that width exactly the stores of the semantics. -/
theorem Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_widthAt (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes : List Nat) (eitvs : List (Option Range.Itv)) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (i : Range.Itv), eitvs.getD b.idx none = some i →
      ∀ x : Int, Range.Itv.Mem ((bufs.get b).read x : Int) i)
    (hw : k.widthAt params bufs gdims osizes eitvs = some w) (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW w.wrap params bufs gdims g = k.evalGroup params bufs gdims g := by
  unfold Kernel.widthAt at hw
  rcases hm : k.boundAt params bufs gdims osizes eitvs with _ | m
  · rw [hm] at hw; exact absurd hw (by simp)
  · rw [hm] at hw
    have hlt : m < w.limit := by
      simp only [Option.bind_some] at hw
      split at hw
      · simp only [Option.some.injEq] at hw; subst hw; assumption
      · split at hw
        · simp only [Option.some.injEq] at hw; subst hw; assumption
        · exact absurd hw (by simp)
    exact Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundAt k params bufs gdims osizes eitvs m hm _
      (w.limit - 1) he (by omega) (fun x hx => IntW.Lemmas.wrap_eq_of_natAbs_lt w x (by omega)) g hg

end At

end NumLean.KernelLang
