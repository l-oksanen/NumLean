/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.LaunchLemmas

/-!
# Stores: general lemmas

Lemmas about the stores of one step of a program (which of them go to a shared array, which to an output, and
what a shared array holds after them), for proofs by induction over programs. A name in the lists exists under
the namespace given.

The lemmas about variables, environments and tuples of buffers (`Var.Lemmas.eq_of_idx`, `split_*`, `castTo?_*`,
`Env.Lemmas.get_set_*`, `get_append_*`, `Bufs.Lemmas.get_append_*`) are in `IR/EvalLemmas.lean`.

In the namespace `Bufs.Lemmas`:

* `dims_set_write`, `dims_applyShared`, `dims_freeze` (with `Prog.Lemmas.dims_sh_step`): a step keeps the
  extents of the shared arrays.

In the namespace `Write.Lemmas`:

* `at?_eq`, `valueAt_cons`, `toOuts_cons_inl`, `toOuts_cons_inr`, `sharedKeysAll_cons_inl`,
  `sharedKeysAll_cons_inr`, `sharedKeys_flatMap`: the stores of a step, one by one;
* `scalarsAt_real`, `scalarsAt_arr`, `scalarsAt_of_idx_ne`: the scalars of a store to an output.

In the namespace `Stores.Lemmas`: `run_cons`, `run_congr`, `independent_of_map_fst`.

In the namespace `Lemmas`: `getFlat_zero`, `getFlat_const` (the components of constant small arrays).

The lemmas about the state of a work-group (`Prog.Lemmas.eval_seq`, `get_sh_step`, …) are in
`Run/IndependentLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

theorem Write.Lemmas.at?_eq {τ σ : Ty} (v : Var shared τ) (p : Nat) (t : Var (shared ++ S.outs) σ) (i : Int)
    (y : σ.denote R) :
    Write.at? (S := S) v p { target := t, idx := i, val := y } =
      match Var.split shared t with
      | .inl u => if i = (p : Int) then Var.castTo? u v y else none
      | .inr _ => none := by
  simp only [Write.at?]
  cases Var.split shared t <;> simp only

theorem Write.Lemmas.valueAt_cons {τ : Ty} (v : Var shared τ) (p : Nat) (old : τ.denote R)
    (w : Write R (shared ++ S.outs)) (ws : List (Write R (shared ++ S.outs))) :
    Write.valueAt v p old (w :: ws) = Write.valueAt v p ((Write.at? v p w).getD old) ws := rfl

theorem Write.Lemmas.toOuts_cons_inl {σ : Ty} (u : Var shared σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.toOuts (S := S) ({ target := Var.inl u, idx := i, val := y } :: l) = Write.toOuts (S := S) l := by
  simp only [Write.toOuts, List.filterMap_cons, Var.Lemmas.split_inl_eq]

theorem Write.Lemmas.toOuts_cons_inr {σ : Ty} (u : Var S.outs σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.toOuts (S := S) ({ target := Var.inr shared u, idx := i, val := y } :: l) =
      { target := u, idx := i, val := y } :: Write.toOuts (S := S) l := by
  simp only [Write.toOuts, List.filterMap_cons, Var.Lemmas.split_inr_eq]

theorem Write.Lemmas.sharedKeysAll_cons_inl {σ : Ty} (u : Var shared σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll (S := S) ({ target := Var.inl u, idx := i, val := y } :: l) =
      (u.idx, i) :: Write.sharedKeysAll (S := S) l := by
  simp only [Write.sharedKeysAll, List.filterMap_cons, Var.Lemmas.split_inl_eq]

theorem Write.Lemmas.sharedKeysAll_cons_inr {σ : Ty} (u : Var S.outs σ) (i : Int) (y : σ.denote R)
    (l : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll (S := S) ({ target := Var.inr shared u, idx := i, val := y } :: l) =
      Write.sharedKeysAll (S := S) l := by
  simp only [Write.sharedKeysAll, List.filterMap_cons, Var.Lemmas.split_inr_eq]

theorem Write.Lemmas.sharedKeys_flatMap {ι : Type} (sh : Bufs R shared) (l : List ι)
    (f : ι → List (Write R (shared ++ S.outs))) :
    Write.sharedKeys (S := S) sh (l.flatMap f) = l.flatMap fun i => Write.sharedKeys (S := S) sh (f i) := by
  simp only [Write.sharedKeys, Write.sharedKeysAll, List.filterMap_flatMap, List.filter_flatMap]

/-- A store of a real is one store of a scalar to its buffer. -/
theorem Write.Lemmas.scalarsAt_real {O : List Ty} (j : Nat) (t : Var O .real) (i : Int) (v : R) :
    Write.scalarsAt j ({ target := t, idx := i, val := v } : Write R O) = if t.idx = j then [(i, v)] else [] := rfl

/-- A store of a small array is the stores of its components. -/
theorem Write.Lemmas.scalarsAt_arr {O : List Ty} (j : Nat) {r : Rank} {s : Shape r} (t : Var O (.arr s)) (i : Int)
    (v : SmallTensor R s) :
    Write.scalarsAt j ({ target := t, idx := i, val := v } : Write R O)
      = if t.idx = j then
          (List.finRange s.numel).map fun c => ((s.numel : Int) * i + (c.val : Int), SmallTensor.getFlat v c)
        else [] := rfl

/-- A store to another buffer is no store to the buffer number `j`. -/
theorem Write.Lemmas.scalarsAt_of_idx_ne {O : List Ty} (j : Nat) (w : Write R O) (h : w.target.idx ≠ j) :
    Write.scalarsAt j w = [] := by
  obtain ⟨t, i, v⟩ := w
  rename_i σ
  cases σ <;> simp_all [Write.scalarsAt]

omit [SmallTensorOps R Rt] in
theorem Stores.Lemmas.run_cons {α : Type} (m : Nat) (w : Int × α) (ws : List (Int × α)) (f : Nat → α) :
    Stores.run m (w :: ws) f = Stores.run m ws (Stores.store m f w) := rfl

omit [SmallTensorOps R Rt] in
/-- The stores into an output of `m` elements, read inside it, see the contents only inside it. -/
theorem Stores.Lemmas.run_congr {α : Type} (m : Nat) (ws : List (Int × α)) :
    ∀ {f g : Nat → α}, (∀ i, i < m → f i = g i) → ∀ i, i < m → Stores.run m ws f i = Stores.run m ws g i := by
  induction ws with
  | nil => exact fun h i hi => h i hi
  | cons w ws ih =>
    intro f g h i hi
    rw [Stores.Lemmas.run_cons, Stores.Lemmas.run_cons]
    refine ih (fun i hi => ?_) i hi
    unfold Stores.store
    split
    · simp only [Function.update_apply]
      split
      · rfl
      · exact h i hi
    · exact h i hi

omit [SmallTensorOps R Rt] in
/-- Independence of a list of stores is about its destinations only. -/
theorem Stores.Lemmas.independent_of_map_fst {α β : Type} {m : Nat} {l : List (Int × α)} {l' : List (Int × β)}
    (h : l'.map Prod.fst = l.map Prod.fst) (hl : Stores.Independent m l) : Stores.Independent m l' := by
  unfold Stores.Independent at hl ⊢
  have e : ∀ {γ : Type} (l : List (Int × γ)),
      (l.filter fun w => decide (Stores.InB m w.1)).map Prod.fst =
        (l.map Prod.fst).filter fun d => decide (Stores.InB m d) := fun l =>
    (List.filter_map (f := Prod.fst) (p := fun d => decide (Stores.InB m d)) (l := l)).symm
  rw [e] at hl ⊢
  rw [h]
  exact hl

theorem Bufs.Lemmas.dims_set_write : ∀ {Γ : List Ty} {σ τ : Ty} (u : Var Γ σ) (v : Var Γ τ) (sh : Bufs R Γ)
    (i : Int) (x : σ.denote R),
    (Bufs.get v (Bufs.set u ((Bufs.get u sh).write i x) sh)).dims = (Bufs.get v sh).dims
  | _, _, _, .here, .here, sh, i, x => by
    show (BufView.write sh.1 i x).dims = sh.1.dims
    unfold BufView.write
    split <;> rfl
  | _, _, _, .here, .there _, _, _, _ => rfl
  | _, _, _, .there _, .here, _, _, _ => rfl
  | _, _, _, .there u, .there v, sh, i, x => Bufs.Lemmas.dims_set_write u v sh.2 i x

theorem Bufs.Lemmas.dims_applyShared {τ : Ty} (v : Var shared τ) :
    ∀ (ws : List (Write R (shared ++ S.outs))) (sh : Bufs R shared),
      (Bufs.get v (Write.applyShared sh ws)).dims = (Bufs.get v sh).dims := by
  intro ws
  induction ws with
  | nil => intro sh; rfl
  | cons w ws ih =>
    intro sh
    cases hs : Var.split shared w.target with
    | inr u =>
      have e1 : Write.applyShared sh (w :: ws) = Write.applyShared sh ws := by simp only [Write.applyShared, hs]
      rw [e1]; exact ih sh
    | inl u =>
      have e1 : Write.applyShared sh (w :: ws)
          = Write.applyShared (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) ws := by
        simp only [Write.applyShared, hs]
      rw [e1, ih]
      exact Bufs.Lemmas.dims_set_write u v sh w.idx w.val

theorem Bufs.Lemmas.dims_freeze : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (sh : Bufs R Γ),
    (Bufs.get v sh.freeze).dims = (Bufs.get v sh).dims
  | _, _, .here, _ => rfl
  | _, _, .there v, sh => Bufs.Lemmas.dims_freeze v sh.2

/-- A step keeps the extents of the shared arrays. -/
theorem Prog.Lemmas.dims_sh_step [ROps R] (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    {d : Nat} {Γ : List Ty} (s : Stmt (stepSig S shared d) Γ) (δ : Env R (counters d))
    (st : GroupState R shared S.outs groupSize Γ) {τ : Ty} (v : Var shared τ) :
    (Bufs.get v ((Prog.step s).eval groupSize gdims params bufs g δ st).sh).dims = (Bufs.get v st.sh).dims := by
  show (Bufs.get v (List.foldl _ st.sh (List.finRange groupSize)).freeze).dims = _
  rw [Bufs.Lemmas.dims_freeze, Prog.Lemmas.foldl_applyShared (fun lid : Fin groupSize =>
    (Vector.ofFn fun lid : Fin groupSize => s.writes (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])[lid])]
  exact Bufs.Lemmas.dims_applyShared v _ st.sh

theorem Lemmas.getFlat_zero [ROps R] {r : Rank} {s : Shape r} (k : Fin s.numel) :
    (0 : SmallTensor R s).getFlat k = 0 := by
  simp [SmallTensor.getFlat]

theorem Lemmas.getFlat_const {r : Rank} {s : Shape r} (x : R) (k : Fin s.numel) :
    (SmallTensor.const x : SmallTensor R s).getFlat k = x := by
  simp [SmallTensor.getFlat]

end NumLean.KernelLang
