module

public import NumLean.Kernel.Run.TensorLemmas

/-!
# Variables, environments and stores: general lemmas

Facts about the IR and the semantics of work-group programs that proofs by induction over programs use (they were
first proved for the forward mode of `Kernel`, in NumLeanAD):

* `Var.Lemmas.eq_of_idx`, `split_inl_eq`, `split_inr_eq`, `split_spec`, `castTo?_self`, `castTo?_ne`: a variable
  is its index; `Var.split` on `Var.inl` and `Var.inr`;
* `Env.Lemmas.get_set_self`, `get_set_ne`; `Bufs.Lemmas.get_append_inl`, `get_append_inr`;
* `Write.Lemmas.at?_eq`, `valueAt_cons`, `toOuts_cons_inl`, `toOuts_cons_inr`, `sharedKeysAll_cons_inl`,
  `sharedKeysAll_cons_inr`, `sharedKeys_flatMap`, `scalarsAt_real`, `scalarsAt_arr`, `scalarsAt_of_idx_ne`: the stores of a step, one by one;
* `Stores.Lemmas.run_cons`, `run_congr`, `independent_of_map_fst`;
* `Bufs.Lemmas.dims_set_write`, `dims_applyShared`, `dims_freeze`, `Prog.Lemmas.dims_sh_step`: a step keeps the
  extents of the shared arrays (the counterparts of `size_…`);
* `Lemmas.getFlat_zero`, `Lemmas.getFlat_const`: the components of constant small arrays.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-- **The same index is the same variable.** -/
theorem Var.Lemmas.eq_of_idx : ∀ {Γ : List Ty} {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ), v.idx = w.idx →
    ∃ h : τ = σ, h ▸ v = w
  | _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _, _, _, .here, .there _, h => by simp [Var.idx] at h
  | _, _, _, .there _, .here, h => by simp [Var.idx] at h
  | _, _, _, .there v, .there w, h => by
    obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx v w (Nat.succ.inj h)
    exact ⟨rfl, rfl⟩

theorem Env.Lemmas.get_set_self : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R) (ρ : Env R Γ),
    (ρ.set v x).get v = x
  | _, _, .here, _, _ => rfl
  | _, _, .there v, x, ρ => Env.Lemmas.get_set_self v x ρ.2

theorem Env.Lemmas.get_set_ne : ∀ {Γ : List Ty} {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ) (x : τ.denote R)
    (ρ : Env R Γ), v.idx ≠ w.idx → (ρ.set v x).get w = ρ.get w
  | _, _, _, .here, .here, _, _, h => absurd rfl h
  | _, _, _, .here, .there _, _, _, _ => rfl
  | _, _, _, .there _, .here, _, _, _ => rfl
  | _, _, _, .there v, .there w, x, ρ, h => Env.Lemmas.get_set_ne v w x ρ.2 fun e => h (congrArg Nat.succ e)

theorem Var.Lemmas.split_inl_eq : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ),
    Var.split Γ (Var.inl v : Var (Γ ++ Δ) τ) = .inl v
  | _ :: _, _, _, .here => rfl
  | _ :: _, _, _, .there v => by simp only [Var.inl, Var.split, Var.Lemmas.split_inl_eq v]

theorem Var.Lemmas.split_inr_eq : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ),
    Var.split Γ (Var.inr Γ v) = .inr v
  | [], _, _, _ => rfl
  | _ :: Γ, _, _, v => by simp only [Var.inr, Var.split, Var.Lemmas.split_inr_eq Γ v]

/-- A variable of two lists is of the first or of the second. -/
theorem Var.Lemmas.split_spec : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var (Γ ++ Δ) τ),
    (∃ u : Var Γ τ, v = Var.inl u) ∨ (∃ u : Var Δ τ, v = Var.inr Γ u)
  | [], _, _, v => .inr ⟨v, rfl⟩
  | _ :: _, _, _, .here => .inl ⟨.here, rfl⟩
  | _ :: Γ, _, _, .there v => by
    rcases Var.Lemmas.split_spec Γ v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl ⟨.there u, rfl⟩
    · exact .inr ⟨u, rfl⟩

theorem Var.Lemmas.castTo?_self : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R),
    Var.castTo? v v x = some x
  | _, _, .here, _ => rfl
  | _, _, .there v, x => Var.Lemmas.castTo?_self v x

theorem Var.Lemmas.castTo?_ne : ∀ {Γ : List Ty} {σ τ : Ty} (u : Var Γ σ) (v : Var Γ τ) (x : σ.denote R),
    u.idx ≠ v.idx → Var.castTo? u v x = none
  | _, _, _, .here, .here, _, h => absurd rfl h
  | _, _, _, .here, .there _, _, _ => rfl
  | _, _, _, .there _, .here, _, _ => rfl
  | _, _, _, .there u, .there v, x, h => Var.Lemmas.castTo?_ne u v x fun e => h (congrArg Nat.succ e)

theorem Bufs.Lemmas.get_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (a : Bufs R Γ) (b : Bufs R Δ),
    Bufs.get (Var.inl v) (Bufs.append a b) = Bufs.get v a
  | _ :: _, _, _, .here, _, _ => rfl
  | _ :: _, _, _, .there v, a, b => Bufs.Lemmas.get_append_inl v a.2 b

theorem Bufs.Lemmas.get_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (a : Bufs R Γ)
    (b : Bufs R Δ), Bufs.get (Var.inr Γ v) (Bufs.append a b) = Bufs.get v b
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, a, b => Bufs.Lemmas.get_append_inr Γ v a.2 b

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
theorem Prog.Lemmas.dims_sh_step [ROps R] (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    {d : Nat} {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d))
    (st : GroupState R shared S.outs lsize Γ) {τ : Ty} (v : Var shared τ) :
    (Bufs.get v ((Prog.step s).eval lsize gdims params bufs g δ st).sh).dims = (Bufs.get v st.sh).dims := by
  show (Bufs.get v (List.foldl _ st.sh (List.finRange lsize)).freeze).dims = _
  rw [Bufs.Lemmas.dims_freeze, Prog.Lemmas.foldl_applyShared (fun lid : Fin lsize =>
    (Vector.ofFn fun lid : Fin lsize => s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])[lid])]
  exact Bufs.Lemmas.dims_applyShared v _ st.sh

theorem Lemmas.getFlat_zero [ROps R] {r : Rank} {s : Shape r} (k : Fin s.numel) :
    (0 : SmallTensor R s).getFlat k = 0 := by
  simp [SmallTensor.getFlat]

theorem Lemmas.getFlat_const {r : Rank} {s : Shape r} (x : R) (k : Fin s.numel) :
    (SmallTensor.const x : SmallTensor R s).getFlat k = x := by
  simp [SmallTensor.getFlat]

end NumLean.KernelLang
