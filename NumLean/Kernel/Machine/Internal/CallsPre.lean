/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.CallsPre
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The calls that are performed: the proofs

The proofs of `Machine/CallsPreLemmas.lean` that are inductions over the trees: a tree that calls no primitive
with a precondition satisfies its obligation (`Expr.Internal.callsPre_of_prePrims`, `Stmt.Internal.…`), and the
calls of a substituted tree (`Expr.Internal.callsPre_substWith`, `callsPre_rename`, `callsPre_subst`,
`Stmt.Internal.callsPre_subst`), and a tree whose preconditioned calls are on loads satisfies it when the entries
of `Kernel.preLoads` hold for the elements of the buffers (`Prog.Internal.callsPre_of_preLoads`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}

/-! ### Kernels without preconditions -/

/-- **A primitive without a precondition**: every call satisfies it. -/
theorem Prim.Internal.pre_of_hasPre {args : List Ty} {ret : Ty} (f : Prim args ret) (h : f.hasPre = false)
    (xs : Env R args) : f.Pre xs := by
  cases hq : f.pre? with
  | none => simp only [Prim.Pre, hq, Prim.PreOf]
  | some q => simp [Prim.hasPre, hq] at h

/-- An expression that calls no primitive with a precondition satisfies its obligation. -/
theorem Expr.Internal.callsPre_of_prePrims (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.prePrims = [] → e.CallsPre c ρ := by
  induction e with
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => intro _; trivial
  | load b i ih => exact ih
  | loadv b n i ih => exact ih
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => exact ih
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro h
    simp only [Expr.prePrims, List.append_eq_nil_iff] at h
    exact ⟨iha h.1, ihb h.2⟩
  | select k a b ihk iha ihb =>
    intro h
    simp only [Expr.prePrims, List.append_eq_nil_iff] at h
    exact ⟨ihk h.1.1, iha h.1.2, ihb h.2⟩
  | vofFn f ih =>
    intro h
    simp only [Expr.prePrims, List.flatMap_eq_nil_iff] at h
    exact fun j => ih j (h j (List.mem_finRange j))
  | call f xs ih =>
    intro h
    simp only [Expr.prePrims, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun j => ih j (h2 j (List.mem_finRange j)), Prim.Internal.pre_of_hasPre f ?_ _⟩
    cases hf : f.hasPre
    · rfl
    · rw [hf] at h1; simp at h1

/-- A statement that calls no primitive with a precondition satisfies its obligation in every run. -/
theorem Stmt.Internal.callsPre_of_prePrims (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    s.prePrims = [] → ∀ ρ : Env R Γ, s.CallsPre c ρ := by
  induction s with
  | skip => intro _ _; trivial
  | seq a b iha ihb =>
    intro h ρ
    simp only [Stmt.prePrims, List.append_eq_nil_iff] at h
    exact ⟨iha h.1 ρ, ihb h.2 _⟩
  | assign v e => intro h ρ; exact Expr.Internal.callsPre_of_prePrims c ρ e h
  | setComp v k e =>
    intro h ρ
    simp only [Stmt.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Expr.Internal.callsPre_of_prePrims c ρ k h.1, Expr.Internal.callsPre_of_prePrims c ρ e h.2⟩
  | letMut e rest ih =>
    intro h ρ
    simp only [Stmt.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Expr.Internal.callsPre_of_prePrims c ρ e h.1, ih h.2 _⟩
  | ite k t e iht ihe =>
    intro h ρ
    simp only [Stmt.prePrims, List.append_eq_nil_iff] at h
    refine ⟨Expr.Internal.callsPre_of_prePrims c ρ k h.1.1, ?_⟩
    cases k.eval c ρ
    · exact ihe h.2 ρ
    · exact iht h.1.2 ρ
  | forRange lo hi body ih =>
    intro h ρ
    simp only [Stmt.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Expr.Internal.callsPre_of_prePrims c ρ lo h.1.1, Expr.Internal.callsPre_of_prePrims c ρ hi h.1.2,
      fun _ _ => ih h.2 _⟩
  | store b i e =>
    intro h ρ
    simp only [Stmt.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Expr.Internal.callsPre_of_prePrims c ρ i h.1, Expr.Internal.callsPre_of_prePrims c ρ e h.2⟩

/-! ### Preconditioned calls of loaded values -/

/-- The entries of two parts are entries of the whole. -/
theorem PreLoad.Internal.both_some {bufs : List Ty} {a b : Option (List (PreLoad bufs))} {ls : List (PreLoad bufs)}
    (h : PreLoad.both a b = some ls) :
    (∃ x, a = some x ∧ ∀ l ∈ x, l ∈ ls) ∧ (∃ y, b = some y ∧ ∀ l ∈ y, l ∈ ls) := by
  match a, b, h with
  | some x, some y, h =>
    simp only [PreLoad.both, Option.some.injEq] at h
    subst h
    exact ⟨⟨x, rfl, fun l hl => List.mem_append_left _ hl⟩, ⟨y, rfl, fun l hl => List.mem_append_right _ hl⟩⟩

/-- The entries of each part are entries of the whole. -/
theorem PreLoad.Internal.all_some {bufs : List Ty} : {as : List (Option (List (PreLoad bufs)))} →
    {ls : List (PreLoad bufs)} → PreLoad.all as = some ls → ∀ a ∈ as, ∃ x, a = some x ∧ ∀ l ∈ x, l ∈ ls
  | [], _, _, _, ha => by simp at ha
  | a :: as, ls, h, a', ha => by
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨x, hx, hxl⟩
    · obtain ⟨z, hz, hzl⟩ := PreLoad.Internal.all_some hy a' ha
      exact ⟨z, hz, fun l hl => hyl l (hzl l hl)⟩

/-- An expression that `Expr.loadOf?` reads as a load is that load. -/
theorem Expr.Internal.loadOf?_eq {Γ : List Ty} {e : Expr S Γ .real} {b : Var S.bufs .real} {i : Expr S Γ .int}
    (h : e.loadOf? = some (b, i)) : e = .load b i := by
  unfold Expr.loadOf? at h
  split at h
  · cases h; rfl
  · cases h

/-- A call whose entry holds for every element of its buffer satisfies its precondition. -/
theorem Prim.Internal.pre_of_preLoad? {Γ : List Ty} {args : List Ty} {ret : Ty} (f : Prim args ret)
    (xs : (i : Fin args.length) → Expr S Γ (args.get i)) (l : PreLoad S.bufs) (h : f.preLoad? xs = some l)
    (c : Ctx R S) (ρ : Env R Γ) (hl : ∀ j : Int, l.pre ((c.bufs.get l.b).read j)) :
    f.Pre (Env.ofFn args fun i => (xs i).eval c ρ) := by
  unfold Prim.preLoad? at h
  split at h
  · rename_i f xs
    split at h
    · rename_i q b i hq hload
      cases h
      have he := Expr.Internal.loadOf?_eq hload
      show Prim.PreOf f.pre? _
      rw [hq]
      have := hl (i.eval c ρ)
      show q ((xs ⟨0, Nat.zero_lt_one⟩).eval c ρ, ())
      rw [he]
      exact this
    · cases h
  · cases h

/-- An expression whose preconditioned calls are on loads satisfies its obligation when their entries hold for
every element of the buffers. -/
theorem Expr.Internal.callsPre_of_preLoads (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    ∀ ls, e.preLoads = some ls → (∀ l ∈ ls, ∀ j : Int, l.pre ((c.bufs.get l.b).read j)) → e.CallsPre c ρ := by
  induction e with
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => intros; trivial
  | load b i ih => exact ih
  | loadv b n i ih => exact ih
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => exact ih
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro ls h hb
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    exact ⟨iha x hx fun l hl => hb l (hxl l hl), ihb y hy fun l hl => hb l (hyl l hl)⟩
  | select k a b ihk iha ihb =>
    intro ls h hb
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    obtain ⟨⟨u, hu, hul⟩, ⟨v, hv, hvl⟩⟩ := PreLoad.Internal.both_some hy
    exact ⟨ihk x hx fun l hl => hb l (hxl l hl), iha u hu fun l hl => hb l (hyl l (hul l hl)),
      ihb v hv fun l hl => hb l (hyl l (hvl l hl))⟩
  | vofFn f ih =>
    intro ls h hb j
    obtain ⟨x, hx, hxl⟩ := PreLoad.Internal.all_some h _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
    exact ih j x hx fun l hl => hb l (hxl l hl)
  | call f xs ih =>
    intro ls h hb
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨z, hz, hzl⟩ := PreLoad.Internal.all_some hy _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
      exact ih j z hz fun l hl => hb l (hyl l (hzl l hl))
    · cases hf : f.hasPre
      · exact Prim.Internal.pre_of_hasPre f hf _
      · simp only [hf, ↓reduceIte] at hx
        cases hl : f.preLoad? xs with
        | none => rw [hl] at hx; cases hx
        | some l =>
          rw [hl] at hx
          cases hx
          exact Prim.Internal.pre_of_preLoad? f xs l hl c ρ (hb l (hxl l (List.mem_singleton_self l)))

/-- A statement whose preconditioned calls are on loads satisfies its obligation in every run when their entries
hold for every element of the buffers. -/
theorem Stmt.Internal.callsPre_of_preLoads (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ ls, s.preLoads = some ls → (∀ l ∈ ls, ∀ j : Int, l.pre ((c.bufs.get l.b).read j)) →
      ∀ ρ : Env R Γ, s.CallsPre c ρ := by
  induction s with
  | skip => intros; trivial
  | seq a b iha ihb =>
    intro ls h hb ρ
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    exact ⟨iha x hx (fun l hl => hb l (hxl l hl)) ρ, ihb y hy (fun l hl => hb l (hyl l hl)) _⟩
  | assign v e => intro ls h hb ρ; exact Expr.Internal.callsPre_of_preLoads c ρ e ls h hb
  | setComp v k e =>
    intro ls h hb ρ
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    exact ⟨Expr.Internal.callsPre_of_preLoads c ρ k x hx fun l hl => hb l (hxl l hl),
      Expr.Internal.callsPre_of_preLoads c ρ e y hy fun l hl => hb l (hyl l hl)⟩
  | letMut e rest ih =>
    intro ls h hb ρ
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    exact ⟨Expr.Internal.callsPre_of_preLoads c ρ e x hx fun l hl => hb l (hxl l hl),
      ih y hy (fun l hl => hb l (hyl l hl)) _⟩
  | ite k t e iht ihe =>
    intro ls h hb ρ
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    obtain ⟨⟨u, hu, hul⟩, ⟨v, hv, hvl⟩⟩ := PreLoad.Internal.both_some hy
    refine ⟨Expr.Internal.callsPre_of_preLoads c ρ k x hx fun l hl => hb l (hxl l hl), ?_⟩
    cases k.eval c ρ
    · exact ihe v hv (fun l hl => hb l (hyl l (hvl l hl))) ρ
    · exact iht u hu (fun l hl => hb l (hyl l (hul l hl))) ρ
  | forRange lo hi body ih =>
    intro ls h hb ρ
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    obtain ⟨⟨u, hu, hul⟩, ⟨v, hv, hvl⟩⟩ := PreLoad.Internal.both_some hy
    exact ⟨Expr.Internal.callsPre_of_preLoads c ρ lo x hx (fun l hl => hb l (hxl l hl)),
      Expr.Internal.callsPre_of_preLoads c ρ hi u hu (fun l hl => hb l (hyl l (hul l hl))),
      fun _ _ => ih v hv (fun l hl => hb l (hyl l (hvl l hl))) _⟩
  | store b i e =>
    intro ls h hb ρ
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    exact ⟨Expr.Internal.callsPre_of_preLoads c ρ i x hx fun l hl => hb l (hxl l hl),
      Expr.Internal.callsPre_of_preLoads c ρ e y hy fun l hl => hb l (hyl l hl)⟩

/-- The entries of a step, as entries of the kernel, hold for the buffers of a work item when they hold for the
buffers of the kernel. -/
theorem PreLoad.Internal.unshareAll_holds {shared bufs : List Ty} {o : Option (List (PreLoad (shared ++ bufs)))}
    {ls : List (PreLoad bufs)} (h : PreLoad.unshareAll shared o = some ls) (sh : Bufs R shared) (b : Bufs R bufs)
    (hb : ∀ l ∈ ls, ∀ j : Int, l.pre ((b.get l.b).read j)) :
    ∃ x, o = some x ∧ ∀ l ∈ x, ∀ j : Int, l.pre (((Bufs.append sh b).get l.b).read j) := by
  match o, h with
  | some x, h =>
    refine ⟨x, rfl, fun l hl j => ?_⟩
    obtain ⟨z, hz, hzl⟩ := PreLoad.Internal.all_some h _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    unfold PreLoad.unshare at hz
    split at hz
    · cases hz
    · rename_i u hu
      cases hz
      have hl' := hb _ (hzl _ (List.mem_singleton_self _)) j
      rcases Var.Lemmas.split_spec shared l.b with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [hv, Var.Lemmas.split_inl_eq] at hu; cases hu
      · rw [hv, Var.Lemmas.split_inr_eq] at hu
        cases hu
        rw [hv, Bufs.Lemmas.get_append_inr]
        exact hl'

/-- A program whose preconditioned calls are on loads of the kernel's buffers satisfies its obligation in every run
of a group when their entries hold for every element of the buffers. -/
theorem Prog.Internal.callsPre_of_preLoads {shared : List Ty} (groupSize : Nat) (gdims : List Nat)
    (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ ls, w.preLoads = some ls → (∀ l ∈ ls, ∀ j : Int, l.pre ((bufs.get l.b).read j)) →
      ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs groupSize Γ),
      w.CallsPre groupSize gdims params bufs g δ st := by
  induction w with
  | skip => intros; trivial
  | seq a b iha ihb =>
    intro ls h hb δ st
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    exact ⟨iha x hx (fun l hl => hb l (hxl l hl)) δ st, ihb y hy (fun l hl => hb l (hyl l hl)) δ _⟩
  | step s =>
    intro ls h hb δ st lid
    obtain ⟨x, hx, hxl⟩ := PreLoad.Internal.unshareAll_holds h st.sh bufs hb
    exact Stmt.Internal.callsPre_of_preLoads _ s x hx hxl _
  | letMut e rest ih =>
    intro ls h hb δ st
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    obtain ⟨z, hz, hzl⟩ := PreLoad.Internal.unshareAll_holds hx st.sh bufs fun l hl => hb l (hxl l hl)
    exact ⟨fun _ => Expr.Internal.callsPre_of_preLoads _ _ e z hz hzl, ih y hy (fun l hl => hb l (hyl l hl)) δ _⟩
  | forRange lo hi body ih =>
    intro ls h hb δ st
    obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩⟩ := PreLoad.Internal.both_some h
    obtain ⟨⟨u, hu, hul⟩, ⟨v, hv, hvl⟩⟩ := PreLoad.Internal.both_some hy
    exact ⟨Expr.Internal.callsPre_of_preLoads _ () lo x hx (fun l hl => hb l (hxl l hl)),
      Expr.Internal.callsPre_of_preLoads _ () hi u hu (fun l hl => hb l (hyl l (hul l hl))),
      fun _ _ => ih v hv (fun l hl => hb l (hyl l (hvl l hl))) _ _⟩

/-! ### Substitutions -/

section Subst

variable {Δ : List Ty}

/-- **The calls of an expression whose leaves are replaced** satisfy their preconditions when those of the
original do and those of the replacing expressions do. -/
theorem Expr.Internal.callsPre_substWith {c : Ctx R S} {c' : Ctx R S'} {Γ Γ' : List Ty}
    {var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ} {σ : Subst S S' Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (hvar : ∀ {τ : Ty} (v : Var Γ τ), (var v).eval c' ρ' = ρ.get v)
    (hvarc : ∀ {τ : Ty} (v : Var Γ τ), (var v).CallsPre c' ρ') (h : σ.Agree c c' ρ')
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' ρ') (hpos : σ.PosCallsPre c' ρ')
    {τ : Ty} (e : Expr S Γ τ) : e.CallsPre c ρ → (e.substWith var σ).CallsPre c' ρ' := by
  induction e with
  | var v => intro _; exact hvarc v
  | param v => intro _; exact hparam v
  | gid => intro _; exact hpos.1
  | gaxis r k => intro _; exact hpos.2.1 r k
  | odim k => intro _; exact hpos.2.2 k
  | len _ | dim _ _ | litInt _ | litNat _ | litSci _ _ _ | litBool _ => intro _; trivial
  | load b i ih => exact ih
  | loadv b n i ih => exact ih
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => exact ih
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb | and a b iha ihb
  | or a b iha ihb | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb =>
    intro hc; exact ⟨iha hc.1, ihb hc.2⟩
  | select k a b ihk iha ihb => intro hc; exact ⟨ihk hc.1, iha hc.2.1, ihb hc.2.2⟩
  | vofFn f ih => intro hc j; exact ih j (hc j)
  | call f xs ih =>
    intro hc
    refine ⟨fun j => ih j (hc.1 j), ?_⟩
    have e : (fun i => ((xs i).substWith var σ).eval c' ρ') = fun i => (xs i).eval c ρ :=
      funext fun i => Expr.Lemmas.eval_substWith hvar h (xs i)
    show f.Pre (Env.ofFn _ fun i => ((xs i).substWith var σ).eval c' ρ')
    rw [e]
    exact hc.2

/-- The calls of an expression with its locals renamed. -/
theorem Expr.Internal.callsPre_rename {c : Ctx R S} {Γ Γ' : List Ty} {r : {τ : Ty} → Var Γ τ → Var Γ' τ}
    {ρ : Env R Γ} {ρ' : Env R Γ'} (hr : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty}
    (e : Expr S Γ τ) : e.CallsPre c ρ → (e.rename r).CallsPre c ρ' :=
  Expr.Internal.callsPre_substWith (var := fun v => .var (r v)) (σ := Subst.id S Γ') (c := c) (c' := c) hr
    (fun _ => trivial) (Subst.Lemmas.agree_id c ρ')
    (fun _ => trivial) ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ e

variable {c : Ctx R S} {c' : Ctx R S'} {σ : Subst S S' Δ} {δ : Env R Δ}

/-- **The calls of a substituted expression** satisfy their preconditions when those of the original and those
of the expressions of the parameters and of the position do. -/
theorem Expr.Internal.callsPre_subst (h : σ.Agree c c' δ)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' δ) (hpos : σ.PosCallsPre c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.CallsPre c ρ → (e.subst σ).CallsPre c' (Env.append ρ δ) :=
  Expr.Internal.callsPre_substWith (var := fun v => .var (Var.inl v)) (ρ := ρ) (ρ' := Env.append ρ δ) (c := c)
    (c' := c')
    (fun v => Env.Lemmas.get_append_inl v ρ δ) (fun _ => trivial) (Subst.Internal.agree_under h ρ)
    (fun v => Expr.Internal.callsPre_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ (hparam v))
    ⟨Expr.Internal.callsPre_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ hpos.1,
      fun r k => Expr.Internal.callsPre_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ (hpos.2.1 r k),
      fun k => Expr.Internal.callsPre_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ (hpos.2.2 k)⟩ e

/-- **The calls of a substituted statement** satisfy their preconditions when those of the original and those of
the expressions of the parameters and of the position do. -/
theorem Stmt.Internal.callsPre_subst (h : σ.Agree c c' δ)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' δ) (hpos : σ.PosCallsPre c' δ)
    {Γ : List Ty} (s : Stmt S Γ) : ∀ ρ : Env R Γ, s.CallsPre c ρ → (s.subst σ).CallsPre c' (Env.append ρ δ) := by
  have he : ∀ {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ),
      e.CallsPre c ρ → (e.subst σ).CallsPre c' (Env.append ρ δ) :=
    fun ρ _ e => Expr.Internal.callsPre_subst h hparam hpos ρ e
  induction s with
  | skip => intro _ _; trivial
  | seq a b iha ihb =>
    intro ρ hc
    refine ⟨iha ρ hc.1, ?_⟩
    show (b.subst σ).CallsPre c' ((a.subst σ).eval c' (Env.append ρ δ))
    rw [Stmt.Lemmas.eval_subst h]
    exact ihb _ hc.2
  | assign v e => intro ρ hc; exact he ρ e hc
  | setComp v k e => intro ρ hc; exact ⟨he ρ k hc.1, he ρ e hc.2⟩
  | letMut e rest ih =>
    intro ρ hc
    refine ⟨he ρ e hc.1, ?_⟩
    show (rest.subst σ).CallsPre c' ((e.subst σ).eval c' (Env.append ρ δ), Env.append ρ δ)
    rw [Expr.Lemmas.eval_subst h]
    exact ih (e.eval c ρ, ρ) hc.2
  | ite k t e iht ihe =>
    intro ρ hc
    refine ⟨he ρ k hc.1, ?_⟩
    show bif (k.subst σ).eval c' (Env.append ρ δ) then (t.subst σ).CallsPre c' (Env.append ρ δ)
      else (e.subst σ).CallsPre c' (Env.append ρ δ)
    rw [Expr.Lemmas.eval_subst h]
    have h2 := hc.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at h2; exact iht ρ h2
    | false => rw [hk] at h2; exact ihe ρ h2
  | forRange lo hi body ih =>
    intro ρ hc
    obtain ⟨hlo, hhi, hbody⟩ := hc
    refine ⟨he ρ lo hlo, he ρ hi hhi, fun j hj => ?_⟩
    simp only [Expr.Lemmas.eval_subst h] at hj ⊢
    have hst : forLoop (lo.eval c ρ) j (fun i ρ' => ((body.subst σ).eval c' (i, ρ')).2) (Env.append ρ δ)
        = Env.append (forLoop (lo.eval c ρ) j (fun i ρ' => (body.eval c (i, ρ')).2) ρ) δ :=
      (Lemmas.forLoop_map (fun a : Env R _ => Env.append a δ) (lo.eval c ρ) j (fun i ρ' => (body.eval c (i, ρ')).2)
        (fun i ρ' => ((body.subst σ).eval c' (i, ρ')).2)
        (fun i a => (congrArg Prod.snd (Stmt.Lemmas.eval_subst h body (i, a))).symm) ρ).symm
    exact (congrArg (fun x => Stmt.CallsPre c' (body.subst σ) ((lo.eval c ρ + j : Int), x)) hst).mpr
      (ih _ (hbody j hj))
  | store b i e => intro ρ hc; exact ⟨he ρ i hc.1, he ρ e hc.2⟩

end Subst

end NumLean.KernelLang
