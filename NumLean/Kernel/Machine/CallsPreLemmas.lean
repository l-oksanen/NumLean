/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.CallsPre
public import NumLean.Kernel.Machine.Internal.CallsPre
public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.IR.Internal.ElemKernel
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The calls that are performed: kernels without preconditions, substitutions

For `Expr.CallsPre` and its relatives (`Machine/CallsPre.lean`):

* `Prim.Lemmas.pre_of_hasPre`: a primitive without a precondition is satisfied by every call;
* `Expr.Lemmas.callsPre_of_prePrims`, `Stmt.Lemmas.…`, `Body.Lemmas.…`, `Prog.Lemmas.…`: a tree that calls no
  primitive with a precondition satisfies its obligation in every run, and **`Kernel.Lemmas.callsPre_of_hasPre`**:
  a kernel without such a call satisfies it for every launch;
* **`Kernel.Lemmas.callsPre_of_preLoads`**: a kernel whose calls with a precondition are on loads of real input
  buffers (`Kernel.preLoads`) satisfies it when the elements of those buffers satisfy the preconditions;
* `Expr.Lemmas.callsPre_substWith`, `callsPre_rename`, `callsPre_subst`, `Stmt.Lemmas.callsPre_subst`,
  `Body.Lemmas.callsPre_toStore`: the calls of a substituted tree are the calls of the original and the calls of
  the expressions of the substitution;
* **`ElemKernel.Lemmas.callsPre_toKernel`**: the obligation of the kernel of a per-element kernel is the
  obligation of its body at every work item.

The inductions over expressions and statements are in `Machine/Internal/CallsPre.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S S' : Sig}

/-! ### Kernels without preconditions -/

/-- **A primitive without a precondition**: every call satisfies it. -/
theorem Prim.Lemmas.pre_of_hasPre {args : List Ty} {ret : Ty} (f : Prim args ret) (h : f.hasPre = false)
    (xs : Env R args) : f.Pre xs :=
  Prim.Internal.pre_of_hasPre f h xs

/-- An expression that calls no primitive with a precondition satisfies its obligation. -/
theorem Expr.Lemmas.callsPre_of_prePrims (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.prePrims = [] → e.CallsPre c ρ :=
  Expr.Internal.callsPre_of_prePrims c ρ e

/-- A statement that calls no primitive with a precondition satisfies its obligation in every run. -/
theorem Stmt.Lemmas.callsPre_of_prePrims (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    s.prePrims = [] → ∀ ρ : Env R Γ, s.CallsPre c ρ :=
  Stmt.Internal.callsPre_of_prePrims c s

/-- **A staged loop** (`Stmt.seqOf`, the statement of `for% a in [0:d] do …`) satisfies its obligation in every
run when each of its statements does in every state: the per-kernel proofs of a launch obligation unfold a staged
loop by this, with `List.mem_ofFn` for its statements. -/
theorem Stmt.Lemmas.callsPre_seqOf (c : Ctx R S) {Γ : List Ty} :
    ∀ ss : List (Stmt S Γ), (∀ s ∈ ss, ∀ ρ : Env R Γ, s.CallsPre c ρ) → ∀ ρ : Env R Γ, (Stmt.seqOf ss).CallsPre c ρ
  | [], _, _ => trivial
  | [s], h, ρ => h s (by simp) ρ
  | s :: t :: ss, h, ρ =>
    ⟨h s (by simp) ρ, Stmt.Lemmas.callsPre_seqOf c (t :: ss) (fun s' hs' => h s' (by simp [hs'])) _⟩

/-- A body that calls no primitive with a precondition satisfies its obligation in every run. -/
theorem Body.Lemmas.callsPre_of_prePrims (c : Ctx R S) {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) :
    b.prePrims = [] → ∀ ρ : Env R Γ, b.CallsPre c ρ := by
  induction b with
  | ret e => intro h ρ; exact Expr.Lemmas.callsPre_of_prePrims c ρ e h
  | letMut e rest ih =>
    intro h ρ
    simp only [Body.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Expr.Lemmas.callsPre_of_prePrims c ρ e h.1, ih h.2 _⟩
  | seq s rest ih =>
    intro h ρ
    simp only [Body.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Stmt.Lemmas.callsPre_of_prePrims c s h.1 ρ, ih h.2 _⟩

/-- A program that calls no primitive with a precondition satisfies its obligation in every run of a group. -/
theorem Prog.Lemmas.callsPre_of_prePrims {shared : List Ty} (groupSize : Nat) (gdims : List Nat)
    (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    w.prePrims = [] → ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs groupSize Γ),
      w.CallsPre groupSize gdims params bufs g δ st := by
  induction w with
  | skip => intro _ _ _; trivial
  | seq a b iha ihb =>
    intro h δ st
    simp only [Prog.prePrims, List.append_eq_nil_iff] at h
    exact ⟨iha h.1 δ st, ihb h.2 δ _⟩
  | step s => intro h δ st lid; exact Stmt.Lemmas.callsPre_of_prePrims _ s h _
  | letMut e rest ih =>
    intro h δ st
    simp only [Prog.prePrims, List.append_eq_nil_iff] at h
    exact ⟨fun _ => Expr.Lemmas.callsPre_of_prePrims _ _ e h.1, ih h.2 δ _⟩
  | forRange lo hi body ih =>
    intro h δ st
    simp only [Prog.prePrims, List.append_eq_nil_iff] at h
    exact ⟨Expr.Lemmas.callsPre_of_prePrims _ () lo h.1.1, Expr.Lemmas.callsPre_of_prePrims _ () hi h.1.2,
      fun _ _ => ih h.2 _ _⟩

/-- **A kernel that calls no primitive with a precondition satisfies its launch obligation**, for every launch. -/
theorem Kernel.Lemmas.callsPre_of_hasPre (k : Kernel) (h : k.hasPre = false) {params : Env R k.sig.params}
    {bufs : Bufs R k.sig.bufs} {gdims : List Nat} : k.CallsPre params bufs gdims := by
  simp only [Kernel.hasPre, Bool.not_eq_false', List.isEmpty_iff] at h
  exact fun g _ => Prog.Lemmas.callsPre_of_prePrims _ _ _ _ _ k.body h () k.initState

/-- **The launch obligation from the elements of the buffers**: when every call of the kernel with a precondition
is on a load of a real input buffer (`Kernel.preLoads`), it holds for a launch whose buffers have only elements
that satisfy the preconditions of their calls. A load outside a buffer gives `0`, so the condition is asked of
every read `j : Int`: of the elements and of `0`. -/
theorem Kernel.Lemmas.callsPre_of_preLoads (k : Kernel) {ls : List (PreLoad k.sig.bufs)} (h : k.preLoads = some ls)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (hb : ∀ l ∈ ls, ∀ j : Int, l.pre ((bufs.get l.b).read j)) : k.CallsPre params bufs gdims :=
  fun _ _ => Prog.Internal.callsPre_of_preLoads _ _ _ _ _ k.body ls h hb () k.initState

/-! ### Substitutions -/

section Subst

variable {Δ : List Ty}

/-- **The calls of an expression whose leaves are replaced** satisfy their preconditions when those of the
original do and those of the replacing expressions do. -/
theorem Expr.Lemmas.callsPre_substWith {c : Ctx R S} {c' : Ctx R S'} {Γ Γ' : List Ty}
    {var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ} {σ : Subst S S' Γ'} {ρ : Env R Γ} {ρ' : Env R Γ'}
    (hvar : ∀ {τ : Ty} (v : Var Γ τ), (var v).eval c' ρ' = ρ.get v)
    (hvarc : ∀ {τ : Ty} (v : Var Γ τ), (var v).CallsPre c' ρ') (h : σ.Agree c c' ρ')
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' ρ') (hpos : σ.PosCallsPre c' ρ')
    {τ : Ty} (e : Expr S Γ τ) : e.CallsPre c ρ → (e.substWith var σ).CallsPre c' ρ' :=
  Expr.Internal.callsPre_substWith hvar hvarc h hparam hpos e

/-- The calls of an expression with its locals renamed. -/
theorem Expr.Lemmas.callsPre_rename {c : Ctx R S} {Γ Γ' : List Ty} {r : {τ : Ty} → Var Γ τ → Var Γ' τ}
    {ρ : Env R Γ} {ρ' : Env R Γ'} (hr : ∀ {τ : Ty} (v : Var Γ τ), ρ'.get (r v) = ρ.get v) {τ : Ty}
    (e : Expr S Γ τ) : e.CallsPre c ρ → (e.rename r).CallsPre c ρ' :=
  Expr.Internal.callsPre_rename hr e

variable {c : Ctx R S} {c' : Ctx R S'} {σ : Subst S S' Δ} {δ : Env R Δ}

/-- **The calls of a substituted expression** satisfy their preconditions when those of the original and those
of the expressions of the parameters and of the position do. -/
theorem Expr.Lemmas.callsPre_subst (h : σ.Agree c c' δ)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' δ) (hpos : σ.PosCallsPre c' δ)
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) :
    e.CallsPre c ρ → (e.subst σ).CallsPre c' (Env.append ρ δ) :=
  Expr.Internal.callsPre_subst h hparam hpos ρ e

/-- **The calls of a substituted statement** satisfy their preconditions when those of the original and those of
the expressions of the parameters and of the position do. -/
theorem Stmt.Lemmas.callsPre_subst (h : σ.Agree c c' δ)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' δ) (hpos : σ.PosCallsPre c' δ)
    {Γ : List Ty} (s : Stmt S Γ) : ∀ ρ : Env R Γ, s.CallsPre c ρ → (s.subst σ).CallsPre c' (Env.append ρ δ) :=
  Stmt.Internal.callsPre_subst h hparam hpos s

/-- **The calls of the statement of a body that stores its result** satisfy their preconditions when those of
the body and those of the expressions of the parameters and of the position do. -/
theorem Body.Lemmas.callsPre_toStore (h : σ.Agree c c' δ)
    (hparam : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).CallsPre c' δ) (hpos : σ.PosCallsPre c' δ)
    {τ : Ty} (o : Var S'.outs τ) {Γ : List Ty} (b : Body S Γ τ) :
    ∀ ρ : Env R Γ, b.CallsPre c ρ → (b.toStore σ o).CallsPre c' (Env.append ρ δ) := by
  induction b with
  | @ret Γ τ e =>
    intro ρ hc
    exact ⟨Expr.Lemmas.callsPre_rename (fun w => Env.Lemmas.get_append_inr Γ w ρ δ) _ hpos.1,
      Expr.Lemmas.callsPre_subst h hparam hpos ρ e hc⟩
  | letMut e rest ih =>
    intro ρ hc
    refine ⟨Expr.Lemmas.callsPre_subst h hparam hpos ρ e hc.1, ?_⟩
    show (rest.toStore σ o).CallsPre c' ((e.subst σ).eval c' (Env.append ρ δ), Env.append ρ δ)
    rw [Expr.Lemmas.eval_subst h]
    exact ih o (e.eval c ρ, ρ) hc.2
  | seq s rest ih =>
    intro ρ hc
    refine ⟨Stmt.Lemmas.callsPre_subst h hparam hpos s ρ hc.1, ?_⟩
    show (rest.toStore σ o).CallsPre c' ((s.subst σ).eval c' (Env.append ρ δ))
    rw [Stmt.Lemmas.eval_subst h]
    exact ih o _ hc.2

end Subst

/-! ### Per-element kernels -/

/-- **The launch obligation of the kernel of a per-element kernel** is the obligation of its body at every work
item of the launch. -/
theorem ElemKernel.Lemmas.callsPre_toKernel {out : Ty} (k : ElemKernel out) {params : Env R k.sig.params}
    {bufs : Bufs R k.sig.bufs} {gdims : List Nat}
    (h : ∀ g < axesSize gdims, k.body.CallsPre { params := params, bufs := bufs, gid := g, odims := gdims } ()) :
    k.toKernel.CallsPre params bufs gdims := by
  intro g hg lid
  exact Body.Lemmas.callsPre_toStore (ElemKernel.Internal.stepMap_agree k params bufs gdims g lid.val)
    (fun _ => trivial) ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩ .here k.body () (h g hg)

end NumLean.KernelLang
