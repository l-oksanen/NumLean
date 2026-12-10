/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Map
public import NumLean.Kernel.Run.ElemKernelLemmas

/-!
# The kernel of an element-wise map: the proofs

The theorems about `Lib/Map.lean`, listed in `Lib/MapLemmas.lean`:

* `Env.Internal.get_reals`: the value of a real parameter;
* `MapExpr.Internal.toIR_eval`: **the expression of a tree evaluates to the tree**, in every model, when its
  inputs, parameters and literals evaluate to theirs;
* `MapExpr.Internal.toIR_loads`: the expression of a tree loads only where its inputs and parameters do;
* `MapExpr.Internal.evalAt_elemKernel`: the element of the work item `g` of the kernel of a tree is the tree at the
  entries `g` of the inputs, with the parameters;
* `MapExpr.Internal.elemKernel_inPlace`: a launch of the kernel of a tree may store into any of its input buffers.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] in
/-- The value of the real parameter `k` of `N`. -/
theorem Env.Internal.get_reals : ∀ (N k : Nat) (h : k < N) (f : Nat → R),
    (Env.reals (R := R) f N).get (rvar N k h) = f k
  | _ + 1, 0, _, _ => rfl
  | N + 1, k + 1, h, f => get_reals N k (Nat.lt_of_succ_lt_succ h) (fun j => f (j + 1))

end NumLean.KernelLang

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nparam : Nat} {S : Sig} {Γ : List Ty}

/-- **The expression of a tree evaluates to the tree**: when the input `i` evaluates to `V i`, the parameter `j`
to `params j`, and the literals of the tree (starting at `off`) to the literals. In every model. -/
theorem Internal.toIR_eval (c : Ctx R S) (ρ : Env R Γ) (vars : Fin nvar → Expr S Γ .real)
    (par : Nat → Expr S Γ .real) (V : Fin nvar → R) (params : Fin nparam → R)
    (hv : ∀ i, (vars i).eval c ρ = V i) (hp : ∀ i : Fin nparam, (par i.val).eval c ρ = params i) :
    ∀ (k : MapExpr R nvar nparam) (off : Nat),
      (∀ j (h : j < k.nlits), (par (nparam + off + j)).eval c ρ = k.lits[j]) →
      (k.toIR vars par off).eval c ρ = k.eval V params := by
  intro k
  induction k with
  | var i => intro off _; exact hv i
  | param i => intro off _; exact hp i
  | lit x => intro off hl; simpa [toIR, eval, lits] using hl 0 (by simp [nlits, lits])
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro off hl
    have ha := iha off fun j h => by
      rw [hl j (by simp [nlits, lits] at h ⊢; omega)]
      simp only [lits]
      exact List.getElem_append_left (by simpa [nlits] using h)
    have hb := ihb (off + a.nlits) fun j h => by
      rw [show nparam + (off + a.nlits) + j = nparam + off + (a.nlits + j) by omega,
        hl _ (by simp [nlits, lits] at h ⊢; omega)]
      simp only [lits]
      rw [List.getElem_append_right (by simp [nlits])]
      congr 1
      simp [nlits]
    simp only [toIR, Expr.eval, RBin.eval, eval, ha, hb]
  | neg a ih | abs a ih | sqrt a ih | exp a ih | log a ih | sin a ih | cos a ih | npow _ a ih =>
    intro off hl
    have ha := ih off fun j h => hl j (by simpa [nlits, lits] using h)
    simp only [toIR, Expr.eval, RUn.eval, eval, ha]

/-- **The expression of a tree loads only where its inputs and parameters do.** -/
theorem Internal.toIR_loads (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (vars : Fin nvar → Expr S Γ .real) (par : Nat → Expr S Γ .real) (hv : ∀ i, (vars i).Loads P c ρ)
    (hp : ∀ j, (par j).Loads P c ρ) : ∀ (k : MapExpr R nvar nparam) (off : Nat), (k.toIR vars par off).Loads P c ρ := by
  intro k
  induction k with
  | var i => intro _; exact hv i
  | param i => intro _; exact hp _
  | lit _ => intro _; exact hp _
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | min a b iha ihb | max a b iha ihb =>
    intro off
    exact ⟨iha off, ihb _⟩
  | neg a ih | abs a ih | sqrt a ih | exp a ih | log a ih | sin a ih | cos a ih | npow _ a ih =>
    intro off
    exact ih off

/-- **The element of the work item `g` of the kernel of a tree** is the tree at the entries `g` of the input
buffers, with the parameters, in every model. -/
theorem Internal.evalAt_elemKernel (k : MapExpr R nvar nparam) (params : Fin nparam → R)
    (bufs : Bufs R k.kernelSig.bufs) (g : Nat) (gdims : List Nat) :
    k.elemKernel.evalAt (k.kernelParams params) bufs g gdims
      = k.eval (fun i => (bufs.get (rvar nvar i.val i.isLt)).read (g : Int)) params := by
  unfold ElemKernel.evalAt elemKernel
  simp only [Body.eval]
  refine Internal.toIR_eval _ _ _ _ _ _ (fun i => rfl) (fun i => ?_) k 0 (fun j h => ?_)
  · have hi : i.val < nparam + k.nlits := by omega
    simp only [parOf, hi, ↓reduceDIte, Expr.eval, kernelParams, Env.Internal.get_reals, i.isLt]
  · have hj : nparam + 0 + j < nparam + k.nlits := by unfold nlits at h ⊢; omega
    have hn : ¬ (nparam + 0 + j < nparam) := by omega
    simp only [parOf, hj, ↓reduceDIte, Expr.eval, kernelParams, Env.Internal.get_reals, hn]
    rw [Nat.add_zero, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
      Option.getD_some]

/-- **A launch of the kernel of a tree may store into any of its input buffers**: every load of a work item is at
its own position. -/
theorem Internal.elemKernel_inPlace (k : MapExpr R nvar nparam) (params : Env R k.kernelSig.params)
    (bufs : Bufs R k.kernelSig.bufs) (gdims : List Nat) (j m : Nat) :
    k.elemKernel.toKernel.InPlace params bufs gdims j m := by
  refine ElemKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ fun c => ?_
  refine Internal.toIR_loads (Γ := []) _ c () _ _ (fun i => ?_) (fun j => ?_) k 0
  · exact ⟨trivial, fun _ => rfl⟩
  unfold parOf
  split <;> trivial

end NumLean.MapExpr
