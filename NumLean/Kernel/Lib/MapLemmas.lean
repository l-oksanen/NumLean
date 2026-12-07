/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Map

/-!
# The kernel of an element-wise map: what it computes

The theorems about `MapExpr.toIR` and `MapExpr.elemKernel` (`Lib/Map.lean`), in the namespace `MapExpr.Lemmas`,
proved in `Lib/Internal/Map.lean`:

* `toIR_eval`: **the expression of a tree in the IR evaluates to the tree** (`MapExpr.eval`), in every model,
  when its inputs, parameters and literals evaluate to theirs;
* `toIR_loads`: it loads only where its inputs and parameters do;
* `evalAt_elemKernel`: **the element of the work item `g` of `k.elemKernel`** with the parameters
  `k.kernelParams params` is `k.eval` of the entries `g` of the input buffers;
* `elemKernel_inPlace`: a launch of `k.elemKernel` may store into any of its input buffers (`Kernel.InPlace`).
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nparam : Nat} {S : Sig} {Γ : List Ty}

/-- **The expression of a tree in the IR evaluates to the tree**, in every model. -/
theorem Lemmas.toIR_eval (c : Ctx R S) (ρ : Env R Γ) (vars : Fin nvar → Expr S Γ .real)
    (par : Nat → Expr S Γ .real) (V : Fin nvar → R) (params : Fin nparam → R)
    (hv : ∀ i, (vars i).eval c ρ = V i) (hp : ∀ i : Fin nparam, (par i.val).eval c ρ = params i)
    (k : MapExpr R nvar nparam) (off : Nat)
    (hl : ∀ j (h : j < k.nlits), (par (nparam + off + j)).eval c ρ = k.lits[j]) :
    (k.toIR vars par off).eval c ρ = k.eval V params :=
  Internal.toIR_eval c ρ vars par V params hv hp k off hl

/-- The expression of a tree loads only where its inputs and parameters do. -/
theorem Lemmas.toIR_loads (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) (ρ : Env R Γ)
    (vars : Fin nvar → Expr S Γ .real) (par : Nat → Expr S Γ .real) (hv : ∀ i, (vars i).Loads P c ρ)
    (hp : ∀ j, (par j).Loads P c ρ) (k : MapExpr R nvar nparam) (off : Nat) : (k.toIR vars par off).Loads P c ρ :=
  Internal.toIR_loads P c ρ vars par hv hp k off

/-- **The element of the work item `g` of the kernel of a tree** is the tree at the entries `g` of the input
buffers, with the parameters, in every model. -/
theorem Lemmas.evalAt_elemKernel (k : MapExpr R nvar nparam) (params : Fin nparam → R)
    (bufs : Bufs R k.kernelSig.bufs) (g : Nat) (gdims : List Nat) :
    k.elemKernel.evalAt (k.kernelParams params) bufs g gdims
      = k.eval (fun i => (bufs.get (rvar nvar i.val i.isLt)).read (g : Int)) params :=
  Internal.evalAt_elemKernel k params bufs g gdims

/-- A launch of the kernel of a tree may store into any of its input buffers. -/
theorem Lemmas.elemKernel_inPlace (k : MapExpr R nvar nparam) (params : Env R k.kernelSig.params)
    (bufs : Bufs R k.kernelSig.bufs) (gdims : List Nat) (j m : Nat) :
    k.elemKernel.toKernel.InPlace params bufs gdims j m :=
  Internal.elemKernel_inPlace k params bufs gdims j m

end NumLean.MapExpr
