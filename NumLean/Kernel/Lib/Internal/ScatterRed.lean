/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.Update.Layout
public import NumLean.Kernel.Lib.ScatterRed
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The ordered scatter-add of one destination per work item: what a work item stores

For `scatterRedN p` with the integer parameters `f` (`Env.ints`): one slot per work item, at its position in the
layout of the destination (`Update.posN f p 0`), with the value
`forLoop 0 T (fun t acc => acc + src[spos + t * sred]) dst[dpos]` (`scatterRedN_countAt`, `scatterRedN_destAt`,
`scatterRedN_valAt`); the launch is independent when different work items have different destinations
(`scatterRedN_independent`), and it may store into the destination it reads, with no hypothesis
(`scatterRedN_inPlace`: a work item loads the destination only at its own position).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `scatterRedN` has one slot. -/
theorem Update.Internal.scatterRedN_countAt (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i : Nat) :
    (scatterRedN p).countAt (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `scatterRedN`: its position in the layout of the destination. -/
theorem Update.Internal.scatterRedN_destAt (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (scatterRedN p).destAt (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n i s = Update.posN f p 0 n i :=
  Expr.Lemmas.eval_layoutPos _ _ p _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scatterRedN` stores**: the entry of the destination at its position, then
`+ src[spos + t * sred]` for `t = 0, 1, …, T - 1`, in this order, in every model (`T` is the parameter `2 p + 2`,
`sred` the parameter `2 p + 3`). -/
theorem Update.Internal.scatterRedN_valAt (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (scatterRedN p).valAt (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n i s
      = forLoop 0 (f (2 * p + 2)).toNat (fun t acc => acc + x.read (Update.posN f p (p + 1) n i + t * f (2 * p + 3)))
          (y.read (Update.posN f p 0 n i)) := by
  have hd := scatterRedN_destAt p f y x n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [scatterRedN, Body.eval, Stmt.eval, Expr.eval, scatterRedN.step, Env.get,
    Env.set, IBin.eval, RBin.eval, Bufs.get, vctx, Env.pre, Update.lift0, Env.Lemmas.get_ints, Int.sub_zero]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep (β := Int × Unit) 0 (f (2 * p + 2)).toNat
    (fun b t acc => acc + x.read (b.1 + t * f (2 * p + 3)))
  refine (congrArg Prod.fst (key _)).trans ?_
  have hx := Expr.Lemmas.eval_layoutPos (Γ := [])
    (sctx (S := scatterRedN.sig p) (Env.ints f (2 * p + 4)) (y, (x, ())) n i s (Update.posN f p 0 n i)) () p
    (2 * p + 4) (p + 1) (by omega) Update.lift0 f (fun k hk => Env.Lemmas.get_ints _ k hk f)
  exact congrArg (fun b => forLoop 0 (f (2 * p + 2)).toNat (fun t acc => acc + x.read (b + t * f (2 * p + 3)))
    (y.read (Update.posN f p 0 n i))) hx

/-- **`scatterRedN` is independent** when different work items have different positions in the layout of the
destination. -/
theorem Update.Internal.scatterRedN_independent (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f p 0 n i = Update.posN f p 0 n i' → i = i') :
    (scatterRedN p).Independent (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scatterRedN_countAt] at hs hs'
  rw [scatterRedN_destAt, scatterRedN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`scatterRedN` may store into the destination it reads**: a work item loads the destination only at its own
position. -/
theorem Update.Internal.scatterRedN_inPlace (p : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (m : Nat) :
    (scatterRedN p).InPlace (R := R) (Env.ints f (2 * p + 4)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun _ => trivial) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ p _ _ _ _
  · simp only [scatterRedN, scatterRedN.step, Body.Loads, Stmt.Loads, Expr.Loads,
      Var.idx, true_and]
    exact ⟨Expr.Lemmas.loads_layoutPos _ c _ p _ _ _ _, fun _ => rfl, fun _ _ h => absurd h (by omega), trivial⟩

end NumLean.KernelLang
