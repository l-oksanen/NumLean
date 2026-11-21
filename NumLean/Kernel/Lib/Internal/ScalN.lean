module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.UpdateN
public import NumLean.Kernel.Lib.ScalN
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The scaling of the entries of a layout, with one buffer: what a work item stores

For `scalN r` with the integer parameters `f`: one slot per work item, at its position in the layout
(`Update.posN f r 0`), with `c * y[ypos]` (`scalN_countAt`, `scalN_destAt`, `scalN_valAt`); the launch is
independent when different work items have different positions (`scalN_independent`), and may store into the `y`
it reads, with no hypothesis on the layout (`scalN_inPlace`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `scalN` has one slot. -/
theorem Update.Lemmas.scalN_countAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i : Nat) :
    (scalN r).countAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i = 1 := rfl

/-- The destination of a work item of `scalN`: its position in the layout of `y`. -/
theorem Update.Lemmas.scalN_destAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i s : Nat) :
    (scalN r).destAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i s = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scalN` stores**: `c` times the entry at its destination. -/
theorem Update.Lemmas.scalN_valAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i s : Nat) :
    (scalN r).valAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i s = c * y.read (Update.posN f r 0 n i) := by
  have hd := scalN_destAt r c f y n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  rfl

/-- **`scalN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.scalN_independent (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (scalN r).Independent (R := R) (c, Env.ints f (r + 1)) (y, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scalN_countAt] at hs hs'
  rw [scalN_destAt, scalN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`scalN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scalN_inPlace (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (m : Nat) :
    (scalN r).InPlace (R := R) (c, Env.ints f (r + 1)) (y, ()) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · exact ⟨trivial, trivial, fun _ => rfl⟩

end NumLean.KernelLang
