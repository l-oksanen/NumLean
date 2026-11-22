module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Internal.AxesLoads
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Copy
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# Copies through layouts of any rank: what a work item stores

For `copyN r` with the integer parameters `f` (`Env.ints`): one slot per work item, at its position in the layout of
`y` (`Update.posN f r (r + 1)`), with the value `x[xpos]` (`copyN_countAt`, `copyN_destAt`, `copyN_valAt`); the
launch is independent when different work items have different positions in the layout of `y`
(`copyN_independent`), and it may store into `y`, with no hypothesis (`copyN_inPlace`: it does not read `y`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `copyN` has one slot. -/
theorem Update.Lemmas.copyN_countAt (r : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i : Nat) :
    (copyN r).countAt (R := R) (Env.ints f (2 * r + 2)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `copyN`: its position in the layout of `y`. -/
theorem Update.Lemmas.copyN_destAt (r : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (copyN r).destAt (R := R) (Env.ints f (2 * r + 2)) (y, (x, ())) n i s = Update.posN f r (r + 1) n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `copyN` stores**: `x[xpos]`, in every model. -/
theorem Update.Lemmas.copyN_valAt (r : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (copyN r).valAt (R := R) (Env.ints f (2 * r + 2)) (y, (x, ())) n i s = x.read (Update.posN f r 0 n i) := by
  unfold StoreKernel.valAt
  simp only [copyN, copyN.build, Body.eval, Expr.eval]
  have hx := Expr.Lemmas.eval_layoutPos (Γ := [])
    (sctx (S := { params := List.replicate (2 * r + 2) Ty.int, bufs := [.real, .real] })
      (Env.ints f (2 * r + 2)) (y, (x, ())) n i s
      ((copyN r).dest.eval (sctx (Env.ints (R := R) f (2 * r + 2)) (y, (x, ())) n i s 0) ())) () r (2 * r + 2) 0
    (by omega) Update.lift0 f (fun k hk => Env.Lemmas.get_ints _ k hk f)
  exact congrArg x.read hx

/-- **`copyN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.copyN_independent (r : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (copyN r).Independent (R := R) (Env.ints f (2 * r + 2)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [copyN_countAt] at hs hs'
  rw [copyN_destAt, copyN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`copyN` may store into `y`**: it does not read it. -/
theorem Update.Lemmas.copyN_inPlace (r : Nat) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (m : Nat) :
    (copyN r).InPlace (R := R) (Env.ints f (2 * r + 2)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · exact ⟨Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _, fun h => absurd h (by simp [Var.idx])⟩

end NumLean.KernelLang
