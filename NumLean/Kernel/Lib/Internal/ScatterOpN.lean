module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.UpdateN
public import NumLean.Kernel.Lib.ScatterOpN
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# Updates of a destination layout from a row-major operand: what a work item stores

For `scatterOpN op r` with the integer parameters `f`: one slot per work item, at its position in the layout
(`Update.posN f r 0`), with `op.eval c y[ypos] x[e]` (`scatterOpN_countAt`, `scatterOpN_destAt`,
`scatterOpN_valAt`); the launch is independent when different work items have different positions
(`scatterOpN_independent`), and may store into the `y` it reads, with no hypothesis on the layout
(`scatterOpN_inPlace`: a work item loads `y` only at its own destination, `StoreKernel.Lemmas.inPlace_of_own`).

The same for `scatterOp2N op r`, which reads the operand at its position in its own layout: `scatterOp2N_countAt`,
`scatterOp2N_destAt`, `scatterOp2N_valAt`, `scatterOp2N_independent`, `scatterOp2N_inPlace`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `scatterOpN` has one slot. -/
theorem Update.Lemmas.scatterOpN_countAt (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (i : Nat) : (scatterOpN op r).countAt (R := R) (c, Env.ints f (r + 1)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `scatterOpN`: its position in the layout of `y`. -/
theorem Update.Lemmas.scatterOpN_destAt (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (i s : Nat) :
    (scatterOpN op r).destAt (R := R) (c, Env.ints f (r + 1)) (y, (x, ())) n i s = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scatterOpN` stores**: the update of the entry at its destination. -/
theorem Update.Lemmas.scatterOpN_valAt (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (i s : Nat) :
    (scatterOpN op r).valAt (R := R) (c, Env.ints f (r + 1)) (y, (x, ())) n i s
      = op.eval c (y.read (Update.posN f r 0 n i)) (x.read (i : Int)) := by
  have hd := scatterOpN_destAt op r c f y x n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  cases op
  · simp only [scatterOpN, Update.Op.expr, Body.eval]
    exact Prim.Lemmas.eval_call Lib.fma _ _ _
  · rfl
  · rfl

/-- **`scatterOpN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.scatterOpN_independent (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (scatterOpN op r).Independent (R := R) (c, Env.ints f (r + 1)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scatterOpN_countAt] at hs hs'
  rw [scatterOpN_destAt, scatterOpN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`scatterOpN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scatterOpN_inPlace (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (m : Nat) : (scatterOpN op r).InPlace (R := R) (c, Env.ints f (r + 1)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · cases op
    · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
      exact ⟨trivial, ⟨trivial, fun h => absurd h (by simp [Var.idx])⟩, ⟨trivial, fun _ => rfl⟩, trivial⟩
    · exact ⟨⟨trivial, fun _ => rfl⟩, trivial, fun h => absurd h (by simp [Var.idx])⟩
    · exact ⟨trivial, trivial, fun _ => rfl⟩

/-! ### The operand through its own layout -/

/-- A work item of `scatterOp2N` has one slot. -/
theorem Update.Lemmas.scatterOp2N_countAt (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (i : Nat) : (scatterOp2N op r).countAt (R := R) (c, Env.ints f (2 * r + 2)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `scatterOp2N`: its position in the layout of `y`. -/
theorem Update.Lemmas.scatterOp2N_destAt (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (i s : Nat) :
    (scatterOp2N op r).destAt (R := R) (c, Env.ints f (2 * r + 2)) (y, (x, ())) n i s = Update.posN f r (r + 1) n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scatterOp2N` stores**: the update of the entry at its destination from the entry of the
operand at its position in the layout of the operand. -/
theorem Update.Lemmas.scatterOp2N_valAt (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (i s : Nat) :
    (scatterOp2N op r).valAt (R := R) (c, Env.ints f (2 * r + 2)) (y, (x, ())) n i s
      = op.eval c (y.read (Update.posN f r (r + 1) n i)) (x.read (Update.posN f r 0 n i)) := by
  have hd := scatterOp2N_destAt op r c f y x n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  have hx := Expr.Lemmas.eval_layoutPos (Γ := [])
    (sctx (S := Update.opSig2 r) (c, Env.ints f (2 * r + 2)) (y, (x, ())) n i s (Update.posN f r (r + 1) n i)) () r
    (2 * r + 2) 0 (by omega) Update.lift1 f (fun k hk => Env.Lemmas.get_ints _ k hk f)
  cases op
  · simp only [scatterOp2N, Update.Op.expr2, Body.eval]
    refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    exact congrArg (fun p => ROps.fma c (x.read p) (y.read (Update.posN f r (r + 1) n i))) hx
  · exact congrArg (fun p => y.read (Update.posN f r (r + 1) n i) * x.read p) hx
  · rfl

/-- **`scatterOp2N` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.scatterOp2N_independent (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (scatterOp2N op r).Independent (R := R) (c, Env.ints f (2 * r + 2)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scatterOp2N_countAt] at hs hs'
  rw [scatterOp2N_destAt, scatterOp2N_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`scatterOp2N` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scatterOp2N_inPlace (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (m : Nat) :
    (scatterOp2N op r).InPlace (R := R) (c, Env.ints f (2 * r + 2)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · cases op
    · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
      exact ⟨trivial, ⟨Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _, fun h => absurd h (by simp [Var.idx])⟩,
        ⟨trivial, fun _ => rfl⟩, trivial⟩
    · exact ⟨⟨trivial, fun _ => rfl⟩, Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _,
        fun h => absurd h (by simp [Var.idx])⟩
    · exact ⟨trivial, trivial, fun _ => rfl⟩

end NumLean.KernelLang
