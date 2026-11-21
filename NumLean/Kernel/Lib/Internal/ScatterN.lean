module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.UpdateN
public import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# Scattering through a layout of any rank: what a work item stores

For `scatterN r` and `scatterAddN r` with the integer parameters `f`: one slot per work item, at its position in
the layout (`Update.posN f r 0`), with the value `x[e]`, or `beta * y[ypos] + x[e]` fused (`scatterN_countAt`,
`scatterN_destAt`, `scatterN_valAt`, and the same for `scatterAddN`); the launches are independent when different
work items have different positions (`scatterN_independent`, `scatterAddN_independent`), and `scatterAddN` may
store into the `y` it reads, with no hypothesis on the layout (`scatterAddN_inPlace`: a work item loads `y` only
at its own destination, `StoreKernel.Lemmas.inPlace_of_own`).

`Layout.Lemmas.posN_ints0`, `Layout.Lemmas.posN_ints0_inj`: with the integers of a layout (`Layout.ints0`,
`Run/Layout.lean`) the position is the entry the layout sends the index to, so an injective layout gives the
hypothesis of the independence theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `scatterN` has one slot. -/
theorem Update.Lemmas.scatterN_countAt (r : Nat) (f : Nat → Int) (x : BufView R .real) (n : Grid) (i : Nat) :
    (scatterN r).countAt (R := R) (Env.ints f (r + 1)) (x, ()) n i = 1 := rfl

/-- The destination of a work item of `scatterN`: its position in the layout. -/
theorem Update.Lemmas.scatterN_destAt (r : Nat) (f : Nat → Int) (x : BufView R .real) (n : Grid) (i s : Nat) :
    (scatterN r).destAt (R := R) (Env.ints f (r + 1)) (x, ()) n i s = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scatterN` stores**: `x[e]`. -/
theorem Update.Lemmas.scatterN_valAt (r : Nat) (f : Nat → Int) (x : BufView R .real) (n : Grid) (i s : Nat) :
    (scatterN r).valAt (R := R) (Env.ints f (r + 1)) (x, ()) n i s = x.read (i : Int) := rfl

/-- **`scatterN` is independent** when different work items have different positions in the layout. -/
theorem Update.Lemmas.scatterN_independent (r : Nat) (f : Nat → Int) (x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (scatterN r).Independent (R := R) (Env.ints f (r + 1)) (x, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scatterN_countAt] at hs hs'
  rw [scatterN_destAt, scatterN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- A work item of `scatterAddN` has one slot. -/
theorem Update.Lemmas.scatterAddN_countAt (r : Nat) (beta : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid)
    (i : Nat) : (scatterAddN r).countAt (R := R) (beta, Env.ints f (r + 1)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `scatterAddN`: its position in the layout of `y`. -/
theorem Update.Lemmas.scatterAddN_destAt (r : Nat) (beta : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid)
    (i s : Nat) :
    (scatterAddN r).destAt (R := R) (beta, Env.ints f (r + 1)) (y, (x, ())) n i s = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scatterAddN` stores**: `beta * y[ypos] + x[e]`, fused. -/
theorem Update.Lemmas.scatterAddN_valAt (r : Nat) (beta : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid)
    (i s : Nat) :
    (scatterAddN r).valAt (R := R) (beta, Env.ints f (r + 1)) (y, (x, ())) n i s
      = ROps.fma beta (y.read (Update.posN f r 0 n i)) (x.read (i : Int)) := by
  have hd := scatterAddN_destAt r beta f y x n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [scatterAddN, Body.eval]
  exact Prim.Lemmas.eval_call Lib.fma _ _ _

/-- **`scatterAddN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.scatterAddN_independent (r : Nat) (beta : R) (f : Nat → Int) (y x : BufView R .real)
    (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (scatterAddN r).Independent (R := R) (beta, Env.ints f (r + 1)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scatterAddN_countAt] at hs hs'
  rw [scatterAddN_destAt, scatterAddN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`scatterAddN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scatterAddN_inPlace (r : Nat) (beta : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid)
    (m : Nat) : (scatterAddN r).InPlace (R := R) (beta, Env.ints f (r + 1)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
    exact ⟨trivial, ⟨trivial, fun _ => rfl⟩, ⟨trivial, fun h => absurd h (by simp [Var.idx])⟩, trivial⟩

omit [ROps R] [SmallTensorOps R Rt] in
/-- **The position a store kernel computes with the integers of a layout** (`Layout.ints0`, `Layout.grid1`) for
the work item `i`: the entry the layout sends the index `fromFin i` to. -/
theorem Layout.Lemmas.posN_ints0 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) (i : Nat)
    (hi : i < shape.numel) :
    Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i
      = (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD [] [] (Layout.offZ l) (Axes.strides (Layout.axes1 l) 0) (Layout.grid1 l)
    (by simp [Axes.strides, Layout.grid1, Layout.dims1]) i
  rw [List.append_nil] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ l] 0 (by simp) (Axes.Lemmas.length_strsZ l) i
    (by rw [← Axes.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ l + ·) hd)

omit [ROps R] [SmallTensorOps R Rt] in
/-- An injective layout sends different work items to different positions. -/
theorem Layout.Lemmas.posN_ints0_inj {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m))
    (hl : l.Injective) :
    ∀ i i' : Nat, i < (Layout.grid1 l).n → i' < (Layout.grid1 l).n →
      Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i
        = Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i' → i = i' := by
  intro i i' hi hi' he
  rw [posN_ints0 l i hi, posN_ints0 l i' hi'] at he
  have key : l.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩)
      = l.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩) := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have := congrArg (fun t : FinHTuple shape => (IndexType.toFin t).val) (hl key)
  simpa using this

end NumLean.KernelLang
