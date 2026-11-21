module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Internal.AxesLoads
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# Updates in place through layouts of any rank: what a work item stores

For `axpyN r` with the integer parameters `f` (`Env.ints`): the positions of the work item `i` in the two layouts
are `Update.posN`, the offset plus `Axes.dot` of its indices along the axes with the strides.

* `posN_getD`: the position from a list of integer parameters (`Layout.intsZ`);
* `axpyN_countAt`, `axpyN_destAt`, `axpyN_valAt`: one slot, at the position in the layout of `y`, with the fused
  `a * x[xpos] + y[ypos]`;
* `axpyN_independent`: the launch is independent when different work items have different positions in the
  layout of `y`;
* `axpyN_inPlace`: the launch may store into `y` (`StoreKernel.InPlace`), with no hypothesis on the layouts: a
  work item loads `y` only at its own destination (`StoreKernel.Lemmas.inPlace_of_own`).

That the index expressions of the kernels over `r` axes (`IR/Axes.lean`) perform no load
(`Expr.Lemmas.loads_layoutPos`, `Expr.Lemmas.loads_posAt`, …) is in `IR/Internal/AxesLoads.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### `axpyN` -/

/-- **The position from a list of integer parameters**: when the parameters are a list in which the offset `off`
and the strides `strs` of a layout start at the position `B`, the position of the work item is the offset plus
`Axes.dot` of its indices with the strides. -/
theorem Update.Lemmas.posN_getD (pre post : List Int) (off : Int) (strs : List Int) (n : Grid)
    (hr : strs.length = n.dims.length) (i : Nat) :
    Update.posN (fun j => (pre ++ off :: strs ++ post).getD j 0) n.dims.length pre.length n i
      = off + Axes.dot (Axes.digits n.dims i) strs := by
  unfold Update.posN Axes.digits
  congr 1
  · simp
  · congr 1
    refine List.ext_getElem (by simp [hr]) fun j h1 h2 => ?_
    have hj : j < strs.length := h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega)]
    have e : pre.length + 1 + j - pre.length = j + 1 := by omega
    rw [e, List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    rfl

/-- A work item of `axpyN` has one slot. -/
theorem Update.Lemmas.axpyN_countAt (r : Nat) (a : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i : Nat) :
    (axpyN r).countAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `axpyN`: its position in the layout of `y`. -/
theorem Update.Lemmas.axpyN_destAt (r : Nat) (a : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (axpyN r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n i s = Update.posN f r (r + 1) n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `axpyN` stores**: `a * x[xpos] + y[ypos]`, fused. -/
theorem Update.Lemmas.axpyN_valAt (r : Nat) (a : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (axpyN r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n i s
      = ROps.fma a (x.read (Update.posN f r 0 n i)) (y.read (Update.posN f r (r + 1) n i)) := by
  have hd := axpyN_destAt r a f y x n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [axpyN, axpyN.build, Body.eval]
  refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
  have hx := Expr.Lemmas.eval_layoutPos (Γ := [])
    (sctx (S := { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real, .real] })
      (a, Env.ints f (2 * r + 2)) (y, (x, ())) n i s (Update.posN f r (r + 1) n i)) () r (2 * r + 2) 0 (by omega)
    Update.lift1 f (fun k hk => Env.Lemmas.get_ints _ k hk f)
  exact congrArg (fun p => ROps.fma a (x.read p) (y.read (Update.posN f r (r + 1) n i))) hx

/-- **`axpyN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.axpyN_independent (r : Nat) (a : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (axpyN r).Independent (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [axpyN_countAt] at hs hs'
  rw [axpyN_destAt, axpyN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`axpyN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.axpyN_inPlace (r : Nat) (a : R) (f : Nat → Int) (y x : BufView R .real) (n : Grid)
    (m : Nat) : (axpyN r).InPlace (R := R) (a, Env.ints f (2 * r + 2)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
    exact ⟨trivial, ⟨Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _, fun h => absurd h (by simp [Var.idx])⟩,
      ⟨trivial, fun _ => rfl⟩, trivial⟩

end NumLean.KernelLang
