module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Internal.AxesLoads
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.AxpySelfN
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The update of a buffer from itself through two layouts: what a work item stores

For `axpySelfN r` with the integer parameters `f` (`Env.ints`): the positions of the work item `i` in the layout
of the source and in the layout of the destination are `Update.posN f r 0 n i` and `Update.posN f r (r + 1) n i`
(the offset plus `Axes.dot` of its indices along the axes with the strides, `Update.Lemmas.posN_getD`).

* `axpySelfN_countAt`, `axpySelfN_destAt`, `axpySelfN_valAt`: one slot, at the position in the layout of the
  destination, with the fused `a * d[spos] + d[dpos]`;
* `axpySelfN_independent`: the launch is independent when different work items have different positions in the
  layout of the destination;
* `axpySelfN_inPlace`: the launch may store into the buffer it reads (`StoreKernel.InPlace`) when no source
  position of a work item is a destination position of a work item: a work item loads the buffer at its own
  destination, and at its source, which nobody stores to.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `axpySelfN` has one slot. -/
theorem Update.Lemmas.axpySelfN_countAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i : Nat) : (axpySelfN r).countAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i = 1 := rfl

/-- The destination of a work item of `axpySelfN`: its position in the layout of the destination. -/
theorem Update.Lemmas.axpySelfN_destAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) :
    (axpySelfN r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i s = Update.posN f r (r + 1) n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- The source position that a work item of `axpySelfN` computes: its position in the layout of the source. -/
theorem Update.Lemmas.axpySelfN_srcPos (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) (p : Int) :
    (Expr.layoutPos (Γ := []) r (2 * r + 2) 0 (by omega) Update.lift1).eval
        (sctx (S := { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real] })
          (a, Env.ints f (2 * r + 2)) (d, ()) n i s p) ()
      = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos (Γ := [])
    (sctx (S := { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real] })
      (a, Env.ints f (2 * r + 2)) (d, ()) n i s p) () r (2 * r + 2) 0 (by omega) Update.lift1 f
    (fun k hk => Env.Lemmas.get_ints _ k hk f)

/-- **What a work item of `axpySelfN` stores**: `a * d[spos] + d[dpos]`, fused. -/
theorem Update.Lemmas.axpySelfN_valAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) :
    (axpySelfN r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i s
      = ROps.fma a (d.read (Update.posN f r 0 n i)) (d.read (Update.posN f r (r + 1) n i)) := by
  have hd := axpySelfN_destAt r a f d n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [axpySelfN, axpySelfN.build, Body.eval]
  refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
  exact congrArg (fun p => ROps.fma a (d.read p) (d.read (Update.posN f r (r + 1) n i)))
    (axpySelfN_srcPos r a f d n i s _)

/-- **`axpySelfN` is independent** when different work items have different positions in the layout of the
destination. -/
theorem Update.Lemmas.axpySelfN_independent (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (axpySelfN r).Independent (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [axpySelfN_countAt] at hs hs'
  rw [axpySelfN_destAt, axpySelfN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`axpySelfN` may store into the buffer it reads** when no source position of a work item is a destination
position of a work item: a work item loads its own destination, and its source, which nobody stores to. -/
theorem Update.Lemmas.axpySelfN_inPlace (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (m : Nat) (hdisj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i ≠ Update.posN f r (r + 1) n i') :
    (axpySelfN r).InPlace (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n m 0 := by
  intro i hi
  refine ⟨trivial, fun s _ => ⟨Expr.Lemmas.loads_layoutPos _ _ _ r _ _ _ _, ?_⟩⟩
  refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
  refine ⟨trivial, ⟨Expr.Lemmas.loads_layoutPos _ _ _ r _ _ _ _, ?_⟩, ⟨trivial, fun _ _ _ => rfl⟩, trivial⟩
  intro _ _ hmem
  exfalso
  obtain ⟨i', s', hi', _, he⟩ := (StoreKernel.Lemmas.mem_dests _ _ _ _ _).mp hmem
  rw [axpySelfN_destAt] at he
  exact hdisj i i' hi hi' ((axpySelfN_srcPos r a f d n i s _).symm.trans he.symm)

end NumLean.KernelLang
