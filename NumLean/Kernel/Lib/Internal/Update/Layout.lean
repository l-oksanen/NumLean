/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Update.Layout
public import NumLean.Kernel.Run.LayoutLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# Updates in place through layouts of any rank: what a work item stores

For the kernels of `Lib/Update/Layout.lean` with the integer parameters `f` (`Env.ints`): the position of the work
item `i` in a layout is `Update.posN f r B n i`, the offset plus `Axes.dot` of its indices along the axes with the
strides (`posN_getD`). Every kernel has one slot per work item, at its position in the layout of the destination;
its launch is independent when different work items have different positions there, and may store into the
destination it reads (`StoreKernel.InPlace`): a work item loads the destination only at its own position
(`StoreKernel.Lemmas.inPlace_of_own`).

* `updN_countAt`, `updN_destAt`, `updN_valAt`, `updN_independent`, `updN_inPlace`: `op.eval c y[ypos] x[xpos]`,
  for every update `op` and both operands (`xpos` is `updN.xAt`: the work item itself for a row-major operand);
* `scalN_…`: `c * y[ypos]`;
* `axpySelfN_…` (and `axpySelfN_srcPos`): `a * d[spos] + d[dpos]`, fused; in place when no source position of a
  work item is a destination position of a work item;
* `gerN_…`: `(alpha * u[e / J]) * v[e % J] + A[apos]`, fused;
* `Layout.Internal.posN_ints0`, `posN_ints0_inj`: with the integers of one layout (`Layout.ints0`) the position is
  the entry the layout sends the index to, so an injective layout gives the hypothesis of the independence.

That the index expressions of the kernels over `r` axes (`IR/Axes.lean`) perform no load
(`Expr.Lemmas.loads_layoutPos`, …) is in `IR/LoadsLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### Positions -/

/-- **The position from a list of integer parameters**: when the parameters are a list in which the offset `off`
and the strides `strs` of a layout start at the position `B`, the position of the work item is the offset plus
`Axes.dot` of its indices with the strides. -/
theorem Update.Internal.posN_getD (pre post : List Int) (off : Int) (strs : List Int) (n : Grid)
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

omit [ROps R] [SmallTensorOps R Rt] in
/-- **The position a store kernel computes with the integers of a layout** (`Layout.ints0`, `Layout.grid1`) for
the work item `i`: the entry the layout sends the index `fromFin i` to. -/
theorem Layout.Internal.posN_ints0 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) (i : Nat)
    (hi : i < shape.numel) :
    Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i
      = (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Internal.posN_getD [] [] (Layout.offZ l) (Axes.strides (Layout.axes1 l) 0) (Layout.grid1 l)
    (by simp [Axes.strides, Layout.grid1, Layout.dims1]) i
  rw [List.append_nil] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ l] 0 (by simp) (Axes.Lemmas.length_strsZ l) i
    (by rw [← HTuple.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ l + ·) hd)

omit [ROps R] [SmallTensorOps R Rt] in
/-- An injective layout sends different work items to different positions. -/
theorem Layout.Internal.posN_ints0_inj {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m))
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

/-! ### `updN` -/

/-- The position of the entry of the operand that a work item of `updN op r rowMajor` reads: the work item itself
for a row-major operand, its position in the layout of the operand otherwise. -/
def updN.xAt (f : Nat → Int) (rowMajor : Bool) (r : Nat) (n : Grid) (i : Nat) : Int :=
  match rowMajor with
  | true => (i : Int)
  | false => Update.posN f r 0 n i

/-- A work item of `updN` has one slot. -/
theorem Update.Internal.updN_countAt {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (i : Nat) :
    (updN op r rm).countAt (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i = 1 := rfl

/-- The destination of a work item of `updN`: its position in the layout of `y`. -/
theorem Update.Internal.updN_destAt {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (updN op r rm).destAt (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i s
      = Update.posN f r (updN.yB rm r) n i := by
  cases rm
  · exact Expr.Lemmas.eval_layoutPos _ _ r (2 * r + 2) (r + 1) (by omega) _ f
      fun k hk => Env.Lemmas.get_ints _ k hk f
  · exact Expr.Lemmas.eval_layoutPos _ _ r (r + 1) 0 (by omega) _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `updN` stores**: the update of the entry at its destination from the entry of the operand
it reads (`updN.xAt`), in every model. -/
theorem Update.Internal.updN_valAt {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (updN op r rm).valAt (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i s
      = op.eval c (y.read (Update.posN f r (updN.yB rm r) n i)) (x.read (updN.xAt f rm r n i)) := by
  have hd := updN_destAt (rm := rm) op r c f y x n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  have hx : (updN.xPos rm r).eval
      (sctx (S := updN.sig r rm) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i s
        (Update.posN f r (updN.yB rm r) n i)) () = updN.xAt f rm r n i := by
    cases rm
    · exact Expr.Lemmas.eval_layoutPos (Γ := [])
        (sctx (S := updN.sig r false) (c, Env.ints f (updN.nInts false r)) (y, (x, ())) n i s
          (Update.posN f r (updN.yB false r) n i)) () r (2 * r + 2) 0 (by omega) Update.lift1 f
        (fun k hk => Env.Lemmas.get_ints _ k hk f)
    · rfl
  cases op
  · simp only [updN, Update.Op.expr, Body.eval]
    refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    exact congrArg (fun p => ROps.fma c (x.read p) (y.read (Update.posN f r (updN.yB rm r) n i))) hx
  · exact congrArg (fun p => y.read (Update.posN f r (updN.yB rm r) n i) * x.read p) hx
  · exact congrArg x.read hx
  · simp only [updN, Update.Op.expr, Body.eval]
    refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    exact congrArg (fun p => ROps.fma c (y.read (Update.posN f r (updN.yB rm r) n i)) (x.read p)) hx

/-- **`updN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Internal.updN_independent {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (updN.yB rm r) n i = Update.posN f r (updN.yB rm r) n i' → i = i') :
    (updN op r rm).Independent (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [updN_countAt] at hs hs'
  rw [updN_destAt, updN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`updN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Internal.updN_inPlace {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (m : Nat) :
    (updN op r rm).InPlace (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun _ => trivial) (fun c => ?_) (fun c => ?_)
  · trivial
  · cases rm
    · exact Expr.Lemmas.loads_layoutPos _ c _ r (2 * r + 2) (r + 1) (by omega) _
    · exact Expr.Lemmas.loads_layoutPos _ c _ r (r + 1) 0 (by omega) _
  · cases rm
    · cases op
      · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
        exact ⟨trivial, ⟨Expr.Lemmas.loads_layoutPos _ c _ r (2 * r + 2) 0 (by omega) _,
          fun h => absurd h (by simp [Var.idx])⟩, ⟨trivial, fun _ => rfl⟩, trivial⟩
      · exact ⟨⟨trivial, fun _ => rfl⟩, Expr.Lemmas.loads_layoutPos _ c _ r (2 * r + 2) 0 (by omega) _,
          fun h => absurd h (by simp [Var.idx])⟩
      · exact ⟨Expr.Lemmas.loads_layoutPos _ c _ r (2 * r + 2) 0 (by omega) _,
          fun h => absurd h (by simp [Var.idx])⟩
      · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
        exact ⟨trivial, ⟨trivial, fun _ => rfl⟩,
          ⟨Expr.Lemmas.loads_layoutPos _ c _ r (2 * r + 2) 0 (by omega) _,
            fun h => absurd h (by simp [Var.idx])⟩, trivial⟩
    · cases op
      · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
        exact ⟨trivial, ⟨trivial, fun h => absurd h (by simp [Var.idx])⟩, ⟨trivial, fun _ => rfl⟩, trivial⟩
      · exact ⟨⟨trivial, fun _ => rfl⟩, trivial, fun h => absurd h (by simp [Var.idx])⟩
      · exact ⟨trivial, fun h => absurd h (by simp [Var.idx])⟩
      · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
        exact ⟨trivial, ⟨trivial, fun _ => rfl⟩, ⟨trivial, fun h => absurd h (by simp [Var.idx])⟩, trivial⟩

/-! ### `scalN` -/

/-- A work item of `scalN` has one slot. -/
theorem Update.Internal.scalN_countAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i : Nat) :
    (scalN r).countAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i = 1 := rfl

/-- The destination of a work item of `scalN`: its position in the layout of `y`. -/
theorem Update.Internal.scalN_destAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i s : Nat) :
    (scalN r).destAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i s = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `scalN` stores**: `c` times the entry at its destination. -/
theorem Update.Internal.scalN_valAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i s : Nat) :
    (scalN r).valAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i s = c * y.read (Update.posN f r 0 n i) := by
  have hd := scalN_destAt r c f y n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  rfl

/-- **`scalN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Internal.scalN_independent (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (scalN r).Independent (R := R) (c, Env.ints f (r + 1)) (y, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [scalN_countAt] at hs hs'
  rw [scalN_destAt, scalN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`scalN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Internal.scalN_inPlace (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (m : Nat) :
    (scalN r).InPlace (R := R) (c, Env.ints f (r + 1)) (y, ()) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun _ => trivial) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · exact ⟨trivial, trivial, fun _ => rfl⟩

/-! ### `axpySelfN` -/

/-- A work item of `axpySelfN` has one slot. -/
theorem Update.Internal.axpySelfN_countAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i : Nat) : (axpySelfN r).countAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i = 1 := rfl

/-- The destination of a work item of `axpySelfN`: its position in the layout of the destination. -/
theorem Update.Internal.axpySelfN_destAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) :
    (axpySelfN r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i s = Update.posN f r (r + 1) n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- The source position that a work item of `axpySelfN` computes: its position in the layout of the source. -/
theorem Update.Internal.axpySelfN_srcPos (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) (p : Int) :
    (Expr.layoutPos (Γ := []) r (2 * r + 2) 0 (by omega) Update.lift1).eval
        (sctx (S := axpySelfN.sig r) (a, Env.ints f (2 * r + 2)) (d, ()) n i s p) ()
      = Update.posN f r 0 n i :=
  Expr.Lemmas.eval_layoutPos (Γ := [])
    (sctx (S := axpySelfN.sig r) (a, Env.ints f (2 * r + 2)) (d, ()) n i s p) () r (2 * r + 2) 0 (by omega)
    Update.lift1 f (fun k hk => Env.Lemmas.get_ints _ k hk f)

/-- **What a work item of `axpySelfN` stores**: `a * d[spos] + d[dpos]`, fused. -/
theorem Update.Internal.axpySelfN_valAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) :
    (axpySelfN r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i s
      = ROps.fma a (d.read (Update.posN f r 0 n i)) (d.read (Update.posN f r (r + 1) n i)) := by
  have hd := axpySelfN_destAt r a f d n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [axpySelfN, Body.eval]
  refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
  exact congrArg (fun p => ROps.fma a (d.read p) (d.read (Update.posN f r (r + 1) n i)))
    (axpySelfN_srcPos r a f d n i s _)

/-- **`axpySelfN` is independent** when different work items have different positions in the layout of the
destination. -/
theorem Update.Internal.axpySelfN_independent (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (axpySelfN r).Independent (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [axpySelfN_countAt] at hs hs'
  rw [axpySelfN_destAt, axpySelfN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`axpySelfN` may store into the buffer it reads** when no source position of a work item is a destination
position of a work item: a work item loads its own destination, and its source, which nobody stores to. -/
theorem Update.Internal.axpySelfN_inPlace (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (m : Nat) (hdisj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i ≠ Update.posN f r (r + 1) n i') :
    (axpySelfN r).InPlace (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_dests _ _ _ _ _ _ fun i hi => ?_
  refine ⟨trivial, trivial, fun s _ => ⟨Expr.Lemmas.loads_layoutPos _ _ _ r _ _ _ _, ?_⟩⟩
  refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
  refine ⟨trivial, ⟨Expr.Lemmas.loads_layoutPos _ _ _ r _ _ _ _, ?_⟩, ⟨trivial, fun _ _ _ => rfl⟩, trivial⟩
  intro _ _ hmem
  exfalso
  obtain ⟨i', s', hi', _, he⟩ := (StoreKernel.Lemmas.mem_dests _ _ _ _ _).mp hmem
  rw [axpySelfN_destAt] at he
  exact hdisj i i' hi hi' ((axpySelfN_srcPos r a f d n i s _).symm.trans he.symm)

/-! ### `gerN` -/

/-- A work item of `gerN` has one slot. -/
theorem Update.Internal.gerN_countAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i : Nat) : (gerN r).countAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i = 1 := rfl

/-- The destination of a work item of `gerN`: its position in the layout of `A`. -/
theorem Update.Internal.gerN_destAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i s : Nat) :
    (gerN r).destAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i s = Update.posN f r 1 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `gerN` stores**: `(alpha * u[e / J]) * v[e % J] + A[apos]`, fused. -/
theorem Update.Internal.gerN_valAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i s : Nat) :
    (gerN r).valAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i s
      = ROps.fma (alpha * u.read ((i : Int).tdiv (f 0))) (v.read ((i : Int).tmod (f 0)))
          (A.read (Update.posN f r 1 n i)) := by
  have hd := gerN_destAt r alpha f A u v n i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [gerN, Body.eval]
  refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
  have h0 : Env.get (R := R) (ivar (r + 2) 0 (by omega)) (Env.ints f (r + 2)) = f 0 :=
    Env.Lemmas.get_ints (r + 2) 0 (by omega) f
  show ROps.fma (alpha * u.read ((i : Int).tdiv (Env.get (R := R) (ivar (r + 2) 0 (by omega)) (Env.ints f (r + 2)))))
    (v.read ((i : Int).tmod (Env.get (R := R) (ivar (r + 2) 0 (by omega)) (Env.ints f (r + 2))))) _ = _
  rw [h0]
  rfl

/-- **`gerN` is independent** when different work items have different positions in the layout of `A`. -/
theorem Update.Internal.gerN_independent (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 1 n i = Update.posN f r 1 n i' → i = i') :
    (gerN r).Independent (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [gerN_countAt] at hs hs'
  rw [gerN_destAt, gerN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`gerN` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem Update.Internal.gerN_inPlace (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (m : Nat) : (gerN r).InPlace (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun _ => trivial) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
    exact ⟨⟨trivial, ⟨trivial, trivial⟩, fun h => absurd h (by simp [Var.idx])⟩,
      ⟨⟨trivial, trivial⟩, fun h => absurd h (by simp [Var.idx])⟩, ⟨trivial, fun _ => rfl⟩, trivial⟩

end NumLean.KernelLang
