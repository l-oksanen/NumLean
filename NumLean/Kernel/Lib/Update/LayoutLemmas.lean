/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Update.Layout

/-!
# Updates in place through layouts of any rank: what they compute

The theorems about `updN op r`, `scalN r`, `axpySelfN r` and `gerN r` (`Lib/Update/Layout.lean`), in the namespace
`Update.Lemmas`. They are proved in `Lib/Internal/Update/Layout.lean`; the ones to use, with the integer parameters
`f` (`Env.ints`):

* `updN_countAt`, `updN_destAt`, `updN_valAt`: a work item has one slot, at its position in the layout of `y`
  (`Update.posN f r (updN.yB rowMajor r)`), with `op.eval c y[ypos] x[xpos]` (`xpos` is `updN.xAt`: the work item
  itself for a row-major operand), in every model, for every update `op`;
* `updN_independent`: the launch is independent when different work items have different positions in the layout
  of `y`; `updN_inPlace`: it may store into the buffer `y` it reads (`StoreKernel.InPlace`), so
  `StoreKernel.runInPlace` can be called, with no hypothesis on the layouts;
* the same for `scalN` (`scalN_valAt`: `c * y[ypos]`), `axpySelfN` (`axpySelfN_valAt`: `a * d[spos] + d[dpos]`,
  fused; `axpySelfN_inPlace` when no source position is a destination position) and `gerN` (`gerN_valAt`);
* `posN_getD`: `Update.posN` from a list of integer parameters, as the offset plus `Axes.dot` of the indices of the
  work item with the strides; `Layout.Lemmas.posN_ints0`, `posN_ints0_inj`: with the integers of one layout, the
  entry the layout sends the index to, and the independence from an injective layout.

For a kernel of one's own over `r` axes: `Expr.Lemmas.loads_layoutPos`, `Expr.Lemmas.loads_posAt` (the index
expressions of `IR/Axes.lean` perform no load; `IR/LoadsLemmas.lean`), the hypotheses of
`StoreKernel.Lemmas.inPlace_of_own`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The position from a list of integer parameters**: when the parameters are a list in which the offset `off`
and the strides `strs` of a layout start at the position `B`, the position of the work item is the offset plus
`Axes.dot` of its indices with the strides. -/
theorem Update.Lemmas.posN_getD (pre post : List Int) (off : Int) (strs : List Int) (n : Grid)
    (hr : strs.length = n.dims.length) (i : Nat) :
    Update.posN (fun j => (pre ++ off :: strs ++ post).getD j 0) n.dims.length pre.length n i
      = off + Axes.dot (Axes.digits n.dims i) strs :=
  Update.Internal.posN_getD pre post off strs n hr i

omit [ROps R] [SmallTensorOps R Rt] in
/-- **The position a store kernel computes with the integers of a layout** (`Layout.ints0`, `Layout.grid1`) for
the work item `i`: the entry the layout sends the index `fromFin i` to. -/
theorem Layout.Lemmas.posN_ints0 {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m)) (i : Nat)
    (hi : i < shape.numel) :
    Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i
      = (((l.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) :=
  Layout.Internal.posN_ints0 l i hi

omit [ROps R] [SmallTensorOps R Rt] in
/-- An injective layout sends different work items to different positions. -/
theorem Layout.Lemmas.posN_ints0_inj {q : Rank} {shape : Shape q} {m : Nat} (l : Layout shape h(m))
    (hl : l.Injective) :
    ∀ i i' : Nat, i < (Layout.grid1 l).n → i' < (Layout.grid1 l).n →
      Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i
        = Update.posN (Layout.ints0 l) (Layout.grid1 l).dims.length 0 (Layout.grid1 l) i' → i = i' :=
  Layout.Internal.posN_ints0_inj l hl

/-- A work item of `updN` has one slot. -/
theorem Update.Lemmas.updN_countAt {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (i : Nat) :
    (updN op r rm).countAt (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i = 1 :=
  Update.Internal.updN_countAt op r c f y x n i

/-- The destination of a work item of `updN`: its position in the layout of `y`. -/
theorem Update.Lemmas.updN_destAt {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (updN op r rm).destAt (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i s
      = Update.posN f r (updN.yB rm r) n i :=
  Update.Internal.updN_destAt op r c f y x n i s

/-- **What a work item of `updN` stores**: the update of the entry at its destination from the entry of the operand
it reads (`updN.xAt`), in every model. -/
theorem Update.Lemmas.updN_valAt {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (i s : Nat) :
    (updN op r rm).valAt (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n i s
      = op.eval c (y.read (Update.posN f r (updN.yB rm r) n i)) (x.read (updN.xAt f rm r n i)) :=
  Update.Internal.updN_valAt op r c f y x n i s

/-- **`updN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.updN_independent {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (updN.yB rm r) n i = Update.posN f r (updN.yB rm r) n i' → i = i') :
    (updN op r rm).Independent (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n m :=
  Update.Internal.updN_independent op r c f y x n m hinj

/-- **`updN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.updN_inPlace {rm : Bool} (op : Update.Op) (r : Nat) (c : R) (f : Nat → Int)
    (y x : BufView R .real) (n : Grid) (m : Nat) :
    (updN op r rm).InPlace (R := R) (c, Env.ints f (updN.nInts rm r)) (y, (x, ())) n m 0 :=
  Update.Internal.updN_inPlace op r c f y x n m

/-- A work item of `scalN` has one slot. -/
theorem Update.Lemmas.scalN_countAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i : Nat) :
    (scalN r).countAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i = 1 :=
  Update.Internal.scalN_countAt r c f y n i

/-- The destination of a work item of `scalN`: its position in the layout of `y`. -/
theorem Update.Lemmas.scalN_destAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i s : Nat) :
    (scalN r).destAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i s = Update.posN f r 0 n i :=
  Update.Internal.scalN_destAt r c f y n i s

/-- **What a work item of `scalN` stores**: `c` times the entry at its destination. -/
theorem Update.Lemmas.scalN_valAt (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (i s : Nat) :
    (scalN r).valAt (R := R) (c, Env.ints f (r + 1)) (y, ()) n i s = c * y.read (Update.posN f r 0 n i) :=
  Update.Internal.scalN_valAt r c f y n i s

/-- **`scalN` is independent** when different work items have different positions in the layout of `y`. -/
theorem Update.Lemmas.scalN_independent (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (scalN r).Independent (R := R) (c, Env.ints f (r + 1)) (y, ()) n m :=
  Update.Internal.scalN_independent r c f y n m hinj

/-- **`scalN` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scalN_inPlace (r : Nat) (c : R) (f : Nat → Int) (y : BufView R .real) (n : Grid) (m : Nat) :
    (scalN r).InPlace (R := R) (c, Env.ints f (r + 1)) (y, ()) n m 0 :=
  Update.Internal.scalN_inPlace r c f y n m

/-- A work item of `axpySelfN` has one slot. -/
theorem Update.Lemmas.axpySelfN_countAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i : Nat) : (axpySelfN r).countAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i = 1 :=
  Update.Internal.axpySelfN_countAt r a f d n i

/-- The destination of a work item of `axpySelfN`: its position in the layout of the destination. -/
theorem Update.Lemmas.axpySelfN_destAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) :
    (axpySelfN r).destAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i s = Update.posN f r (r + 1) n i :=
  Update.Internal.axpySelfN_destAt r a f d n i s

/-- **What a work item of `axpySelfN` stores**: `a * d[spos] + d[dpos]`, fused. -/
theorem Update.Lemmas.axpySelfN_valAt (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (i s : Nat) :
    (axpySelfN r).valAt (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n i s
      = ROps.fma a (d.read (Update.posN f r 0 n i)) (d.read (Update.posN f r (r + 1) n i)) :=
  Update.Internal.axpySelfN_valAt r a f d n i s

/-- **`axpySelfN` is independent** when different work items have different positions in the layout of the
destination. -/
theorem Update.Lemmas.axpySelfN_independent (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n →
      Update.posN f r (r + 1) n i = Update.posN f r (r + 1) n i' → i = i') :
    (axpySelfN r).Independent (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n m :=
  Update.Internal.axpySelfN_independent r a f d n m hinj

/-- **`axpySelfN` may store into the buffer it reads** when no source position of a work item is a destination
position of a work item: a work item loads its own destination, and its source, which nobody stores to. -/
theorem Update.Lemmas.axpySelfN_inPlace (r : Nat) (a : R) (f : Nat → Int) (d : BufView R .real) (n : Grid)
    (m : Nat) (hdisj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i ≠ Update.posN f r (r + 1) n i') :
    (axpySelfN r).InPlace (R := R) (a, Env.ints f (2 * r + 2)) (d, ()) n m 0 :=
  Update.Internal.axpySelfN_inPlace r a f d n m hdisj

/-- A work item of `gerN` has one slot. -/
theorem Update.Lemmas.gerN_countAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i : Nat) : (gerN r).countAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i = 1 :=
  Update.Internal.gerN_countAt r alpha f A u v n i

/-- The destination of a work item of `gerN`: its position in the layout of `A`. -/
theorem Update.Lemmas.gerN_destAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i s : Nat) :
    (gerN r).destAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i s = Update.posN f r 1 n i :=
  Update.Internal.gerN_destAt r alpha f A u v n i s

/-- **What a work item of `gerN` stores**: `(alpha * u[e / J]) * v[e % J] + A[apos]`, fused. -/
theorem Update.Lemmas.gerN_valAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i s : Nat) :
    (gerN r).valAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i s
      = ROps.fma (alpha * u.read ((i : Int).tdiv (f 0))) (v.read ((i : Int).tmod (f 0)))
          (A.read (Update.posN f r 1 n i)) :=
  Update.Internal.gerN_valAt r alpha f A u v n i s

/-- **`gerN` is independent** when different work items have different positions in the layout of `A`. -/
theorem Update.Lemmas.gerN_independent (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 1 n i = Update.posN f r 1 n i' → i = i') :
    (gerN r).Independent (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n m :=
  Update.Internal.gerN_independent r alpha f A u v n m hinj

/-- **`gerN` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem Update.Lemmas.gerN_inPlace (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (m : Nat) : (gerN r).InPlace (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n m 0 :=
  Update.Internal.gerN_inPlace r alpha f A u v n m

/-! ### The positions of a work item in two layouts

With the integers of two layouts (`Layout.ints2`, `Layout.grid2`): the entries the layouts send the index
`fromFin i` to, the independence of a launch that stores through an injective second layout, and that a launch
through two disjoint layouts into one buffer loads nothing it stores. -/

omit [ROps R] [SmallTensorOps R Rt] in
/-- The normalised strides are as many as the normalised axes. (For `Layout.Lemmas.posN_ints2_x`, `Layout.Lemmas.posN_ints2_y`.) -/
theorem Layout.Lemmas.ints2_length_strides {q : Rank} {shape : Shape q} {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (l : Nat) :
    (Axes.strides (Layout.axes2 xmap ymap) l).length = (Layout.grid2 xmap ymap).dims.length := by
  simp [Axes.strides, Layout.grid2]

omit [ROps R] [SmallTensorOps R Rt] in
/-- The position the kernel computes in the layout of `x`: the entry of the index `fromFin i`. -/
theorem Layout.Lemmas.posN_ints2_x {q : Rank} {shape : Shape q} {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (i : Nat) (hi : i < shape.numel) :
    Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length 0 (Layout.grid2 xmap ymap) i
      = (((xmap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD [] (Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1) (Layout.offZ xmap)
    (Axes.strides (Layout.axes2 xmap ymap) 0) (Layout.grid2 xmap ymap) (Layout.Lemmas.ints2_length_strides xmap ymap 0) i
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 0 (by simp)
    (Axes.Lemmas.length_strsZ xmap) i (by rw [← HTuple.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ xmap + ·) hd)

omit [ROps R] [SmallTensorOps R Rt] in
/-- The position the kernel computes in the layout of `y`: the entry of the index `fromFin i`. (For
`Layout.Lemmas.posN_ints2_y_inj`.) -/
theorem Layout.Lemmas.posN_ints2_y {q : Rank} {shape : Shape q} {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (i : Nat) (hi : i < shape.numel) :
    Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length ((Layout.grid2 xmap ymap).dims.length + 1) (Layout.grid2 xmap ymap) i
      = (((ymap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val).toScalar : Nat) : Int) := by
  rw [← Axes.Lemmas.layout_pos_fromFin]
  have h := Update.Lemmas.posN_getD (Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0) [] (Layout.offZ ymap)
    (Axes.strides (Layout.axes2 xmap ymap) 1) (Layout.grid2 xmap ymap) (Layout.Lemmas.ints2_length_strides xmap ymap 1) i
  rw [List.append_nil] at h
  have e : (Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0).length = (Layout.grid2 xmap ymap).dims.length + 1 := by
    rw [List.length_cons, Layout.Lemmas.ints2_length_strides]
  rw [e] at h
  have hd := Axes.Lemmas.dot_normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap] 1 (by simp)
    (Axes.Lemmas.length_strsZ ymap) i (by rw [← HTuple.Lemmas.numel_eq_prod]; exact hi)
  exact h.trans (congrArg (Layout.offZ ymap + ·) hd)

omit [ROps R] [SmallTensorOps R Rt] in
/-- An injective layout sends different work items to different positions: the hypothesis of the independence of
the launch of `update` (and of `axpySelf`). -/
theorem Layout.Lemmas.posN_ints2_y_inj {q : Rank} {shape : Shape q} {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    ∀ i i' : Nat, i < (Layout.grid2 xmap ymap).n → i' < (Layout.grid2 xmap ymap).n →
      Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length ((Layout.grid2 xmap ymap).dims.length + 1) (Layout.grid2 xmap ymap) i
        = Update.posN (Layout.ints2 xmap ymap) (Layout.grid2 xmap ymap).dims.length ((Layout.grid2 xmap ymap).dims.length + 1) (Layout.grid2 xmap ymap) i' →
      i = i' := by
  intro i i' hi hi' he
  rw [Layout.Lemmas.posN_ints2_y xmap ymap i hi, Layout.Lemmas.posN_ints2_y xmap ymap i' hi'] at he
  have key : ymap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩)
      = ymap.evalFin (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩) := by
    unfold FinHTupleMap.evalFin
    congr 1
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  have := congrArg (fun t : FinHTuple shape => (IndexType.toFin t).val) (hymap key)
  simpa using this

omit [ROps R] [SmallTensorOps R Rt] in
/-- Disjoint layouts: no position of a work item in the source layout is a position of a work item in the
destination layout. (The hypothesis of `Update.Lemmas.axpySelfN_inPlace`, for `axpySelf`.) -/
theorem Layout.Lemmas.posN_ints2_disj {q : Rank} {shape : Shape q} {n : Nat} (srcMap dstMap : Layout shape h(n))
    (h : Disjoint srcMap.range dstMap.range) :
    ∀ i i' : Nat, i < (Layout.grid2 srcMap dstMap).n → i' < (Layout.grid2 srcMap dstMap).n →
      Update.posN (Layout.ints2 srcMap dstMap) (Layout.grid2 srcMap dstMap).dims.length 0 (Layout.grid2 srcMap dstMap) i
        ≠ Update.posN (Layout.ints2 srcMap dstMap) (Layout.grid2 srcMap dstMap).dims.length
            ((Layout.grid2 srcMap dstMap).dims.length + 1) (Layout.grid2 srcMap dstMap) i' := by
  intro i i' hi hi' he
  rw [Layout.Lemmas.posN_ints2_x srcMap dstMap i hi, Layout.Lemmas.posN_ints2_y srcMap dstMap i' hi'] at he
  have key : srcMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩).val
      = dstMap.eval (IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩).val := by
    apply HTuple.Lemmas.toScalar_injective
    exact_mod_cast he
  exact Set.disjoint_left.mp h ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i, hi⟩, rfl⟩
    ⟨IndexType.fromFin (I := FinHTuple shape) ⟨i', hi'⟩, key.symm⟩

end NumLean.KernelLang
