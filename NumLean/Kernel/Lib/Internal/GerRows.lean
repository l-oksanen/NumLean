/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.GerRows
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The rank-one update by rows and by columns: what a slot stores, independence, in place

For `gerRows` and `gerCols` (`Lib/GerRows.lean`), in the namespace `Update.Internal`:

* `gerRows_countAt`, `gerCols_countAt`: a work item has `J` slots (the entries of its row), `I` slots (the entries
  of its column);
* `gerRows_destAt`, `gerRows_valAt`: the slot `s` of the work item `i` of `gerRows` stores
  `(alpha * x[xo + i xs]) * y[yo + s ys] + A[ao + i ar + s ac]`, fused, at `ao + i ar + s ac`, in every model;
* `gerCols_destAt`, `gerCols_valAt`: the slot `s` of the work item `j` of `gerCols` stores
  `(alpha * x[xo + s xs]) * y[yo + j ys] + A[ao + s ar + j ac]`, fused, at `ao + s ar + j ac`: the same
  expression for the entry of the row `s` and the column `j`;
* `gerRows_independent`, `gerCols_independent`: the launch is independent when the layout of the matrix sends
  different pairs of a row and a column to different entries;
* `gerRows_inPlace`, `gerCols_inPlace`: the launch may store into the buffer `A` it reads
  (`StoreKernel.InPlace`): a slot loads `A` only at its own destination. No hypothesis on the strides.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### `gerRows` -/

/-- A work item of `gerRows` has `J` slots: the entries of its row. -/
theorem Update.Internal.gerRows_countAt (alpha : R) (J : Nat) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (i : Nat) :
    gerRows.countAt (R := R) (alpha, ((J : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i
      = J := by
  simp [gerRows, StoreKernel.countAt, Body.eval, Expr.eval, sctx, Env.get]

/-- The destination of the slot `s` of the work item `i` of `gerRows`: the entry of the row `i` and the column
`s`. -/
theorem Update.Internal.gerRows_destAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (i s : Nat) :
    gerRows.destAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i s
      = ao + (i : Int) * ar + (s : Int) * ac := by
  simp [gerRows, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a slot of `gerRows` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Internal.gerRows_valAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (i s : Nat) :
    gerRows.valAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i s
      = ROps.fma (alpha * x.read (xo + (i : Int) * xs)) (y.read (yo + (s : Int) * ys))
          (A.read (ao + (i : Int) * ar + (s : Int) * ac)) := by
  simp only [gerRows, StoreKernel.valAt, StoreKernel.preAt, PreBody.eval, Env.pre, sctx, vctx, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval,
    ssig, vsig, Prim.Lemmas.eval_call, EArgs.eval, Expr.loadN, Bufs.get, Lib.fma]

/-- **`gerRows` is independent** when the layout of `A` sends different pairs of a row and a column to different
entries. -/
theorem Update.Internal.gerRows_independent (alpha : R) (J : Nat) (xo xs yo ys ao ar ac : Int)
    (A x y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i s i' s' : Nat, i < n.n → s < J → i' < n.n → s' < J →
      ao + (i : Int) * ar + (s : Int) * ac = ao + (i' : Int) * ar + (s' : Int) * ac → i = i' ∧ s = s') :
    gerRows.Independent (R := R) (alpha, ((J : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))))
      (A, (x, (y, ()))) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [gerRows_countAt] at hs hs'
  rw [gerRows_destAt, gerRows_destAt] at he
  exact hinj i s i' s' hi hs hi' hs' he

/-- **`gerRows` may store into the buffer `A` it reads**: a slot loads `A` only at its own destination. -/
theorem Update.Internal.gerRows_inPlace (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerRows.InPlace (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n m 0 := by
  inplace_of_own gerRows

/-! ### `gerCols` -/

/-- A work item of `gerCols` has `I` slots: the entries of its column. -/
theorem Update.Internal.gerCols_countAt (alpha : R) (I : Nat) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (j : Nat) :
    gerCols.countAt (R := R) (alpha, ((I : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n j
      = I := by
  simp [gerCols, StoreKernel.countAt, Body.eval, Expr.eval, sctx, Env.get]

/-- The destination of the slot `s` of the work item `j` of `gerCols`: the entry of the row `s` and the column
`j`. -/
theorem Update.Internal.gerCols_destAt (alpha : R) (I xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (j s : Nat) :
    gerCols.destAt (R := R) (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n j s
      = ao + (s : Int) * ar + (j : Int) * ac := by
  simp [gerCols, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a slot of `gerCols` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Internal.gerCols_valAt (alpha : R) (I xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (j s : Nat) :
    gerCols.valAt (R := R) (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n j s
      = ROps.fma (alpha * x.read (xo + (s : Int) * xs)) (y.read (yo + (j : Int) * ys))
          (A.read (ao + (s : Int) * ar + (j : Int) * ac)) := by
  simp only [gerCols, StoreKernel.valAt, StoreKernel.preAt, PreBody.eval, Env.pre, sctx, vctx, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval,
    ssig, vsig, Prim.Lemmas.eval_call, EArgs.eval, Expr.loadN, Bufs.get, Lib.fma]

/-- **`gerCols` is independent** when the layout of `A` sends different pairs of a row and a column to different
entries. -/
theorem Update.Internal.gerCols_independent (alpha : R) (I : Nat) (xo xs yo ys ao ar ac : Int)
    (A x y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ j s j' s' : Nat, j < n.n → s < I → j' < n.n → s' < I →
      ao + (s : Int) * ar + (j : Int) * ac = ao + (s' : Int) * ar + (j' : Int) * ac → j = j' ∧ s = s') :
    gerCols.Independent (R := R) (alpha, ((I : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))))
      (A, (x, (y, ()))) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun j s j' s' hj hs hj' hs' _ he => ?_
  rw [gerCols_countAt] at hs hs'
  rw [gerCols_destAt, gerCols_destAt] at he
  exact hinj j s j' s' hj hs hj' hs' he

/-- **`gerCols` may store into the buffer `A` it reads**: a slot loads `A` only at its own destination. -/
theorem Update.Internal.gerCols_inPlace (alpha : R) (I xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerCols.InPlace (R := R) (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n m 0 := by
  inplace_of_own gerCols

end NumLean.KernelLang
