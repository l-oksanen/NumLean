/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.GerRows

/-!
# The rank-one update by rows and by columns: what it computes

The theorems about `gerRows` and `gerCols` (`Lib/GerRows.lean`), in the namespace `Update.Lemmas`. They are proved
in `Lib/Internal/GerRows.lean`; the ones to use:

* `gerRows_countAt`, `gerCols_countAt`: a work item has `J` slots (the entries of its row), `I` slots (the entries
  of its column);
* `gerRows_destAt`, `gerRows_valAt`, `gerCols_destAt`, `gerCols_valAt`: the slot of the row `i` and the column
  `j` stores `(alpha * x[xo + i xs]) * y[yo + j ys] + A[ao + i ar + j ac]`, fused, at `ao + i ar + j ac`, in every
  model (the work item is the row and the slot the column for `gerRows`, the other way for `gerCols`);
* `gerRows_independent`, `gerCols_independent`: the launch is independent when the layout of the matrix sends
  different pairs of a row and a column to different entries;
* `gerRows_inPlace`, `gerCols_inPlace`: the launch may store into the buffer `A` it reads
  (`StoreKernel.InPlace`), so `StoreKernel.runInPlace` can be called; no hypothesis on the strides.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `gerRows` has `J` slots: the entries of its row. -/
theorem Update.Lemmas.gerRows_countAt (alpha : R) (J : Nat) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (i : Nat) :
    gerRows.countAt (R := R) (alpha, ((J : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i
      = J :=
  Update.Internal.gerRows_countAt alpha J xo xs yo ys ao ar ac A x y n i

/-- The destination of the slot `s` of the work item `i` of `gerRows`: the entry of the row `i` and the column
`s`. -/
theorem Update.Lemmas.gerRows_destAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (i s : Nat) :
    gerRows.destAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i s
      = ao + (i : Int) * ar + (s : Int) * ac :=
  Update.Internal.gerRows_destAt alpha J xo xs yo ys ao ar ac A x y n i s

/-- **What a slot of `gerRows` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Lemmas.gerRows_valAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (i s : Nat) :
    gerRows.valAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i s
      = ROps.fma (alpha * x.read (xo + (i : Int) * xs)) (y.read (yo + (s : Int) * ys))
          (A.read (ao + (i : Int) * ar + (s : Int) * ac)) :=
  Update.Internal.gerRows_valAt alpha J xo xs yo ys ao ar ac A x y n i s

/-- **`gerRows` is independent** when the layout of `A` sends different pairs of a row and a column to different
entries. -/
theorem Update.Lemmas.gerRows_independent (alpha : R) (J : Nat) (xo xs yo ys ao ar ac : Int)
    (A x y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ i s i' s' : Nat, i < n.n → s < J → i' < n.n → s' < J →
      ao + (i : Int) * ar + (s : Int) * ac = ao + (i' : Int) * ar + (s' : Int) * ac → i = i' ∧ s = s') :
    gerRows.Independent (R := R) (alpha, ((J : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))))
      (A, (x, (y, ()))) n m :=
  Update.Internal.gerRows_independent alpha J xo xs yo ys ao ar ac A x y n m hinj

/-- **`gerRows` may store into the buffer `A` it reads**: a slot loads `A` only at its own destination. -/
theorem Update.Lemmas.gerRows_inPlace (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerRows.InPlace (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n m 0 :=
  Update.Internal.gerRows_inPlace alpha J xo xs yo ys ao ar ac A x y n m

/-- A work item of `gerCols` has `I` slots: the entries of its column. -/
theorem Update.Lemmas.gerCols_countAt (alpha : R) (I : Nat) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (j : Nat) :
    gerCols.countAt (R := R) (alpha, ((I : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n j
      = I :=
  Update.Internal.gerCols_countAt alpha I xo xs yo ys ao ar ac A x y n j

/-- The destination of the slot `s` of the work item `j` of `gerCols`: the entry of the row `s` and the column
`j`. -/
theorem Update.Lemmas.gerCols_destAt (alpha : R) (I xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (j s : Nat) :
    gerCols.destAt (R := R) (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n j s
      = ao + (s : Int) * ar + (j : Int) * ac :=
  Update.Internal.gerCols_destAt alpha I xo xs yo ys ao ar ac A x y n j s

/-- **What a slot of `gerCols` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Lemmas.gerCols_valAt (alpha : R) (I xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (j s : Nat) :
    gerCols.valAt (R := R) (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n j s
      = ROps.fma (alpha * x.read (xo + (s : Int) * xs)) (y.read (yo + (j : Int) * ys))
          (A.read (ao + (s : Int) * ar + (j : Int) * ac)) :=
  Update.Internal.gerCols_valAt alpha I xo xs yo ys ao ar ac A x y n j s

/-- **`gerCols` is independent** when the layout of `A` sends different pairs of a row and a column to different
entries. -/
theorem Update.Lemmas.gerCols_independent (alpha : R) (I : Nat) (xo xs yo ys ao ar ac : Int)
    (A x y : BufView R .real) (n : Grid) (m : Nat)
    (hinj : ∀ j s j' s' : Nat, j < n.n → s < I → j' < n.n → s' < I →
      ao + (s : Int) * ar + (j : Int) * ac = ao + (s' : Int) * ar + (j' : Int) * ac → j = j' ∧ s = s') :
    gerCols.Independent (R := R) (alpha, ((I : Int), (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))))
      (A, (x, (y, ()))) n m :=
  Update.Internal.gerCols_independent alpha I xo xs yo ys ao ar ac A x y n m hinj

/-- **`gerCols` may store into the buffer `A` it reads**: a slot loads `A` only at its own destination. -/
theorem Update.Lemmas.gerCols_inPlace (alpha : R) (I xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerCols.InPlace (R := R) (alpha, (I, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n m 0 :=
  Update.Internal.gerCols_inPlace alpha I xo xs yo ys ao ar ac A x y n m

end NumLean.KernelLang
