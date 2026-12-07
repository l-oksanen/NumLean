/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Update

/-!
# Updates in place through strided layouts: what they compute

The theorems about the kernels of `Lib/Update.lean` (`scalS`, `gerS`), in the namespace `Update.Lemmas`, proved in
`Lib/Internal/Update.lean`:

* what a work item stores, in every model: one slot (`scalS_countAt`, `gerS_countAt`), at the destination
  `scalS_destAt`, `gerS_destAt` (`yo + i ys`; for `gerS`, `Update.gerDest`), with the value `scalS_valAt`,
  `gerS_valAt`;
* **independence**: `scalS_independent` when the stride of the destination is not zero (the proof `Ops.scalAll`
  takes); `gerS_independent` when the layout of the matrix is injective on the work items, which the row-major
  layout is (`gerDest_rowMajor_inj`);
* **in place**: `scalS_inPlace`, `gerS_inPlace`: the launch may store into the buffer it reads
  (`StoreKernel.InPlace`), so `StoreKernel.runInPlace` can be called; they take `n : Grid` and no hypothesis on the
  strides;
* `affine_inj`: positions `o + i s` with `s ≠ 0` determine `i`; `forLoop_fmaSum`: the loop of a fused sum is
  `Update.fmaSum`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Update

/-- The positions `o + i s` of a strided layout with `s ≠ 0` determine `i`. -/
theorem Lemmas.affine_inj {o s : Int} (hs : s ≠ 0) {i i' : Nat} (h : o + (i : Int) * s = o + (i' : Int) * s) :
    i = i' :=
  Internal.affine_inj hs h

end Update

theorem Update.Lemmas.scalS_countAt (a : R) (yo ys : Int) (y : BufView R .real) (n i : Nat) :
    scalS.countAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i = 1 :=
  Update.Internal.scalS_countAt a yo ys y n i

theorem Update.Lemmas.scalS_destAt (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.destAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = yo + (i : Int) * ys :=
  Update.Internal.scalS_destAt a yo ys y n i s

/-- **What a work item of `scalS` stores**: `a * y[yo + i ys]`. -/
theorem Update.Lemmas.scalS_valAt (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.valAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = a * y.read (yo + (i : Int) * ys) :=
  Update.Internal.scalS_valAt a yo ys y n i s

/-- **`scalS` is independent** when the stride of the destination is not zero. (Proof obligation of
`Ops.scalAll`.) -/
theorem Update.Lemmas.scalS_independent (a : R) (yo ys : Int) (hys : ys ≠ 0) (y : BufView R .real) (n m : Nat) :
    scalS.Independent (R := R) (a, (yo, (ys, ()))) (y, ()) n m :=
  Update.Internal.scalS_independent a yo ys hys y n m

/-- **`scalS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scalS_inPlace (a : R) (yo ys : Int) (y : BufView R .real) (n : Grid) (m : Nat) :
    scalS.InPlace (R := R) (a, (yo, (ys, ()))) (y, ()) n m 0 :=
  Update.Internal.scalS_inPlace a yo ys y n m

/-- The loop of a fused sum is `Update.fmaSum`. -/
theorem Update.Lemmas.forLoop_fmaSum (f g : Int → R) (n : Nat) :
    forLoop 0 n (fun i a => ROps.fma (f i) (g i) a) (0 : R)
      = Update.fmaSum (fun k => f (k : Int)) (fun k => g (k : Int)) n :=
  Update.Internal.forLoop_fmaSum f g n

theorem Update.Lemmas.gerS_countAt (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J i : Nat) :
    gerS.countAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) i = 1 :=
  Update.Internal.gerS_countAt alpha xo xs yo ys ao ar ac A x y I J i

/-- The row and the column of the work item `g` of a launch over `I x J`: `g / J` and `g % J`. -/
theorem Update.Lemmas.axisIndex_two (I J g : Nat) :
    axisIndex [I, J] g 2 0 = g / J ∧ axisIndex [I, J] g 2 1 = g % J :=
  Update.Internal.axisIndex_two I J g

theorem Update.Lemmas.gerS_destAt (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J i s : Nat) :
    gerS.destAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) i s = Update.gerDest J ao ar ac i :=
  Update.Internal.gerS_destAt alpha xo xs yo ys ao ar ac A x y I J i s

/-- **What a work item of `gerS` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Lemmas.gerS_valAt (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J i s : Nat) :
    gerS.valAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) i s
      = ROps.fma (alpha * x.read (xo + ((i / J : Nat) : Int) * xs)) (y.read (yo + ((i % J : Nat) : Int) * ys))
          (A.read (Update.gerDest J ao ar ac i)) :=
  Update.Internal.gerS_valAt alpha xo xs yo ys ao ar ac A x y I J i s

/-- **`gerS` is independent** when the layout of `A` sends different work items to different entries. -/
theorem Update.Lemmas.gerS_independent (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J m : Nat)
    (hinj : ∀ g g' : Nat, g < I * J → g' < I * J → gerDest J ao ar ac g = gerDest J ao ar ac g' → g = g') :
    gerS.Independent (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) m :=
  Update.Internal.gerS_independent alpha xo xs yo ys ao ar ac A x y I J m hinj

/-- **`gerS` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem Update.Lemmas.gerS_inPlace (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerS.InPlace (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ()))) n m 0 :=
  Update.Internal.gerS_inPlace alpha xo xs yo ys ao ar ac A x y n m

/-- The row-major layout of a matrix with `J` columns is injective on the work items. -/
theorem Update.Lemmas.gerDest_rowMajor_inj (J : Nat) (g g' : Nat)
    (h : gerDest J 0 (J : Int) 1 g = gerDest J 0 (J : Int) 1 g') : g = g' :=
  Update.Internal.gerDest_rowMajor_inj J g g' h

end NumLean.KernelLang
