/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.IR.KFunLemmas

/-!
# The updates in place: what they store, independence, and that they may store into what they read

For each kernel of `Lib/Update.lean`: the destination and the value of a work item in every model
(`…_destAt`, `…_valAt`), **independence** (`…_independent`: for `scalS` when the stride of the destination is not
zero, for `gerS` when the layout of the matrix is injective on the work items, which the row-major layout is,
`gerDest_rowMajor_inj`), and **`StoreKernel.InPlace`** (`…_inPlace`): the launch may store into the buffer it reads,
so `StoreKernel.runInPlace` can be called.

The `…_inPlace` theorems are about the loads of the bodies (`StoreKernel.Lemmas.inPlace_of_own`, by the
tactic `inplace_of_own`): a work item loads the output only at its own destination, so they need no hypothesis
on the strides.

`Update.Internal.affine_inj`: positions `o + i s` with `s ≠ 0` determine `i`; `Update.Internal.forLoop_fmaSum`: the
loop of a fused sum is `Update.fmaSum`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Update

/-- The positions `o + i s` of a strided layout with `s ≠ 0` determine `i`. -/
theorem Internal.affine_inj {o s : Int} (hs : s ≠ 0) {i i' : Nat} (h : o + (i : Int) * s = o + (i' : Int) * s) :
    i = i' := by
  have h' : (i : Int) * s = (i' : Int) * s := by omega
  exact_mod_cast Int.eq_of_mul_eq_mul_right hs h'

end Update

/-! ### `scalS` -/

theorem Update.Internal.scalS_countAt (a : R) (yo ys : Int) (y : BufView R .real) (n i : Nat) :
    scalS.countAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i = 1 := by
  simp [scalS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Internal.scalS_destAt (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.destAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = yo + (i : Int) * ys := by
  simp [scalS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a work item of `scalS` stores**: `a * y[yo + i ys]`. -/
theorem Update.Internal.scalS_valAt (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.valAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = a * y.read (yo + (i : Int) * ys) := by
  simp only [scalS, StoreKernel.valAt, sctx, vctx, Env.pre, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval]
  rfl

/-- **`scalS` is independent** when the stride of the destination is not zero. (Proof obligation of
`Ops.scalAll`.) -/
theorem Update.Internal.scalS_independent (a : R) (yo ys : Int) (hys : ys ≠ 0) (y : BufView R .real) (n m : Nat) :
    scalS.Independent (R := R) (a, (yo, (ys, ()))) (y, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [scalS_countAt] at hs hs'
  rw [scalS_destAt, scalS_destAt] at he
  exact ⟨affine_inj hys he, by omega⟩

/-- **`scalS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Internal.scalS_inPlace (a : R) (yo ys : Int) (y : BufView R .real) (n : Grid) (m : Nat) :
    scalS.InPlace (R := R) (a, (yo, (ys, ()))) (y, ()) n m 0 := by
  inplace_of_own scalS

/-! ### The fused sum -/

/-- The loop of a fused sum is `Update.fmaSum`. -/
theorem Update.Internal.forLoop_fmaSum (f g : Int → R) (n : Nat) :
    forLoop 0 n (fun i a => ROps.fma (f i) (g i) a) (0 : R)
      = Update.fmaSum (fun k => f (k : Int)) (fun k => g (k : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [NumLean.KernelLang.Lemmas.forLoop_succ, ih, Int.zero_add]; rfl

/-! ### `gerS` -/

theorem Update.Internal.gerS_countAt (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J i : Nat) :
    gerS.countAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) i = 1 := by
  simp [gerS, StoreKernel.countAt, Body.eval, Expr.eval]

/-- The row and the column of the work item `g` of a launch over `I x J`: `g / J` and `g % J`. -/
theorem Update.Internal.axisIndex_two (I J g : Nat) :
    axisIndex [I, J] g 2 0 = g / J ∧ axisIndex [I, J] g 2 1 = g % J := by
  simp [axisIndex, axisStride]

theorem Update.Internal.gerS_destAt (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J i s : Nat) :
    gerS.destAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) i s = Update.gerDest J ao ar ac i := by
  simp only [gerS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval, Grid.ofDims,
    (axisIndex_two I J i).1, (axisIndex_two I J i).2, Update.gerDest]

/-- **What a work item of `gerS` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Internal.gerS_valAt (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J i s : Nat) :
    gerS.valAt (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) i s
      = ROps.fma (alpha * x.read (xo + ((i / J : Nat) : Int) * xs)) (y.read (yo + ((i % J : Nat) : Int) * ys))
          (A.read (Update.gerDest J ao ar ac i)) := by
  have hd := gerS_destAt alpha xo xs yo ys ao ar ac A x y I J i s
  unfold StoreKernel.destAt at hd
  unfold StoreKernel.valAt
  rw [hd]
  simp only [gerS, vctx, Env.pre, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval,
    ssig, Prim.Lemmas.eval_call, EArgs.eval, Expr.loadN, Bufs.get, Lib.fma, Grid.ofDims,
    (axisIndex_two I J i).1, (axisIndex_two I J i).2]

/-- **`gerS` is independent** when the layout of `A` sends different work items to different entries. -/
theorem Update.Internal.gerS_independent (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (I J m : Nat)
    (hinj : ∀ g g' : Nat, g < I * J → g' < I * J → gerDest J ao ar ac g = gerDest J ao ar ac g' → g = g') :
    gerS.Independent (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ())))
      (Grid.ofDims [I, J]) m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [gerS_countAt] at hs hs'
  rw [gerS_destAt, gerS_destAt] at he
  have hn : (Grid.ofDims [I, J]).n = I * J := by simp [Grid.ofDims, axesSize]
  rw [hn] at hi hi'
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`gerS` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem Update.Internal.gerS_inPlace (alpha : R) (xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerS.InPlace (R := R) (alpha, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ())))))))) (A, (x, (y, ()))) n m 0 := by
  inplace_of_own gerS

/-- The row-major layout of a matrix with `J` columns is injective on the work items. -/
theorem Update.Internal.gerDest_rowMajor_inj (J : Nat) (g g' : Nat)
    (h : gerDest J 0 (J : Int) 1 g = gerDest J 0 (J : Int) 1 g') : g = g' := by
  unfold gerDest at h
  have e : ∀ t : Nat, (0 : Int) + ((t / J : Nat) : Int) * (J : Int) + ((t % J : Nat) : Int) * 1 = (t : Int) := by
    intro t
    have := Nat.div_add_mod t J
    push_cast
    nlinarith
  rw [e, e] at h
  exact_mod_cast h

end NumLean.KernelLang
