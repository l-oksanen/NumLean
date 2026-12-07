/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.IR.KFunLemmas

/-!
# Updates in place through strided layouts: kernels used by the tests

Store kernels whose first input buffer is the output (`StoreKernel.runInPlace`): the work item `i` of `n` updates
one entry of `y`, at the position `yo + i * ys` (an offset and a stride), from the entry it holds.

* `axpyS`: `y[yo + i ys] := a * x[xo + i xs] + y[yo + i ys]`, by one fused multiply-add;
* `mulS`: `y[yo + i ys] := y[yo + i ys] * x[xo + i xs]`;
* `axpySelfS`: `d[t + i ts] := a * d[s + i ss] + d[t + i ts]`: source and destination in one buffer;
* `gemvS`: `y := alpha A x + beta y` by rows, `A` with an offset and two strides.

The launches are independent when the stride of the destination is not zero, and may store into the buffer they
read (`StoreKernel.InPlace`): a work item reads the output only at its own destination; for `axpySelfS` also at
its source, which must not be a destination. The theorems, in the namespace `Update.Lemmas`: one slot per work item
(`…_countAt`), its destination (`…_destAt`) and value (`…_valAt`, `mulS` has no value lemma: its value unfolds by
`simp`), independence (`…_independent`, and `axpyS_independent_of_inj` for a destination layout that is injective on
the work items) and `…_inPlace`.

`axpyS.built`, `mulS.built`, `axpySelfS.built`, `gemvS.built` are the kernels of these store kernels
(`StoreKernel.toKernel`) as constants, built once. The kernels of the library (`scalS`, `gerS`, `Update.fmaSum`)
are in `NumLean/Kernel/Lib/Update.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Examples

open NumLean.KernelLang NumLean.Tensor

/-- `y[yo + i ys] := a * x[xo + i xs] + y[yo + i ys]` for the work items `i`, fused. Buffers: `y`, then `x`. -/
def axpyS : StoreKernel where
  sig := { params := [.real, .int, .int, .int, .int], bufs := [.real, .real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there (.there .here)))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there .here)))))))))
  val := (kernel% (slot loc : int) (a : real) (xo xs yo ys : int) [y, x] => return fma(a, x[xo + gid * xs], y[loc])).body

/-- `y[yo + i ys] := y[yo + i ys] * x[xo + i xs]`. Buffers: `y`, then `x`. -/
def mulS : StoreKernel where
  sig := { params := [.int, .int, .int, .int], bufs := [.real, .real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there .here))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there .here))))))))
  val := (kernel% (slot loc : int) (xo xs yo ys : int) [y, x] => return y[loc] * x[xo + gid * xs]).body

/-- `d[t + i ts] := a * d[s + i ss] + d[t + i ts]`, fused: source and destination are entries of the one buffer
`d`. -/
def axpySelfS : StoreKernel where
  sig := { params := [.real, .int, .int, .int, .int], bufs := [.real] }
  count := .ret (.litInt 1)
  -- the destination `t + gid * ts`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there (.there .here)))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there .here)))))))))
  val := (kernel% (slot loc : int) (a : real) (so ss dt ts : int) [d] => return fma(a, d[so + gid * ss], d[loc])).body

/-- **The matrix-vector product in place**: `y[yo + i ys] := alpha * (∑ₖ A[ao + i ar + k ac] * x[xo + k xs]) +
beta * y[yo + i ys]` for the rows `i`; `K` is the number of columns, the sum is a fused fold in the order of `k`
and the result one more fused multiply-add. Buffers: `y`, `A`, `x`. -/
def gemvS : StoreKernel where
  sig := { params := [.real, .real, .int, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .real, .real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))
  val := (kernel% (slot loc : int) (alpha beta : real) (K ao ar ac xo xs yo ys : int) [y, A, x] =>
    let mut acc : real := 0
    for k in [0:K] do
      acc := fma(A[ao + gid * ar + k * ac], x[xo + k * xs], acc)
    return fma(alpha, acc, beta * y[loc])).body

/-! ### The kernels, built once -/

/-- **The kernel of `axpyS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def axpyS.built : Kernel := axpyS.toKernel

/-- **The kernel of `mulS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def mulS.built : Kernel := mulS.toKernel

/-- **The kernel of `axpySelfS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def axpySelfS.built : Kernel := axpySelfS.toKernel

/-- **The kernel of `gemvS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def gemvS.built : Kernel := gemvS.toKernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### `axpyS` -/

theorem Update.Lemmas.axpyS_countAt (a : R) (xo xs yo ys : Int) (y x : BufView R .real) (n i : Nat) :
    axpyS.countAt (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n i = 1 := by
  simp [axpyS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Lemmas.axpyS_destAt (a : R) (xo xs yo ys : Int) (y x : BufView R .real) (n i s : Nat) :
    axpyS.destAt (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n i s = yo + (i : Int) * ys := by
  simp [axpyS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a work item of `axpyS` stores**: `a * x[xo + i xs] + y[yo + i ys]`, fused. -/
theorem Update.Lemmas.axpyS_valAt (a : R) (xo xs yo ys : Int) (y x : BufView R .real) (n i s : Nat) :
    axpyS.valAt (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n i s
      = ROps.fma a (x.read (xo + (i : Int) * xs)) (y.read (yo + (i : Int) * ys)) := by
  simp only [axpyS, StoreKernel.valAt, sctx, vctx, Env.pre, Body.eval, Expr.eval, Env.get, IBin.eval]
  rfl

/-- **`axpyS` is independent** when different work items have different destinations (an injective layout of the
destination). -/
theorem Update.Lemmas.axpyS_independent_of_inj (a : R) (xo xs yo ys : Int) (y x : BufView R .real) (n m : Nat)
    (hinj : ∀ i i' : Nat, i < n → i' < n → yo + (i : Int) * ys = yo + (i' : Int) * ys → i = i') :
    axpyS.Independent (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [axpyS_countAt] at hs hs'
  rw [axpyS_destAt, axpyS_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`axpyS` is independent** when the stride of the destination is not zero. -/
theorem Update.Lemmas.axpyS_independent (a : R) (xo xs yo ys : Int) (hys : ys ≠ 0) (y x : BufView R .real)
    (n m : Nat) : axpyS.Independent (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n m :=
  axpyS_independent_of_inj a xo xs yo ys y x n m fun _ _ _ _ h => NumLean.KernelLang.Update.Lemmas.affine_inj hys h

/-- **`axpyS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.axpyS_inPlace (a : R) (xo xs yo ys : Int) (y x : BufView R .real) (n : Grid) (m : Nat) :
    axpyS.InPlace (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n m 0 := by
  inplace_of_own axpyS

/-! ### `mulS` -/

theorem Update.Lemmas.mulS_countAt (xo xs yo ys : Int) (y x : BufView R .real) (n i : Nat) :
    mulS.countAt (R := R) (xo, (xs, (yo, (ys, ())))) (y, (x, ())) n i = 1 := by
  simp [mulS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Lemmas.mulS_destAt (xo xs yo ys : Int) (y x : BufView R .real) (n i s : Nat) :
    mulS.destAt (R := R) (xo, (xs, (yo, (ys, ())))) (y, (x, ())) n i s = yo + (i : Int) * ys := by
  simp [mulS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **`mulS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.mulS_inPlace (xo xs yo ys : Int) (y x : BufView R .real) (n : Grid) (m : Nat) :
    mulS.InPlace (R := R) (xo, (xs, (yo, (ys, ())))) (y, (x, ())) n m 0 := by
  inplace_of_own mulS

/-! ### `axpySelfS` -/

theorem Update.Lemmas.axpySelfS_countAt (a : R) (so ss dt ts : Int) (d : BufView R .real) (n i : Nat) :
    axpySelfS.countAt (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n i = 1 := by
  simp [axpySelfS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Lemmas.axpySelfS_destAt (a : R) (so ss dt ts : Int) (d : BufView R .real) (n i s : Nat) :
    axpySelfS.destAt (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n i s = dt + (i : Int) * ts := by
  simp [axpySelfS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a work item of `axpySelfS` stores**: `a * d[so + i ss] + d[dt + i ts]`, fused. -/
theorem Update.Lemmas.axpySelfS_valAt (a : R) (so ss dt ts : Int) (d : BufView R .real) (n i s : Nat) :
    axpySelfS.valAt (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n i s
      = ROps.fma a (d.read (so + (i : Int) * ss)) (d.read (dt + (i : Int) * ts)) := by
  simp only [axpySelfS, StoreKernel.valAt, sctx, vctx, Env.pre, Body.eval, Expr.eval, Env.get, IBin.eval]
  rfl

theorem Update.Lemmas.axpySelfS_independent (a : R) (so ss dt ts : Int) (hts : ts ≠ 0) (d : BufView R .real)
    (n m : Nat) : axpySelfS.Independent (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [axpySelfS_countAt] at hs hs'
  rw [axpySelfS_destAt, axpySelfS_destAt] at he
  exact ⟨NumLean.KernelLang.Update.Lemmas.affine_inj hts he, by omega⟩

/-- **`axpySelfS` may store into the buffer it reads** when no source is a destination: a work item loads its
own destination, and its source, which nobody stores to. -/
theorem Update.Lemmas.axpySelfS_inPlace (a : R) (so ss dt ts : Int) (d : BufView R .real) (n m : Nat)
    (hdisj : ∀ i i' : Nat, i < n → i' < n → so + (i : Int) * ss ≠ dt + (i' : Int) * ts) :
    axpySelfS.InPlace (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_dests _ _ _ _ _ _ fun i hi => ?_
  refine ⟨by simp [axpySelfS, Body.Loads, Expr.Loads], trivial, fun s _ => ⟨by simp [axpySelfS, Body.Loads, Expr.Loads], ?_⟩⟩
  -- the source is not a destination of the launch
  have hsrc : so + (i : Int) * ss ∉
      (axpySelfS.stores (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n).map Prod.fst := by
    intro hmem
    obtain ⟨i', s', hi', _, he⟩ := (StoreKernel.Lemmas.mem_dests _ _ _ _ _).mp hmem
    rw [axpySelfS_destAt] at he
    exact hdisj i i' hi hi' he.symm
  rw [axpySelfS_destAt]
  generalize (axpySelfS.stores (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n).map Prod.fst = D at hsrc ⊢
  simp only [axpySelfS]
  simp [Body.Loads, Expr.Loads, Prim.Lemmas.loads_call, EArgs.Loads, Expr.Lemmas.loads_loadN_one, Expr.eval,
    Var.idx, Env.get, vctx, Env.pre, IBin.eval]
  exact fun _ h => absurd h hsrc

/-! ### `gemvS` -/

theorem Update.Lemmas.gemvS_countAt (alpha beta : R) (K ao ar ac xo xs yo ys : Int) (y A x : BufView R .real)
    (n i : Nat) :
    gemvS.countAt (R := R) (alpha, (beta, (K, (ao, (ar, (ac, (xo, (xs, (yo, (ys, ())))))))))) (y, (A, (x, ()))) n i
      = 1 := by
  simp [gemvS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Lemmas.gemvS_destAt (alpha beta : R) (K ao ar ac xo xs yo ys : Int) (y A x : BufView R .real)
    (n i s : Nat) :
    gemvS.destAt (R := R) (alpha, (beta, (K, (ao, (ar, (ac, (xo, (xs, (yo, (ys, ())))))))))) (y, (A, (x, ()))) n i s
      = yo + (i : Int) * ys := by
  simp [gemvS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a work item of `gemvS` stores**: `alpha * (the fused sum of the row) + beta * y[yo + i ys]`, by one
more fused multiply-add. -/
theorem Update.Lemmas.gemvS_valAt (alpha beta : R) (K : Nat) (ao ar ac xo xs yo ys : Int) (y A x : BufView R .real)
    (n i s : Nat) :
    gemvS.valAt (R := R) (alpha, (beta, ((K : Int), (ao, (ar, (ac, (xo, (xs, (yo, (ys, ())))))))))) (y, (A, (x, ())))
        n i s
      = ROps.fma alpha (Update.fmaSum (fun k => A.read (ao + (i : Int) * ar + (k : Int) * ac))
          (fun k => x.read (xo + (k : Int) * xs)) K) (beta * y.read (yo + (i : Int) * ys)) := by
  simp only [gemvS, StoreKernel.valAt, sctx, vctx, Env.pre, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, IBin.eval, RBin.eval,
    ssig, Prim.Lemmas.eval_call, EArgs.eval, Expr.loadN, Bufs.get, Lib.fma]
  rw [NumLean.KernelLang.Lemmas.forLoop_fold_fst, Int.sub_zero, Int.toNat_natCast]
  exact congrArg (fun t => ROps.fma alpha t _) (NumLean.KernelLang.Update.Lemmas.forLoop_fmaSum _ _ K)

theorem Update.Lemmas.gemvS_independent (alpha beta : R) (K ao ar ac xo xs yo ys : Int) (hys : ys ≠ 0)
    (y A x : BufView R .real) (n m : Nat) :
    gemvS.Independent (R := R) (alpha, (beta, (K, (ao, (ar, (ac, (xo, (xs, (yo, (ys, ())))))))))) (y, (A, (x, ())))
      n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [gemvS_countAt] at hs hs'
  rw [gemvS_destAt, gemvS_destAt] at he
  exact ⟨NumLean.KernelLang.Update.Lemmas.affine_inj hys he, by omega⟩

/-- **`gemvS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.gemvS_inPlace (alpha beta : R) (K : Nat) (ao ar ac xo xs yo ys : Int)
    (y A x : BufView R .real) (n : Grid) (m : Nat) :
    gemvS.InPlace (R := R) (alpha, (beta, ((K : Int), (ao, (ar, (ac, (xo, (xs, (yo, (ys, ()))))))))))
      (y, (A, (x, ()))) n m 0 := by
  inplace_of_own gemvS

end NumLean.Tests.KernelLang.Examples
