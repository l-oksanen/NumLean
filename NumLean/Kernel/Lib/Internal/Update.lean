module

public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Run.StoreKernel.RunLemmas
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.IR.KFunLemmas

/-!
# The updates in place: what they store, independence, and that they may store into what they read

For each kernel of `Lib/Update.lean`: the destination and the value of a work item in every model
(`…_destAt`, `…_valAt`), **independence** when the stride of the destination is not zero (`…_independent`), and
**`StoreKernel.InPlace`** (`…_inPlace`): the launch may store into the buffer it reads, so
`StoreKernel.runInPlace` can be called. For `axpySelfS` the sources must not be destinations.

`gemvS`, `gerS`: the same; `gerS` is independent when the layout of the matrix is injective on the work items
(`gerDest_rowMajor_inj`: the row-major layout is).

The `…_inPlace` theorems are about the loads of the three bodies (`StoreKernel.Lemmas.inPlace_of_own`, by the
tactic `inplace_of_own`): a work item loads the output only at its own destination, so they need no hypothesis
on the strides.

`Update.Lemmas.affine_inj`: positions `o + i s` with `s ≠ 0` determine `i`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Update

/-- The positions `o + i s` of a strided layout with `s ≠ 0` determine `i`. -/
theorem Lemmas.affine_inj {o s : Int} (hs : s ≠ 0) {i i' : Nat} (h : o + (i : Int) * s = o + (i' : Int) * s) :
    i = i' := by
  have h' : (i : Int) * s = (i' : Int) * s := by omega
  exact_mod_cast Int.eq_of_mul_eq_mul_right hs h'

end Update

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
  simp only [axpyS, StoreKernel.valAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]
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
  axpyS_independent_of_inj a xo xs yo ys y x n m fun _ _ _ _ h => affine_inj hys h

/-- **`axpyS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.axpyS_inPlace (a : R) (xo xs yo ys : Int) (y x : BufView R .real) (n : Grid) (m : Nat) :
    axpyS.InPlace (R := R) (a, (xo, (xs, (yo, (ys, ()))))) (y, (x, ())) n m 0 := by
  inplace_of_own axpyS

/-! ### `scalS` -/

theorem Update.Lemmas.scalS_countAt (a : R) (yo ys : Int) (y : BufView R .real) (n i : Nat) :
    scalS.countAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i = 1 := by
  simp [scalS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Lemmas.scalS_destAt (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.destAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = yo + (i : Int) * ys := by
  simp [scalS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]

/-- **What a work item of `scalS` stores**: `a * y[yo + i ys]`. -/
theorem Update.Lemmas.scalS_valAt (a : R) (yo ys : Int) (y : BufView R .real) (n i s : Nat) :
    scalS.valAt (R := R) (a, (yo, (ys, ()))) (y, ()) n i s = a * y.read (yo + (i : Int) * ys) := by
  simp only [scalS, StoreKernel.valAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval]
  rfl

/-- **`scalS` is independent** when the stride of the destination is not zero. (Proof obligation of
`Ops.scalAll`.) -/
theorem Update.Lemmas.scalS_independent (a : R) (yo ys : Int) (hys : ys ≠ 0) (y : BufView R .real) (n m : Nat) :
    scalS.Independent (R := R) (a, (yo, (ys, ()))) (y, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [scalS_countAt] at hs hs'
  rw [scalS_destAt, scalS_destAt] at he
  exact ⟨affine_inj hys he, by omega⟩

/-- **`scalS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.scalS_inPlace (a : R) (yo ys : Int) (y : BufView R .real) (n : Grid) (m : Nat) :
    scalS.InPlace (R := R) (a, (yo, (ys, ()))) (y, ()) n m 0 := by
  inplace_of_own scalS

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
  simp only [axpySelfS, StoreKernel.valAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval]
  rfl

theorem Update.Lemmas.axpySelfS_independent (a : R) (so ss dt ts : Int) (hts : ts ≠ 0) (d : BufView R .real)
    (n m : Nat) : axpySelfS.Independent (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [axpySelfS_countAt] at hs hs'
  rw [axpySelfS_destAt, axpySelfS_destAt] at he
  exact ⟨affine_inj hts he, by omega⟩

/-- **`axpySelfS` may store into the buffer it reads** when no source is a destination: a work item loads its
own destination, and its source, which nobody stores to. -/
theorem Update.Lemmas.axpySelfS_inPlace (a : R) (so ss dt ts : Int) (d : BufView R .real) (n m : Nat)
    (hdisj : ∀ i i' : Nat, i < n → i' < n → so + (i : Int) * ss ≠ dt + (i' : Int) * ts) :
    axpySelfS.InPlace (R := R) (a, (so, (ss, (dt, (ts, ()))))) (d, ()) n m 0 := by
  intro i hi
  refine ⟨by simp [axpySelfS, Body.Loads, Expr.Loads], fun s _ => ⟨by simp [axpySelfS, Body.Loads, Expr.Loads], ?_⟩⟩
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
    Var.idx, Env.get, sctx, IBin.eval]
  exact fun _ h => absurd h hsrc

/-! ### `gemvS` -/

/-- The loop of a fused sum is `Update.fmaSum`. -/
theorem Update.Lemmas.forLoop_fmaSum (f g : Int → R) (n : Nat) :
    forLoop 0 n (fun i a => ROps.fma (f i) (g i) a) (0 : R)
      = Update.fmaSum (fun k => f (k : Int)) (fun k => g (k : Int)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [NumLean.KernelLang.Lemmas.forLoop_succ, ih, Int.zero_add]; rfl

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
  simp only [gemvS, StoreKernel.valAt, sctx, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, IBin.eval, RBin.eval,
    ssig, Prim.Lemmas.eval_call, EArgs.eval, Expr.loadN, Bufs.get, Lib.fma]
  rw [NumLean.KernelLang.Lemmas.forLoop_fold_fst, Int.sub_zero, Int.toNat_natCast]
  exact congrArg (fun t => ROps.fma alpha t _) (forLoop_fmaSum _ _ K)

theorem Update.Lemmas.gemvS_independent (alpha beta : R) (K ao ar ac xo xs yo ys : Int) (hys : ys ≠ 0)
    (y A x : BufView R .real) (n m : Nat) :
    gemvS.Independent (R := R) (alpha, (beta, (K, (ao, (ar, (ac, (xo, (xs, (yo, (ys, ())))))))))) (y, (A, (x, ())))
      n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [gemvS_countAt] at hs hs'
  rw [gemvS_destAt, gemvS_destAt] at he
  exact ⟨affine_inj hys he, by omega⟩

/-- **`gemvS` may store into the buffer `y` it reads**: a work item loads `y` only at its own destination. -/
theorem Update.Lemmas.gemvS_inPlace (alpha beta : R) (K : Nat) (ao ar ac xo xs yo ys : Int)
    (y A x : BufView R .real) (n : Grid) (m : Nat) :
    gemvS.InPlace (R := R) (alpha, (beta, ((K : Int), (ao, (ar, (ac, (xo, (xs, (yo, (ys, ()))))))))))
      (y, (A, (x, ()))) n m 0 := by
  inplace_of_own gemvS

/-! ### `gerS` -/

theorem Update.Lemmas.gerS_countAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real) (n i : Nat) :
    gerS.countAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i = 1 := by
  simp [gerS, StoreKernel.countAt, Body.eval, Expr.eval]

theorem Update.Lemmas.gerS_destAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n i s : Nat) :
    gerS.destAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i s
      = Update.gerDest J ao ar ac i := by
  simp [gerS, StoreKernel.destAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval, Update.gerDest]

/-- **What a work item of `gerS` stores**: `(alpha * x[row]) * y[column] + A[destination]`, fused. -/
theorem Update.Lemmas.gerS_valAt (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n i s : Nat) :
    gerS.valAt (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n i s
      = ROps.fma (alpha * x.read (xo + (i : Int).tdiv J * xs)) (y.read (yo + (i : Int).tmod J * ys))
          (A.read (Update.gerDest J ao ar ac i)) := by
  simp only [gerS, StoreKernel.valAt, sctx, Body.eval, Expr.eval, Env.get, IBin.eval, RBin.eval,
    ssig, Prim.Lemmas.eval_call, EArgs.eval, Expr.loadN, Bufs.get, Lib.fma]
  rfl

/-- **`gerS` is independent** when the layout of `A` sends different work items to different entries. -/
theorem Update.Lemmas.gerS_independent (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n m : Nat) (hinj : ∀ g g' : Nat, g < n → g' < n → gerDest J ao ar ac g = gerDest J ao ar ac g' → g = g') :
    gerS.Independent (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [gerS_countAt] at hs hs'
  rw [gerS_destAt, gerS_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`gerS` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem Update.Lemmas.gerS_inPlace (alpha : R) (J xo xs yo ys ao ar ac : Int) (A x y : BufView R .real)
    (n : Grid) (m : Nat) :
    gerS.InPlace (R := R) (alpha, (J, (xo, (xs, (yo, (ys, (ao, (ar, (ac, ()))))))))) (A, (x, (y, ()))) n m 0 := by
  inplace_of_own gerS

/-- The row-major layout of a matrix with `J` columns is injective on the work items. -/
theorem Update.Lemmas.gerDest_rowMajor_inj (J : Nat) (g g' : Nat)
    (h : gerDest (J : Int) 0 (J : Int) 1 g = gerDest (J : Int) 0 (J : Int) 1 g') : g = g' := by
  unfold gerDest at h
  have e : ∀ t : Nat, (0 : Int) + (t : Int).tdiv (J : Int) * (J : Int) + (t : Int).tmod (J : Int) * 1 = (t : Int) := by
    intro t
    have := Int.tmod_add_tdiv_mul (t : Int) (J : Int)
    omega
  rw [e, e] at h
  exact_mod_cast h

end NumLean.KernelLang
