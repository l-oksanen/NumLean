module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.UpdateN
public import NumLean.Kernel.Lib.GerN
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The rank-one update through a layout of any rank: what a work item stores

For `gerN r` with the integer parameters `f` (`f 0 = J`, then the layout of `A`): one slot per work item, at its
position in the layout (`Update.posN f r 1`), with `(alpha * u[e / J]) * v[e % J] + A[apos]` fused (`gerN_countAt`,
`gerN_destAt`, `gerN_valAt`); the launch is independent when different work items have different positions
(`gerN_independent`), and may store into `A`, with no hypothesis on the layout (`gerN_inPlace`: a work item loads
`A` only at its own destination, `StoreKernel.Lemmas.inPlace_of_own`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A work item of `gerN` has one slot. -/
theorem Update.Lemmas.gerN_countAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i : Nat) : (gerN r).countAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i = 1 := rfl

/-- The destination of a work item of `gerN`: its position in the layout of `A`. -/
theorem Update.Lemmas.gerN_destAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (i s : Nat) :
    (gerN r).destAt (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n i s = Update.posN f r 1 n i :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun k hk => Env.Lemmas.get_ints _ k hk f

/-- **What a work item of `gerN` stores**: `(alpha * u[e / J]) * v[e % J] + A[apos]`, fused. -/
theorem Update.Lemmas.gerN_valAt (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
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
theorem Update.Lemmas.gerN_independent (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (m : Nat) (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 1 n i = Update.posN f r 1 n i' → i = i') :
    (gerN r).Independent (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [gerN_countAt] at hs hs'
  rw [gerN_destAt, gerN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`gerN` may store into the buffer `A` it reads**: a work item loads `A` only at its own destination. -/
theorem Update.Lemmas.gerN_inPlace (r : Nat) (alpha : R) (f : Nat → Int) (A u v : BufView R .real) (n : Grid)
    (m : Nat) : (gerN r).InPlace (R := R) (alpha, Env.ints f (r + 2)) (A, (u, (v, ()))) n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · refine (Prim.Lemmas.loads_call _ _ _).mpr ?_
    exact ⟨⟨trivial, ⟨trivial, trivial⟩, fun h => absurd h (by simp [Var.idx])⟩,
      ⟨⟨trivial, trivial⟩, fun h => absurd h (by simp [Var.idx])⟩, ⟨trivial, fun _ => rfl⟩, trivial⟩

end NumLean.KernelLang
