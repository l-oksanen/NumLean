/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.Map
public import NumLean.Kernel.Lib.MapLayout
public import NumLean.Kernel.Lib.Update.Layout
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The kernel of an element-wise map through layouts: the proofs

The theorems about `MapExpr.mapN` (`Lib/MapLayout.lean`), listed in `Lib/MapLayoutLemmas.lean`, with the integer
parameters `f` (`Env.ints`) and the parameters of the tree (`MapExpr.layoutParams`):

* `get_liftInt`, `get_liftReal`: the integer parameter `j` is `f j`, the real parameter `j` the parameter or the
  literal of the tree;
* `eval_posOf`: the position of the work item in the layout of the input `i` is `Update.posN f r (i (r + 1))`;
* `mapN_countAt`, `mapN_destAt`, `mapN_valAt`: one slot, at the position in the first layout, with the tree at the
  entries of the inputs at their positions;
* `mapN_independent`: independent when different work items have different positions in the first layout;
* `mapN_inPlace`: the launch may store into the first input, which it reads only at the destination of the slot.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nvar nparam : Nat}

omit [ROps R] in
/-- The number of the real buffer `k` of `N`. -/
theorem Internal.idx_rvar : ∀ (N k : Nat) (h : k < N), (rvar N k h).idx = k
  | _ + 1, 0, _ => rfl
  | N + 1, k + 1, h => by
    show (rvar N k (Nat.lt_of_succ_lt_succ h)).idx + 1 = k + 1
    rw [idx_rvar N k]

/-- The integer parameter `j` is `f j`. -/
theorem Internal.get_liftInt (k : MapExpr R nvar nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
    (s : Int) (d : Int) (j : Nat) (hj : j < nInts nvar r) :
    Env.get (k.liftInt r (ivar _ j hj)) ((s, d, k.layoutParams r f params) : Env R (ssig (k.layoutSig r)).params)
      = f j := by
  show (Env.append (Env.ints f (nInts nvar r)) (k.kernelParams params)).get (Var.inl (ivar _ j hj)) = f j
  rw [Env.Lemmas.get_append_inl, Env.Lemmas.get_ints]

/-- The real parameter `j` is the parameter `j` of the tree, or its literal `j - nparam`. -/
theorem Internal.get_liftReal (k : MapExpr R nvar nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
    (s : Int) (d : Int) (j : Nat) (hj : j < nparam + k.nlits) :
    Env.get (k.liftReal r (rvar _ j hj)) ((s, d, k.layoutParams r f params) : Env R (ssig (k.layoutSig r)).params)
      = if h : j < nparam then params ⟨j, h⟩ else k.lits.getD (j - nparam) 0 := by
  show (Env.append (Env.ints f (nInts nvar r)) (k.kernelParams params)).get (Var.inr _ (rvar _ j hj)) = _
  rw [Env.Lemmas.get_append_inr, kernelParams, Env.Internal.get_reals]

/-- **The position of the work item in the layout of the input `i`.** -/
theorem Internal.eval_posOf (k : MapExpr R nvar nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
    (bufs : Bufs R (k.layoutSig r).bufs) (n : Grid) (g s : Nat) (d : Int) (i : Fin nvar) :
    (k.posOf r i).eval (sctx (k.layoutParams r f params) bufs n g s d) () = Update.posN f r (i.val * (r + 1)) n g :=
  Expr.Lemmas.eval_layoutPos _ _ r _ _ _ _ f fun j hj => Internal.get_liftInt k r f params _ _ j hj

variable (k : MapExpr R (nvar + 1) nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.layoutSig r).bufs) (n : Grid)

/-- A work item of `mapN` has one slot. -/
theorem Internal.mapN_countAt (g : Nat) : (k.mapN r).countAt (k.layoutParams r f params) bufs n g = 1 := rfl

/-- The destination of a work item of `mapN`: its position in the first layout. -/
theorem Internal.mapN_destAt (g s : Nat) :
    (k.mapN r).destAt (k.layoutParams r f params) bufs n g s = Update.posN f r 0 n g := by
  have := Internal.eval_posOf k r f params bufs n g s 0 0
  rw [Fin.val_zero, Nat.zero_mul] at this
  exact this

/-- **What a work item of `mapN` stores**: the tree at the entries of the inputs, each at the position of the work
item in its layout, in every model. -/
theorem Internal.mapN_valAt (g s : Nat) :
    (k.mapN r).valAt (k.layoutParams r f params) bufs n g s
      = k.eval (fun i => (bufs.get (rvar (nvar + 1) i.val i.isLt)).read (Update.posN f r (i.val * (r + 1)) n g))
          params := by
  unfold StoreKernel.valAt
  simp only [mapN, Body.eval]
  refine Internal.toIR_eval (Γ := []) _ () _ _ _ params (fun i => ?_) (fun i => ?_) k 0 (fun j h => ?_)
  · unfold varOf
    split
    · next h0 =>
      obtain rfl : i = 0 := Fin.ext h0
      have hd := Internal.mapN_destAt k r f params bufs n g s
      unfold StoreKernel.destAt at hd
      simp only [Expr.eval, Fin.val_zero, Nat.zero_mul]
      exact congrArg _ hd
    · simp only [Expr.eval]
      exact congrArg _ (Internal.eval_posOf k r f params bufs n g s _ i)
  · have hi : i.val < nparam + k.nlits := by omega
    simp only [parOfN, hi, ↓reduceDIte, Expr.eval]
    exact (Internal.get_liftReal k r f params _ _ i.val hi).trans (by simp [i.isLt])
  · have hj : nparam + 0 + j < nparam + k.nlits := by unfold nlits at h ⊢; omega
    have hn : ¬ (nparam + 0 + j < nparam) := by omega
    simp only [parOfN, hj, ↓reduceDIte, Expr.eval]
    refine (Internal.get_liftReal k r f params _ _ _ hj).trans ?_
    have e : nparam + 0 + j - nparam = j := by omega
    simp only [hn, ↓reduceDIte, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **`mapN` is independent** when different work items have different positions in the first layout. -/
theorem Internal.mapN_independent (m : Nat)
    (hinj : ∀ i i' : Nat, i < n.n → i' < n.n → Update.posN f r 0 n i = Update.posN f r 0 n i' → i = i') :
    (k.mapN r).Independent (k.layoutParams r f params) bufs n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ he => ?_
  rw [Internal.mapN_countAt] at hs hs'
  rw [Internal.mapN_destAt, Internal.mapN_destAt] at he
  exact ⟨hinj i i' hi hi' he, by omega⟩

/-- **`mapN` may store into the first input**: a work item loads it only at its own destination. -/
theorem Internal.mapN_inPlace (m : Nat) :
    (k.mapN r).InPlace (k.layoutParams r f params) bufs n m 0 := by
  refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ (fun c => ?_) (fun _ => trivial) (fun c => ?_) (fun c => ?_)
  · trivial
  · exact Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _
  · refine Internal.toIR_loads (Γ := []) _ c () _ _ (fun i => ?_) (fun j => ?_) k 0
    · unfold varOf
      split
      · exact ⟨trivial, fun _ => rfl⟩
      · next h0 =>
        exact ⟨Expr.Lemmas.loads_layoutPos _ c _ r _ _ _ _,
          fun hb => absurd ((Internal.idx_rvar (nvar + 1) i.val i.isLt).symm.trans hb) h0⟩
    · unfold parOfN
      split <;> trivial

end NumLean.MapExpr
