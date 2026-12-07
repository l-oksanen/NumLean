/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Lib.Internal.Map
public import NumLean.Kernel.Lib.Internal.MapLayout
public import NumLean.Kernel.Lib.MapReduce
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The kernels of the reductions of an element-wise map: the proofs

The theorems about `MapExpr.gmapN` and `MapExpr.maxN` (`Lib/MapReduce.lean`), listed in `Lib/MapReduceLemmas.lean`:

* `gmapN_countAt`, `gmapN_destAt`, `gmapN_valAt`, `gmapN_independent`: the work item `g` stores the tree at the
  entries of the inputs at their positions, at the entry `g`; the launch is independent;
* `maxN_countAt`, `maxN_destAt`, `maxN_valAt`: the one slot of a work item, at the entry `0`, holds the left fold of
  `ROps.max` over the tree at the entries of the layout at the row-major positions `0, 1, …, count - 1`
  (`Axes.posZ` of the integers of the layout); `maxN_independent`: a launch of one work item is independent.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nvar nparam : Nat}

/-! ### The gather -/

section Gather

variable (k : MapExpr R nvar nparam) (r : Nat) (f : Nat → Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.layoutSig r).bufs) (n : Grid)

/-- A work item of `gmapN` has one slot. -/
theorem Internal.gmapN_countAt (g : Nat) : (k.gmapN r).countAt (k.layoutParams r f params) bufs n g = 1 := rfl

/-- The destination of the work item `g` of `gmapN` is `g`. -/
theorem Internal.gmapN_destAt (g s : Nat) : (k.gmapN r).destAt (k.layoutParams r f params) bufs n g s = g := rfl

/-- **What a work item of `gmapN` stores**: the tree at the entries of the inputs, each at the position of the work
item in its layout, in every model. -/
theorem Internal.gmapN_valAt (g s : Nat) :
    (k.gmapN r).valAt (k.layoutParams r f params) bufs n g s
      = k.eval (fun i => (bufs.get (rvar nvar i.val i.isLt)).read (Update.posN f r (i.val * (r + 1)) n g)) params := by
  unfold StoreKernel.valAt
  simp only [gmapN, Body.eval]
  refine Internal.toIR_eval (Γ := []) _ () _ _ _ params (fun i => ?_) (fun i => ?_) k 0 (fun j h => ?_)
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

/-- **`gmapN` is independent**: every work item stores at its own entry. -/
theorem Internal.gmapN_independent (m : Nat) : (k.gmapN r).Independent (k.layoutParams r f params) bufs n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [Internal.gmapN_countAt] at hs hs'
  rw [Internal.gmapN_destAt, Internal.gmapN_destAt] at he
  exact ⟨by exact_mod_cast he, by omega⟩

end Gather

/-! ### The fold of the maximum -/

section Max

variable (k : MapExpr R 1 nparam) (r : Nat) (f : Nat → Int) (count : Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.foldSig r).bufs) (n : Grid)

/-- The integer `j` of the layout is `f j`. -/
theorem Internal.get_foldInt (s d : Int) (j : Nat) (hj : j < 3 * r + 1) :
    Env.get (k.foldInt r (ivar _ j hj)) ((s, d, k.foldParams r f count params) : Env R (ssig (k.foldSig r)).params)
      = f j := by
  show (k.foldParams r f count params).get (Var.inl (ivar _ j hj)) = f j
  unfold foldParams
  rw [Env.Lemmas.get_append_inl, Env.Lemmas.get_ints]

/-- The real parameter `j` of `maxN` is the parameter `j` of the tree, or its literal `j - nparam`. -/
theorem Internal.eval_foldPar (s d : Int) (j : Nat) (hj : j < nparam + k.nlits) {Γ : List Ty} (ρ : Env R Γ) (g : Nat) :
    (k.foldPar r j (Γ := Γ)).eval
        ({ params := (s, d, k.foldParams r f count params), bufs := bufs, gid := g, odims := n.dims } :
          Ctx R (ssig (k.foldSig r))) ρ
      = if h : j < nparam then params ⟨j, h⟩ else k.lits.getD (j - nparam) 0 := by
  unfold foldPar
  simp only [hj, ↓reduceDIte, Expr.eval]
  show (k.foldParams r f count params).get (Var.inr _ (.there (rvar _ j hj))) = _
  unfold foldParams
  rw [Env.Lemmas.get_append_inr]
  show (k.kernelParams params).get (rvar _ j hj) = _
  rw [kernelParams, Env.Internal.get_reals]

/-- **The tree at the entry at the row-major position `e` of the layout.** -/
theorem Internal.eval_foldEntry (s d : Int) {Γ : List Ty} (ρ : Env R Γ) (g : Nat)
    (e : Expr (ssig (k.foldSig r)) Γ .int) :
    (k.foldEntry r e).eval
        ({ params := (s, d, k.foldParams r f count params), bufs := bufs, gid := g, odims := n.dims } :
          Ctx R (ssig (k.foldSig r))) ρ
      = k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r)
          (e.eval ({ params := (s, d, k.foldParams r f count params), bufs := bufs, gid := g, odims := n.dims } :
            Ctx R (ssig (k.foldSig r))) ρ))) params := by
  refine Internal.toIR_eval _ ρ _ _ _ params (fun i => ?_) (fun i => ?_) k 0 (fun j h => ?_)
  · show (bufs.get .here).read _ = _
    rw [Expr.Lemmas.eval_posAt _ _ r (3 * r + 1) 0 (2 * r) _ _ _ f
      fun j hj => Internal.get_foldInt k r f count params s d j hj]
  · have hi : i.val < nparam + k.nlits := by omega
    rw [Internal.eval_foldPar k r f count params bufs n s d i.val hi ρ g]
    simp [i.isLt]
  · have hj : nparam + 0 + j < nparam + k.nlits := by unfold nlits at h ⊢; omega
    have hn : ¬ (nparam + 0 + j < nparam) := by omega
    rw [Internal.eval_foldPar k r f count params bufs n s d _ hj ρ g]
    have e : nparam + 0 + j - nparam = j := by omega
    simp only [hn, ↓reduceDIte, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A work item of `maxN` has one slot. -/
theorem Internal.maxN_countAt (g : Nat) : (k.maxN r).countAt (k.foldParams r f count params) bufs n g = 1 := rfl

/-- The destination of a work item of `maxN` is the entry `0`. -/
theorem Internal.maxN_destAt (g s : Nat) : (k.maxN r).destAt (k.foldParams r f count params) bufs n g s = 0 := rfl

/-- The loop of `maxN` is the left fold of `ROps.max`. -/
theorem Internal.forLoop_max (E : Int → R) (a : R) : ∀ N : Nat,
    (forLoop 1 N (fun i (ρ : R × Unit) => (ROps.max ρ.1 (E i), ())) (a, ())).1
      = Fin.foldl N (fun acc (j : Fin N) => ROps.max acc (E (1 + (j.val : Int)))) a
  | 0 => rfl
  | N + 1 => by
    rw [Lemmas.forLoop_succ, Fin.foldl_succ_last]
    show ROps.max (forLoop 1 N _ (a, ())).1 _ = _
    rw [Internal.forLoop_max E a N]
    rfl

/-- **The body of a fold of the maximum**: `acc := E(0)`, then `acc := max(acc, E(e))` for `e = 1, …, count - 1`,
returns the left fold of `ROps.max` over `F 0, F 1, …`. -/
theorem Internal.eval_maxBody {S : Sig} (c : Ctx R S)
    (E : {Γ : List Ty} → Expr S Γ .int → Expr S Γ .real) (F : Int → R)
    (hE : ∀ {Γ : List Ty} (ρ : Env R Γ) (e : Expr S Γ .int), (E e).eval c ρ = F (e.eval c ρ))
    (cnt : Expr S [.real] .int) (N : Int) (hcnt : ∀ ρ : Env R [.real], cnt.eval c ρ = N) :
    (Body.letMut (E (.litInt 0)) (Body.seq (Stmt.forRange (.litInt 1) cnt
      (.assign (.there .here) (.rbin .max (.var (.there .here)) (E (.var .here))))) (.ret (.var .here)))).eval c ()
      = Fin.foldl (N - 1).toNat (fun acc (j : Fin (N - 1).toNat) => ROps.max acc (F (1 + (j.val : Int)))) (F 0) := by
  show Env.get .here (Stmt.eval c (Stmt.forRange (.litInt 1) cnt _) ((E (Γ := []) (.litInt 0)).eval c (), ())) = _
  simp only [Stmt.eval]
  rw [hcnt, hE]
  simp only [Expr.eval, hE, RBin.eval, Env.set, Env.get]
  show (forLoop 1 (N - 1).toNat (fun i (ρ : R × Unit) => (ROps.max ρ.1 (F i), ())) (F 0, ())).1 = _
  exact Internal.forLoop_max F (F 0) _

/-- **What the work item of `maxN` stores**: the left fold of `ROps.max` over the tree at the entries of the layout
at the row-major positions `0, 1, …, count - 1`, from the first one. -/
theorem Internal.maxN_valAt (g s : Nat) :
    (k.maxN r).valAt (k.foldParams r f count params) bufs n g s
      = Fin.foldl (count - 1).toNat
          (fun acc (j : Fin (count - 1).toNat) =>
            ROps.max acc (k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) (1 + (j.val : Int)))) params))
          (k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) 0)) params) :=
  Internal.eval_maxBody _ (fun e => k.foldEntry r e)
    (fun e => k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) e)) params)
    (fun ρ e => Internal.eval_foldEntry k r f count params bufs n s 0 ρ g e) _ count fun ρ => by
      show (k.foldParams r f count params).get (Var.inr _ .here) = count
      unfold foldParams
      rw [Env.Lemmas.get_append_inr]
      rfl

/-- **`maxN` is independent** on a launch of one work item. -/
theorem Internal.maxN_independent (m : Nat) :
    (k.maxN r).Independent (k.foldParams r f count params) bufs (1 : Nat) m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' hi hs hi' hs' _ _ => ?_
  rw [Internal.maxN_countAt] at hs hs'
  change i < 1 at hi
  change i' < 1 at hi'
  exact ⟨by omega, by omega⟩

end Max

/-! ### The fold of the maximum by segments -/

section Seg

variable (k : MapExpr R 1 nparam) (r : Nat) (f : Nat → Int) (count len : Int) (params : Fin nparam → R)
  (bufs : Bufs R (k.segSig r).bufs) (n : Grid)

/-- The integer `j` of the layout is `f j`. -/
theorem Internal.get_segInt (s d : Int) (j : Nat) (hj : j < 3 * r + 1) :
    Env.get (k.segInt r (ivar _ j hj)) ((s, d, k.segParams r f count len params) : Env R (ssig (k.segSig r)).params)
      = f j := by
  show (k.segParams r f count len params).get (Var.inl (ivar _ j hj)) = f j
  unfold segParams
  rw [Env.Lemmas.get_append_inl, Env.Lemmas.get_ints]

/-- The real parameter `j` of `maxSegN` is the parameter `j` of the tree, or its literal `j - nparam`. -/
theorem Internal.eval_segPar (s d : Int) (j : Nat) (hj : j < nparam + k.nlits) {Γ : List Ty} (ρ : Env R Γ) (g : Nat) :
    (k.segPar r j (Γ := Γ)).eval
        ({ params := (s, d, k.segParams r f count len params), bufs := bufs, gid := g, odims := n.dims } :
          Ctx R (ssig (k.segSig r))) ρ
      = if h : j < nparam then params ⟨j, h⟩ else k.lits.getD (j - nparam) 0 := by
  unfold segPar
  simp only [hj, ↓reduceDIte, Expr.eval]
  show (k.segParams r f count len params).get (Var.inr _ (.there (.there (rvar _ j hj)))) = _
  unfold segParams
  rw [Env.Lemmas.get_append_inr]
  show (k.kernelParams params).get (rvar _ j hj) = _
  rw [kernelParams, Env.Internal.get_reals]

/-- **The tree at the entry `g C + e` of the layout.** -/
theorem Internal.eval_segEntry (s d : Int) {Γ : List Ty} (ρ : Env R Γ) (g : Nat)
    (e : Expr (ssig (k.segSig r)) Γ .int) :
    (k.segEntry r e).eval
        ({ params := (s, d, k.segParams r f count len params), bufs := bufs, gid := g, odims := n.dims } :
          Ctx R (ssig (k.segSig r))) ρ
      = k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) ((g : Int) * len
          + e.eval ({ params := (s, d, k.segParams r f count len params), bufs := bufs, gid := g, odims := n.dims } :
            Ctx R (ssig (k.segSig r))) ρ))) params := by
  refine Internal.toIR_eval _ ρ _ _ _ params (fun i => ?_) (fun i => ?_) k 0 (fun j h => ?_)
  · show (bufs.get .here).read _ = _
    rw [Expr.Lemmas.eval_posAt _ _ r (3 * r + 1) 0 (2 * r) _ _ _ f
      fun j hj => Internal.get_segInt k r f count len params s d j hj]
    congr 2
    show (g : Int) * (k.segParams r f count len params).get (Var.inr _ (.there .here)) + _ = _
    unfold segParams
    rw [Env.Lemmas.get_append_inr]
    rfl
  · have hi : i.val < nparam + k.nlits := by omega
    rw [Internal.eval_segPar k r f count len params bufs n s d i.val hi ρ g]
    simp [i.isLt]
  · have hj : nparam + 0 + j < nparam + k.nlits := by unfold nlits at h ⊢; omega
    have hn : ¬ (nparam + 0 + j < nparam) := by omega
    rw [Internal.eval_segPar k r f count len params bufs n s d _ hj ρ g]
    have e : nparam + 0 + j - nparam = j := by omega
    simp only [hn, ↓reduceDIte, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- A work item of `maxSegN` has one slot. -/
theorem Internal.maxSegN_countAt (g : Nat) :
    (k.maxSegN r).countAt (k.segParams r f count len params) bufs n g = 1 := rfl

/-- The destination of the work item `g` of `maxSegN` is `g`. -/
theorem Internal.maxSegN_destAt (g s : Nat) :
    (k.maxSegN r).destAt (k.segParams r f count len params) bufs n g s = g := rfl

/-- **What the work item `g` of `maxSegN` stores**: the left fold of `ROps.max` over the tree at the entries of the
layout at the row-major positions `g C, g C + 1, …` of its segment (`min C (count - g C)` of them). -/
theorem Internal.maxSegN_valAt (g s : Nat) :
    (k.maxSegN r).valAt (k.segParams r f count len params) bufs n g s
      = Fin.foldl (Min.min len (count - (g : Int) * len) - 1).toNat
          (fun acc (j : Fin (Min.min len (count - (g : Int) * len) - 1).toNat) =>
            ROps.max acc (k.eval (fun _ => (bufs.get .here).read
              (Axes.posZ f r 0 (2 * r) ((g : Int) * len + (1 + (j.val : Int))))) params))
          (k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) ((g : Int) * len + 0))) params) :=
  Internal.eval_maxBody _ (fun e => k.segEntry r e)
    (fun e => k.eval (fun _ => (bufs.get .here).read (Axes.posZ f r 0 (2 * r) ((g : Int) * len + e))) params)
    (fun ρ e => Internal.eval_segEntry k r f count len params bufs n s g ρ g e)
    (.ibin .min (.param (k.segLen r)) (.ibin .sub (.param (k.segCount r)) (segBase (.param (k.segLen r)))))
    (Min.min len (count - (g : Int) * len)) fun ρ => by
      show IBin.eval .min ((k.segParams r f count len params).get (Var.inr _ (.there .here)))
          (IBin.eval .sub ((k.segParams r f count len params).get (Var.inr _ .here))
            (IBin.eval .mul (g : Int) ((k.segParams r f count len params).get (Var.inr _ (.there .here))))) = _
      unfold segParams
      rw [Env.Lemmas.get_append_inr, Env.Lemmas.get_append_inr]
      show (if (count - (g : Int) * len) < len then (count - (g : Int) * len) else len) = _
      rw [Int.min_def]
      split <;> split <;> omega

/-- **`maxSegN` is independent**: every work item stores at its own entry. -/
theorem Internal.maxSegN_independent (m : Nat) :
    (k.maxSegN r).Independent (k.segParams r f count len params) bufs n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [Internal.maxSegN_countAt] at hs hs'
  rw [Internal.maxSegN_destAt, Internal.maxSegN_destAt] at he
  exact ⟨by exact_mod_cast he, by omega⟩

end Seg

end NumLean.MapExpr
