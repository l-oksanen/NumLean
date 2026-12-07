/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.MapSum
public import NumLean.Kernel.Lib.Internal.MapReduce
public import NumLean.Kernel.Lib.Internal.Reduce.Lanes

/-!
# The sum of an element-wise map by lanes: what a group stores

The proofs of the theorems of `Lib/MapSumLemmas.lean`, in the namespace `MapExpr.Internal`: a group of
`sumLanesN k lg r` stores, at its index, the halving tree over its lanes, every lane the sum of the tree at the
entries of the layout at its row-major positions, from `0`, in order (`MapExpr.laneMapSumF`): the general lane
program of `Lib/Reduce.lean` (`Reduce.Internal.lanesBody_group`) with the update `acc + k(x[pos e])`
(`eval_sumUpd`, from `MapExpr.Internal.toIR_eval`).
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nparam : Nat}

variable (k : MapExpr R 1 nparam) (r : Nat) (n P : Int) (f : Nat → Int) (params : Fin nparam → R)

/-- The integer `j` of the layout is `f j`. -/
theorem Internal.get_sumInt (lid : Int) (j : Nat) (hj : j < 3 * r + 1) :
    Env.get (k.sumInt r (ivar _ j hj)) ((lid, k.sumParams r n P f params) : Env R (k.sumW r).params) = f j := by
  show (Env.append (Env.ints f (3 * r + 1)) (k.kernelParams params)).get (Var.inl (ivar _ j hj)) = f j
  rw [Env.Lemmas.get_append_inl, Env.Lemmas.get_ints]

/-- The real parameter `j` of `sumLanesN` is the parameter `j` of the tree, or its literal `j - nparam`. -/
theorem Internal.eval_sumPar (j : Nat) (hj : j < nparam + k.nlits) (c : Ctx R (k.sumW r))
    (hc : c.params = ((c.params.1, k.sumParams r n P f params) : Env R (k.sumW r).params))
    (ρ : Env R [.int, .real, .int, .int]) :
    (k.sumPar r j).eval c ρ = if h : j < nparam then params ⟨j, h⟩ else k.lits.getD (j - nparam) 0 := by
  unfold sumPar
  simp only [hj, ↓reduceDIte, Expr.eval]
  rw [hc]
  show (Env.append (Env.ints f (3 * r + 1)) (k.kernelParams params)).get (Var.inr _ (rvar _ j hj)) = _
  rw [Env.Lemmas.get_append_inr, kernelParams, Env.Internal.get_reals]

end NumLean.MapExpr

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nparam : Nat}

variable (k : MapExpr R 1 nparam) (r : Nat) (n P : Int) (f : Nat → Int) (params : Fin nparam → R)

/-- **The update of a lane of `sumLanesN`**: `acc` plus the tree at the entry of the layout at the row-major
position `g L + v + j P`. -/
theorem Internal.eval_sumUpd (lg : Nat) (G g : Nat) (x : BufView R .real) (sh : Bufs R [Ty.real]) (lid : Nat)
    (ρ : Env R [.int, .real, .int, .int]) :
    (k.sumUpd lg r).eval (stepCtx (R := R) [G] (S := Reduce.sigU (k.sumPs r) [.real]) (k.sumParams r n P f params)
        (x, ()) g () sh lid) ρ
      = ρ.2.1 + k.eval (fun _ => x.read (Axes.posZ f r 0 (2 * r)
          ((g : Int) * 2 ^ lg + ρ.2.2.2.1 + ρ.1 * P))) params := by
  show ρ.2.1 + _ = _
  congr 1
  refine Internal.toIR_eval _ ρ _ _ _ params (fun i => ?_) (fun i => ?_) k 0 (fun j h => ?_)
  · show x.read _ = _
    rw [Expr.Lemmas.eval_posAt _ _ r (3 * r + 1) 0 (2 * r) _ _ _ f
      fun j hj => Internal.get_sumInt k r n P f params lid j hj]
    congr 2
    simp only [sumEntry, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Reduce.Internal.axisIndex_one]
    rfl
  · have hi : i.val < nparam + k.nlits := by omega
    rw [Internal.eval_sumPar k r n P f params i.val hi _ rfl ρ]
    simp [i.isLt]
  · have hj : nparam + 0 + j < nparam + k.nlits := by unfold nlits at h ⊢; omega
    have hn : ¬ (nparam + 0 + j < nparam) := by omega
    rw [Internal.eval_sumPar k r n P f params _ hj _ rfl ρ]
    have e : nparam + 0 + j - nparam = j := by omega
    simp only [hn, ↓reduceDIte, e]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **A group of `sumLanesN`**: its stores to the shared array go to different locations in every step, and it
stores, at its index, the halving tree over its lanes, every lane the sum of the tree at the entries of the layout
at its row-major positions. In every model. -/
theorem Internal.sumLanesN_group (lg : Nat) (x : BufView R .real) (G g : Nat) :
    (k.sumLanesN lg r).body.RaceFree (R := R) (k.sumLanesN lg r).groupSize [G] (k.sumParams r n P f params) (x, ()) g ()
      (k.sumLanesN lg r).initState ∧
    (k.sumLanesN lg r).evalGroup (R := R) (k.sumParams r n P f params) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := Reduce.tree lg (fun v => laneMapSumF k params x (Axes.posZ f r 0 (2 * r)) n P
             ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Reduce.Internal.lanesBody_group lg (ps := k.sumPs r) (bs := [.real]) _ _ [G]
    (k.sumParams r n P f params) (x, ()) g
    (fun v => (n - ((g : Int) * 2 ^ lg + v) + P - 1).tdiv P)
    (fun v j acc => acc + k.eval (fun _ => x.read (Axes.posZ f r 0 (2 * r) ((g : Int) * 2 ^ lg + v + j * P)))
      params)
    (fun sh lid ρ => ?_) (fun sh lid ρ => Internal.eval_sumUpd k r n P f params lg G g x sh lid ρ) _ rfl
    (fun v h => ?_) rfl
  · simp only [sumCnt, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Reduce.Internal.axisIndex_one]
    rfl
  · show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
    rw [Vector.getElem_ofFn]
    show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
    rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- The stores of a launch of `sumLanesN` to the output: for every group, its sum at its index. -/
theorem Internal.outStores_sumLanesN (lg : Nat) (x : BufView R .real) (G : Nat) :
    (k.sumLanesN lg r).outStores (R := R) (k.sumParams r n P f params) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), Reduce.tree lg (fun v => laneMapSumF k params x (Axes.posZ f r 0 (2 * r)) n P
            ((g : Int) * 2 ^ lg + (v : Int))) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.sumLanesN_group k r n P f params lg x G g).2]
  rfl

/-- **The launch of `sumLanesN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Internal.sumLanesN_independent (lg : Nat) (x : BufView R .real) (G m : Nat) :
    (k.sumLanesN lg r).Independent (R := R) (k.sumParams r n P f params) (x, ()) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.sumLanesN_group k r n P f params lg x G g).1) ?_
  rw [Internal.outStores_sumLanesN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **A lane of the tree at the loads is the lane of the tensor of the tree's values**: when `y` holds at the
row-major position `e` the tree at `x[F e]`, for every `e < n`. -/
theorem Internal.laneMapSumF_eq (x y : BufView R .real) (F G : Int → Int) (nn PP : Nat) (p : Nat) (hp : p < PP)
    (hy : ∀ e : Nat, e < nn → y.read (G (e : Int)) = k.eval (fun _ => x.read (F (e : Int))) params) :
    laneMapSumF k params x F (nn : Int) (PP : Int) (p : Int) = Reduce.laneSumF y G (nn : Int) (PP : Int) (p : Int) := by
  unfold laneMapSumF Reduce.laneSumF
  have key : ∀ j : Nat, j ≤ Reduce.laneCount (nn : Int) (PP : Int) (p : Int) →
      forLoop 0 j (fun i acc => acc + k.eval (fun _ => x.read (F ((p : Int) + i * (PP : Int)))) params) 0
        = forLoop 0 j (fun i acc => acc + y.read (G ((p : Int) + i * (PP : Int)))) 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [NumLean.KernelLang.Lemmas.forLoop_succ, NumLean.KernelLang.Lemmas.forLoop_succ, ih (by omega)]
      have hlt : p + j * PP < nn := by
        rw [Reduce.Internal.laneCount_nat nn PP p hp] at hj
        have h2 := Nat.div_mul_le_self (nn + PP - 1 - p) PP
        have h3 : (j + 1) * PP ≤ (nn + PP - 1 - p) / PP * PP := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      have e : (p : Int) + (0 + (j : Int)) * (PP : Int) = ((p + j * PP : Nat) : Int) := by push_cast; ring
      rw [e, hy _ hlt]
  exact key _ (Nat.le_refl _)

end NumLean.MapExpr
