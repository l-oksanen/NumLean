/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Internal.Reduce
public import NumLean.Kernel.Lib.Internal.Reduce.Real
public import NumLean.Kernel.Lib.Reduce.Lanes

/-!
# Reductions on a device: the proofs of the lanes through layouts

The proofs of the theorems of `Lib/Reduce/LanesLemmas.lean`, in the namespace `Reduce.Internal`:

* `lanesStep0_eval`, `lanesStep0_writes`, `lanesStep1_writes`: the steps of `sumLanesN`, whose entries are read at
  the positions `ix`, for every `ix` whose value is a function `F` of the row-major position; `posAt_eval`;
* `sumN_group`, `outStores_sumN`, `sumN_independent`: a group of `sumLanesN lg r` stores, at its index, the halving
  tree over its lane sums (`Reduce.laneSumF` with `F = Axes.posZ`: the position in the layout), in every model;
* the same for `dotLanesN` and `gemvLanesN` (from `Reduce.Internal.lanesBody_group`) and for `gemvLanesAN` (from
  `Reduce.Internal.lanesBodyF_group`); `rowLaneX_eq`: a lane that reads `x` where a row-major copy has the same
  entries is `Reduce.rowLane` of the copy.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- What the first step of a lane program over a layout computes: the lane sum. -/
theorem Internal.lanesStep0_eval (lg N : Nat)
    (ix : Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int →
      Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int) (F : Int → Int)
    (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (hix : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      (ix (laneEntry N)).eval (stepCtx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid) ρ
        = F (ρ.2.2.1 + ρ.1 * P))
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStep0 lg N ix).eval (stepCtx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid)
        (a, p, (v : Int), ())
      = (laneSumF x F n P ((g : Int) * 2 ^ lg + v), (g : Int) * 2 ^ lg + v, (v : Int), ()) := by
  simp only [lanesStep0, Stmt.eval, Expr.eval, hix]
  simp only [Env.get, Env.set, IBin.eval, RBin.eval, stepCtx, Bufs.get, Bufs.append, Env.append,
    Internal.axisIndex_one]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => acc + x.read (F (ρ.1 + i * P))) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at key ⊢
  exact key

/-- What the first step of a lane program over a layout stores: the lane sum, to the shared array. -/
theorem Internal.lanesStep0_writes (lg N : Nat)
    (ix : Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int →
      Expr (stepSig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int) (F : Int → Int)
    (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (hix : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      (ix (laneEntry N)).eval (stepCtx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid) ρ
        = F (ρ.2.2.1 + ρ.1 * P))
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStep0 lg N ix).writes (stepCtx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid)
        (a, p, (v : Int), ())
      = [bufWrite (v : Int) (laneSumF x F n P ((g : Int) * 2 ^ lg + v))] := by
  simp only [lanesStep0, Stmt.writes, Stmt.eval, Expr.eval, hix]
  simp only [Env.get, Env.set, IBin.eval, RBin.eval, stepCtx, Bufs.get, Bufs.append, Env.append,
    Internal.axisIndex_one]
  have k1 := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => acc + x.read (F (ρ.1 + i * P))) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  have k2 := NumLean.KernelLang.Lemmas.forLoop_writes_nil
    (γ := Write R (stepSig (sigN N) [Ty.real] 0).outs) 0
    ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun i (ρ : R × Int × Int × Unit) => (ρ.1 + x.read (F (ρ.2.1 + i * P)), ρ.2)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at k1 k2
  simp only [List.nil_append, Int.sub_zero]
  refine (congrArg (· ++ _) (congrArg Prod.snd k2)).trans ?_
  refine (congrArg (fun L : R × Int × Int × Unit =>
    [({ τ := .real, target := .here, idx := L.2.2.1, val := L.1 } : Write R ([Ty.real] ++ [Ty.real]))]) k1).trans ?_
  rfl

/-- What the last step of a lane program stores: the lane `0` stores its value at the index of the group. -/
theorem Internal.lanesStep1_writes (N : Nat) (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStep1 N).writes (stepCtx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid)
        (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) a] else [] :=
  Internal.lanesStepV_writes (ps := psDot N) (bs := [.real]) gdims (n, (P, Env.ints f N)) (x, ()) g sh lid a p v

/-- The position `sumLanesN` computes for the entry at a row-major position. -/
theorem Internal.posAt_eval (r : Nat) (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]) :
    (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) liftN (laneEntry (3 * r + 1))).eval
        (stepCtx (R := R) gdims (S := sigN (3 * r + 1)) (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () sh lid) ρ
      = Axes.posZ f r 0 (2 * r) (ρ.2.2.1 + ρ.1 * P) :=
  Expr.Lemmas.eval_posAt
    (stepCtx (R := R) gdims (S := sigN (3 * r + 1)) (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () sh lid) ρ r
    (3 * r + 1) 0 (2 * r) _ _ liftN f (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) _

/-- **A group of `sumLanesN`**: its stores to the shared array go to different locations in every step, and it
stores one value to the output, at the index of the group: the halving tree over the lane sums of its `2 ^ lg`
lanes, each the sum of the entries of the layout at its row-major positions. In every model. -/
theorem Internal.sumN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G g : Nat) :
    (sumLanesN lg r).body.RaceFree (R := R) (sumLanesN lg r).groupSize [G]
      (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () (sumLanesN lg r).initState ∧
    (sumLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Internal.lanes_out lg (ps := .int :: .int :: List.replicate (3 * r + 1) Ty.int) (bs := [.real]) [G]
    (n, (P, Env.ints f (3 * r + 1))) (x, ()) g
    (lanesStep0 lg (3 * r + 1) (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) liftN))
    (lanesStep1 (3 * r + 1)) _ (fun v => (g : Int) * 2 ^ lg + (v : Int)) (g : Int)
    (fun sh v a p _ => Internal.lanesStep0_eval lg _ _ _ _ n P f x g
      (fun sh lid ρ => Internal.posAt_eval r _ n P f x g sh lid ρ) sh v a p v)
    (fun sh v a p _ => Internal.lanesStep0_writes lg _ _ _ _ n P f x g
      (fun sh lid ρ => Internal.posAt_eval r _ n P f x g sh lid ρ) sh v a p v)
    (fun sh v a p _ => Internal.lanesStep1_writes _ _ n P f x g sh v a p v) _ rfl (fun v h => ?_) rfl
  show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
  rw [Vector.getElem_ofFn]
  show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
  rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- The stores of a launch of `sumLanesN` to the output: for every group, its sum at its index. -/
theorem Internal.outStores_sumN (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G : Nat) :
    (sumLanesN lg r).outStores (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.sumN_group lg r n P f x G g).2]
  rfl

/-- **The launch of `sumLanesN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Internal.sumN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G m : Nat) :
    (sumLanesN lg r).Independent (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.sumN_group lg r n P f x G g).1) ?_
  rw [Internal.outStores_sumN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `dotLanesN` -/

/-- **A group of `dotLanesN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes; its stores to the shared array go to different locations in every step. In every model. -/
theorem Internal.dotN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G g : Nat) :
    (dotLanesN lg r).body.RaceFree (R := R) (dotLanesN lg r).groupSize [G]
      (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () (dotLanesN lg r).initState ∧
    (dotLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
             ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Internal.lanesBody_group lg (ps := psDot (4 * r + 2)) (bs := [.real, .real]) _ _ [G]
    (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g
    (fun v => (n - ((g : Int) * 2 ^ lg + v) + P - 1).tdiv P)
    (fun v j acc => ROps.fma (x.read (Axes.posZ f r 0 (2 * r) ((g : Int) * 2 ^ lg + v + j * P)))
      (y.read (Axes.posZ f r 0 (3 * r + 1) ((g : Int) * 2 ^ lg + v + j * P))) acc)
    (fun sh lid ρ => ?_) (fun sh lid ρ => ?_) _ rfl (fun v h => ?_) rfl
  · simp only [Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
  · refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    have he : (dotEntry lg (4 * r + 2)).eval
        (stepCtx (R := R) [G] (S := sigU (psDot (4 * r + 2)) [.real, .real])
          (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () sh lid) ρ
        = (g : Int) * 2 ^ lg + ρ.2.2.2.1 + ρ.1 * P := by
      simp only [dotEntry, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    have hx := Expr.Lemmas.eval_posAt
      (stepCtx (R := R) [G] (S := sigU (psDot (4 * r + 2)) [.real, .real])
        (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () sh lid) ρ r (4 * r + 2) 0 (2 * r)
      (by omega) (by omega) liftDot f (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f)
      (dotEntry lg (4 * r + 2))
    have hy := Expr.Lemmas.eval_posAt
      (stepCtx (R := R) [G] (S := sigU (psDot (4 * r + 2)) [.real, .real])
        (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () sh lid) ρ r (4 * r + 2) 0 (3 * r + 1)
      (by omega) (by omega) liftDot f (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f)
      (dotEntry lg (4 * r + 2))
    rw [he] at hx hy
    exact congrArg₂ (fun a b => ROps.fma (x.read a) (y.read b) ρ.2.1) hx hy
  · show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
    rw [Vector.getElem_ofFn]
    show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
    rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- The stores of a launch of `dotLanesN` to the output: for every group, its value at its index. -/
theorem Internal.outStores_dotN (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G : Nat) :
    (dotLanesN lg r).outStores (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
            ((g : Int) * 2 ^ lg + (v : Int))) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.dotN_group lg r n P f x y G g).2]
  rfl

/-- **The launch of `dotLanesN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Internal.dotN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G m : Nat) :
    (dotLanesN lg r).Independent (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.dotN_group lg r n P f x y G g).1) ?_
  rw [Internal.outStores_dotN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `gemvLanesN` -/

/-- **A group of `gemvLanesN`**: the row of its index: it stores, there, the halving tree over the lanes of the
row. In every model. -/
theorem Internal.gemvN_group (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvLanesN lg r).body.RaceFree (R := R) (gemvLanesN lg r).groupSize [G]
      (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () (gemvLanesN lg r).initState ∧
    (gemvLanesN lg r).evalGroup (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Internal.lanesBody_group lg (ps := psC (3 * r + 1)) (bs := [.real, .real]) _ _ [G]
    (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
    (fun v => (K - v + 2 ^ lg - 1).tdiv (2 ^ lg))
    (fun v j acc => ROps.fma (A.read (Axes.posZ f r 0 (2 * r) ((g : Int) * K + (v + j * 2 ^ lg))))
      (x.read (v + j * 2 ^ lg)) acc)
    (fun sh lid ρ => rfl) (fun sh lid ρ => ?_) _ rfl (fun v h => ?_) rfl
  · refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    have he : (Expr.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here))) (gemvCol lg (3 * r + 1))).eval
        (stepCtx (R := R) [G] (S := sigU (psC (3 * r + 1)) [.real, .real])
          (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () sh lid) ρ
        = (g : Int) * K + (ρ.2.2.2.1 + ρ.1 * 2 ^ lg) := by
      simp only [gemvCol, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    have hx := Expr.Lemmas.eval_posAt
      (stepCtx (R := R) [G] (S := sigU (psC (3 * r + 1)) [.real, .real])
        (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () sh lid) ρ r (3 * r + 1) 0 (2 * r)
      (by omega) (by omega) liftGemv f (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f)
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here))) (gemvCol lg (3 * r + 1)))
    rw [he] at hx
    exact congrArg (fun a => ROps.fma (A.read a) (x.read (ρ.2.2.2.1 + ρ.1 * 2 ^ lg)) ρ.2.1) hx
  · show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
    rw [Vector.getElem_ofFn]
    show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
    rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- The stores of a launch of `gemvLanesN` to the output: for every row, its value at its index. -/
theorem Internal.outStores_gemvN (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvLanesN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.gemvN_group lg r K f A x G g).2]
  rfl

/-- **The launch of `gemvLanesN` is independent**, for every input, layout, number of rows and output size. -/
theorem Internal.gemvN_independent (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvLanesN lg r).Independent (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.gemvN_group lg r K f A x G g).1) ?_
  rw [Internal.outStores_gemvN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **A group of `gemvLanesAN`**: the row of its index: it stores, there, `alpha` times the halving tree over the
lanes of the row. In every model. -/
theorem Internal.gemvAN_group (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G g : Nat) :
    (gemvLanesAN lg ra rx).body.RaceFree (R := R) (gemvLanesAN lg ra rx).groupSize [G]
      (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () (gemvLanesAN lg ra rx).initState ∧
    (gemvLanesAN lg ra rx).evalGroup (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := alpha * tree lg (fun v => rowLaneX A x (Axes.posZ f ra 0 (2 * ra))
             (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Internal.lanesBodyF_group lg (ps := psGemvA (3 * ra + 1 + (3 * rx + 1))) (bs := [.real, .real]) _ _ _ [G]
    (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g
    (fun v => (K - v + 2 ^ lg - 1).tdiv (2 ^ lg))
    (fun v j acc => ROps.fma (A.read (Axes.posZ f ra 0 (2 * ra) ((g : Int) * K + (v + j * 2 ^ lg))))
      (x.read (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx) (v + j * 2 ^ lg))) acc)
    (fun a => alpha * a)
    (fun sh lid ρ => rfl) (fun sh lid ρ => ?_) (fun sh lid ρ => rfl) _ rfl (fun v h => ?_) rfl
  · refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    have hc : (gemvColA lg (3 * ra + 1 + (3 * rx + 1))).eval
        (stepCtx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
          (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ
        = ρ.2.2.2.1 + ρ.1 * 2 ^ lg := by
      simp only [gemvColA, Expr.eval, Env.get, IBin.eval]
    have he : (Expr.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here)))
          (gemvColA lg (3 * ra + 1 + (3 * rx + 1)))).eval
        (stepCtx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
          (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ
        = (g : Int) * K + (ρ.2.2.2.1 + ρ.1 * 2 ^ lg) := by
      simp only [gemvColA, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    have hget : ∀ (k : Nat) (hk : k < 3 * ra + 1 + (3 * rx + 1)),
        (Env.ints (R := R) f (3 * ra + 1 + (3 * rx + 1))).get (ivar (3 * ra + 1 + (3 * rx + 1)) k hk) = f k :=
      fun k hk => Env.Lemmas.get_ints (R := R) (3 * ra + 1 + (3 * rx + 1)) k hk f
    have ha := Expr.Lemmas.eval_posAt
      (stepCtx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
        (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ ra
      (3 * ra + 1 + (3 * rx + 1)) 0 (2 * ra) (by omega) (by omega) liftGemvA f hget
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here))) (gemvColA lg (3 * ra + 1 + (3 * rx + 1))))
    have hx := Expr.Lemmas.eval_posAt
      (stepCtx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
        (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ rx
      (3 * ra + 1 + (3 * rx + 1)) (3 * ra + 1) (3 * ra + 1 + 2 * rx) (by omega) (by omega) liftGemvA f hget
      (gemvColA lg (3 * ra + 1 + (3 * rx + 1)))
    rw [he] at ha
    rw [hc] at hx
    exact congrArg₂ (fun a b => ROps.fma (A.read a) (x.read b) ρ.2.1) ha hx
  · show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
    rw [Vector.getElem_ofFn]
    show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
    rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- The stores of a launch of `gemvLanesAN` to the output: for every row, `alpha` times its value at its index. -/
theorem Internal.outStores_gemvAN (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G : Nat) :
    (gemvLanesAN lg ra rx).outStores (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), alpha * tree lg (fun v => rowLaneX A x (Axes.posZ f ra 0 (2 * ra))
            (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.gemvAN_group lg ra rx K alpha f A x G g).2]
  rfl

/-- **The launch of `gemvLanesAN` is independent**, for every input, layouts, number of rows and output size. -/
theorem Internal.gemvAN_independent (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G m : Nat) :
    (gemvLanesAN lg ra rx).Independent (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G]
      m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.gemvAN_group lg ra rx K alpha f A x G g).1) ?_
  rw [Internal.outStores_gemvAN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **A lane that reads `x` through a layout is the lane of a row-major copy** `x'` with the same entries:
`x[Fx k] = x'[k]` for the columns `k` below `K`. -/
theorem Internal.rowLaneX_eq (A x x' : BufView R .real) (FA Fx : Int → Int) (K L : Nat) (row : Int) (v : Nat)
    (hv : v < L) (hx : ∀ k : Nat, k < K → x.read (Fx (k : Int)) = x'.read (k : Int)) :
    rowLaneX A x FA Fx (K : Int) (L : Int) row (v : Int) = rowLane A x' FA (K : Int) (L : Int) row (v : Int) := by
  unfold rowLaneX rowLane
  have key : ∀ k : Nat, k ≤ laneCount (K : Int) (L : Int) (v : Int) →
      forLoop 0 k (fun i acc => ROps.fma (A.read (FA (row * (K : Int) + ((v : Int) + i * (L : Int)))))
          (x.read (Fx ((v : Int) + i * (L : Int)))) acc) 0
        = forLoop 0 k (fun i acc => ROps.fma (A.read (FA (row * (K : Int) + ((v : Int) + i * (L : Int)))))
          (x'.read ((v : Int) + i * (L : Int))) acc) 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [NumLean.KernelLang.Lemmas.forLoop_succ, NumLean.KernelLang.Lemmas.forLoop_succ, ih (by omega)]
      have hlt : v + k * L < K := by
        rw [Internal.laneCount_nat K L v hv] at hk
        have h2 := Nat.div_mul_le_self (K + L - 1 - v) L
        have h3 : (k + 1) * L ≤ (K + L - 1 - v) / L * L := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      have e : (v : Int) + (0 + (k : Int)) * (L : Int) = ((v + k * L : Nat) : Int) := by push_cast; ring
      rw [e, hx _ hlt]
  exact key _ (Nat.le_refl _)

end Reduce

end NumLean.KernelLang
