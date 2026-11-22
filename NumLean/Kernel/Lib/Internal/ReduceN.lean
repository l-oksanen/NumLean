module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Internal.Reduce
public import NumLean.Kernel.Lib.ReduceN

/-!
# The sum through a layout of any rank: what a group stores

* `lanesStep0_eval`, `lanesStep0_writes`, `lanesStep1_writes`: the steps of a lane program whose entries are read
  at the positions `ix`, for every `ix` whose value is a function `F` of the row-major position;
* `sumN_group`, `outStores_sumN`: a group of `sumLanesN lg r` stores, at its index, the halving tree over its lane
  sums (`Reduce.laneSumF` with `F = Axes.posZ`: the position in the layout), in every model;
* `sumN_independent`: the launch is independent, for every input and every integers.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- What the first step of a lane program over a layout computes: the lane sum. -/
theorem Lemmas.lanesStep0_eval (lg N : Nat)
    (ix : Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int →
      Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int) (F : Int → Int)
    (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (hix : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      (ix (laneEntry N)).eval (wctx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid) ρ
        = F (ρ.2.2.1 + ρ.1 * P))
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStep0 lg N ix).eval (wctx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid)
        (a, p, (v : Int), ())
      = (laneSumF x F n P ((g : Int) * 2 ^ lg + v), (g : Int) * 2 ^ lg + v, (v : Int), ()) := by
  simp only [lanesStep0, Stmt.eval, Expr.eval, hix]
  simp only [Env.get, Env.set, IBin.eval, RBin.eval, wctx, Bufs.get, Bufs.append, Env.append,
    Lemmas.axisIndex_one]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => acc + x.read (F (ρ.1 + i * P))) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at key ⊢
  exact key

/-- What the first step of a lane program over a layout stores: the lane sum, to the shared array. -/
theorem Lemmas.lanesStep0_writes (lg N : Nat)
    (ix : Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int →
      Expr (wsig (sigN N) [Ty.real] 0) [.int, .real, .int, .int] .int) (F : Int → Int)
    (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (hix : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      (ix (laneEntry N)).eval (wctx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid) ρ
        = F (ρ.2.2.1 + ρ.1 * P))
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStep0 lg N ix).writes (wctx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid)
        (a, p, (v : Int), ())
      = [bufWrite (v : Int) (laneSumF x F n P ((g : Int) * 2 ^ lg + v))] := by
  simp only [lanesStep0, Stmt.writes, Stmt.eval, Expr.eval, hix]
  simp only [Env.get, Env.set, IBin.eval, RBin.eval, wctx, Bufs.get, Bufs.append, Env.append,
    Lemmas.axisIndex_one]
  have k1 := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => acc + x.read (F (ρ.1 + i * P))) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  have k2 := NumLean.KernelLang.Lemmas.forLoop_writes_nil
    (γ := Write R (wsig (sigN N) [Ty.real] 0).outs) 0
    ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun i (ρ : R × Int × Int × Unit) => (ρ.1 + x.read (F (ρ.2.1 + i * P)), ρ.2)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at k1 k2
  simp only [List.nil_append, Int.sub_zero]
  refine (congrArg (· ++ _) (congrArg Prod.snd k2)).trans ?_
  refine (congrArg (fun L : R × Int × Int × Unit =>
    [({ τ := .real, target := .here, idx := L.2.2.1, val := L.1 } : Write R ([Ty.real] ++ [Ty.real]))]) k1).trans ?_
  rfl

/-- What the last step of a lane program stores: the lane `0` stores its value at the index of the group. -/
theorem Lemmas.lanesStep1_writes (N : Nat) (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStep1 N).writes (wctx (R := R) gdims (S := sigN N) (n, (P, Env.ints f N)) (x, ()) g () sh lid)
        (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) a] else [] := by
  simp only [lanesStep1, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, wctx, Env.append,
    Lemmas.axisIndex_one]
  by_cases h : v < 1
  · have h' : ((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_true, Bool.cond_true, ite_true]; rfl
  · have h' : ¬((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_false, Bool.cond_false, ite_false]

/-- What the first step of a general lane program computes: the fold of the update, from `0`. -/
theorem Lemmas.lanesStepU_eval (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepU lg ps bs cnt upd).eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = (forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0, (g : Int) * 2 ^ lg + v, (v : Int), ()) := by
  simp only [lanesStepU, Stmt.eval, Expr.eval, hc, hu]
  simp only [Env.get, Env.set, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 (C (v : Int) - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => U ρ.2.1 i acc) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at key ⊢
  exact key

/-- What the first step of a general lane program stores: the lane value, to the shared array. -/
theorem Lemmas.lanesStepU_writes (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepU lg ps bs cnt upd).writes (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = [bufWrite (v : Int) (forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0)] := by
  simp only [lanesStepU, Stmt.writes, Stmt.eval, Expr.eval, hc, hu]
  simp only [Env.get, Env.set, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
  have k1 := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 (C (v : Int) - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => U ρ.2.1 i acc) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  have k2 := NumLean.KernelLang.Lemmas.forLoop_writes_nil
    (γ := Write R (wsig (sigU ps bs) [Ty.real] 0).outs) 0 (C (v : Int) - 0).toNat
    (fun i (ρ : R × Int × Int × Unit) => (U ρ.2.2.1 i ρ.1, ρ.2)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at k1 k2
  simp only [List.nil_append, Int.sub_zero]
  refine (congrArg (· ++ _) (congrArg Prod.snd k2)).trans ?_
  refine (congrArg (fun L : R × Int × Int × Unit =>
    [({ τ := .real, target := .here, idx := L.2.2.1, val := L.1 } : Write R ([Ty.real] ++ [Ty.real]))]) k1).trans ?_
  rfl

/-- What the last step of a general lane program stores. -/
theorem Lemmas.lanesStepV_writes {ps bs : List Ty} (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs)
    (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepV ps bs).writes (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) a] else [] := by
  simp only [lanesStepV, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, wctx, Env.append,
    Lemmas.axisIndex_one]
  by_cases h : v < 1
  · have h' : ((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_true, Bool.cond_true, ite_true]; rfl
  · have h' : ¬((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_false, Bool.cond_false, ite_false]

/-- **A group of a general lane program**: its stores to the shared array go to different locations in every
step, and it stores one value to the output, at the index of the group: the halving tree over the values of its
`2 ^ lg` lanes, each the fold of the update from `0`. In every model. -/
theorem Lemmas.lanesBody_group (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (lanesBody lg ps bs cnt upd).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((lanesBody lg ps bs cnt upd).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0) lg 0 }] :=
  Lemmas.lanes_out lg (ps := ps) (bs := bs) gdims params bufs g
    (lanesStepU lg ps bs cnt upd) (lanesStepV ps bs) _ (fun v => (g : Int) * 2 ^ lg + (v : Int)) (g : Int)
    (fun sh v a p _ => Lemmas.lanesStepU_eval lg cnt upd gdims params bufs g C U hc hu sh v a p v)
    (fun sh v a p _ => Lemmas.lanesStepU_writes lg cnt upd gdims params bufs g C U hc hu sh v a p v)
    (fun sh v a p _ => Lemmas.lanesStepV_writes gdims params bufs g sh v a p v) st hsz hpv hout

/-- The position `sumLanesN` computes for the entry at a row-major position. -/
theorem Lemmas.posAt_eval (r : Nat) (gdims : List Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]) :
    (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) liftN (laneEntry (3 * r + 1))).eval
        (wctx (R := R) gdims (S := sigN (3 * r + 1)) (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () sh lid) ρ
      = Axes.posZ f r 0 (2 * r) (ρ.2.2.1 + ρ.1 * P) :=
  Expr.Lemmas.eval_posAt
    (wctx (R := R) gdims (S := sigN (3 * r + 1)) (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () sh lid) ρ r
    (3 * r + 1) 0 (2 * r) _ _ liftN f (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) _

/-- **A group of `sumLanesN`**: its stores to the shared array go to different locations in every step, and it
stores one value to the output, at the index of the group: the halving tree over the lane sums of its `2 ^ lg`
lanes, each the sum of the entries of the layout at its row-major positions. In every model. -/
theorem Lemmas.sumN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G g : Nat) :
    (sumLanesN lg r).body.RaceFree (R := R) (sumLanesN lg r).lsize [G]
      (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () (sumLanesN lg r).initState ∧
    (sumLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Lemmas.lanes_out lg (ps := .int :: .int :: List.replicate (3 * r + 1) Ty.int) (bs := [.real]) [G]
    (n, (P, Env.ints f (3 * r + 1))) (x, ()) g
    (lanesStep0 lg (3 * r + 1) (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) liftN))
    (lanesStep1 (3 * r + 1)) _ (fun v => (g : Int) * 2 ^ lg + (v : Int)) (g : Int)
    (fun sh v a p _ => Lemmas.lanesStep0_eval lg _ _ _ _ n P f x g
      (fun sh lid ρ => Lemmas.posAt_eval r _ n P f x g sh lid ρ) sh v a p v)
    (fun sh v a p _ => Lemmas.lanesStep0_writes lg _ _ _ _ n P f x g
      (fun sh lid ρ => Lemmas.posAt_eval r _ n P f x g sh lid ρ) sh v a p v)
    (fun sh v a p _ => Lemmas.lanesStep1_writes _ _ n P f x g sh v a p v) _ rfl (fun v h => ?_) rfl
  show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
  rw [Vector.getElem_ofFn]
  show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
  rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- The stores of a launch of `sumLanesN` to the output: for every group, its sum at its index. -/
theorem Lemmas.outStores_sumN (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G : Nat) :
    (sumLanesN lg r).outStores (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.sumN_group lg r n P f x G g).2]
  rfl

/-- **The launch of `sumLanesN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Lemmas.sumN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G m : Nat) :
    (sumLanesN lg r).Independent (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Lemmas.sumN_group lg r n P f x G g).1) ?_
  rw [Lemmas.outStores_sumN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `dotLanesN` -/

/-- **A group of `dotLanesN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.dotN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G g : Nat) :
    (dotLanesN lg r).body.RaceFree (R := R) (dotLanesN lg r).lsize [G]
      (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () (dotLanesN lg r).initState ∧
    (dotLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
             ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Lemmas.lanesBody_group lg (ps := psDot (4 * r + 2)) (bs := [.real, .real]) _ _ [G]
    (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g
    (fun v => (n - ((g : Int) * 2 ^ lg + v) + P - 1).tdiv P)
    (fun v j acc => ROps.fma (x.read (Axes.posZ f r 0 (2 * r) ((g : Int) * 2 ^ lg + v + j * P)))
      (y.read (Axes.posZ f r 0 (3 * r + 1) ((g : Int) * 2 ^ lg + v + j * P))) acc)
    (fun sh lid ρ => ?_) (fun sh lid ρ => ?_) _ rfl (fun v h => ?_) rfl
  · simp only [Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
  · refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    have he : (dotEntry lg (4 * r + 2)).eval
        (wctx (R := R) [G] (S := sigU (psDot (4 * r + 2)) [.real, .real])
          (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () sh lid) ρ
        = (g : Int) * 2 ^ lg + ρ.2.2.2.1 + ρ.1 * P := by
      simp only [dotEntry, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    have hx := Expr.Lemmas.eval_posAt
      (wctx (R := R) [G] (S := sigU (psDot (4 * r + 2)) [.real, .real])
        (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () sh lid) ρ r (4 * r + 2) 0 (2 * r)
      (by omega) (by omega) liftDot f (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f)
      (dotEntry lg (4 * r + 2))
    have hy := Expr.Lemmas.eval_posAt
      (wctx (R := R) [G] (S := sigU (psDot (4 * r + 2)) [.real, .real])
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
theorem Lemmas.outStores_dotN (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G : Nat) :
    (dotLanesN lg r).outStores (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
            ((g : Int) * 2 ^ lg + (v : Int))) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.dotN_group lg r n P f x y G g).2]
  rfl

/-- **The launch of `dotLanesN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Lemmas.dotN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G m : Nat) :
    (dotLanesN lg r).Independent (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Lemmas.dotN_group lg r n P f x y G g).1) ?_
  rw [Lemmas.outStores_dotN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `gemvLanesN` -/

/-- **A group of `gemvLanesN`**: the row of its index: it stores, there, the halving tree over the lanes of the
row. In every model. -/
theorem Lemmas.gemvN_group (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvLanesN lg r).body.RaceFree (R := R) (gemvLanesN lg r).lsize [G]
      (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () (gemvLanesN lg r).initState ∧
    (gemvLanesN lg r).evalGroup (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Lemmas.lanesBody_group lg (ps := psGemv (3 * r + 1)) (bs := [.real, .real]) _ _ [G]
    (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
    (fun v => (K - v + 2 ^ lg - 1).tdiv (2 ^ lg))
    (fun v j acc => ROps.fma (A.read (Axes.posZ f r 0 (2 * r) ((g : Int) * K + (v + j * 2 ^ lg))))
      (x.read (v + j * 2 ^ lg)) acc)
    (fun sh lid ρ => rfl) (fun sh lid ρ => ?_) _ rfl (fun v h => ?_) rfl
  · refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    have he : (Expr.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here))) (gemvCol lg (3 * r + 1))).eval
        (wctx (R := R) [G] (S := sigU (psGemv (3 * r + 1)) [.real, .real])
          (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () sh lid) ρ
        = (g : Int) * K + (ρ.2.2.2.1 + ρ.1 * 2 ^ lg) := by
      simp only [gemvCol, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    have hx := Expr.Lemmas.eval_posAt
      (wctx (R := R) [G] (S := sigU (psGemv (3 * r + 1)) [.real, .real])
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
theorem Lemmas.outStores_gemvN (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvLanesN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.gemvN_group lg r K f A x G g).2]
  rfl

/-- **The launch of `gemvLanesN` is independent**, for every input, layout, number of rows and output size. -/
theorem Lemmas.gemvN_independent (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvLanesN lg r).Independent (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Lemmas.gemvN_group lg r K f A x G g).1) ?_
  rw [Lemmas.outStores_gemvN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

end Reduce

end NumLean.KernelLang
