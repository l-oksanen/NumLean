module

public import NumLean.Kernel.IR.Internal.SubstLemmas
public import NumLean.Kernel.Lib.GemvMatSet
public import NumLean.Kernel.Lib.Internal.GemvMat

/-!
# `alpha * A x` stored through a layout in one launch: what a group stores, the proofs

The proofs of the theorems of `Lib/GemvMatSetLemmas.lean` that are long, in the namespace `Reduce.Internal`:

* `tree_out_map`: `Reduce.Lemmas.tree_out` for a last step that stores a function `φ` of the sum of the lane `0`
  at any index;
* `chunkBodyS_group`: what a group of `Reduce.chunkBodyS` stores (as `Reduce.Lemmas.chunkBody_group`, from
  `Reduce.Lemmas.chunk_loops`, `chunk_tail` and `tree_out_map`);
* `setStep_writes`: the stores of the last step of `gemvMatSet`;
* `gemvMatSet_group`: what a group of `gemvMatSet` stores.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The halving tree and the store of the group, for a last step that stores a function of the sum.** As
`Reduce.Lemmas.tree_out`: from a state in which the work item `v` holds `lane v` and the shared array holds these
values, the levels of the tree and a last step in which the first work item stores `φ` of its sum at `gi` store
one value: `φ` of the tree of the lane values. -/
theorem Internal.tree_out_map (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s1 : Stmt (wsig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int) (φ : R → R)
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi (φ a)] else [])
    (st1 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz1 : st1.sh.1.size = 2 ^ lg)
    (hpv1 : ∀ (v : Nat) (h : v < 2 ^ lg), st1.pv[v] = (lane v, pval v, (v : Int), ()))
    (hbuf1 : ∀ v, v < 2 ^ lg → st1.sh.1.get v = lane v) (hout1 : st1.out = []) :
    ((levels lg).seq ((Prog.step s1).seq Prog.skip)).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st1 ∧
    (((levels lg).seq ((Prog.step s1).seq Prog.skip)).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st1).out
      = [{ τ := .real, target := .here, idx := gi, val := φ (tree lg lane lg 0) }] := by
  obtain ⟨hrfL, hout2, hpv2⟩ := Lemmas.levels_inv (S := { params := ps, bufs := bs, outs := [.real] }) lg gdims
    params bufs g st1 lane pval hsz1 hpv1 hbuf1
  generalize hst2 : (levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params
    bufs g () st1 = st2 at hout2 hpv2
  have hw1 : ∀ lid : Fin (2 ^ lg),
      s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh lid.val)
        st2.pv[lid]
      = if lid.val < 1 then [outWrite gi (φ (tree lg lane lg lid.val))] else [] := by
    intro lid
    rw [show st2.pv[lid] = st2.pv[lid.val] from rfl, hpv2 lid.val lid.isLt, h1w _ lid.val _ _ lid.isLt]
  refine ⟨⟨hrfL, ?_, trivial⟩, ?_⟩
  · -- the last step stores to the output only
    rw [hst2]
    have : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
        Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) st2.sh
          (s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh
            lid.val) st2.pv[lid])) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
      rw [hw1 lid]
      split <;> rfl
    show List.Nodup _
    rw [this]; exact List.nodup_nil
  · rw [Prog.Lemmas.eval_seq, Prog.Lemmas.eval_seq, Prog.Lemmas.eval_skip, hst2, Prog.Lemmas.out_eval_step, hout2,
      hout1, List.nil_append]
    have : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
        Write.toOuts (S := { params := ps, bufs := bs, outs := [.real] })
          (s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh
            lid.val) st2.pv[lid]))
        = (List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
            if lid.val < 1 then [({ τ := .real, target := .here, idx := gi, val := φ (tree lg lane lg lid.val) } :
              Write R [Ty.real])] else [] := by
      refine List.flatMap_congr fun lid _ => ?_
      rw [hw1 lid]
      split <;> simp [outWrite, Write.toOuts, Var.split]
    rw [this]
    exact Lemmas.flatMap_first (fun v => [({ τ := .real, target := .here, idx := gi, val := φ (tree lg lane lg v) } :
      Write R [Ty.real])]) (2 ^ lg) (Nat.pos_of_ne_zero (by positivity))

/-- What a group of `Reduce.chunkBodyS` stores, from the state with the private variables `(acc, p, v)`. -/
theorem Internal.chunkBodyS_inner (lg : Nat) {ps bs : List Ty} (fullF : Expr (usig (sigU ps bs) 0) [] .int)
    (sF : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (usig (sigU ps bs) 0) [] .int)
    (sG : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (s1 : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat) (gi : Int) (φ : R → R)
    (hQF : fullF.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = if v < 1 then [outWrite gi (φ a)] else [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), st0.pv[v] = ((0 : R), (0 : Int), (v : Int), ())) (hout0 : st0.out = []) :
    ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).seq
      ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).seq
        ((Prog.step (chunkTail tc sT)).seq
          ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).RaceFree
      (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0 ∧
    (((Prog.forRange (.litInt 0) fullF (Prog.step sF)).seq
      ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).seq
        ((Prog.step (chunkTail tc sT)).seq
          ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).eval
      (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0).out
      = [{ τ := .real, target := .here, idx := gi,
           val := φ (tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0) }] := by
  obtain ⟨hrf0, hrf1, hsz1, hout1, hpv1⟩ := Lemmas.chunk_loops lg fullF sF fullG sG gdims params bufs g QF QG Q U
    hQF hQG hGe hGw hcase st0 (fun _ => 0) (fun _ => 0) hsz0 hpv0
  generalize hst1 : (Prog.forRange (.litInt 0) fullG (Prog.step sG)).eval (S := sigU ps bs) (2 ^ lg) gdims params
    bufs g () ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs
      g () st0) = st1 at hsz1 hout1 hpv1
  have hlane : ∀ (v : Nat), v < 2 ^ lg →
      (bif decide (T v) then U (v : Int) Q (forLoop 0 Q.toNat (fun i acc => U (v : Int) i acc) 0)
        else forLoop 0 Q.toNat (fun i acc => U (v : Int) i acc) 0)
      = forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0 := by
    intro v h
    rw [hC v h]
    by_cases ht : T v
    · have hq : ((Q.toNat : Nat) : Int) = Q := Int.toNat_of_nonneg (hQ0 v h ht)
      rw [ite_eq_left ht, decide_eq_true ht, Bool.cond_true, NumLean.KernelLang.Lemmas.forLoop_succ, Int.zero_add, hq]
    · rw [ite_eq_right ht, decide_eq_false ht, Bool.cond_false, Nat.add_zero]
  obtain ⟨hsz2, hpv2, hbuf2, hout2, hrf2⟩ := Lemmas.chunk_tail lg gdims params bufs g (chunkTail tc sT)
    (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) (fun _ => 0) st1 hsz1 (hout1.trans hout0)
    (fun v h => by
      rw [hpv1 v h, Lemmas.chunkTail_eval, htc _ v _ _ h, hTe _ v _ _ h, ← hlane v h]
      cases decide (T v) <;> rfl)
    (fun v h => by
      rw [hpv1 v h, Lemmas.chunkTail_writes, htc _ v _ _ h, hTe _ v _ _ h, hTw _ v _ _ h, ← hlane v h]
      cases decide (T v) <;> rfl)
  obtain ⟨hrf3, hout3⟩ := Internal.tree_out_map lg (ps := ps) (bs := bs) gdims params bufs g s1
    (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) (fun _ => 0) gi φ h1w _ hsz2 hpv2 hbuf2 hout2
  refine ⟨⟨hrf0, hrf1, ?_, ?_⟩, ?_⟩
  · rw [hst1]; exact hrf2
  · rw [hst1]; exact hrf3
  · rw [Prog.Lemmas.eval_seq, Prog.Lemmas.eval_seq, Prog.Lemmas.eval_seq, hst1]
    exact hout3


/-- **What a group of `Reduce.chunkBodyS` stores.** The hypotheses on the loops and on the step after them are
those of `Reduce.Lemmas.chunkBody_group`; in the last step `s1` the lane `0`, holding the sum `a`, stores `φ a`
at `gi`. The group stores one value, at `gi`: `φ` of the halving tree over the folds of `U v` over `C v`
counters, from `0`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Internal.chunkBodyS_group (lg : Nat) {ps bs : List Ty} (fullF : Expr (usig (sigU ps bs) 0) [] .int)
    (sF : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (usig (sigU ps bs) 0) [] .int)
    (sG : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (s1 : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat) (gi : Int) (φ : R → R)
    (hQF : fullF.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = if v < 1 then [outWrite gi (φ a)] else [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (chunkBodyS lg ps bs fullF sF fullG sG tc sT s1).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((chunkBodyS lg ps bs fullF sF fullG sG tc sT s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        st).out
      = [{ τ := .real, target := .here, idx := gi,
           val := φ (tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0) }] := by
  unfold chunkBodyS
  rw [Prog.Lemmas.out_eval_letMut, Prog.Lemmas.out_eval_letMut]
  refine Internal.chunkBodyS_inner lg fullF sF fullG sG tc sT s1 gdims params bufs g QF QG Q T U C gi φ hQF hQG
    hGe hGw hcase htc hTe hTw h1w hC hQ0 _ hsz (fun v h => ?_) hout
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [hpv v h]
  rfl

/-- The stores of the last step of `gemvMatSet`: the lane `0` stores `alpha * a` at `yo + g * ys`. -/
theorem Internal.setStep_writes {bs : List Ty} (gdims : List Nat) (K : Int) (f : Nat → Int) (yo ys : Int)
    (alpha : R) (bufs : Bufs R bs) (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (setStep bs).writes
        (wctx (R := R) gdims (S := sigU psS bs) (paramsS K f yo ys alpha) bufs g ()
          sh lid) (a, p, (v : Int), ())
      = if v < 1 then [outWrite (yo + (g : Int) * ys) (alpha * a)] else [] := by
  simp only [setStep, paramsS, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, wctx, Env.append, Lemmas.axisIndex_one]
  by_cases h : v < 1
  · have h' : ((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_true, Bool.cond_true, ite_true]; rfl
  · have h' : ¬((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_false, Bool.cond_false, ite_false]

/-- **A group of `gemvMatSet`**: the row of its index: it stores one value, at `yo + g * ys`: `alpha` times the
halving tree over the lanes of the row (`Reduce.matLane`), with the integers `f 0, …, f 4` as `ao`, `ar`, `ac`,
`xo`, `xs`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Internal.gemvMatSet_group (lg : Nat) (K : Int) (f : Nat → Int) (yo ys : Int) (alpha : R)
    (A x : BufView R .real) (G g : Nat) :
    (gemvMatSet lg).body.RaceFree (R := R) (gemvMatSet lg).lsize [G]
      (paramsS K f yo ys alpha) (A, (x, ())) g () (gemvMatSet lg).initState ∧
    (gemvMatSet lg).evalGroup (R := R) (paramsS K f yo ys alpha) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := yo + (g : Int) * ys,
           val := alpha * tree lg
             (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  have hf : ∀ (k : Nat) (hk : k < 5),
      (Env.append (Γ := List.replicate 5 Ty.int) (Δ := [.int, .int, .real]) (Env.ints (R := R) f 5)
        (yo, (ys, (alpha, ())))).get (Var.inl (ivar 5 k hk)) = f k :=
    fun k hk => (Env.Lemmas.get_append_inl _ _ _).trans (Env.Lemmas.get_ints (R := R) 5 k hk f)
  refine Internal.chunkBodyS_group lg (ps := psS) (bs := [.real, .real]) _ _ _ _ _ _ _ [G]
    (paramsS K f yo ys alpha) (A, (x, ())) g _ _ (K.tdiv (2 ^ lg))
    (fun v => (v : Int) + K.tdiv (2 ^ lg) * 2 ^ lg < K)
    (fun v j a => ROps.fma (A.read (f 0 + (g : Int) * f 1 + (v + j * 2 ^ lg) * f 2))
      (x.read (f 3 + (v + j * 2 ^ lg) * f 4)) a)
    (fun v => laneCount K (2 ^ lg) (v : Int)) (yo + (g : Int) * ys) (fun a => alpha * a) rfl rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => rfl) ?_
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => rfl)
    (fun sh v a p _ => Internal.setStep_writes (bs := [.real, .real]) [G] K f yo ys alpha (A, (x, ())) g sh v a p v)
    (fun v h => (Lemmas.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Lemmas.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Lemmas.initPv lg v h) rfl
  · refine (Internal.matGen_eval liftS1 _
      (wctx (S := sigU psS [.real, .real]) (d := 1) [G] (paramsS K f yo ys alpha)
        (A, (x, ())) g (j, ()) sh v) f hf a (p, (v : Int), ())).trans ?_
    simp only [entryS1, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    rfl
  · rcases Lemmas.loop_cases 1 (fun _ => matUnit liftSU) (.param .here) (2 ^ lg)
      (uctx (R := R) (S := sigU psS [.real, .real]) [G] (paramsS K f yo ys alpha)
        (A, (x, ())) g ())
      with ⟨h1, h2⟩ | ⟨_, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · obtain ⟨hs2, hs4⟩ := Internal.matUnit_eval (Γ := []) liftSU
        (uctx (R := R) (S := sigU psS [.real, .real]) [G] (paramsS K f yo ys alpha)
          (A, (x, ())) g ()) () f hf hc
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => rfl⟩
      refine (Internal.matFast_eval liftS1 _
        (wctx (S := sigU psS [.real, .real]) (d := 1) [G] (paramsS K f yo ys alpha)
          (A, (x, ())) g (j, ()) sh v) f hf hs2 hs4 a (p, (v : Int), ())).trans ?_
      simp only [entryS1, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
      rfl
  · refine (Internal.matGen_eval liftS0 _
      (wctx (S := sigU psS [.real, .real]) (d := 0) [G] (paramsS K f yo ys alpha)
        (A, (x, ())) g () sh v) f hf a (p, (v : Int), ())).trans ?_
    simp only [entryS0, fullS0, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    rfl

end Reduce

end NumLean.KernelLang
