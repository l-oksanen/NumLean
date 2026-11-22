module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.GemvLanesA
public import NumLean.Kernel.Lib.Internal.ReduceN
public import NumLean.Kernel.Lib.Internal.ReduceReal

/-!
# The matrix-vector product as lanes with the vector through its layout: what a group stores

* `lanes_outF_inner`, `lanes_outF`: what a group of a lane program stores when its last step stores a function
  of the value of the tree;
* `lanesStepF_writes`, `lanesBodyF_group`: the same for the general lane program `Reduce.lanesBodyF`;
* `gemvAN_group`, `outStores_gemvAN`: a group of `gemvLanesAN lg ra rx` stores, at its index, `alpha` times the
  halving tree over the lanes of its row (`Reduce.rowLaneX`), in every model;
* `gemvAN_independent`: the launch is independent, for every input and every integers;
* `rowLaneX_eq`: a lane that reads `x` where a row-major copy has the same entries is `Reduce.rowLane` of the
  copy.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- `Lemmas.lanes_out_inner` for a last step that stores a function `fin` of the value of the tree. -/
theorem Lemmas.lanes_outF_inner (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 s1 : Stmt (wsig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int) (fin : R → R)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi (fin a)] else [])
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), ∃ (a : R) (p : Int), st0.pv[v] = (a, p, (v : Int), ()))
    (hout0 : st0.out = []) :
    ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0 ∧
    (((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0).out
      = [{ τ := .real, target := .here, idx := gi, val := fin (tree lg lane lg 0) }] := by
  obtain ⟨hsz1, hpv1, hbuf1, hout1, hrf0⟩ := Lemmas.lanes_step0 lg gdims params bufs g s0 lane pval h0e h0w st0
    hsz0 hpv0 hout0
  obtain ⟨hrfL, hout2, hpv2⟩ := Lemmas.levels_inv (S := { params := ps, bufs := bs, outs := [.real] }) lg gdims params bufs g
    ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0) lane pval hsz1 hpv1 hbuf1
  have hw1 : ∀ lid : Fin (2 ^ lg), s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g ()
      ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0)).sh
        lid.val)
      ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0)).pv[lid]
      = if lid.val < 1 then [outWrite gi (fin (tree lg lane lg lid.val))] else [] := by
    intro lid
    rw [show ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g ()
      st0)).pv[lid] = ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs
      g () st0)).pv[lid.val] from rfl, hpv2 lid.val lid.isLt, h1w _ lid.val _ _ lid.isLt]
  refine ⟨⟨hrf0, hrfL, ?_, trivial⟩, ?_⟩
  · -- the last step stores to the output only
    have : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) => Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] })
        ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0)).sh
        (s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g ()
          ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0)).sh
            lid.val)
          ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g ()
            st0)).pv[lid])) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
      rw [hw1 lid]
      split <;> rfl
    show List.Nodup _
    rw [this]; exact List.nodup_nil
  · rw [Prog.Lemmas.eval_seq, Prog.Lemmas.eval_seq, Prog.Lemmas.eval_seq, Prog.Lemmas.eval_skip,
      Prog.Lemmas.out_eval_step, hout2, hout1, List.nil_append]
    have : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) => Write.toOuts (S := { params := ps, bufs := bs, outs := [.real] })
        (s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g ()
          ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0)).sh
            lid.val)
          ((levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g ()
            st0)).pv[lid]))
        = (List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
            if lid.val < 1 then [({ τ := .real, target := .here, idx := gi, val := fin (tree lg lane lg lid.val) } :
              Write R [Ty.real])] else [] := by
      refine List.flatMap_congr fun lid _ => ?_
      rw [hw1 lid]
      split <;> simp [outWrite, Write.toOuts, Var.split]
    rw [this]
    exact Lemmas.flatMap_first (fun v => [({ τ := .real, target := .here, idx := gi, val := fin (tree lg lane lg v) } :
      Write R [Ty.real])]) (2 ^ lg) (Nat.pos_of_ne_zero (by positivity))

/-- **What a group of a lane program with a last step of its own stores**: as `Lemmas.lanes_out`, for a last
step in which the first work item stores `fin` of its value at `gi` of the output: the group stores
`fin (tree lg lane lg 0)`. -/
theorem Lemmas.lanes_outF (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 s1 : Stmt (wsig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int) (fin : R → R)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi (fin a)] else [])
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st ∧
    ((Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := gi, val := fin (tree lg lane lg 0) }] := by
  rw [Prog.Lemmas.out_eval_letMut, Prog.Lemmas.out_eval_letMut]
  refine Lemmas.lanes_outF_inner lg gdims params bufs g s0 s1 lane pval gi fin h0e h0w h1w _ hsz (fun v h => ?_) hout
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact ⟨_, _, by rw [hpv v h]⟩

/-- What the last step of a lane program with a last step of its own stores. -/
theorem Lemmas.lanesStepF_writes {ps bs : List Ty}
    (fin : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real) (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (Fv : R → R)
    (hf : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      fin.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = Fv ρ.1)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepF ps bs fin).writes (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) (Fv a)] else [] := by
  simp only [lanesStepF, Stmt.writes, hf]
  simp only [Expr.eval, Env.get, Cmp.evalInt, wctx, Env.append, Lemmas.axisIndex_one]
  by_cases h : v < 1
  · have h' : ((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_true, Bool.cond_true, ite_true]; rfl
  · have h' : ¬((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_false, Bool.cond_false, ite_false]

/-- **A group of a general lane program with a last step of its own**: it stores one value to the output, at the
index of the group: `Fv` of the halving tree over the values of its `2 ^ lg` lanes, each the fold of the update
from `0`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.lanesBodyF_group (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (wsig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (fin : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (Fv : R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (hf : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      fin.eval (wctx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = Fv ρ.1)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (lanesBodyF lg ps bs cnt upd fin).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((lanesBodyF lg ps bs cnt upd fin).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := Fv (tree lg (fun v => forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0) lg 0) }] :=
  Lemmas.lanes_outF lg (ps := ps) (bs := bs) gdims params bufs g
    (lanesStepU lg ps bs cnt upd) (lanesStepF ps bs fin) _ (fun v => (g : Int) * 2 ^ lg + (v : Int)) (g : Int) Fv
    (fun sh v a p _ => Lemmas.lanesStepU_eval lg cnt upd gdims params bufs g C U hc hu sh v a p v)
    (fun sh v a p _ => Lemmas.lanesStepU_writes lg cnt upd gdims params bufs g C U hc hu sh v a p v)
    (fun sh v a p _ => Lemmas.lanesStepF_writes fin gdims params bufs g Fv hf sh v a p v) st hsz hpv hout

/-- **A group of `gemvLanesAN`**: the row of its index: it stores, there, `alpha` times the halving tree over the
lanes of the row. In every model. -/
theorem Lemmas.gemvAN_group (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G g : Nat) :
    (gemvLanesAN lg ra rx).body.RaceFree (R := R) (gemvLanesAN lg ra rx).lsize [G]
      (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () (gemvLanesAN lg ra rx).initState ∧
    (gemvLanesAN lg ra rx).evalGroup (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := alpha * tree lg (fun v => rowLaneX A x (Axes.posZ f ra 0 (2 * ra))
             (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  refine Lemmas.lanesBodyF_group lg (ps := psGemvA (3 * ra + 1 + (3 * rx + 1))) (bs := [.real, .real]) _ _ _ [G]
    (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g
    (fun v => (K - v + 2 ^ lg - 1).tdiv (2 ^ lg))
    (fun v j acc => ROps.fma (A.read (Axes.posZ f ra 0 (2 * ra) ((g : Int) * K + (v + j * 2 ^ lg))))
      (x.read (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx) (v + j * 2 ^ lg))) acc)
    (fun a => alpha * a)
    (fun sh lid ρ => rfl) (fun sh lid ρ => ?_) (fun sh lid ρ => rfl) _ rfl (fun v h => ?_) rfl
  · refine (Prim.Lemmas.eval_call Lib.fma _ _ _).trans ?_
    have hc : (gemvColA lg (3 * ra + 1 + (3 * rx + 1))).eval
        (wctx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
          (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ
        = ρ.2.2.2.1 + ρ.1 * 2 ^ lg := by
      simp only [gemvColA, Expr.eval, Env.get, IBin.eval]
    have he : (Expr.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here)))
          (gemvColA lg (3 * ra + 1 + (3 * rx + 1)))).eval
        (wctx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
          (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ
        = (g : Int) * K + (ρ.2.2.2.1 + ρ.1 * 2 ^ lg) := by
      simp only [gemvColA, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    have hget : ∀ (k : Nat) (hk : k < 3 * ra + 1 + (3 * rx + 1)),
        (Env.ints (R := R) f (3 * ra + 1 + (3 * rx + 1))).get (ivar (3 * ra + 1 + (3 * rx + 1)) k hk) = f k :=
      fun k hk => Env.Lemmas.get_ints (R := R) (3 * ra + 1 + (3 * rx + 1)) k hk f
    have ha := Expr.Lemmas.eval_posAt
      (wctx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
        (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () sh lid) ρ ra
      (3 * ra + 1 + (3 * rx + 1)) 0 (2 * ra) (by omega) (by omega) liftGemvA f hget
      (.ibin .add (.ibin .mul (.gaxis 1 0) (.param (.there .here))) (gemvColA lg (3 * ra + 1 + (3 * rx + 1))))
    have hx := Expr.Lemmas.eval_posAt
      (wctx (R := R) [G] (S := sigU (psGemvA (3 * ra + 1 + (3 * rx + 1))) [.real, .real])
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
theorem Lemmas.outStores_gemvAN (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G : Nat) :
    (gemvLanesAN lg ra rx).outStores (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), alpha * tree lg (fun v => rowLaneX A x (Axes.posZ f ra 0 (2 * ra))
            (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.gemvAN_group lg ra rx K alpha f A x G g).2]
  rfl

/-- **The launch of `gemvLanesAN` is independent**, for every input, layouts, number of rows and output size. -/
theorem Lemmas.gemvAN_independent (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G m : Nat) :
    (gemvLanesAN lg ra rx).Independent (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G]
      m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Lemmas.gemvAN_group lg ra rx K alpha f A x G g).1) ?_
  rw [Lemmas.outStores_gemvAN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **A lane that reads `x` through a layout is the lane of a row-major copy** `x'` with the same entries:
`x[Fx k] = x'[k]` for the columns `k` below `K`. -/
theorem Lemmas.rowLaneX_eq (A x x' : BufView R .real) (FA Fx : Int → Int) (K L : Nat) (row : Int) (v : Nat)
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
        rw [Lemmas.laneCount_nat K L v hv] at hk
        have h2 := Nat.div_mul_le_self (K + L - 1 - v) L
        have h3 : (k + 1) * L ≤ (K + L - 1 - v) / L * L := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      have e : (v : Int) + (0 + (k : Int)) * (L : Int) = ((v + k * L : Nat) : Int) := by push_cast; ring
      rw [e, hx _ hlt]
  exact key _ (Nat.le_refl _)

end Reduce

end NumLean.KernelLang
