module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Internal.ReduceN
public import NumLean.Kernel.Lib.ReduceChunk

/-!
# Reductions for the host: what a group stores, in every model

The proofs of the theorems about the kernels of `Lib/ReduceChunk.lean`; `Lib/ReduceChunkLemmas.lean` lists the
ones to use. All are in the namespace `Reduce.Lemmas`.

* `tree_out`: from a state in which every work item holds its lane value and the shared array holds these values,
  the halving tree and the last step store the tree of the lane values (the second half of
  `Reduce.Lemmas.lanes_out` of `Lib/Internal/Reduce.lean`, for any program before it);
* `chunk_loop`: the loop of the group: after it the work item `v` holds the fold of the update over the counters
  of the loop; `chunk_tail`: the step after it;
* `laneCount_chunk`: the number of entries of a lane is the number of whole blocks, and one more when its entry
  in the last block exists;
* `chunkBody_group`: **what a group of a lane program in the order of the host stores**: the halving tree over the
  folds of the update, each over the number of entries of its lane: the value of `Reduce.lanesBody`;
* `fastIf_eval`, `fastIf_writes`, `unitPos_eval`, `unitStride_eval`: a statement with a second form for contiguous
  layouts means its general form;
* `sumChunkN_group`, `dotChunkN_group`, `gemvChunkN_group`, with the stores of a launch (`outStores_…`) and the
  independence of a launch (`…_independent`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### The tree and the last step, from the lane values -/

/-- **The halving tree and the store of the group, from the lane values.** From a state in which the work item `v`
holds the value `lane v` and the shared array holds these values, with no store to the outputs so far, the levels
of the tree and a last step in which the first work item stores its sum at `gi` store one value: the tree of the
lane values; and the stores to the shared array go to different locations in every step. -/
theorem Lemmas.tree_out (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s1 : Stmt (wsig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int)
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi a] else [])
    (st1 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz1 : st1.sh.1.size = 2 ^ lg)
    (hpv1 : ∀ (v : Nat) (h : v < 2 ^ lg), st1.pv[v] = (lane v, pval v, (v : Int), ()))
    (hbuf1 : ∀ v, v < 2 ^ lg → st1.sh.1.get v = lane v) (hout1 : st1.out = []) :
    ((levels lg).seq ((Prog.step s1).seq Prog.skip)).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st1 ∧
    (((levels lg).seq ((Prog.step s1).seq Prog.skip)).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st1).out
      = [{ τ := .real, target := .here, idx := gi, val := tree lg lane lg 0 }] := by
  obtain ⟨hrfL, hout2, hpv2⟩ := Lemmas.levels_inv (S := { params := ps, bufs := bs, outs := [.real] }) lg gdims
    params bufs g st1 lane pval hsz1 hpv1 hbuf1
  generalize hst2 : (levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params
    bufs g () st1 = st2 at hout2 hpv2
  have hw1 : ∀ lid : Fin (2 ^ lg),
      s1.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh lid.val)
        st2.pv[lid]
      = if lid.val < 1 then [outWrite gi (tree lg lane lg lid.val)] else [] := by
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
            if lid.val < 1 then [({ τ := .real, target := .here, idx := gi, val := tree lg lane lg lid.val } :
              Write R [Ty.real])] else [] := by
      refine List.flatMap_congr fun lid _ => ?_
      rw [hw1 lid]
      split <;> simp [outWrite, Write.toOuts, Var.split]
    rw [this]
    exact Lemmas.flatMap_first (fun v => [({ τ := .real, target := .here, idx := gi, val := tree lg lane lg v } :
      Write R [Ty.real])]) (2 ^ lg) (Nat.pos_of_ne_zero (by positivity))

/-! ### The loop of the group and the step after it -/

/-- **The loop of the group over the whole blocks.** Its step is a statement `s1` that every work item runs: it
replaces the sum `a` of the work item `v` by `U v j a` in the block of the counter `j`, and stores nothing. From a
state in which the work item `v` holds `acc0 v`, after the loop over `Q` blocks it holds the fold of `U v` over
the counters `0, …, Q - 1`; the size of the shared array and the stores to the outputs are as before, and no step
stores to the shared array. -/
theorem Lemmas.chunk_loop (lg : Nat) {ps bs : List Ty} (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs)
    (g : Nat) (full : Expr (usig (sigU ps bs) 0) [] .int)
    (s1 : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (Q : Int) (U : Int → Int → R → R)
    (hQ : full.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = Q)
    (h1e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (acc0 : Nat → R) (pval : Nat → Int)
    (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), st0.pv[v] = (acc0 v, pval v, (v : Int), ())) :
    (Prog.forRange (.litInt 0) full (Prog.step s1)).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0 ∧
    ((Prog.forRange (.litInt 0) full (Prog.step s1)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
      st0).sh.1.size = 2 ^ lg ∧
    ((Prog.forRange (.litInt 0) full (Prog.step s1)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
      st0).out = st0.out ∧
    ∀ (v : Nat) (h : v < 2 ^ lg),
      ((Prog.forRange (.litInt 0) full (Prog.step s1)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        st0).pv[v] = (forLoop 0 Q.toNat (fun i acc => U (v : Int) i acc) (acc0 v), pval v, (v : Int), ()) := by
  -- the state after `k` blocks
  let P : Nat → GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int] → Prop := fun k st' =>
    st'.sh.1.size = 2 ^ lg ∧ st'.out = st0.out ∧
      ∀ (v : Nat) (h : v < 2 ^ lg),
        st'.pv[v] = (forLoop 0 k (fun i acc => U (v : Int) i acc) (acc0 v), pval v, (v : Int), ())
  have inv : ∀ k : Nat, P k
      (forLoop 0 k (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g (i, ()) st)
        st0) := by
    intro k
    refine NumLean.KernelLang.Lemmas.forLoop_inv_count P 0 k _ st0 ⟨hsz0, rfl, hpv0⟩ fun k' st' _ hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, ?_, fun v h => ?_⟩
    · exact (Prog.Lemmas.size_sh_eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g
        (Var.here : Var [Ty.real] .real) (Prog.step s1) _ st').trans h1
    · rw [Prog.Lemmas.out_eval_step, h2]
      suffices hnil : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
          Write.toOuts (S := sigU ps bs)
            (s1.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g ((0 : Int) + (k' : Int), ()) st'.sh
              lid.val) st'.pv[lid])) = [] by
        rw [hnil, List.append_nil]
      refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
      rw [show st'.pv[lid] = st'.pv[lid.val] from rfl, h3 lid.val lid.isLt, h1w _ lid.val _ _ _ lid.isLt]
      rfl
    · rw [Prog.Lemmas.pv_eval_step (S := sigU ps bs) (2 ^ lg) gdims params bufs g s1 _ st' v h, h3 v h,
        h1e _ v _ _ _ h, NumLean.KernelLang.Lemmas.forLoop_succ]
  have hev : (Prog.forRange (.litInt 0) full (Prog.step s1)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
      st0 = forLoop 0 Q.toNat
        (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g (i, ()) st) st0 := by
    show forLoop (0 : Int) ((full.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () : Int) - 0).toNat
      _ st0 = _
    rw [hQ, Int.sub_zero]
  refine ⟨?_, ?_⟩
  · -- no step of the loop stores to the shared array
    intro k _
    show ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
      Write.sharedKeys (S := sigU ps bs) _ (s1.writes _ _)).Nodup
    obtain ⟨_, _, h3⟩ := inv k
    have : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
        Write.sharedKeys (S := sigU ps bs)
          (forLoop 0 k (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g (i, ()) st)
            st0).sh
          (s1.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g ((0 : Int) + (k : Int), ())
            (forLoop 0 k (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g (i, ()) st)
              st0).sh lid.val)
            (forLoop 0 k (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g (i, ()) st)
              st0).pv[lid])) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
      rw [show (forLoop 0 k (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g (i, ())
          st) st0).pv[lid] = (forLoop 0 k (fun i st => (Prog.step s1).eval (S := sigU ps bs) (2 ^ lg) gdims params
          bufs g (i, ()) st) st0).pv[lid.val] from rfl, h3 lid.val lid.isLt, h1w _ lid.val _ _ _ lid.isLt]
      rfl
    exact this ▸ List.nodup_nil
  · rw [hev]
    exact inv Q.toNat

/-- **The step after the loop of the group.** A step `s0` in which the work item `v` comes to hold `lane v` and
stores it at `buf[v]`, from the state `st0`: after it every work item holds its lane value, the shared array holds
the lane values, nothing is stored to the outputs, and the stores go to different locations. (As
`Reduce.Lemmas.lanes_step0`, for a step whose result depends on the state before it.) -/
theorem Lemmas.chunk_tail (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 : Stmt (wsig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int)
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hout0 : st0.out = [])
    (h0e : ∀ (v : Nat) (h : v < 2 ^ lg),
      s0.eval (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh v) st0.pv[v]
        = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (v : Nat) (h : v < 2 ^ lg),
      s0.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh v)
        st0.pv[v] = [bufWrite (v : Int) (lane v)]) :
    ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g ()
      st0).sh.1.size = 2 ^ lg ∧
    (∀ v (h : v < 2 ^ lg), ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims
      params bufs g () st0).pv[v] = (lane v, pval v, (v : Int), ())) ∧
    (∀ v, v < 2 ^ lg → ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims
      params bufs g () st0).sh.1.get v = lane v) ∧
    ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g ()
      st0).out = [] ∧
    (Prog.step s0).RaceFree (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g ()
      st0 := by
  have hws0 : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
      s0.writes (wctx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh lid.val)
        st0.pv[lid])
      = (List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) => [bufWrite (lid.val : Int) (lane lid.val)] := by
    refine List.flatMap_congr fun lid _ => ?_
    rw [show st0.pv[lid] = st0.pv[lid.val] from rfl, h0w lid.val lid.isLt]
  refine ⟨?_, fun v h => ?_, fun v hv => ?_, ?_, ?_⟩
  · exact (Prog.Lemmas.size_sh_eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs
      g (Var.here : Var [Ty.real] .real) (Prog.step s0) () st0).trans hsz0
  · rw [Prog.Lemmas.pv_eval_step (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g
      s0 () st0 v h, h0e v h]
  · have := (Prog.Lemmas.get_sh_step (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs
      g s0 () st0 (Var.here : Var [Ty.real] .real) v (by show v < st0.sh.1.size; rw [hsz0]; exact hv)).2
    rw [hws0] at this
    refine this.trans (Prog.Lemmas.valueAt_of_forall _ _ _ _ (fun w hw y hy => ?_)
      ⟨bufWrite (v : Int) (lane v), ?_, ?_⟩ _)
    · obtain ⟨lid, _, hw⟩ := List.mem_flatMap.mp hw
      rw [List.mem_singleton] at hw
      subst hw
      rw [Lemmas.at?_bufWrite] at hy
      by_cases he : ((lid.val : Nat) : Int) = (v : Int)
      · have : lid.val = v := by exact_mod_cast he
        rw [ite_eq_left he] at hy
        simp only [Option.some.injEq] at hy
        rw [← hy, this]
      · rw [ite_eq_right he] at hy
        exact absurd hy (by simp)
    · exact List.mem_flatMap.mpr ⟨⟨v, hv⟩, List.mem_finRange _, List.mem_singleton.mpr rfl⟩
    · rw [Lemmas.at?_bufWrite]; simp
  · rw [Prog.Lemmas.out_eval_step, hout0, List.nil_append]
    refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
    rw [show st0.pv[lid] = st0.pv[lid.val] from rfl, h0w lid.val lid.isLt]
    simp [bufWrite, Write.toOuts, Var.split]
  · refine Lemmas.nodup_keys (2 ^ lg) _ (fun lid => ?_) (fun lid k hk => ?_)
    · show (Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) _
        (s0.writes _ st0.pv[lid.val])).Nodup
      rw [h0w lid.val lid.isLt]
      exact (Lemmas.keys_bufWrite _ _ _).1
    · have hk' : k ∈ Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) _
          (s0.writes _ st0.pv[lid.val]) := hk
      rw [h0w lid.val lid.isLt] at hk'
      exact (Lemmas.keys_bufWrite _ _ _).2 k hk'

/-- What the step `chunkTail` computes: the update once more for a work item whose condition holds. -/
theorem Lemmas.chunkTail_eval {ps bs : List Ty} (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) (c : Ctx R (wsig (sigU ps bs) [Ty.real] 0))
    (ρ : Env R [.real, .int, .int]) :
    (chunkTail tc sT).eval c ρ = bif tc.eval c ρ then sT.eval c ρ else ρ := rfl

/-- What the step `chunkTail` stores: the stores of the update, then the sum of the work item at `buf[v]`. -/
theorem Lemmas.chunkTail_writes {ps bs : List Ty}
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) (c : Ctx R (wsig (sigU ps bs) [Ty.real] 0))
    (ρ : Env R [.real, .int, .int]) :
    (chunkTail tc sT).writes c ρ
      = (bif tc.eval c ρ then sT.writes c ρ else []) ++
        [bufWrite ((bif tc.eval c ρ then sT.eval c ρ else ρ).2.2.1) ((bif tc.eval c ρ then sT.eval c ρ else ρ).1)] :=
  rfl

/-! ### The number of entries of a lane -/

/-- **The number of entries of the lane `v` of `L` lanes over `n` entries**: the number of whole blocks of `L`,
and one more when the entry of the lane in the block after them is below `n`. -/
theorem Lemmas.laneCount_chunk (n L v : Int) (hL : 0 < L) (hv0 : 0 ≤ v) (hv : v < L) :
    laneCount n L v = (n.tdiv L).toNat + (if v + n.tdiv L * L < n then 1 else 0) ∧
      (v + n.tdiv L * L < n → 0 ≤ n.tdiv L) := by
  unfold laneCount
  by_cases hn : 0 ≤ n
  · have hq0 : 0 ≤ n / L := Int.ediv_nonneg hn (le_of_lt hL)
    have hr0 : 0 ≤ n % L := Int.emod_nonneg n (ne_of_gt hL)
    have hr1 : n % L < L := Int.emod_lt_of_pos n hL
    have hdm : L * (n / L) + n % L = n := Int.mul_ediv_add_emod n L
    rw [Int.tdiv_eq_ediv_of_nonneg hn, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    refine ⟨?_, fun _ => hq0⟩
    have hmul : n / L * L = L * (n / L) := Int.mul_comm _ _
    by_cases hlt : v < n % L
    · have hc : v + n / L * L < n := by omega
      rw [ite_eq_left hc]
      have : (n - v + L - 1) / L = n / L + 1 := by
        refine ((Int.ediv_emod_unique (r := n % L - v - 1) hL).mpr ⟨?_, ?_, ?_⟩).1
        · rw [Int.mul_add]; omega
        · omega
        · omega
      rw [this]
      omega
    · have hc : ¬(v + n / L * L < n) := by omega
      rw [ite_eq_right hc]
      have : (n - v + L - 1) / L = n / L := by
        refine ((Int.ediv_emod_unique (r := n % L - v + L - 1) hL).mpr ⟨?_, ?_, ?_⟩).1
        · omega
        · omega
        · omega
      rw [this]
      omega
  · have hn' : n < 0 := by omega
    have tdn : ∀ a : Int, a ≤ 0 → a.tdiv L ≤ 0 := by
      intro a ha
      have := Int.tdiv_nonneg (a := -a) (b := L) (by omega) (le_of_lt hL)
      rw [Int.neg_tdiv] at this
      omega
    have hq : n.tdiv L ≤ 0 := tdn n (le_of_lt hn')
    have hm : n.tmod L ≤ 0 := by
      have := Int.tmod_nonneg (a := -n) L (by omega)
      rw [Int.neg_tmod] at this
      omega
    have hdm : L * n.tdiv L + n.tmod L = n := Int.mul_tdiv_add_tmod n L
    have hmul : n.tdiv L * L = L * n.tdiv L := Int.mul_comm _ _
    have hc : ¬(v + n.tdiv L * L < n) := by omega
    refine ⟨?_, fun h => absurd h hc⟩
    rw [ite_eq_right hc]
    have h1 : (n - v + L - 1).tdiv L ≤ 0 := by
      by_cases ha : 0 ≤ n - v + L - 1
      · rw [Int.tdiv_eq_ediv_of_nonneg ha, Int.ediv_eq_zero_of_lt ha (by omega)]
      · exact tdn _ (by omega)
    omega

/-! ### What a group of a lane program in the order of the host stores -/

/-- What a group of `Reduce.chunkBody` stores, from the state with the private variables `(acc, p, v)`. -/
theorem Lemmas.chunkBody_inner (lg : Nat) {ps bs : List Ty} (full : Expr (usig (sigU ps bs) 0) [] .int)
    (s1 : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat)
    (hQ : full.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = Q)
    (h1e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), st0.pv[v] = ((0 : R), (0 : Int), (v : Int), ())) (hout0 : st0.out = []) :
    ((Prog.forRange (.litInt 0) full (Prog.step s1)).seq
      ((Prog.step (chunkTail tc sT)).seq
        ((levels lg).seq ((Prog.step (lanesStepV ps bs)).seq Prog.skip)))).RaceFree
      (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0 ∧
    (((Prog.forRange (.litInt 0) full (Prog.step s1)).seq
      ((Prog.step (chunkTail tc sT)).seq
        ((levels lg).seq ((Prog.step (lanesStepV ps bs)).seq Prog.skip)))).eval
      (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0 }] := by
  obtain ⟨hrf1, hsz1, hout1, hpv1⟩ := Lemmas.chunk_loop lg gdims params bufs g full s1 Q U hQ h1e h1w st0
    (fun _ => 0) (fun _ => 0) hsz0 hpv0
  generalize hst1 : (Prog.forRange (.litInt 0) full (Prog.step s1)).eval (S := sigU ps bs) (2 ^ lg) gdims params
    bufs g () st0 = st1 at hsz1 hout1 hpv1
  -- the value of the lane `v`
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
  obtain ⟨hrf3, hout3⟩ := Lemmas.tree_out lg (ps := ps) (bs := bs) gdims params bufs g (lanesStepV ps bs)
    (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) (fun _ => 0) (g : Int)
    (fun sh v a p _ => Lemmas.lanesStepV_writes gdims params bufs g sh v a p v) _ hsz2 hpv2 hbuf2 hout2
  refine ⟨⟨hrf1, ?_, ?_⟩, ?_⟩
  · rw [hst1]; exact hrf2
  · rw [hst1]; exact hrf3
  · rw [Prog.Lemmas.eval_seq, Prog.Lemmas.eval_seq, hst1]
    exact hout3


/-- **What a group of `Reduce.chunkBody` stores.** The step of the loop replaces the sum `a` of the work item `v`
by `U v j a` for the counter `j`; the loop runs `Q` times; in the step after it the work items with `T v` run the
update for the counter `Q`. When `C v` is `Q`, and one more for the work items with `T v`, the group stores one
value at its index: the halving tree over the folds of `U v` over `C v` counters, from `0`: what a group of
`Reduce.lanesBody` stores when a lane runs `C v` iterations of `U v`. Its stores to the shared array go to
different locations in every step. In every model. -/
theorem Lemmas.chunkBody_group (lg : Nat) {ps bs : List Ty} (full : Expr (usig (sigU ps bs) 0) [] .int)
    (s1 : Stmt (wsig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (wsig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat)
    (hQ : full.eval (uctx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = Q)
    (h1e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.eval (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (wctx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (wctx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (chunkBody lg ps bs full s1 tc sT).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((chunkBody lg ps bs full s1 tc sT).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0 }] := by
  unfold chunkBody
  rw [Prog.Lemmas.out_eval_letMut, Prog.Lemmas.out_eval_letMut]
  refine Lemmas.chunkBody_inner lg full s1 tc sT gdims params bufs g Q T U C hQ h1e h1w htc hTe hTw hC hQ0 _ hsz
    (fun v h => ?_) hout
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [hpv v h]
  rfl

/-! ### A statement with a second form for contiguous layouts -/

/-- **A statement with a second form means its general form**, when the two forms compute the same whenever the
condition holds. -/
theorem Lemmas.fastIf_eval {S : Sig} {Γ : List Ty} (r : Nat) (c : r = 1 → Expr S Γ .bool)
    (fast : r = 1 → Stmt S Γ) (gen : Stmt S Γ) (ctx : Ctx R S) (ρ : Env R Γ)
    (h : ∀ hr : r = 1, (c hr).eval ctx ρ = true → (fast hr).eval ctx ρ = gen.eval ctx ρ) :
    (fastIf r c fast gen).eval ctx ρ = gen.eval ctx ρ := by
  unfold fastIf
  split
  · rename_i hr
    show (bif (c hr).eval ctx ρ then (fast hr).eval ctx ρ else gen.eval ctx ρ) = _
    cases hc : (c hr).eval ctx ρ
    · rfl
    · exact h hr hc
  · rfl

/-- A statement with a second form stores what its general form stores, when the two forms store the same
whenever the condition holds. -/
theorem Lemmas.fastIf_writes {S : Sig} {Γ : List Ty} (r : Nat) (c : r = 1 → Expr S Γ .bool)
    (fast : r = 1 → Stmt S Γ) (gen : Stmt S Γ) (ctx : Ctx R S) (ρ : Env R Γ)
    (h : ∀ hr : r = 1, (c hr).eval ctx ρ = true → (fast hr).writes ctx ρ = gen.writes ctx ρ) :
    (fastIf r c fast gen).writes ctx ρ = gen.writes ctx ρ := by
  unfold fastIf
  split
  · rename_i hr
    show (bif (c hr).eval ctx ρ then (fast hr).writes ctx ρ else gen.writes ctx ρ) = _
    cases hc : (c hr).eval ctx ρ
    · rfl
    · exact h hr hc
  · rfl

/-- The condition "the stride is `1`" holds only when the stride is `1`. -/
theorem Lemmas.unitStride_eval {S : Sig} {Γ : List Ty} (N B : Nat) (hB : B + 1 < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (ctx : Ctx R S) (ρ : Env R Γ) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), ctx.params.get (lift (ivar N k hk)) = f k)
    (h : (unitStride (Γ := Γ) N B hB lift).eval ctx ρ = true) : f (B + 1) = 1 := by
  have h' : (ctx.params.get (lift (ivar N (B + 1) hB)) == (1 : Int)) = true := h
  rw [hf] at h'
  exact eq_of_beq h'

/-- **The position in a layout over one axis with the stride `1`** is the position `Expr.posAt` computes. -/
theorem Lemmas.unitPos_eval {S : Sig} {Γ : List Ty} (r N B : Nat) (hr : r = 1) (hB : B + 1 < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (ctx : Ctx R S) (ρ : Env R Γ) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), ctx.params.get (lift (ivar N k hk)) = f k) (h1 : f (B + 1) = 1)
    (e : Expr S Γ .int) :
    (unitPos N B (by omega) lift e).eval ctx ρ = Axes.posZ f r 0 B (e.eval ctx ρ) := by
  subst hr
  show ctx.params.get (lift (ivar N B _)) + e.eval ctx ρ = _
  rw [hf]
  simp [Axes.posZ, Axes.digitZ, h1]

/-- What `acc := fma(X, Y, acc)` computes. -/
theorem Lemmas.fmaAssign_eval {S : Sig} (X Y : Expr S [.real, .int, .int] .real) (ctx : Ctx R S) (a : R)
    (ρ : Env R [.int, .int]) :
    (Stmt.assign .here (Lib.fma.call (X, Y, Expr.var .here, PUnit.unit))).eval ctx (a, ρ)
      = (ROps.fma (X.eval ctx (a, ρ)) (Y.eval ctx (a, ρ)) a, ρ) :=
  Prod.ext (Prim.Lemmas.eval_call Lib.fma _ _ _) rfl

/-! ### `sumChunkN` -/

/-- What the update of the sum computes: `acc + x[pos e]`, in both forms. -/
theorem Lemmas.sumStmt_eval {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ k (hk : k < 3 * r + 1), ctx.params.get (lift (ivar (3 * r + 1) k hk)) = f k) (a : R)
    (ρ : Env R [.int, .int]) :
    (sumStmt r lift e).eval ctx (a, ρ)
      = (a + ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (e.eval ctx (a, ρ))), ρ) := by
  have hx := Expr.Lemmas.eval_posAt ctx (a, ρ) r (3 * r + 1) 0 (2 * r) (by omega) (by omega) lift f hf e
  unfold sumStmt
  rw [Lemmas.fastIf_eval]
  · exact Prod.ext (congrArg (fun q => a + ctx.bufs.2.1.read q) hx) rfl
  · intro hr hc
    have h1 := Lemmas.unitStride_eval (Γ := [.real, .int, .int]) (3 * r + 1) (2 * r) (by omega) lift ctx (a, ρ) f hf hc
    have ux := Lemmas.unitPos_eval r (3 * r + 1) (2 * r) hr (by omega) lift ctx (a, ρ) f hf h1 e
    exact Prod.ext (congrArg (fun q => a + ctx.bufs.2.1.read q) (ux.trans hx.symm)) rfl

/-- The update of the sum stores nothing. -/
theorem Lemmas.sumStmt_writes {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d)) (ρ : Env R [.real, .int, .int]) :
    (sumStmt r lift e).writes ctx ρ = [] := by
  unfold sumStmt
  rw [Lemmas.fastIf_writes]
  · rfl
  · intro _ _; rfl

omit [ROps R] in
/-- The local indices of the work items of a group of `2 ^ lg`: the work item `v` has the index `v`. -/
theorem Lemmas.initPv (lg v : Nat) (h : v < 2 ^ lg) :
    (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = ((v : Int), ()) := by
  rw [Vector.getElem_ofFn]
  show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
  rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- **A group of `sumChunkN`**: its stores to the shared array go to different locations in every step, and it
stores one value to the output, at its index: the halving tree over the lane sums of its `2 ^ lg` lanes, the lane
`v` being the sum of the entries of the layout at the row-major positions `v, v + 2 ^ lg, …` below `n`
(`Reduce.laneSumF` with the stride `2 ^ lg`). In every model. -/
theorem Lemmas.sumChunkN_group (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G g : Nat) :
    (sumChunkN lg r).body.RaceFree (R := R) (sumChunkN lg r).lsize [G]
      (n, Env.ints f (3 * r + 1)) (x, ()) g () (sumChunkN lg r).initState ∧
    (sumChunkN lg r).evalGroup (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n (2 ^ lg) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Lemmas.chunkBody_group lg (ps := psC (3 * r + 1)) (bs := [.real]) _ _ _ _ [G]
    (n, Env.ints f (3 * r + 1)) (x, ()) g (n.tdiv (2 ^ lg)) (fun v => (v : Int) + n.tdiv (2 ^ lg) * 2 ^ lg < n)
    (fun v j a => a + x.read (Axes.posZ f r 0 (2 * r) (v + j * 2 ^ lg)))
    (fun v => laneCount n (2 ^ lg) (v : Int)) rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => Lemmas.sumStmt_writes r liftC1 _ _ _)
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => Lemmas.sumStmt_writes r liftC0 _ _ _)
    (fun v h => (Lemmas.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Lemmas.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Lemmas.initPv lg v h) rfl
  · exact Lemmas.sumStmt_eval r liftC1 _
      (wctx (S := sigU (psC (3 * r + 1)) [.real]) (d := 1) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())
  · exact Lemmas.sumStmt_eval r liftC0 _
      (wctx (S := sigU (psC (3 * r + 1)) [.real]) (d := 0) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())

/-- The stores of a launch of `sumChunkN` to the output: for every group, its sum at its index. -/
theorem Lemmas.outStores_sumChunkN (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G : Nat) :
    (sumChunkN lg r).outStores (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n (2 ^ lg) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.sumChunkN_group lg r n f x G g).2]
  rfl

/-- **The launch of `sumChunkN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Lemmas.sumChunkN_independent (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G m : Nat) :
    (sumChunkN lg r).Independent (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] m := by
  refine ⟨fun g _ => (Lemmas.sumChunkN_group lg r n f x G g).1, ?_⟩
  rw [Lemmas.outStores_sumChunkN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `dotChunkN` -/

/-- What the update of the dot product computes: `fma(x[xpos e], y[ypos e], acc)`, in both forms. -/
theorem Lemmas.dotStmt_eval {d : Nat} (r : Nat)
    (lift : Var (List.replicate (4 * r + 2) Ty.int) .int →
      Var (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ k (hk : k < 4 * r + 2), ctx.params.get (lift (ivar (4 * r + 2) k hk)) = f k) (a : R)
    (ρ : Env R [.int, .int]) :
    (dotStmt r lift e).eval ctx (a, ρ)
      = (ROps.fma (ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (e.eval ctx (a, ρ))))
          (ctx.bufs.2.2.1.read (Axes.posZ f r 0 (3 * r + 1) (e.eval ctx (a, ρ)))) a, ρ) := by
  have hx := Expr.Lemmas.eval_posAt ctx (a, ρ) r (4 * r + 2) 0 (2 * r) (by omega) (by omega) lift f hf e
  have hy := Expr.Lemmas.eval_posAt ctx (a, ρ) r (4 * r + 2) 0 (3 * r + 1) (by omega) (by omega) lift f hf e
  unfold dotStmt
  rw [Lemmas.fastIf_eval]
  · rw [Lemmas.fmaAssign_eval]
    exact Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a) hx hy) rfl
  · intro hr hc
    obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
    have h1 := Lemmas.unitStride_eval (Γ := [.real, .int, .int]) (4 * r + 2) (2 * r) (by omega) lift ctx (a, ρ) f hf hc1
    have h2 := Lemmas.unitStride_eval (Γ := [.real, .int, .int]) (4 * r + 2) (3 * r + 1) (by omega) lift ctx (a, ρ) f hf hc2
    have ux := Lemmas.unitPos_eval r (4 * r + 2) (2 * r) hr (by omega) lift ctx (a, ρ) f hf h1 e
    have uy := Lemmas.unitPos_eval r (4 * r + 2) (3 * r + 1) hr (by omega) lift ctx (a, ρ) f hf h2 e
    rw [Lemmas.fmaAssign_eval, Lemmas.fmaAssign_eval]
    exact Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a)
      (ux.trans hx.symm) (uy.trans hy.symm)) rfl

/-- The update of the dot product stores nothing. -/
theorem Lemmas.dotStmt_writes {d : Nat} (r : Nat)
    (lift : Var (List.replicate (4 * r + 2) Ty.int) .int →
      Var (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d)) (ρ : Env R [.real, .int, .int]) :
    (dotStmt r lift e).writes ctx ρ = [] := by
  unfold dotStmt
  rw [Lemmas.fastIf_writes]
  · rfl
  · intro _ _; rfl

/-- **A group of `dotChunkN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes, the lane `v` being the fused sum of the products of the entries of the two layouts at the
row-major positions `v, v + 2 ^ lg, …` below `n` (`Reduce.laneDotF` with the stride `2 ^ lg`); its stores to the
shared array go to different locations in every step. In every model. -/
theorem Lemmas.dotChunkN_group (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G g : Nat) :
    (dotChunkN lg r).body.RaceFree (R := R) (dotChunkN lg r).lsize [G]
      (n, Env.ints f (4 * r + 2)) (x, (y, ())) g () (dotChunkN lg r).initState ∧
    (dotChunkN lg r).evalGroup (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n
             (2 ^ lg) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Lemmas.chunkBody_group lg (ps := psC (4 * r + 2)) (bs := [.real, .real]) _ _ _ _ [G]
    (n, Env.ints f (4 * r + 2)) (x, (y, ())) g (n.tdiv (2 ^ lg))
    (fun v => (v : Int) + n.tdiv (2 ^ lg) * 2 ^ lg < n)
    (fun v j a => ROps.fma (x.read (Axes.posZ f r 0 (2 * r) (v + j * 2 ^ lg)))
      (y.read (Axes.posZ f r 0 (3 * r + 1) (v + j * 2 ^ lg))) a)
    (fun v => laneCount n (2 ^ lg) (v : Int)) rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => Lemmas.dotStmt_writes r liftC1 _ _ _)
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => Lemmas.dotStmt_writes r liftC0 _ _ _)
    (fun v h => (Lemmas.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Lemmas.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Lemmas.initPv lg v h) rfl
  · exact Lemmas.dotStmt_eval r liftC1 _
      (wctx (S := sigU (psC (4 * r + 2)) [.real, .real]) (d := 1) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g
        (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) a (p, (v : Int), ())
  · exact Lemmas.dotStmt_eval r liftC0 _
      (wctx (S := sigU (psC (4 * r + 2)) [.real, .real]) (d := 0) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g
        () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) a (p, (v : Int), ())

/-- The stores of a launch of `dotChunkN` to the output: for every group, its value at its index. -/
theorem Lemmas.outStores_dotChunkN (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G : Nat) :
    (dotChunkN lg r).outStores (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n
            (2 ^ lg) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.dotChunkN_group lg r n f x y G g).2]
  rfl

/-- **The launch of `dotChunkN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Lemmas.dotChunkN_independent (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G m : Nat) :
    (dotChunkN lg r).Independent (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] m := by
  refine ⟨fun g _ => (Lemmas.dotChunkN_group lg r n f x y G g).1, ?_⟩
  rw [Lemmas.outStores_dotChunkN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `gemvChunkN` -/

/-- What the update of a row of the matrix-vector product computes: `fma(A[apos ea], x[k], acc)`, in both
forms. -/
theorem Lemmas.gemvStmt_eval {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d).params .int)
    (ea k : Expr (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 3 * r + 1), ctx.params.get (lift (ivar (3 * r + 1) j hj)) = f j) (a : R)
    (ρ : Env R [.int, .int]) :
    (gemvStmt r lift ea k).eval ctx (a, ρ)
      = (ROps.fma (ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (ea.eval ctx (a, ρ))))
          (ctx.bufs.2.2.1.read (k.eval ctx (a, ρ))) a, ρ) := by
  have hx := Expr.Lemmas.eval_posAt ctx (a, ρ) r (3 * r + 1) 0 (2 * r) (by omega) (by omega) lift f hf ea
  unfold gemvStmt
  rw [Lemmas.fastIf_eval]
  · rw [Lemmas.fmaAssign_eval]
    exact Prod.ext (congrArg (fun p => ROps.fma (ctx.bufs.2.1.read p)
      (ctx.bufs.2.2.1.read (Expr.eval (Γ := [.real, .int, .int]) ctx (a, ρ) k)) a)
      hx) rfl
  · intro hr hc
    have h1 := Lemmas.unitStride_eval (Γ := [.real, .int, .int]) (3 * r + 1) (2 * r) (by omega) lift ctx (a, ρ) f hf hc
    have ux := Lemmas.unitPos_eval r (3 * r + 1) (2 * r) hr (by omega) lift ctx (a, ρ) f hf h1 ea
    rw [Lemmas.fmaAssign_eval, Lemmas.fmaAssign_eval]
    exact Prod.ext (congrArg (fun p => ROps.fma (ctx.bufs.2.1.read p)
      (ctx.bufs.2.2.1.read (Expr.eval (Γ := [.real, .int, .int]) ctx (a, ρ) k)) a)
      (ux.trans hx.symm)) rfl

/-- The update of a row of the matrix-vector product stores nothing. -/
theorem Lemmas.gemvStmt_writes {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d).params .int)
    (ea k : Expr (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (wsig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d)) (ρ : Env R [.real, .int, .int]) :
    (gemvStmt r lift ea k).writes ctx ρ = [] := by
  unfold gemvStmt
  rw [Lemmas.fastIf_writes]
  · rfl
  · intro _ _; rfl

/-- **A group of `gemvChunkN`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.rowLane`): what a group of `gemvLanesN` stores. In every model. -/
theorem Lemmas.gemvChunkN_group (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvChunkN lg r).body.RaceFree (R := R) (gemvChunkN lg r).lsize [G]
      (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () (gemvChunkN lg r).initState ∧
    (gemvChunkN lg r).evalGroup (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Lemmas.chunkBody_group lg (ps := psC (3 * r + 1)) (bs := [.real, .real]) _ _ _ _ [G]
    (K, Env.ints f (3 * r + 1)) (A, (x, ())) g (K.tdiv (2 ^ lg))
    (fun v => (v : Int) + K.tdiv (2 ^ lg) * 2 ^ lg < K)
    (fun v j a => ROps.fma (A.read (Axes.posZ f r 0 (2 * r) ((g : Int) * K + (v + j * 2 ^ lg))))
      (x.read (v + j * 2 ^ lg)) a)
    (fun v => laneCount K (2 ^ lg) (v : Int)) rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => Lemmas.gemvStmt_writes r liftC1 _ _ _ _)
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => Lemmas.gemvStmt_writes r liftC0 _ _ _ _)
    (fun v h => (Lemmas.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Lemmas.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Lemmas.initPv lg v h) rfl
  · refine (Lemmas.gemvStmt_eval r liftC1 _ _
      (wctx (S := sigU (psC (3 * r + 1)) [.real, .real]) (d := 1) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
        (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry1, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    rfl
  · refine (Lemmas.gemvStmt_eval r liftC0 _ _
      (wctx (S := sigU (psC (3 * r + 1)) [.real, .real]) (d := 0) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
        () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry0, full0, Expr.eval, Env.get, IBin.eval, wctx, Env.append, Lemmas.axisIndex_one]
    rfl

/-- The stores of a launch of `gemvChunkN` to the output: for every row, its value at its index. -/
theorem Lemmas.outStores_gemvChunkN (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvChunkN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Lemmas.gemvChunkN_group lg r K f A x G g).2]
  rfl

/-- **The launch of `gemvChunkN` is independent**, for every input, layout, number of rows and output size. -/
theorem Lemmas.gemvChunkN_independent (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvChunkN lg r).Independent (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] m := by
  refine ⟨fun g _ => (Lemmas.gemvChunkN_group lg r K f A x G g).1, ?_⟩
  rw [Lemmas.outStores_gemvChunkN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **The launches of `gemvChunkN` and of `gemvLanesN` store the same**: for every row, the same value at its
index, in every model. -/
theorem Lemmas.outStores_gemvChunkN_eq (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvChunkN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (gemvLanesN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0 := by
  rw [Lemmas.outStores_gemvChunkN, Lemmas.outStores_gemvN]

end Reduce

end NumLean.KernelLang
