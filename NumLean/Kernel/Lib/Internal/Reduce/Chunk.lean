/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.IR.Internal.Loads
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.Lib.Internal.Reduce.Lanes
public import NumLean.Kernel.Lib.Reduce.Chunk

/-!
# Reductions on the host: the proofs of the lanes over consecutive memory

The proofs of the theorems of `Lib/Reduce/ChunkLemmas.lean`, in the namespace `Reduce.Internal`:

* `chunk_loop`: a loop of the group: after it the work item `v` holds the fold of the update over the counters
  of the loop; `chunk_loop_zero`: a loop that runs no block; `chunk_loops`: the two loops of which one runs;
  `chunk_tail`: the step after them;
* `laneCount_chunk`: the number of entries of a lane is the number of whole blocks, and one more when its entry
  in the last block exists;
* `chunkBodyS_inner`, `chunkBodyS_group`: **what a group of a lane program in the order of the host stores**, with
  any last step: `φ` of the halving tree over the folds of the update, each over the number of entries of its lane
  (the loops, the step after them, then `Reduce.Internal.tree_out`); `chunkBody_group`: the case of the store of
  the value at `part[g]`, the value of `Reduce.lanesBody`;
* `loop_cases`, `fastStmt_eq`, `unitPos_eval`, `unitStride_eval`: of the loop for contiguous layouts and the
  general loop one runs, and the step of the first reads the positions that the general step reads;
* `sumChunkN_group`, `dotChunkN_group`, `gemvChunkN_group`, with the stores of a launch (`outStores_…`) and the
  independence of a launch (`…_independent`);
* `matGen_eval`, `matFast_eval`, `matUnit_eval`, `gemvMatChunk_group`, `lane_entry_lt`, `matLane_eq_rowLane`,
  `rowLane_congr`: the rows of a matrix through any layout (`gemvMatChunk`);
* `setStep_writes`, `gemvMatSet_group`: `alpha * A x` stored through a layout (`gemvMatSet`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-! ### The tree and the last step, from the lane values -/

/-! ### The loop of the group and the step after it -/

/-- **The loop of the group over the whole blocks.** Its step is a statement `s1` that every work item runs: it
replaces the sum `a` of the work item `v` by `U v j a` in the block of the counter `j`, and stores nothing. From a
state in which the work item `v` holds `acc0 v`, after the loop over `Q` blocks it holds the fold of `U v` over
the counters `0, …, Q - 1`; the size of the shared array and the stores to the outputs are as before, and no step
stores to the shared array. -/
theorem Internal.chunk_loop (lg : Nat) {ps bs : List Ty} (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs)
    (g : Nat) (full : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (s1 : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (Q : Int) (U : Int → Int → R → R)
    (hQ : full.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = Q)
    (h1e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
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
            (s1.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g ((0 : Int) + (k' : Int), ()) st'.sh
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
    show forLoop (0 : Int) ((full.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () : Int) - 0).toNat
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
          (s1.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g ((0 : Int) + (k : Int), ())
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

/-- **A loop of the group that runs no block**: with a bound that is not positive it leaves the state as it is,
and no step runs. -/
theorem Internal.chunk_loop_zero (lg : Nat) {ps bs : List Ty} (gdims : List Nat) (params : Env R ps)
    (bufs : Bufs R bs) (g : Nat) (full : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (s1 : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (hQ : (full.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () : Int) ≤ 0)
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) :
    (Prog.forRange (.litInt 0) full (Prog.step s1)).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0 ∧
    (Prog.forRange (.litInt 0) full (Prog.step s1)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0
      = st0 := by
  have h0 : ((full.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () : Int) - 0).toNat = 0 :=
    Int.toNat_eq_zero.mpr (by rw [Int.sub_zero]; exact hQ)
  refine ⟨?_, ?_⟩
  · intro k hk
    have hk' : k < ((full.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () : Int) - 0).toNat := hk
    rw [h0] at hk'
    exact absurd hk' (Nat.not_lt_zero _)
  · show forLoop (0 : Int)
      ((full.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () : Int) - 0).toNat _ st0 = st0
    rw [h0]
    rfl

/-- **The step after the loop of the group.** A step `s0` in which the work item `v` comes to hold `lane v` and
stores it at `buf[v]`, from the state `st0`: after it every work item holds its lane value, the shared array holds
the lane values, nothing is stored to the outputs, and the stores go to different locations. (As
`Reduce.Internal.lanes_step0`, for a step whose result depends on the state before it.) -/
theorem Internal.chunk_tail (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int)
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hout0 : st0.out = [])
    (h0e : ∀ (v : Nat) (h : v < 2 ^ lg),
      s0.eval (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh v) st0.pv[v]
        = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (v : Nat) (h : v < 2 ^ lg),
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh v)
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
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh lid.val)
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
      rw [Internal.at?_bufWrite] at hy
      by_cases he : ((lid.val : Nat) : Int) = (v : Int)
      · have : lid.val = v := by exact_mod_cast he
        rw [ite_eq_left he] at hy
        simp only [Option.some.injEq] at hy
        rw [← hy, this]
      · rw [ite_eq_right he] at hy
        exact absurd hy (by simp)
    · exact List.mem_flatMap.mpr ⟨⟨v, hv⟩, List.mem_finRange _, List.mem_singleton.mpr rfl⟩
    · rw [Internal.at?_bufWrite]; simp
  · rw [Prog.Lemmas.out_eval_step, hout0, List.nil_append]
    refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
    rw [show st0.pv[lid] = st0.pv[lid.val] from rfl, h0w lid.val lid.isLt]
    simp [bufWrite, Write.toOuts, Var.split]
  · refine Internal.nodup_keys (2 ^ lg) _ (fun lid => ?_) (fun lid k hk => ?_)
    · show (Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) _
        (s0.writes _ st0.pv[lid.val])).Nodup
      rw [h0w lid.val lid.isLt]
      exact (Internal.keys_bufWrite _ _ _).1
    · have hk' : k ∈ Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) _
          (s0.writes _ st0.pv[lid.val]) := hk
      rw [h0w lid.val lid.isLt] at hk'
      exact (Internal.keys_bufWrite _ _ _).2 k hk'

/-- What the step `chunkTail` computes: the update once more for a work item whose condition holds. -/
theorem Internal.chunkTail_eval {ps bs : List Ty} (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) (c : Ctx R (stepSig (sigU ps bs) [Ty.real] 0))
    (ρ : Env R [.real, .int, .int]) :
    (chunkTail tc sT).eval c ρ = bif tc.eval c ρ then sT.eval c ρ else ρ := rfl

/-- What the step `chunkTail` stores: the stores of the update, then the sum of the work item at `buf[v]`. -/
theorem Internal.chunkTail_writes {ps bs : List Ty}
    (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int]) (c : Ctx R (stepSig (sigU ps bs) [Ty.real] 0))
    (ρ : Env R [.real, .int, .int]) :
    (chunkTail tc sT).writes c ρ
      = (bif tc.eval c ρ then sT.writes c ρ else []) ++
        [bufWrite ((bif tc.eval c ρ then sT.eval c ρ else ρ).2.2.1) ((bif tc.eval c ρ then sT.eval c ρ else ρ).1)] :=
  rfl

/-! ### The number of entries of a lane -/

/-- **The number of entries of the lane `v` of `L` lanes over `n` entries**: the number of whole blocks of `L`,
and one more when the entry of the lane in the block after them is below `n`. -/
theorem Internal.laneCount_chunk (n L v : Int) (hL : 0 < L) (hv0 : 0 ≤ v) (hv : v < L) :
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

/-- **The two loops of the group**, of which one runs. The general loop replaces the sum `a` of the work item `v`
by `U v j a` for the counter `j`. Either the first loop runs no block and the general loop runs `Q`, or the first
loop runs `Q` blocks with a step that does the same and the general loop runs none. After the two loops the work
item `v` holds the fold of `U v` over `Q` counters. -/
theorem Internal.chunk_loops (lg : Nat) {ps bs : List Ty} (fullF : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sF : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sG : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (U : Int → Int → R → R)
    (hQF : fullF.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (acc0 : Nat → R) (pval : Nat → Int)
    (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), st0.pv[v] = (acc0 v, pval v, (v : Int), ())) :
    (Prog.forRange (.litInt 0) fullF (Prog.step sF)).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0 ∧
    (Prog.forRange (.litInt 0) fullG (Prog.step sG)).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
      ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        st0) ∧
    ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
      ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        st0)).sh.1.size = 2 ^ lg ∧
    ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
      ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        st0)).out = st0.out ∧
    ∀ (v : Nat) (h : v < 2 ^ lg),
      ((Prog.forRange (.litInt 0) fullG (Prog.step sG)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
        ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g ()
          st0)).pv[v] = (forLoop 0 Q.toNat (fun i acc => U (v : Int) i acc) (acc0 v), pval v, (v : Int), ()) := by
  rcases hcase with ⟨hF0, hGQ⟩ | ⟨hFQ, hG0, hFe, hFw⟩
  · obtain ⟨rf1, e1⟩ := Internal.chunk_loop_zero lg gdims params bufs g fullF sF (by rw [hQF]; exact hF0) st0
    rw [e1]
    obtain ⟨rf2, h2, h3, h4⟩ := Internal.chunk_loop lg gdims params bufs g fullG sG Q U (hQG.trans hGQ) hGe hGw st0
      acc0 pval hsz0 hpv0
    exact ⟨rf1, rf2, h2, h3, h4⟩
  · obtain ⟨rf1, h2, h3, h4⟩ := Internal.chunk_loop lg gdims params bufs g fullF sF Q U (hQF.trans hFQ) hFe hFw st0
      acc0 pval hsz0 hpv0
    obtain ⟨rf2, e2⟩ := Internal.chunk_loop_zero lg gdims params bufs g fullG sG (by rw [hQG]; exact hG0)
      ((Prog.forRange (.litInt 0) fullF (Prog.step sF)).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st0)
    rw [e2]
    exact ⟨rf1, rf2, h2, h3, h4⟩

/-- What a group of `Reduce.chunkBodyS` stores, from the state with the private variables `(acc, p, v)`. -/
theorem Internal.chunkBodyS_inner (lg : Nat) {ps bs : List Ty} (fullF : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sF : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sG : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (s1 : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat) (gi : Int) (φ : R → R)
    (hQF : fullF.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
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
  obtain ⟨hrf0, hrf1, hsz1, hout1, hpv1⟩ := Internal.chunk_loops lg fullF sF fullG sG gdims params bufs g QF QG Q U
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
  obtain ⟨hsz2, hpv2, hbuf2, hout2, hrf2⟩ := Internal.chunk_tail lg gdims params bufs g (chunkTail tc sT)
    (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) (fun _ => 0) st1 hsz1 (hout1.trans hout0)
    (fun v h => by
      rw [hpv1 v h, Internal.chunkTail_eval, htc _ v _ _ h, hTe _ v _ _ h, ← hlane v h]
      cases decide (T v) <;> rfl)
    (fun v h => by
      rw [hpv1 v h, Internal.chunkTail_writes, htc _ v _ _ h, hTe _ v _ _ h, hTw _ v _ _ h, ← hlane v h]
      cases decide (T v) <;> rfl)
  obtain ⟨hrf3, hout3⟩ := Internal.tree_out lg (ps := ps) (bs := bs) gdims params bufs g s1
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
theorem Internal.chunkBodyS_group (lg : Nat) {ps bs : List Ty} (fullF : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sF : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sG : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (s1 : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat) (gi : Int) (φ : R → R)
    (hQF : fullF.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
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

/-- **What a group of `Reduce.chunkBody` stores.** The general loop replaces the sum `a` of the work item `v` by
`U v j a` for the counter `j`. Of the two loops one runs `Q` blocks and the other none, and the step of the first
loop, when it runs, does what the general step does (`hcase`); in the step after them the work items with `T v`
run the update for the counter `Q`. When `C v` is `Q`, and one more for the work items with `T v`, the group
stores one value at its index: the halving tree over the folds of `U v` over `C v` counters, from `0`: what a
group of `Reduce.lanesBody` stores when a lane runs `C v` iterations of `U v`. Its stores to the shared array go
to different locations in every step. In every model. -/
theorem Internal.chunkBody_group (lg : Nat) {ps bs : List Ty} (fullF : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sF : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int]) (fullG : Expr (uniformSig (sigU ps bs) 0) [] .int)
    (sG : Stmt (stepSig (sigU ps bs) [Ty.real] 1) [.real, .int, .int])
    (tc : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .bool)
    (sT : Stmt (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int])
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (QF QG Q : Int) (T : Nat → Prop)
    [DecidablePred T] (U : Int → Int → R → R) (C : Nat → Nat)
    (hQF : fullF.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QF)
    (hQG : fullG.eval (uniformCtx (R := R) (S := sigU ps bs) gdims params bufs g ()) () = QG)
    (hGe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
        = (U (v : Int) j a, p, (v : Int), ()))
    (hGw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
      sG.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])
    (hcase : (QF ≤ 0 ∧ QG = Q) ∨ (QF = Q ∧ QG ≤ 0 ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.eval (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ())
          = (U (v : Int) j a, p, (v : Int), ())) ∧
      (∀ (sh : Bufs R [Ty.real]) (v : Nat) (j : Int) (a : R) (p : Int), v < 2 ^ lg →
        sF.writes (stepCtx (S := sigU ps bs) (d := 1) gdims params bufs g (j, ()) sh v) (a, p, (v : Int), ()) = [])))
    (htc : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      tc.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = decide (T v))
    (hTe : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.eval (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ())
        = (U (v : Int) Q a, p, (v : Int), ()))
    (hTw : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      sT.writes (stepCtx (S := sigU ps bs) gdims params bufs g () sh v) (a, p, (v : Int), ()) = [])
    (hC : ∀ v, v < 2 ^ lg → C v = Q.toNat + (if T v then 1 else 0)) (hQ0 : ∀ v, v < 2 ^ lg → T v → 0 ≤ Q)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (chunkBody lg ps bs fullF sF fullG sG tc sT).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((chunkBody lg ps bs fullF sF fullG sG tc sT).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C v) (fun i acc => U (v : Int) i acc) 0) lg 0 }] :=
  Internal.chunkBodyS_group lg fullF sF fullG sG tc sT (lanesStepV ps bs) gdims params bufs g QF QG Q T U C (g : Int)
    (fun a => a) hQF hQG hGe hGw hcase htc hTe hTw
    (fun sh v a p _ => Internal.lanesStepV_writes gdims params bufs g sh v a p v) hC hQ0 st hsz hpv hout

/-! ### The loop for contiguous layouts -/

/-- **Of the two loops one runs**: either the loop for contiguous layouts runs no block and the general loop runs
all of them, or the launch is over one axis, the condition holds, the first loop runs all the blocks and the
general loop none. -/
theorem Internal.loop_cases {S : Sig} (r : Nat) (c : r = 1 → Expr S [] .bool) (n : Expr S [] .int) (L : Int)
    (ctx : Ctx R S) :
    ((loopF r c n L).eval ctx () = (0 : Int) ∧ (loopG r c n L).eval ctx () = (n.eval ctx () : Int).tdiv L) ∨
    (∃ h : r = 1, (c h).eval ctx () = true ∧ (loopF r c n L).eval ctx () = (n.eval ctx () : Int).tdiv L ∧
      (loopG r c n L).eval ctx () = (0 : Int)) := by
  unfold loopF loopG
  by_cases h : r = 1
  · rw [dite_eq_left h, dite_eq_left h]
    cases hc : (c h).eval ctx ()
    · left
      refine ⟨?_, ?_⟩
      · show (bif (c h).eval ctx () then (n.eval ctx () : Int) else 0).tdiv L = 0
        rw [hc]; exact Int.zero_tdiv L
      · show (bif (c h).eval ctx () then (0 : Int) else n.eval ctx ()).tdiv L = _
        rw [hc]; rfl
    · right
      refine ⟨h, hc, ?_, ?_⟩
      · show (bif (c h).eval ctx () then (n.eval ctx () : Int) else 0).tdiv L = _
        rw [hc]; rfl
      · show (bif (c h).eval ctx () then (0 : Int) else n.eval ctx ()).tdiv L = 0
        rw [hc]; exact Int.zero_tdiv L
  · rw [dite_eq_right h, dite_eq_right h]
    exact Or.inl ⟨rfl, rfl⟩

/-- The step of the loop for contiguous layouts, for a launch over one axis. -/
theorem Internal.fastStmt_eq {S : Sig} {Γ : List Ty} (r : Nat) (fast : r = 1 → Stmt S Γ) (h : r = 1) :
    fastStmt r fast = fast h := by
  unfold fastStmt
  rw [dite_eq_left h]

/-- The condition "the stride is `1`" holds only when the stride is `1`. -/
theorem Internal.unitStride_eval {S : Sig} {Γ : List Ty} (N B : Nat) (hB : B + 1 < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (ctx : Ctx R S) (ρ : Env R Γ) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), ctx.params.get (lift (ivar N k hk)) = f k)
    (h : (unitStride (Γ := Γ) N B hB lift).eval ctx ρ = true) : f (B + 1) = 1 := by
  have h' : (ctx.params.get (lift (ivar N (B + 1) hB)) == (1 : Int)) = true := h
  rw [hf] at h'
  exact eq_of_beq h'

/-- **The position in a layout over one axis with the stride `1`** is the position `Expr.posAt` computes. -/
theorem Internal.unitPos_eval {S : Sig} {Γ : List Ty} (r N B : Nat) (hr : r = 1) (hB : B + 1 < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (ctx : Ctx R S) (ρ : Env R Γ) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), ctx.params.get (lift (ivar N k hk)) = f k) (h1 : f (B + 1) = 1)
    (e : Expr S Γ .int) :
    (unitPos N B (by omega) lift e).eval ctx ρ = Axes.posZ f r 0 B (e.eval ctx ρ) := by
  subst hr
  show ctx.params.get (lift (ivar N B _)) + e.eval ctx ρ = _
  rw [hf]
  simp [Axes.posZ, Axes.digitZ, h1]

/-- What `acc := fma(X, Y, acc)` computes. -/
theorem Internal.fmaAssign_eval {S : Sig} (X Y : Expr S [.real, .int, .int] .real) (ctx : Ctx R S) (a : R)
    (ρ : Env R [.int, .int]) :
    (Stmt.assign .here (Lib.fma.call (X, Y, Expr.var .here, PUnit.unit))).eval ctx (a, ρ)
      = (ROps.fma (X.eval ctx (a, ρ)) (Y.eval ctx (a, ρ)) a, ρ) :=
  Prod.ext (Prim.Lemmas.eval_call Lib.fma _ _ _) rfl

omit [ROps R] in
/-- The local indices of the work items of a group of `2 ^ lg`: the work item `v` has the index `v`. -/
theorem Internal.initPv (lg v : Nat) (h : v < 2 ^ lg) :
    (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = ((v : Int), ()) := by
  rw [Vector.getElem_ofFn]
  show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
  rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-! ### `sumChunkN` -/

/-- What the update of the sum computes: `acc + x[pos e]`. -/
theorem Internal.sumGen_eval {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (stepSig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d).params .int)
    (e : Expr (stepSig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ k (hk : k < 3 * r + 1), ctx.params.get (lift (ivar (3 * r + 1) k hk)) = f k) (a : R)
    (ρ : Env R [.int, .int]) :
    (sumGen r lift e).eval ctx (a, ρ)
      = (a + ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (e.eval ctx (a, ρ))), ρ) :=
  Prod.ext (congrArg (fun q => a + ctx.bufs.2.1.read q)
    (Expr.Lemmas.eval_posAt ctx (a, ρ) r (3 * r + 1) 0 (2 * r) (by omega) (by omega) lift f hf e)) rfl

/-- The update of the sum for one axis with the stride `1` computes what the general form computes. -/
theorem Internal.sumFast_eval {d : Nat} (r : Nat) (hr : r = 1)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (stepSig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d).params .int)
    (e : Expr (stepSig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU (psC (3 * r + 1)) [.real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ k (hk : k < 3 * r + 1), ctx.params.get (lift (ivar (3 * r + 1) k hk)) = f k)
    (h1 : f (2 * r + 1) = 1) (a : R) (ρ : Env R [.int, .int]) :
    (sumFast r hr lift e).eval ctx (a, ρ)
      = (a + ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (e.eval ctx (a, ρ))), ρ) :=
  Prod.ext (congrArg (fun q => a + ctx.bufs.2.1.read q)
    (Internal.unitPos_eval r (3 * r + 1) (2 * r) hr (by omega) lift ctx (a, ρ) f hf h1 e)) rfl

/-- **A group of `sumChunkN`**: its stores to the shared array go to different locations in every step, and it
stores one value to the output, at its index: the halving tree over the lane sums of its `2 ^ lg` lanes, the lane
`v` being the sum of the entries of the layout at the row-major positions `v, v + 2 ^ lg, …` below `n`
(`Reduce.laneSumF` with the stride `2 ^ lg`). In every model. -/
theorem Internal.sumChunkN_group (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G g : Nat) :
    (sumChunkN lg r).body.RaceFree (R := R) (sumChunkN lg r).groupSize [G]
      (n, Env.ints f (3 * r + 1)) (x, ()) g () (sumChunkN lg r).initState ∧
    (sumChunkN lg r).evalGroup (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n (2 ^ lg) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Internal.chunkBody_group lg (ps := psC (3 * r + 1)) (bs := [.real]) _ _ _ _ _ _ [G]
    (n, Env.ints f (3 * r + 1)) (x, ()) g _ _ (n.tdiv (2 ^ lg)) (fun v => (v : Int) + n.tdiv (2 ^ lg) * 2 ^ lg < n)
    (fun v j a => a + x.read (Axes.posZ f r 0 (2 * r) (v + j * 2 ^ lg)))
    (fun v => laneCount n (2 ^ lg) (v : Int)) rfl rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => rfl) ?_
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => rfl)
    (fun v h => (Internal.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Internal.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Internal.initPv lg v h) rfl
  · exact Internal.sumGen_eval r liftC1 _
      (stepCtx (S := sigU (psC (3 * r + 1)) [.real]) (d := 1) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())
  · rcases Internal.loop_cases r (fun h => unitStride (3 * r + 1) (2 * r) (by omega) liftCU) (.param .here) (2 ^ lg)
      (uniformCtx (R := R) (S := sigU (psC (3 * r + 1)) [.real]) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g ())
      with ⟨h1, h2⟩ | ⟨hr, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · have hs := Internal.unitStride_eval (Γ := []) (3 * r + 1) (2 * r) (by omega) liftCU
        (uniformCtx (R := R) (S := sigU (psC (3 * r + 1)) [.real]) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g ()) () f
        (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) hc
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => ?_⟩
      · rw [Internal.fastStmt_eq _ _ hr]
        exact Internal.sumFast_eval r hr liftC1 _
          (stepCtx (S := sigU (psC (3 * r + 1)) [.real]) (d := 1) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g (j, ())
            sh v) f
          (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) hs a (p, (v : Int), ())
      · rw [Internal.fastStmt_eq _ _ hr]
        rfl
  · exact Internal.sumGen_eval r liftC0 _
      (stepCtx (S := sigU (psC (3 * r + 1)) [.real]) (d := 0) [G] (n, Env.ints f (3 * r + 1)) (x, ()) g () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())

/-- The stores of a launch of `sumChunkN` to the output: for every group, its sum at its index. -/
theorem Internal.outStores_sumChunkN (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G : Nat) :
    (sumChunkN lg r).outStores (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n (2 ^ lg) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.sumChunkN_group lg r n f x G g).2]
  rfl

/-- **The launch of `sumChunkN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Internal.sumChunkN_independent (lg r : Nat) (n : Int) (f : Nat → Int) (x : BufView R .real) (G m : Nat) :
    (sumChunkN lg r).Independent (R := R) (n, Env.ints f (3 * r + 1)) (x, ()) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.sumChunkN_group lg r n f x G g).1) ?_
  rw [Internal.outStores_sumChunkN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `dotChunkN` -/

/-- What the update of the dot product computes: `fma(x[xpos e], y[ypos e], acc)`. -/
theorem Internal.dotGen_eval {d : Nat} (r : Nat)
    (lift : Var (List.replicate (4 * r + 2) Ty.int) .int →
      Var (stepSig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (stepSig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ k (hk : k < 4 * r + 2), ctx.params.get (lift (ivar (4 * r + 2) k hk)) = f k) (a : R)
    (ρ : Env R [.int, .int]) :
    (dotGen r lift e).eval ctx (a, ρ)
      = (ROps.fma (ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (e.eval ctx (a, ρ))))
          (ctx.bufs.2.2.1.read (Axes.posZ f r 0 (3 * r + 1) (e.eval ctx (a, ρ)))) a, ρ) := by
  unfold dotGen
  rw [Internal.fmaAssign_eval]
  exact Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a)
    (Expr.Lemmas.eval_posAt ctx (a, ρ) r (4 * r + 2) 0 (2 * r) (by omega) (by omega) lift f hf e)
    (Expr.Lemmas.eval_posAt ctx (a, ρ) r (4 * r + 2) 0 (3 * r + 1) (by omega) (by omega) lift f hf e)) rfl

/-- The update of the dot product for one axis with both strides `1` computes what the general form computes. -/
theorem Internal.dotFast_eval {d : Nat} (r : Nat) (hr : r = 1)
    (lift : Var (List.replicate (4 * r + 2) Ty.int) .int →
      Var (stepSig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (stepSig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU (psC (4 * r + 2)) [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ k (hk : k < 4 * r + 2), ctx.params.get (lift (ivar (4 * r + 2) k hk)) = f k)
    (h1 : f (2 * r + 1) = 1) (h2 : f (3 * r + 1 + 1) = 1) (a : R) (ρ : Env R [.int, .int]) :
    (dotFast r hr lift e).eval ctx (a, ρ)
      = (ROps.fma (ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (e.eval ctx (a, ρ))))
          (ctx.bufs.2.2.1.read (Axes.posZ f r 0 (3 * r + 1) (e.eval ctx (a, ρ)))) a, ρ) := by
  unfold dotFast
  rw [Internal.fmaAssign_eval]
  exact Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a)
    (Internal.unitPos_eval r (4 * r + 2) (2 * r) hr (by omega) lift ctx (a, ρ) f hf h1 e)
    (Internal.unitPos_eval r (4 * r + 2) (3 * r + 1) hr (by omega) lift ctx (a, ρ) f hf h2 e)) rfl

/-- **A group of `dotChunkN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes, the lane `v` being the fused sum of the products of the entries of the two layouts at the
row-major positions `v, v + 2 ^ lg, …` below `n` (`Reduce.laneDotF` with the stride `2 ^ lg`); its stores to the
shared array go to different locations in every step. In every model. -/
theorem Internal.dotChunkN_group (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G g : Nat) :
    (dotChunkN lg r).body.RaceFree (R := R) (dotChunkN lg r).groupSize [G]
      (n, Env.ints f (4 * r + 2)) (x, (y, ())) g () (dotChunkN lg r).initState ∧
    (dotChunkN lg r).evalGroup (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n
             (2 ^ lg) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Internal.chunkBody_group lg (ps := psC (4 * r + 2)) (bs := [.real, .real]) _ _ _ _ _ _ [G]
    (n, Env.ints f (4 * r + 2)) (x, (y, ())) g _ _ (n.tdiv (2 ^ lg))
    (fun v => (v : Int) + n.tdiv (2 ^ lg) * 2 ^ lg < n)
    (fun v j a => ROps.fma (x.read (Axes.posZ f r 0 (2 * r) (v + j * 2 ^ lg)))
      (y.read (Axes.posZ f r 0 (3 * r + 1) (v + j * 2 ^ lg))) a)
    (fun v => laneCount n (2 ^ lg) (v : Int)) rfl rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => rfl) ?_
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => rfl)
    (fun v h => (Internal.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Internal.laneCount_chunk n (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Internal.initPv lg v h) rfl
  · exact Internal.dotGen_eval r liftC1 _
      (stepCtx (S := sigU (psC (4 * r + 2)) [.real, .real]) (d := 1) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g
        (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) a (p, (v : Int), ())
  · rcases Internal.loop_cases r
      (fun h => .and (unitStride (4 * r + 2) (2 * r) (by omega) liftCU)
        (unitStride (4 * r + 2) (3 * r + 1) (by omega) liftCU)) (.param .here) (2 ^ lg)
      (uniformCtx (R := R) (S := sigU (psC (4 * r + 2)) [.real, .real]) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g ())
      with ⟨h1, h2⟩ | ⟨hr, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.mp hc
      have hs1 := Internal.unitStride_eval (Γ := []) (4 * r + 2) (2 * r) (by omega) liftCU
        (uniformCtx (R := R) (S := sigU (psC (4 * r + 2)) [.real, .real]) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g
          ()) () f
        (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) hc1
      have hs2 := Internal.unitStride_eval (Γ := []) (4 * r + 2) (3 * r + 1) (by omega) liftCU
        (uniformCtx (R := R) (S := sigU (psC (4 * r + 2)) [.real, .real]) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g
          ()) () f
        (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) hc2
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => ?_⟩
      · rw [Internal.fastStmt_eq _ _ hr]
        exact Internal.dotFast_eval r hr liftC1 _
          (stepCtx (S := sigU (psC (4 * r + 2)) [.real, .real]) (d := 1) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ()))
            g (j, ()) sh v) f
          (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) hs1 hs2 a (p, (v : Int), ())
      · rw [Internal.fastStmt_eq _ _ hr]
        rfl
  · exact Internal.dotGen_eval r liftC0 _
      (stepCtx (S := sigU (psC (4 * r + 2)) [.real, .real]) (d := 0) [G] (n, Env.ints f (4 * r + 2)) (x, (y, ())) g
        () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (4 * r + 2) k hk f) a (p, (v : Int), ())

/-- The stores of a launch of `dotChunkN` to the output: for every group, its value at its index. -/
theorem Internal.outStores_dotChunkN (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G : Nat) :
    (dotChunkN lg r).outStores (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n
            (2 ^ lg) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.dotChunkN_group lg r n f x y G g).2]
  rfl

/-- **The launch of `dotChunkN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Internal.dotChunkN_independent (lg r : Nat) (n : Int) (f : Nat → Int) (x y : BufView R .real) (G m : Nat) :
    (dotChunkN lg r).Independent (R := R) (n, Env.ints f (4 * r + 2)) (x, (y, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.dotChunkN_group lg r n f x y G g).1) ?_
  rw [Internal.outStores_dotChunkN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-! ### `gemvChunkN` -/

/-- What the update of a row of the matrix-vector product computes: `fma(A[apos ea], x[k], acc)`. -/
theorem Internal.gemvGen_eval {d : Nat} (r : Nat)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (stepSig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d).params .int)
    (ea k : Expr (stepSig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 3 * r + 1), ctx.params.get (lift (ivar (3 * r + 1) j hj)) = f j) (a : R)
    (ρ : Env R [.int, .int]) :
    (gemvGen r lift ea k).eval ctx (a, ρ)
      = (ROps.fma (ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (ea.eval ctx (a, ρ))))
          (ctx.bufs.2.2.1.read (k.eval ctx (a, ρ))) a, ρ) := by
  unfold gemvGen
  rw [Internal.fmaAssign_eval]
  exact Prod.ext (congrArg (fun p => ROps.fma (ctx.bufs.2.1.read p)
      (ctx.bufs.2.2.1.read (Expr.eval (Γ := [.real, .int, .int]) ctx (a, ρ) k)) a)
    (Expr.Lemmas.eval_posAt ctx (a, ρ) r (3 * r + 1) 0 (2 * r) (by omega) (by omega) lift f hf ea)) rfl

/-- The update of a row for a layout of the matrix over one axis with the stride `1` computes what the general
form computes. -/
theorem Internal.gemvFast_eval {d : Nat} (r : Nat) (hr : r = 1)
    (lift : Var (List.replicate (3 * r + 1) Ty.int) .int →
      Var (stepSig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d).params .int)
    (ea k : Expr (stepSig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU (psC (3 * r + 1)) [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 3 * r + 1), ctx.params.get (lift (ivar (3 * r + 1) j hj)) = f j)
    (h1 : f (2 * r + 1) = 1) (a : R) (ρ : Env R [.int, .int]) :
    (gemvFast r hr lift ea k).eval ctx (a, ρ)
      = (ROps.fma (ctx.bufs.2.1.read (Axes.posZ f r 0 (2 * r) (ea.eval ctx (a, ρ))))
          (ctx.bufs.2.2.1.read (k.eval ctx (a, ρ))) a, ρ) := by
  unfold gemvFast
  rw [Internal.fmaAssign_eval]
  exact Prod.ext (congrArg (fun p => ROps.fma (ctx.bufs.2.1.read p)
      (ctx.bufs.2.2.1.read (Expr.eval (Γ := [.real, .int, .int]) ctx (a, ρ) k)) a)
    (Internal.unitPos_eval r (3 * r + 1) (2 * r) hr (by omega) lift ctx (a, ρ) f hf h1 ea)) rfl

/-- **A group of `gemvChunkN`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.rowLane`): what a group of `gemvLanesN` stores. In every model. -/
theorem Internal.gemvChunkN_group (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvChunkN lg r).body.RaceFree (R := R) (gemvChunkN lg r).groupSize [G]
      (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () (gemvChunkN lg r).initState ∧
    (gemvChunkN lg r).evalGroup (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Internal.chunkBody_group lg (ps := psC (3 * r + 1)) (bs := [.real, .real]) _ _ _ _ _ _ [G]
    (K, Env.ints f (3 * r + 1)) (A, (x, ())) g _ _ (K.tdiv (2 ^ lg))
    (fun v => (v : Int) + K.tdiv (2 ^ lg) * 2 ^ lg < K)
    (fun v j a => ROps.fma (A.read (Axes.posZ f r 0 (2 * r) ((g : Int) * K + (v + j * 2 ^ lg))))
      (x.read (v + j * 2 ^ lg)) a)
    (fun v => laneCount K (2 ^ lg) (v : Int)) rfl rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => rfl) ?_
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => rfl)
    (fun v h => (Internal.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Internal.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Internal.initPv lg v h) rfl
  · refine (Internal.gemvGen_eval r liftC1 _ _
      (stepCtx (S := sigU (psC (3 * r + 1)) [.real, .real]) (d := 1) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
        (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry1, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    rfl
  · rcases Internal.loop_cases r (fun h => unitStride (3 * r + 1) (2 * r) (by omega) liftCU) (.param .here) (2 ^ lg)
      (uniformCtx (R := R) (S := sigU (psC (3 * r + 1)) [.real, .real]) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ())) g ())
      with ⟨h1, h2⟩ | ⟨hr, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · have hs := Internal.unitStride_eval (Γ := []) (3 * r + 1) (2 * r) (by omega) liftCU
        (uniformCtx (R := R) (S := sigU (psC (3 * r + 1)) [.real, .real]) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
          ()) () f
        (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) hc
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => ?_⟩
      · rw [Internal.fastStmt_eq _ _ hr]
        refine (Internal.gemvFast_eval r hr liftC1 _ _
          (stepCtx (S := sigU (psC (3 * r + 1)) [.real, .real]) (d := 1) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ()))
            g (j, ()) sh v) f
          (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) hs a (p, (v : Int), ())).trans ?_
        simp only [entry1, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
        rfl
      · rw [Internal.fastStmt_eq _ _ hr]
        rfl
  · refine (Internal.gemvGen_eval r liftC0 _ _
      (stepCtx (S := sigU (psC (3 * r + 1)) [.real, .real]) (d := 0) [G] (K, Env.ints f (3 * r + 1)) (A, (x, ())) g
        () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) (3 * r + 1) k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry0, full0, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    rfl

/-- The stores of a launch of `gemvChunkN` to the output: for every row, its value at its index. -/
theorem Internal.outStores_gemvChunkN (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvChunkN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int),
            tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [(Internal.gemvChunkN_group lg r K f A x G g).2]
  rfl

/-- **The launch of `gemvChunkN` is independent**, for every input, layout, number of rows and output size. -/
theorem Internal.gemvChunkN_independent (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvChunkN lg r).Independent (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.gemvChunkN_group lg r K f A x G g).1) ?_
  rw [Internal.outStores_gemvChunkN]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

/-- **The launches of `gemvChunkN` and of `gemvLanesN` store the same**: for every row, the same value at its
index, in every model. -/
theorem Internal.outStores_gemvChunkN_eq (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvChunkN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (gemvLanesN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0 := by
  rw [Internal.outStores_gemvChunkN, Internal.outStores_gemvN]

/-! ### The rows of a matrix through any layout -/
variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- What the general update of `gemvMatChunk` computes: `fma(A[ao + g * ar + e * ac], x[xo + e * xs], acc)`. -/
theorem Internal.matGen_eval {d : Nat} {ps : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int →
      Var (stepSig (sigU ps [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (stepSig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU ps [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 5), ctx.params.get (lift (ivar 5 j hj)) = f j) (a : R) (ρ : Env R [.int, .int]) :
    (matGen lift e).eval ctx (a, ρ)
      = (ROps.fma
          (ctx.bufs.2.1.read (f 0 + (axisIndex ctx.odims ctx.gid 1 0 : Nat) * f 1 + e.eval ctx (a, ρ) * f 2))
          (ctx.bufs.2.2.1.read (f 3 + e.eval ctx (a, ρ) * f 4)) a, ρ) := by
  unfold matGen
  rw [Internal.fmaAssign_eval]
  refine Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a) ?_ ?_) rfl
  · show ctx.params.get (lift (ivar 5 0 _)) + _ * ctx.params.get (lift (ivar 5 1 _))
      + _ * ctx.params.get (lift (ivar 5 2 _)) = _
    rw [hf, hf, hf]
    rfl
  · show ctx.params.get (lift (ivar 5 3 _)) + _ * ctx.params.get (lift (ivar 5 4 _)) = _
    rw [hf, hf]

/-- The update of `gemvMatChunk` for strides `ac = 1` and `xs = 1` computes what the general update computes. -/
theorem Internal.matFast_eval {d : Nat} {ps : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int →
      Var (stepSig (sigU ps [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (stepSig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] .int)
    (ctx : Ctx R (stepSig (sigU ps [.real, .real]) [Ty.real] d)) (f : Nat → Int)
    (hf : ∀ j (hj : j < 5), ctx.params.get (lift (ivar 5 j hj)) = f j) (h2 : f 2 = 1) (h4 : f 4 = 1) (a : R)
    (ρ : Env R [.int, .int]) :
    (matFast lift e).eval ctx (a, ρ)
      = (ROps.fma
          (ctx.bufs.2.1.read (f 0 + (axisIndex ctx.odims ctx.gid 1 0 : Nat) * f 1 + e.eval ctx (a, ρ) * f 2))
          (ctx.bufs.2.2.1.read (f 3 + e.eval ctx (a, ρ) * f 4)) a, ρ) := by
  unfold matFast
  rw [Internal.fmaAssign_eval, h2, h4, Int.mul_one]
  refine Prod.ext (congrArg₂ (fun p q => ROps.fma (ctx.bufs.2.1.read p) (ctx.bufs.2.2.1.read q) a) ?_ ?_) rfl
  · show ctx.params.get (lift (ivar 5 0 _)) + _ * ctx.params.get (lift (ivar 5 1 _)) + _ = _
    rw [hf, hf]
    rfl
  · show ctx.params.get (lift (ivar 5 3 _)) + _ = _
    rw [hf]

/-- The condition of the loop for consecutive memory holds only when `ac = 1` and `xs = 1`. -/
theorem Internal.matUnit_eval {S : Sig} {Γ : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int) (ctx : Ctx R S) (ρ : Env R Γ) (f : Nat → Int)
    (hf : ∀ k (hk : k < 5), ctx.params.get (lift (ivar 5 k hk)) = f k)
    (h : (matUnit (Γ := Γ) lift).eval ctx ρ = true) : f 2 = 1 ∧ f 4 = 1 := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Internal.unitStride_eval 5 1 (by omega) lift ctx ρ f hf h1,
    Internal.unitStride_eval 5 3 (by omega) lift ctx ρ f hf h2⟩

/-- **A group of `gemvMatChunk`**: the row of its index: it stores, there, the halving tree over the lanes of the
row (`Reduce.matLane`); its stores to the shared array go to different locations in every step. In every
model. -/
theorem Internal.gemvMatChunk_group (lg : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvMatChunk lg).body.RaceFree (R := R) (gemvMatChunk lg).groupSize [G]
      (K, Env.ints f 5) (A, (x, ())) g () (gemvMatChunk lg).initState ∧
    (gemvMatChunk lg).evalGroup (R := R) (K, Env.ints f 5) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => matLane A x K (2 ^ lg) (f 0) (f 1) (f 2) (f 3) (f 4) (g : Int) (v : Int)) lg 0 }] := by
  unfold Kernel.evalGroup
  have hL : (0 : Int) < 2 ^ lg := by positivity
  refine Internal.chunkBody_group lg (ps := psC 5) (bs := [.real, .real]) _ _ _ _ _ _ [G]
    (K, Env.ints f 5) (A, (x, ())) g _ _ (K.tdiv (2 ^ lg))
    (fun v => (v : Int) + K.tdiv (2 ^ lg) * 2 ^ lg < K)
    (fun v j a => ROps.fma (A.read (f 0 + (g : Int) * f 1 + (v + j * 2 ^ lg) * f 2))
      (x.read (f 3 + (v + j * 2 ^ lg) * f 4)) a)
    (fun v => laneCount K (2 ^ lg) (v : Int)) rfl rfl
    (fun sh v j a p _ => ?_) (fun sh v j a p _ => rfl) ?_
    (fun sh v a p _ => rfl) (fun sh v a p _ => ?_) (fun sh v a p _ => rfl)
    (fun v h => (Internal.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Internal.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Internal.initPv lg v h) rfl
  · refine (Internal.matGen_eval liftC1 _
      (stepCtx (S := sigU (psC 5) [.real, .real]) (d := 1) [G] (K, Env.ints f 5) (A, (x, ())) g (j, ()) sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry1, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    rfl
  · rcases Internal.loop_cases 1 (fun _ => matUnit liftCU) (.param .here) (2 ^ lg)
      (uniformCtx (R := R) (S := sigU (psC 5) [.real, .real]) [G] (K, Env.ints f 5) (A, (x, ())) g ())
      with ⟨h1, h2⟩ | ⟨_, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · obtain ⟨hs2, hs4⟩ := Internal.matUnit_eval (Γ := []) liftCU
        (uniformCtx (R := R) (S := sigU (psC 5) [.real, .real]) [G] (K, Env.ints f 5) (A, (x, ())) g ()) () f
        (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) hc
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => rfl⟩
      refine (Internal.matFast_eval liftC1 _
        (stepCtx (S := sigU (psC 5) [.real, .real]) (d := 1) [G] (K, Env.ints f 5) (A, (x, ())) g (j, ()) sh v) f
        (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) hs2 hs4 a (p, (v : Int), ())).trans ?_
      simp only [entry1, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
      rfl
  · refine (Internal.matGen_eval liftC0 _
      (stepCtx (S := sigU (psC 5) [.real, .real]) (d := 0) [G] (K, Env.ints f 5) (A, (x, ())) g () sh v) f
      (fun k hk => Env.Lemmas.get_ints (R := R) 5 k hk f) a (p, (v : Int), ())).trans ?_
    simp only [entry0, full0, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    rfl

/-- **The columns of a lane are below `K`**: the entry number `i` of the lane `v` of `L` lanes over `K` columns
is the column `v + i * L`, below `K`. -/
theorem Internal.lane_entry_lt (K L v i : Nat) (hL : 0 < L) (hi : i < laneCount (K : Int) (L : Int) (v : Int)) :
    v + i * L < K := by
  unfold laneCount at hi
  have h0 : (0 : Int) ≤ (K : Int) - (v : Int) + (L : Int) - 1 := by
    by_contra hneg
    have hle : ((K : Int) - (v : Int) + (L : Int) - 1).tdiv (L : Int) ≤ 0 := by
      have := Int.tdiv_nonneg (a := -((K : Int) - (v : Int) + (L : Int) - 1)) (b := (L : Int)) (by omega)
        (by omega)
      rw [Int.neg_tdiv] at this
      omega
    rw [Int.toNat_eq_zero.mpr hle] at hi
    exact Nat.not_lt_zero _ hi
  rw [Int.tdiv_eq_ediv_of_nonneg h0] at hi
  have hq0 : (0 : Int) ≤ ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) :=
    Int.ediv_nonneg h0 (by omega)
  have hi' : ((i : Int) + 1) ≤ ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) := by omega
  have hmul : ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) * (L : Int)
      ≤ (K : Int) - (v : Int) + (L : Int) - 1 := Int.ediv_mul_le _ (by omega)
  have h3 : ((i : Int) + 1) * (L : Int) ≤ ((K : Int) - (v : Int) + (L : Int) - 1) / (L : Int) * (L : Int) :=
    Int.mul_le_mul_of_nonneg_right hi' (by omega)
  have h4 : ((i : Int) + 1) * (L : Int) = (i : Int) * (L : Int) + (L : Int) := by rw [Int.add_mul, Int.one_mul]
  have h5 : ((v + i * L : Nat) : Int) = (v : Int) + (i : Int) * (L : Int) := by push_cast; rfl
  omega

/-- **The lane of `gemvMatChunk` is the lane of `gemvChunkN`** (`Reduce.rowLane`) on a matrix and a vector whose
reads are the same: when the entry `(row, e)` of `A` at `ao + row * ar + e * ac` is the entry that `A'` has at
`F (row * K + e)`, and the entry of `x` at `xo + e * xs` is the entry `e` of `x'`, for every column `e` below
`K`. In every model. -/
theorem Internal.matLane_eq_rowLane (A x A' x' : BufView R .real) (F : Int → Int) (K L : Nat) (hL : 0 < L)
    (ao ar ac xo xs row : Int) (v : Nat)
    (hA : ∀ e : Nat, e < K → A.read (ao + row * ar + (e : Int) * ac) = A'.read (F (row * (K : Int) + (e : Int))))
    (hx : ∀ e : Nat, e < K → x.read (xo + (e : Int) * xs) = x'.read (e : Int)) :
    matLane A x (K : Int) (L : Int) ao ar ac xo xs row (v : Int) = rowLane A' x' F (K : Int) (L : Int) row (v : Int) := by
  unfold matLane rowLane rowLaneX
  simp only [id_eq]
  refine NumLean.KernelLang.Lemmas.forLoop_congr_states 0 _ _ _ _ fun j hj => ?_
  have hlt := Internal.lane_entry_lt K L v j hL hj
  have he : (v : Int) + ((0 : Int) + (j : Int)) * (L : Int) = ((v + j * L : Nat) : Int) := by
    push_cast; rw [Int.zero_add]
  rw [he, hA _ hlt, hx _ hlt]

/-- **The lane of a row reads the columns below `K` of the vector only**: `Reduce.rowLane` is the same on two
vectors whose entries below `K` are the same. In every model. -/
theorem Internal.rowLane_congr (A x x' : BufView R .real) (F : Int → Int) (K L : Nat) (hL : 0 < L) (row : Int)
    (v : Nat) (hx : ∀ e : Nat, e < K → x.read (e : Int) = x'.read (e : Int)) :
    rowLane A x F (K : Int) (L : Int) row (v : Int) = rowLane A x' F (K : Int) (L : Int) row (v : Int) := by
  unfold rowLane rowLaneX
  simp only [id_eq]
  refine NumLean.KernelLang.Lemmas.forLoop_congr_states 0 _ _ _ _ fun j hj => ?_
  have hlt := Internal.lane_entry_lt K L v j hL hj
  have he : (v : Int) + ((0 : Int) + (j : Int)) * (L : Int) = ((v + j * L : Nat) : Int) := by
    push_cast; rw [Int.zero_add]
  rw [he, hx _ hlt]

/-! ### `alpha * A x` stored through a layout -/

/-- The stores of the last step of `gemvMatSet`: the lane `0` stores `alpha * a` at `yo + g * ys`. -/
theorem Internal.setStep_writes {bs : List Ty} (gdims : List Nat) (K : Int) (f : Nat → Int) (yo ys : Int)
    (alpha : R) (bufs : Bufs R bs) (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (setStep bs).writes
        (stepCtx (R := R) gdims (S := sigU psS bs) (paramsS K f yo ys alpha) bufs g ()
          sh lid) (a, p, (v : Int), ())
      = if v < 1 then [outWrite (yo + (g : Int) * ys) (alpha * a)] else [] := by
  simp only [setStep, paramsS, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, stepCtx, Env.append, Internal.axisIndex_one]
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
    (gemvMatSet lg).body.RaceFree (R := R) (gemvMatSet lg).groupSize [G]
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
    (fun v h => (Internal.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).1)
    (fun v h => (Internal.laneCount_chunk K (2 ^ lg) (v : Int) hL (by omega) (by exact_mod_cast h)).2)
    _ rfl (fun v h => Internal.initPv lg v h) rfl
  · refine (Internal.matGen_eval (fun v => liftC1 (Var.inl v)) _
      (stepCtx (S := sigU psS [.real, .real]) (d := 1) [G] (paramsS K f yo ys alpha)
        (A, (x, ())) g (j, ()) sh v) f hf a (p, (v : Int), ())).trans ?_
    simp only [entry1, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    rfl
  · rcases Internal.loop_cases 1 (fun _ => matUnit (fun v => liftCU (Var.inl v))) (.param .here) (2 ^ lg)
      (uniformCtx (R := R) (S := sigU psS [.real, .real]) [G] (paramsS K f yo ys alpha)
        (A, (x, ())) g ())
      with ⟨h1, h2⟩ | ⟨_, hc, h1, h2⟩
    · exact Or.inl ⟨le_of_eq h1, h2⟩
    · obtain ⟨hs2, hs4⟩ := Internal.matUnit_eval (Γ := []) (fun v => liftCU (Var.inl v))
        (uniformCtx (R := R) (S := sigU psS [.real, .real]) [G] (paramsS K f yo ys alpha)
          (A, (x, ())) g ()) () f hf hc
      refine Or.inr ⟨h1, le_of_eq h2, fun sh v j a p _ => ?_, fun sh v j a p _ => rfl⟩
      refine (Internal.matFast_eval (fun v => liftC1 (Var.inl v)) _
        (stepCtx (S := sigU psS [.real, .real]) (d := 1) [G] (paramsS K f yo ys alpha)
          (A, (x, ())) g (j, ()) sh v) f hf hs2 hs4 a (p, (v : Int), ())).trans ?_
      simp only [entry1, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
      rfl
  · refine (Internal.matGen_eval (fun v => liftC0 (Var.inl v)) _
      (stepCtx (S := sigU psS [.real, .real]) (d := 0) [G] (paramsS K f yo ys alpha)
        (A, (x, ())) g () sh v) f hf a (p, (v : Int), ())).trans ?_
    simp only [entry0, full0, Expr.eval, Env.get, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
    rfl

end Reduce

end NumLean.KernelLang
