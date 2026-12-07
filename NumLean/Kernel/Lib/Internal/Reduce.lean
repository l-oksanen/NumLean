/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Kernel.IR.KFunLemmas

/-!
# Reductions: the proofs of the halving tree and of the lane programs

The proofs of the theorems of `Lib/ReduceLemmas.lean`, in the namespace `Reduce.Internal`:

* the steps of a level (`levelRead_eval`, `levelRead_writes`, `levelStore_eval`, `levelStore_writes`: what a work
  item computes and stores), `level_pair` (the state of the group after the two steps of a level), and
  `levels_inv`: **the halving tree in shared memory computes `Reduce.tree`**. From a state in which the work item
  `v` holds the value `f v` and the shared array holds these values, after the levels the work item `v` holds
  `Reduce.tree lg f lg v`: the lane `0` holds the sum of the tree;
* `lanes_step0`, `tree_out`: the first step of a lane program, and the tree followed by a last step that stores a
  function `φ` of the sum of the lane `0`; `lanes_outF` (and `lanes_out`, for the identity): what a group of a lane
  program stores;
* the general lane programs: `lanesStepU_eval`, `lanesStepU_writes`, `lanesStepF_writes`, `lanesStepV_writes`,
  `lanesBodyF_group`, `lanesBody_group`;
* `sumLanes`: `sum_group`, `evalGroup_sum` (a group stores the tree over the lane sums `Reduce.laneSum` of its
  lanes), `outStores_sum`, `sum_independent`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

theorem Internal.levelRead_eval (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (s : Int) (a : R) (p v : Int) :
    (levelRead (S := S) s).eval (stepCtx gdims params bufs g () sh lid) (a, p, v, ())
      = (if v < s then a + sh.1.read (v + s) else a, p, v, ()) := by
  simp only [levelRead, Stmt.eval, Expr.eval, Env.get, Env.set, Cmp.evalInt, RBin.eval, IBin.eval, Expr.loadN, stepCtx,
    Bufs.get, Bufs.append]
  by_cases h : v < s <;> simp [h]

theorem Internal.levelRead_writes (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (s : Int) (ρ : Env R [.real, .int, .int]) :
    (levelRead (S := S) s).writes (stepCtx gdims params bufs g () sh lid) ρ = [] := by
  simp only [levelRead, Stmt.writes]
  cases Expr.eval _ ρ (Expr.icmp Cmp.lt (Expr.var (.there (.there .here))) (Expr.litInt s)) <;> rfl

theorem Internal.levelStore_eval (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (s : Int) (ρ : Env R [.real, .int, .int]) :
    (levelStore (S := S) s).eval (stepCtx gdims params bufs g () sh lid) ρ = ρ := by
  simp only [levelStore, Stmt.eval]
  cases Expr.eval _ ρ (Expr.icmp Cmp.lt (Expr.var (.there (.there .here))) (Expr.litInt s)) <;> rfl

theorem Internal.levelStore_writes (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (sh : Bufs R [Ty.real]) (lid : Nat) (s : Int) (a : R) (p v : Int) :
    (levelStore (S := S) s).writes (stepCtx gdims params bufs g () sh lid) (a, p, v, ())
      = if v < s then [{ τ := .real, target := .here, idx := v, val := a }] else [] := by
  simp only [levelStore, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt]
  by_cases h : v < s <;> simp [h]

/-- A store to the shared array. -/
def bufWrite (i : Int) (x : R) : Write R ([Ty.real] ++ S.outs) := { τ := .real, target := .here, idx := i, val := x }

omit [ROps R] in
/-- What a store to the shared array puts at a position. -/
theorem Internal.at?_bufWrite (i : Int) (x : R) (p : Nat) :
    Write.at? (S := S) (Var.here : Var [Ty.real] .real) p (bufWrite i x) = if i = (p : Int) then some x else none :=
  rfl

omit [ROps R] in
/-- The locations of a store to the shared array: at most its index, once. -/
theorem Internal.keys_bufWrite (sh : Bufs R [Ty.real]) (i : Int) (x : R) :
    (Write.sharedKeys (S := S) sh [bufWrite i x]).Nodup ∧
    ∀ k ∈ Write.sharedKeys (S := S) sh [bufWrite i x], k = (0, i) := by
  have e : Write.sharedKeysAll (S := S) (shared := [Ty.real]) [bufWrite (R := R) i x] = [(0, i)] := rfl
  unfold Write.sharedKeys
  rw [e]
  refine ⟨(List.nodup_singleton _).filter _, fun k hk => ?_⟩
  exact List.mem_singleton.mp (List.mem_of_mem_filter hk)

/-- Lists of locations, one per work item, each at the index of its work item: no location twice. -/
theorem Internal.nodup_keys (L : Nat) (keys : Fin L → List (Nat × Int)) (hn : ∀ lid, (keys lid).Nodup)
    (h : ∀ lid, ∀ k ∈ keys lid, k = (0, (lid.val : Int))) : ((List.finRange L).flatMap keys).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun lid _ => hn lid, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange L) fun lid _ lid' _ hne => ?_
  intro k hk hk'
  have e1 := h lid k hk
  have e2 := h lid' k hk'
  rw [e1] at e2
  have : (lid.val : Int) = (lid'.val : Int) := (Prod.mk.inj e2).2
  exact hne (Fin.ext (by exact_mod_cast this))

/-- **One level of the tree**: from a state in which the work item `v` holds `a v`, after the two steps of the
level with the stride `s` the work item `v < s` holds `a v + buf[v + s]`, the others what they held, and the
shared array holds the new sums of the work items below `s`. Nothing is stored to the outputs. -/
theorem Internal.level_pair (L : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) (s : Nat)
    (hs : 2 * s ≤ L) (st : GroupState R [Ty.real] S.outs L [.real, .int, .int]) (a : Nat → R) (p : Nat → Int)
    (hsz : st.sh.1.size = L) (hpv : ∀ v (h : v < L), st.pv[v] = (a v, p v, (v : Int), ())) :
    let st' := ((Prog.step (levelRead (S := S) (s : Int))).seq
      ((Prog.step (levelStore (S := S) (s : Int))).seq Prog.skip)).eval L gdims params bufs g () st
    st'.sh.1.size = L ∧ st'.out = st.out ∧
    (∀ v (h : v < L), st'.pv[v] = (if v < s then a v + st.sh.1.get (v + s) else a v, p v, (v : Int), ())) ∧
    (∀ v, v < s → st'.sh.1.get v = a v + st.sh.1.get (v + s)) := by
  intro st'
  -- the state after the step that reads
  let st1 := (Prog.step (levelRead (S := S) (s : Int))).eval L gdims params bufs g () st
  have hst' : st' = (Prog.step (levelStore (S := S) (s : Int))).eval L gdims params bufs g () st1 := rfl
  have hpv1 : ∀ v (h : v < L), st1.pv[v] = (if v < s then a v + st.sh.1.get (v + s) else a v, p v, (v : Int), ()) := by
    intro v h
    rw [show st1.pv[v] = ((Prog.step (levelRead (S := S) (s : Int))).eval L gdims params bufs g () st).pv[v] from rfl,
      Prog.Lemmas.pv_eval_step _ _ _ _ _ _ _ _ v h, hpv v h, Internal.levelRead_eval]
    by_cases hv : v < s
    · have hv' : ((v : Int) < (s : Int)) := by exact_mod_cast hv
      rw [ite_eq_left hv', ite_eq_left hv]
      congr 2
      have : ((v : Int) + (s : Int)) = ((v + s : Nat) : Int) := by push_cast; rfl
      rw [this, BufView.Lemmas.read_natCast _ _ (by rw [hsz]; omega)]
    · have hv' : ¬((v : Int) < (s : Int)) := by exact_mod_cast hv
      rw [ite_eq_right hv', ite_eq_right hv]
  have hws1 : ((List.finRange L).flatMap fun lid : Fin L =>
      (levelRead (S := S) (s : Int)).writes (stepCtx gdims params bufs g () st.sh lid.val) st.pv[lid]) = [] := by
    simp [Internal.levelRead_writes]
  have hsh1 : st1.sh.1.size = L ∧ ∀ q, q < L → st1.sh.1.get q = st.sh.1.get q := by
    refine ⟨?_, fun q hq => ?_⟩
    · exact (Prog.Lemmas.size_sh_eval L gdims params bufs g (Var.here : Var [Ty.real] .real)
        (Prog.step (levelRead (S := S) (s : Int))) () st).trans hsz
    · have := (Prog.Lemmas.get_sh_step L gdims params bufs g (levelRead (S := S) (s : Int)) () st
        (Var.here : Var [Ty.real] .real) q (by show q < st.sh.1.size; rw [hsz]; exact hq)).2
      rw [hws1] at this
      exact this
  have hout1 : st1.out = st.out := by
    rw [show st1.out = ((Prog.step (levelRead (S := S) (s : Int))).eval L gdims params bufs g () st).out from rfl,
      Prog.Lemmas.out_eval_step]
    simp [Internal.levelRead_writes, Write.toOuts]
  -- the step that stores
  have hws2 : ((List.finRange L).flatMap fun lid : Fin L =>
      (levelStore (S := S) (s : Int)).writes (stepCtx gdims params bufs g () st1.sh lid.val) st1.pv[lid])
      = (List.finRange L).flatMap fun lid : Fin L =>
          if lid.val < s then [bufWrite (S := S) (lid.val : Int) (a lid.val + st.sh.1.get (lid.val + s))]
          else [] := by
    refine List.flatMap_congr fun lid _ => ?_
    rw [show st1.pv[lid] = st1.pv[lid.val] from rfl, hpv1 lid.val lid.isLt, Internal.levelStore_writes]
    by_cases hv : lid.val < s
    · have hv' : ((lid.val : Int) < (s : Int)) := by exact_mod_cast hv
      rw [ite_eq_left hv', ite_eq_left hv, ite_eq_left hv]; rfl
    · have hv' : ¬((lid.val : Int) < (s : Int)) := by exact_mod_cast hv
      rw [ite_eq_right hv', ite_eq_right hv]
  refine ⟨?_, ?_, fun v h => ?_, fun v hv => ?_⟩
  · rw [hst']
    exact (Prog.Lemmas.size_sh_eval L gdims params bufs g (Var.here : Var [Ty.real] .real)
      (Prog.step (levelStore (S := S) (s : Int))) () st1).trans hsh1.1
  · rw [hst', Prog.Lemmas.out_eval_step, hout1]
    suffices h : ((List.finRange L).flatMap fun lid : Fin L => Write.toOuts (S := S)
        ((levelStore (S := S) (s : Int)).writes (stepCtx gdims params bufs g () st1.sh lid.val) st1.pv[lid])) = [] by
      rw [h, List.append_nil]
    refine List.flatMap_eq_nil_iff.mpr fun lid _ => ?_
    rw [show st1.pv[lid] = st1.pv[lid.val] from rfl, hpv1 lid.val lid.isLt, Internal.levelStore_writes]
    split <;> simp [Write.toOuts, Var.split]
  · rw [hst', Prog.Lemmas.pv_eval_step _ _ _ _ _ _ _ _ v h, Internal.levelStore_eval]
    exact hpv1 v h
  · have hvL : v < L := by omega
    rw [hst']
    have := (Prog.Lemmas.get_sh_step L gdims params bufs g (levelStore (S := S) (s : Int)) () st1
      (Var.here : Var [Ty.real] .real) v (by show v < st1.sh.1.size; rw [hsh1.1]; exact hvL)).2
    rw [hws2] at this
    refine this.trans (Prog.Lemmas.valueAt_of_forall _ _ _ _ (fun w hw y hy => ?_)
      ⟨bufWrite (S := S) (v : Int) (a v + st.sh.1.get (v + s)), ?_, ?_⟩ _)
    · obtain ⟨lid, _, hw⟩ := List.mem_flatMap.mp hw
      by_cases hl : lid.val < s
      · rw [ite_eq_left hl, List.mem_singleton] at hw
        subst hw
        rw [Internal.at?_bufWrite] at hy
        by_cases he : ((lid.val : Nat) : Int) = (v : Int)
        · have : lid.val = v := by exact_mod_cast he
          rw [ite_eq_left he] at hy
          simp only [Option.some.injEq] at hy
          rw [← hy, this]
        · rw [ite_eq_right he] at hy
          exact absurd hy (by simp)
      · rw [ite_eq_right hl] at hw; exact absurd hw (by simp)
    · exact List.mem_flatMap.mpr ⟨⟨v, hvL⟩, List.mem_finRange _, by rw [ite_eq_left hv]; exact List.mem_singleton.mpr rfl⟩
    · rw [Internal.at?_bufWrite]; simp

/-- **The two steps of a level store to different locations**: the step that reads stores nothing, and in the
step that stores every work item stores at its own index. -/
theorem Internal.level_pair_raceFree (L : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) (s : Nat)
    (st : GroupState R [Ty.real] S.outs L [.real, .int, .int]) (a : Nat → R) (p : Nat → Int)
    (hpv : ∀ v (h : v < L), st.pv[v] = (a v, p v, (v : Int), ())) :
    ((Prog.step (levelRead (S := S) (s : Int))).seq
      ((Prog.step (levelStore (S := S) (s : Int))).seq Prog.skip)).RaceFree L gdims params bufs g () st := by
  refine ⟨?_, ?_, trivial⟩
  · show ((List.finRange L).flatMap fun lid : Fin L => Write.sharedKeys (S := S) st.sh
      ((levelRead (S := S) (s : Int)).writes (stepCtx gdims params bufs g () st.sh lid.val) st.pv[lid])).Nodup
    have : ((List.finRange L).flatMap fun lid : Fin L => Write.sharedKeys (S := S) st.sh
        ((levelRead (S := S) (s : Int)).writes (stepCtx gdims params bufs g () st.sh lid.val) st.pv[lid])) = [] :=
      List.flatMap_eq_nil_iff.mpr fun lid _ => by rw [Internal.levelRead_writes]; rfl
    rw [this]; exact List.nodup_nil
  · refine Internal.nodup_keys L _ (fun lid => ?_) (fun lid k hk => ?_)
    · show (Write.sharedKeys (S := S) _ ((levelStore (S := S) (s : Int)).writes _
        ((Prog.step (levelRead (S := S) (s : Int))).eval L gdims params bufs g () st).pv[lid.val])).Nodup
      rw [Prog.Lemmas.pv_eval_step _ _ _ _ _ _ _ _ lid.val lid.isLt, hpv lid.val lid.isLt, Internal.levelRead_eval,
        Internal.levelStore_writes]
      split
      · exact (Internal.keys_bufWrite _ _ _).1
      · exact List.nodup_nil
    · have hk' : k ∈ Write.sharedKeys (S := S) _ ((levelStore (S := S) (s : Int)).writes _
          ((Prog.step (levelRead (S := S) (s : Int))).eval L gdims params bufs g () st).pv[lid.val]) := hk
      rw [Prog.Lemmas.pv_eval_step _ _ _ _ _ _ _ _ lid.val lid.isLt, hpv lid.val lid.isLt, Internal.levelRead_eval,
        Internal.levelStore_writes] at hk'
      split at hk'
      · exact (Internal.keys_bufWrite _ _ _).2 k hk'
      · exact absurd hk' (by simp [Write.sharedKeys, Write.sharedKeysAll])

/-- **The invariant of a list of programs run one after the other**: every program is race free at the state it
starts from and takes `P` from its position to the next. -/
theorem Internal.seqOf_inv {shared : List Ty} (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    {d : Nat} {Γ : List Ty} (δ : Env R (counters d)) (P : Nat → GroupState R shared S.outs groupSize Γ → Prop) :
    ∀ (l : List (Prog S shared d Γ)) (k : Nat) (st : GroupState R shared S.outs groupSize Γ), P k st →
      (∀ (i : Nat) (h : i < l.length) (st' : GroupState R shared S.outs groupSize Γ), P (k + i) st' →
        l[i].RaceFree groupSize gdims params bufs g δ st' ∧ P (k + i + 1) (l[i].eval groupSize gdims params bufs g δ st')) →
      (Prog.seqOf l).RaceFree groupSize gdims params bufs g δ st ∧
        P (k + l.length) ((Prog.seqOf l).eval groupSize gdims params bufs g δ st)
  | [], _, _, h0, _ => ⟨trivial, h0⟩
  | [a], k, st, h0, hs => hs 0 (by simp) st h0
  | a :: b :: rest, k, st, h0, hs => by
    obtain ⟨r1, p1⟩ := hs 0 (by simp) st h0
    obtain ⟨r2, p2⟩ := Internal.seqOf_inv groupSize gdims params bufs g δ P (b :: rest) (k + 1) (a.eval groupSize gdims params bufs g δ st) p1
      (fun i h st' hp => by
        have := hs (i + 1) (by simp at h ⊢; omega) st' (by rw [show k + (i + 1) = k + 1 + i by omega]; exact hp)
        rw [show k + (i + 1) + 1 = k + 1 + i + 1 by omega] at this
        exact this)
    refine ⟨⟨r1, r2⟩, ?_⟩
    rw [show k + (a :: b :: rest).length = k + 1 + (b :: rest).length by simp; omega]
    exact p2

/-- The programs of a list one after the other: a fold over the list. -/
theorem Internal.eval_seqOf {shared : List Ty} (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    {d : Nat} {Γ : List Ty} (δ : Env R (counters d)) :
    ∀ (l : List (Prog S shared d Γ)) (st : GroupState R shared S.outs groupSize Γ),
      (Prog.seqOf l).eval groupSize gdims params bufs g δ st = l.foldl (fun st w => w.eval groupSize gdims params bufs g δ st) st
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, st => by
    show (Prog.seqOf (b :: rest)).eval groupSize gdims params bufs g δ (a.eval groupSize gdims params bufs g δ st) = _
    rw [Internal.eval_seqOf groupSize gdims params bufs g δ (b :: rest)]
    rfl

/-- **The halving tree in shared memory computes `Reduce.tree`.** From a state in which the work item `v` of
`2 ^ lg` holds `f v` and the shared array holds these values, after the levels the work item `v` holds
`tree lg f lg v`; nothing is stored to the outputs, and in every step the stores to the shared array go to
different locations. -/
theorem Internal.levels_inv (lg : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (st : GroupState R [Ty.real] S.outs (2 ^ lg) [.real, .int, .int]) (f : Nat → R) (p : Nat → Int)
    (hsz : st.sh.1.size = 2 ^ lg) (hpv : ∀ v (h : v < 2 ^ lg), st.pv[v] = (f v, p v, (v : Int), ()))
    (hbuf : ∀ v, v < 2 ^ lg → st.sh.1.get v = f v) :
    (levels (S := S) lg).RaceFree (2 ^ lg) gdims params bufs g () st ∧
    ((levels (S := S) lg).eval (2 ^ lg) gdims params bufs g () st).out = st.out ∧
    ∀ v (h : v < 2 ^ lg), ((levels (S := S) lg).eval (2 ^ lg) gdims params bufs g () st).pv[v]
      = (tree lg f lg v, p v, (v : Int), ()) := by
  unfold levels
  have key := Internal.seqOf_inv (2 ^ lg) gdims params bufs g ()
    (fun (k : Nat) (st' : GroupState R [Ty.real] S.outs (2 ^ lg) [.real, .int, .int]) =>
      st'.sh.1.size = 2 ^ lg ∧ st'.out = st.out ∧
      (∀ v (h : v < 2 ^ lg), st'.pv[v] = (tree lg f k v, p v, (v : Int), ())) ∧
      (∀ v, v < 2 ^ (lg - k) → st'.sh.1.get v = tree lg f k v))
    (List.ofFn fun lvl : Fin lg =>
      (Prog.step (levelRead (S := S) ((2 : Int) ^ (lg - 1 - lvl.val)))).seq
        ((Prog.step (levelStore (S := S) ((2 : Int) ^ (lg - 1 - lvl.val)))).seq Prog.skip))
    0 st ⟨hsz, rfl, hpv, fun v hv => hbuf v (by simpa using hv)⟩ (fun i hi st' hst' => ?_)
  · rw [List.length_ofFn, Nat.zero_add] at key
    exact ⟨key.1, key.2.2.1, key.2.2.2.1⟩
  · rw [Nat.zero_add] at hst' ⊢
    rw [List.getElem_ofFn]
    have hi' : i < lg := by simpa using hi
    obtain ⟨h1, h2, h3, h4⟩ := hst'
    have hpow : 2 * 2 ^ (lg - 1 - i) = 2 ^ (lg - i) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hle : 2 ^ (lg - i) ≤ 2 ^ lg := Nat.pow_le_pow_right (by omega) (by omega)
    have hcast : ((2 : Int) ^ (lg - 1 - i)) = ((2 ^ (lg - 1 - i) : Nat) : Int) := by push_cast; rfl
    show Prog.RaceFree _ _ _ _ _ ((Prog.step (levelRead (S := S) ((2 : Int) ^ (lg - 1 - i)))).seq
        ((Prog.step (levelStore (S := S) ((2 : Int) ^ (lg - 1 - i)))).seq Prog.skip)) _ _ ∧ _
    rw [hcast]
    refine ⟨Internal.level_pair_raceFree (2 ^ lg) gdims params bufs g (2 ^ (lg - 1 - i)) st'
      (fun v => tree lg f i v) p h3, ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := Internal.level_pair (2 ^ lg) gdims params bufs g (2 ^ (lg - 1 - i)) (by omega) st'
      (fun v => tree lg f i v) p h1 h3
    refine ⟨g1, g2.trans h2, fun v h => ?_, fun v hv => ?_⟩
    · rw [g3 v h]
      show _ = ((if v < 2 ^ (lg - 1 - i) then tree lg f i v + tree lg f i (v + 2 ^ (lg - 1 - i))
        else tree lg f i v), p v, (v : Int), ())
      by_cases hv : v < 2 ^ (lg - 1 - i)
      · rw [ite_eq_left hv, ite_eq_left hv, h4 _ (by omega)]
      · rw [ite_eq_right hv, ite_eq_right hv]
    · have hv' : v < 2 ^ (lg - 1 - i) := by
        have : lg - (i + 1) = lg - 1 - i := by omega
        rw [this] at hv; exact hv
      rw [g4 v hv', h4 _ (by omega)]
      show _ = (if v < 2 ^ (lg - 1 - i) then tree lg f i v + tree lg f i (v + 2 ^ (lg - 1 - i))
        else tree lg f i v)
      rw [ite_eq_left hv']

/-- The stores of the work items of a group when only the first one stores. -/
theorem Internal.flatMap_first {α : Type} (F : Nat → List α) : ∀ (n : Nat), 0 < n →
    ((List.finRange n).flatMap fun lid : Fin n => if lid.val < 1 then F lid.val else []) = F 0
  | 0, h => absurd h (by omega)
  | n + 1, _ => by
    rw [List.finRange_succ, List.flatMap_cons]
    have : ((List.map Fin.succ (List.finRange n)).flatMap fun lid : Fin (n + 1) =>
        if lid.val < 1 then F lid.val else []) = [] := by
      refine List.flatMap_eq_nil_iff.mpr fun lid hl => ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      simp
    rw [this]
    simp

/-- A store to the output of the kernel. -/
def outWrite {ps bs : List Ty} (i : Int) (x : R) :
    Write R ([Ty.real] ++ ({ params := ps, bufs := bs, outs := [.real] } : Sig).outs) :=
  { τ := .real, target := .there .here, idx := i, val := x }

/-- **The first step of a lane program**: every work item holds its lane value, the shared array holds the lane
values, nothing is stored to the outputs, and the stores go to different locations. -/
theorem Internal.lanes_step0 (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), ∃ (a : R) (p : Int), st0.pv[v] = (a, p, (v : Int), ()))
    (hout0 : st0.out = []) :
    ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0).sh.1.size = 2 ^ lg ∧
    (∀ v (h : v < 2 ^ lg), ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0).pv[v]
      = (lane v, pval v, (v : Int), ())) ∧
    (∀ v, v < 2 ^ lg → ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0).sh.1.get v = lane v) ∧
    ((Prog.step s0).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0).out = [] ∧
    (Prog.step s0).RaceFree (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0 := by
  have hws0 : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st0.sh lid.val) st0.pv[lid])
      = (List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) => [bufWrite (lid.val : Int) (lane lid.val)] := by
    refine List.flatMap_congr fun lid _ => ?_
    obtain ⟨a, p, e⟩ := hpv0 lid.val lid.isLt
    rw [show st0.pv[lid] = st0.pv[lid.val] from rfl, e, h0w _ lid.val a p lid.isLt]
  refine ⟨?_, fun v h => ?_, fun v hv => ?_, ?_, ?_⟩
  · exact (Prog.Lemmas.size_sh_eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g (Var.here : Var [Ty.real] .real)
      (Prog.step s0) () st0).trans hsz0
  · obtain ⟨a, p, e⟩ := hpv0 v h
    rw [Prog.Lemmas.pv_eval_step (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g s0 () st0 v h, e, h0e _ v a p h]
  · have := (Prog.Lemmas.get_sh_step (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g s0 () st0 (Var.here : Var [Ty.real] .real) v
      (by show v < st0.sh.1.size; rw [hsz0]; exact hv)).2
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
    obtain ⟨a, p, e⟩ := hpv0 lid.val lid.isLt
    rw [show st0.pv[lid] = st0.pv[lid.val] from rfl, e, h0w _ lid.val a p lid.isLt]
    simp [bufWrite, Write.toOuts, Var.split]
  · refine Internal.nodup_keys (2 ^ lg) _ (fun lid => ?_) (fun lid k hk => ?_)
    · obtain ⟨a, p, e⟩ := hpv0 lid.val lid.isLt
      show (Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) _ (s0.writes _ st0.pv[lid.val])).Nodup
      rw [e, h0w _ lid.val a p lid.isLt]
      exact (Internal.keys_bufWrite _ _ _).1
    · obtain ⟨a, p, e⟩ := hpv0 lid.val lid.isLt
      have hk' : k ∈ Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) _ (s0.writes _ st0.pv[lid.val]) := hk
      rw [e, h0w _ lid.val a p lid.isLt] at hk'
      exact (Internal.keys_bufWrite _ _ _).2 k hk'

/-- **The halving tree and the store of the group, from the lane values.** From a state in which the work item `v`
holds the value `lane v` and the shared array holds these values, with no store to the outputs so far, the levels
of the tree and a last step in which the first work item stores `φ` of its sum at `gi` store one value: `φ` of the
tree of the lane values; and the stores to the shared array go to different locations in every step. -/
theorem Internal.tree_out (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s1 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int) (φ : R → R)
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi (φ a)] else [])
    (st1 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz1 : st1.sh.1.size = 2 ^ lg)
    (hpv1 : ∀ (v : Nat) (h : v < 2 ^ lg), st1.pv[v] = (lane v, pval v, (v : Int), ()))
    (hbuf1 : ∀ v, v < 2 ^ lg → st1.sh.1.get v = lane v) (hout1 : st1.out = []) :
    ((levels lg).seq ((Prog.step s1).seq Prog.skip)).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st1 ∧
    (((levels lg).seq ((Prog.step s1).seq Prog.skip)).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st1).out
      = [{ τ := .real, target := .here, idx := gi, val := φ (tree lg lane lg 0) }] := by
  obtain ⟨hrfL, hout2, hpv2⟩ := Internal.levels_inv (S := { params := ps, bufs := bs, outs := [.real] }) lg gdims
    params bufs g st1 lane pval hsz1 hpv1 hbuf1
  generalize hst2 : (levels lg).eval (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params
    bufs g () st1 = st2 at hout2 hpv2
  have hw1 : ∀ lid : Fin (2 ^ lg),
      s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh lid.val)
        st2.pv[lid]
      = if lid.val < 1 then [outWrite gi (φ (tree lg lane lg lid.val))] else [] := by
    intro lid
    rw [show st2.pv[lid] = st2.pv[lid.val] from rfl, hpv2 lid.val lid.isLt, h1w _ lid.val _ _ lid.isLt]
  refine ⟨⟨hrfL, ?_, trivial⟩, ?_⟩
  · -- the last step stores to the output only
    rw [hst2]
    have : ((List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
        Write.sharedKeys (S := { params := ps, bufs := bs, outs := [.real] }) st2.sh
          (s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh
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
          (s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () st2.sh
            lid.val) st2.pv[lid]))
        = (List.finRange (2 ^ lg)).flatMap fun lid : Fin (2 ^ lg) =>
            if lid.val < 1 then [({ τ := .real, target := .here, idx := gi, val := φ (tree lg lane lg lid.val) } :
              Write R [Ty.real])] else [] := by
      refine List.flatMap_congr fun lid _ => ?_
      rw [hw1 lid]
      split <;> simp [outWrite, Write.toOuts, Var.split]
    rw [this]
    exact Internal.flatMap_first (fun v => [({ τ := .real, target := .here, idx := gi, val := φ (tree lg lane lg v) } :
      Write R [Ty.real])]) (2 ^ lg) (Nat.pos_of_ne_zero (by positivity))

/-- **What a group of a lane program stores**, from the state with the private variables `(acc, p, v)`, for a last
step that stores a function `fin` of the value of the tree; and in every step its stores to the shared array go to
different locations. -/
theorem Internal.lanes_outF_inner (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 s1 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int) (fin : R → R)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi (fin a)] else [])
    (st0 : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.real, .int, .int]) (hsz0 : st0.sh.1.size = 2 ^ lg)
    (hpv0 : ∀ (v : Nat) (h : v < 2 ^ lg), ∃ (a : R) (p : Int), st0.pv[v] = (a, p, (v : Int), ()))
    (hout0 : st0.out = []) :
    ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0 ∧
    (((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st0).out
      = [{ τ := .real, target := .here, idx := gi, val := fin (tree lg lane lg 0) }] := by
  obtain ⟨hsz1, hpv1, hbuf1, hout1, hrf0⟩ := Internal.lanes_step0 lg gdims params bufs g s0 lane pval h0e h0w st0
    hsz0 hpv0 hout0
  obtain ⟨hrf1, hout2⟩ := Internal.tree_out lg gdims params bufs g s1 lane pval gi fin h1w _ hsz1 hpv1 hbuf1 hout1
  refine ⟨⟨hrf0, hrf1⟩, ?_⟩
  rw [Prog.Lemmas.eval_seq]
  exact hout2

/-- **What a group of a lane program with a last step of its own stores**: as `Lemmas.lanes_out`, for a last
step in which the first work item stores `fin` of its value at `gi` of the output: the group stores
`fin (tree lg lane lg 0)`. -/
theorem Internal.lanes_outF (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 s1 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int) (fin : R → R)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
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
  refine Internal.lanes_outF_inner lg gdims params bufs g s0 s1 lane pval gi fin h0e h0w h1w _ hsz (fun v h => ?_) hout
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact ⟨_, _, by rw [hpv v h]⟩

/-- **What a group of a lane program stores.** A program of the shape of `sumLanes`: a first step
in which the work item `v` computes its lane value `lane v` and stores it to the shared array, the levels of the
tree, and a last step in which the first work item stores its sum at `gi` of the output. The group stores one
value: the sum of the tree of the lane values, `tree lg lane lg 0`; and in every step its stores to the shared
array go to different locations (`lanes_outF` for the identity). -/
theorem Internal.lanes_out (lg : Nat) {ps bs : List Ty} (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat)
    (s0 s1 : Stmt (stepSig { params := ps, bufs := bs, outs := [.real] } [Ty.real] 0) [.real, .int, .int])
    (lane : Nat → R) (pval : Nat → Int) (gi : Int)
    (h0e : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.eval (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = (lane v, pval v, (v : Int), ()))
    (h0w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s0.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = [bufWrite (v : Int) (lane v)])
    (h1w : ∀ (sh : Bufs R [Ty.real]) (v : Nat) (a : R) (p : Int), v < 2 ^ lg →
      s1.writes (stepCtx (S := { params := ps, bufs := bs, outs := [.real] }) gdims params bufs g () sh v)
        (a, p, (v : Int), ()) = if v < 1 then [outWrite gi a] else [])
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).RaceFree
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st ∧
    ((Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step s0).seq ((levels lg).seq ((Prog.step s1).seq Prog.skip))))).eval
      (S := { params := ps, bufs := bs, outs := [.real] }) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := gi, val := tree lg lane lg 0 }] :=
  Internal.lanes_outF lg gdims params bufs g s0 s1 lane pval gi (fun a => a) h0e h0w h1w st hsz hpv hout

/-- The index of the group `g` along the one axis of a launch is `g`, whatever the extent of the grid. -/
theorem Internal.axisIndex_one (gdims : List Nat) (g : Nat) : axisIndex gdims g 1 0 = g := by
  simp [axisIndex, axisStride]

/-! ### General lane programs -/

/-- What the first step of a general lane program computes: the fold of the update, from `0`. -/
theorem Internal.lanesStepU_eval (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepU lg ps bs cnt upd).eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = (forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0, (g : Int) * 2 ^ lg + v, (v : Int), ()) := by
  simp only [lanesStepU, Stmt.eval, Expr.eval, hc, hu]
  simp only [Env.get, Env.set, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 (C (v : Int) - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => U ρ.2.1 i acc) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at key ⊢
  exact key

/-- What the first step of a general lane program stores: the lane value, to the shared array. -/
theorem Internal.lanesStepU_writes (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepU lg ps bs cnt upd).writes (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = [bufWrite (v : Int) (forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0)] := by
  simp only [lanesStepU, Stmt.writes, Stmt.eval, Expr.eval, hc, hu]
  simp only [Env.get, Env.set, IBin.eval, stepCtx, Env.append, Internal.axisIndex_one]
  have k1 := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 (C (v : Int) - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => U ρ.2.1 i acc) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  have k2 := NumLean.KernelLang.Lemmas.forLoop_writes_nil
    (γ := Write R (stepSig (sigU ps bs) [Ty.real] 0).outs) 0 (C (v : Int) - 0).toNat
    (fun i (ρ : R × Int × Int × Unit) => (U ρ.2.2.1 i ρ.1, ρ.2)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at k1 k2
  simp only [List.nil_append, Int.sub_zero]
  refine (congrArg (· ++ _) (congrArg Prod.snd k2)).trans ?_
  refine (congrArg (fun L : R × Int × Int × Unit =>
    [({ τ := .real, target := .here, idx := L.2.2.1, val := L.1 } : Write R ([Ty.real] ++ [Ty.real]))]) k1).trans ?_
  rfl

/-- What the last step of a lane program with a last step of its own stores. -/
theorem Internal.lanesStepF_writes {ps bs : List Ty}
    (fin : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real) (gdims : List Nat)
    (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (Fv : R → R)
    (hf : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      fin.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = Fv ρ.1)
    (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepF ps bs fin).writes (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) (Fv a)] else [] := by
  simp only [lanesStepF, Stmt.writes, hf]
  simp only [Expr.eval, Env.get, Cmp.evalInt, stepCtx, Env.append, Internal.axisIndex_one]
  by_cases h : v < 1
  · have h' : ((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_true, Bool.cond_true, ite_true]; rfl
  · have h' : ¬((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_false, Bool.cond_false, ite_false]

/-- **A group of a general lane program with a last step of its own**: it stores one value to the output, at the
index of the group: `Fv` of the halving tree over the values of its `2 ^ lg` lanes, each the fold of the update
from `0`; its stores to the shared array go to different locations in every step. In every model. -/
theorem Internal.lanesBodyF_group (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (fin : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (Fv : R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (hf : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      fin.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = Fv ρ.1)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (lanesBodyF lg ps bs cnt upd fin).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((lanesBodyF lg ps bs cnt upd fin).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := Fv (tree lg (fun v => forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0) lg 0) }] :=
  Internal.lanes_outF lg (ps := ps) (bs := bs) gdims params bufs g
    (lanesStepU lg ps bs cnt upd) (lanesStepF ps bs fin) _ (fun v => (g : Int) * 2 ^ lg + (v : Int)) (g : Int) Fv
    (fun sh v a p _ => Internal.lanesStepU_eval lg cnt upd gdims params bufs g C U hc hu sh v a p v)
    (fun sh v a p _ => Internal.lanesStepU_writes lg cnt upd gdims params bufs g C U hc hu sh v a p v)
    (fun sh v a p _ => Internal.lanesStepF_writes fin gdims params bufs g Fv hf sh v a p v) st hsz hpv hout

/-- What the last step of a general lane program stores. -/
theorem Internal.lanesStepV_writes {ps bs : List Ty} (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs)
    (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat) (a : R) (p : Int) (v : Nat) :
    (lanesStepV ps bs).writes (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid)
        (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) a] else [] :=
  Internal.lanesStepF_writes (.var .here) gdims params bufs g (fun a => a) (fun _ _ _ => rfl) sh lid a p v

/-- **A group of a general lane program**: its stores to the shared array go to different locations in every
step, and it stores one value to the output, at the index of the group: the halving tree over the values of its
`2 ^ lg` lanes, each the fold of the update from `0`. In every model. -/
theorem Internal.lanesBody_group (lg : Nat) {ps bs : List Ty}
    (cnt : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.real, .int, .int] .int)
    (upd : Expr (stepSig (sigU ps bs) [Ty.real] 0) [.int, .real, .int, .int] .real)
    (gdims : List Nat) (params : Env R ps) (bufs : Bufs R bs) (g : Nat) (C : Int → Int) (U : Int → Int → R → R)
    (hc : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.real, .int, .int]),
      cnt.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = C ρ.2.2.1)
    (hu : ∀ (sh : Bufs R [Ty.real]) (lid : Nat) (ρ : Env R [.int, .real, .int, .int]),
      upd.eval (stepCtx (R := R) gdims (S := sigU ps bs) params bufs g () sh lid) ρ = U ρ.2.2.2.1 ρ.1 ρ.2.1)
    (st : GroupState R [Ty.real] [Ty.real] (2 ^ lg) [.int]) (hsz : st.sh.1.size = 2 ^ lg)
    (hpv : ∀ (v : Nat) (h : v < 2 ^ lg), st.pv[v] = ((v : Int), ())) (hout : st.out = []) :
    (lanesBody lg ps bs cnt upd).RaceFree (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st ∧
    ((lanesBody lg ps bs cnt upd).eval (S := sigU ps bs) (2 ^ lg) gdims params bufs g () st).out
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => forLoop 0 (C (v : Int)).toNat (fun i acc => U (v : Int) i acc) 0) lg 0 }] :=
  Internal.lanesBodyF_group lg cnt upd (.var .here) gdims params bufs g C U (fun a => a) hc hu (fun _ _ _ => rfl) st
    hsz hpv hout

/-! ### `sumLanes` -/

/-- The body of `sumLanes`: the lane sums, the levels of the tree, the store of the group's sum. -/
theorem Internal.sumLanes_body_eq (lg : Nat) :
    (sumLanes lg).body =
      Prog.letMut (Expr.zeroOf Ty.int) (Prog.letMut (Expr.zeroOf Ty.real)
        ((Prog.step (sumLanes.step0 lg)).seq
          ((Reduce.levels lg).seq ((Prog.step (sumLanes.step1 lg)).seq Prog.skip)))) := rfl

theorem Internal.sum_step0_eval (lg : Nat) (gdims : List Nat) (n P : Int) (x : BufView R .real) (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat)
    (a : R) (p : Int) (v : Nat) :
    (sumLanes.step0 lg).eval (stepCtx (R := R) gdims (S := { params := [.int, .int], bufs := [.real], outs := [.real] })
        (n, (P, ())) (x, ()) g () sh lid) (a, p, (v : Int), ())
      = (laneSum x n P ((g : Int) * 2 ^ lg + v), (g : Int) * 2 ^ lg + v, (v : Int), ()) := by
  simp only [sumLanes.step0, Stmt.eval, Expr.eval, Env.get, Env.set, IBin.eval, RBin.eval, Expr.loadN, stepCtx,
    Bufs.get, Bufs.append, Env.append, Internal.axisIndex_one]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => acc + x.read (ρ.1 + i * P)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at key ⊢
  exact key

theorem Internal.sum_step0_writes (lg : Nat) (gdims : List Nat) (n P : Int) (x : BufView R .real) (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat)
    (a : R) (p : Int) (v : Nat) :
    (sumLanes.step0 lg).writes (stepCtx (R := R) gdims (S := { params := [.int, .int], bufs := [.real], outs := [.real] })
        (n, (P, ())) (x, ()) g () sh lid) (a, p, (v : Int), ())
      = [bufWrite (v : Int) (laneSum x n P ((g : Int) * 2 ^ lg + v))] := by
  simp only [sumLanes.step0, Stmt.writes, Stmt.eval, Expr.eval, Env.get, Env.set, IBin.eval, RBin.eval, Expr.loadN, stepCtx,
    Bufs.get, Bufs.append, Env.append, Internal.axisIndex_one]
  have k1 := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun (ρ : Int × Int × Unit) i (acc : R) => acc + x.read (ρ.1 + i * P)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  have k2 := NumLean.KernelLang.Lemmas.forLoop_writes_nil
    (γ := Write R (stepSig { params := [.int, .int], bufs := [.real], outs := [.real] } [Ty.real] 0).outs) 0
    ((n - ((g : Int) * 2 ^ lg + (v : Int)) + P - 1).tdiv P - 0).toNat
    (fun i (ρ : R × Int × Int × Unit) => (ρ.1 + x.read (ρ.2.1 + i * P), ρ.2)) (litNatVal 0, (g : Int) * 2 ^ lg + (v : Int), (v : Int), ())
  rw [Int.sub_zero] at k1 k2
  simp only [List.nil_append, Int.sub_zero]
  refine (congrArg (· ++ _) (congrArg Prod.snd k2)).trans ?_
  refine (congrArg (fun L : R × Int × Int × Unit =>
    [({ τ := .real, target := .here, idx := L.2.2.1, val := L.1 } : Write R ([Ty.real] ++ [Ty.real]))]) k1).trans ?_
  rfl

theorem Internal.sum_step1_writes (lg : Nat) (gdims : List Nat) (n P : Int) (x : BufView R .real) (g : Nat) (sh : Bufs R [Ty.real]) (lid : Nat)
    (a : R) (p : Int) (v : Nat) :
    (sumLanes.step1 lg).writes (stepCtx (R := R) gdims (S := { params := [.int, .int], bufs := [.real], outs := [.real] })
        (n, (P, ())) (x, ()) g () sh lid) (a, p, (v : Int), ())
      = if v < 1 then [outWrite (g : Int) a] else [] := by
  simp only [sumLanes.step1, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, stepCtx, Env.append, Internal.axisIndex_one]
  by_cases h : v < 1
  · have h' : ((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_true, Bool.cond_true, ite_true]; rfl
  · have h' : ¬((v : Int) < 1) := by exact_mod_cast h
    simp only [h', h, decide_false, Bool.cond_false, ite_false]
/-- **A group of `sumLanes`**: in every step its stores to the shared array go to different locations, and it stores
one value to the output, at the index of the group: the sum of the halving tree over the lane values of its
`2 ^ lg` lanes. In every model. -/
theorem Internal.sum_group (lg : Nat) (n P : Int) (x : BufView R .real) (G g : Nat) :
    (sumLanes lg).body.RaceFree (R := R) (sumLanes lg).groupSize [G] (n, (P, ()))
      (x, ()) g () (sumLanes lg).initState ∧
    (sumLanes lg).evalGroup (R := R) (n, (P, ())) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSum x n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] := by
  unfold Kernel.evalGroup
  rw [Internal.sumLanes_body_eq]
  refine Internal.lanes_out lg (ps := [.int, .int]) [G] (bs := [.real]) (n, (P, ())) (x, ()) g
    (sumLanes.step0 lg) (sumLanes.step1 lg) _ (fun v => (g : Int) * 2 ^ lg + (v : Int)) (g : Int)
    (fun sh v a p _ => Internal.sum_step0_eval lg [G] n P x g sh v a p v)
    (fun sh v a p _ => Internal.sum_step0_writes lg [G] n P x g sh v a p v)
    (fun sh v a p _ => Internal.sum_step1_writes lg [G] n P x g sh v a p v) _ rfl (fun v h => ?_) rfl
  show (Vector.ofFn fun lid : Fin (2 ^ lg) => axisEnvFrom (R := R) [2 ^ lg] lid.val 1 0)[v] = _
  rw [Vector.getElem_ofFn]
  show ((((v / 1) % 2 ^ lg : Nat) : Int), ()) = _
  rw [Nat.div_one, Nat.mod_eq_of_lt h]

/-- **What a group of `sumLanes` stores**, in every model. -/
theorem Internal.evalGroup_sum (lg : Nat) (n P : Int) (x : BufView R .real) (G g : Nat) :
    (sumLanes lg).evalGroup (R := R) (n, (P, ())) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSum x n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  (Internal.sum_group lg n P x G g).2

/-- The stores of a launch of `sumLanes` to the output: for every group, its sum at its index. -/
theorem Internal.outStores_sum (lg : Nat) (n P : Int) (x : BufView R .real) (G : Nat) :
    (sumLanes lg).outStores (R := R) (n, (P, ())) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSum x n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0) := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [Internal.evalGroup_sum]
  rfl

/-- **The launch of `sumLanes` is independent**, for every input, grid of groups and output size: `Kernel.run` can
be called. -/
theorem Internal.sum_independent (lg : Nat) (n P : Int) (x : BufView R .real) (G m : Nat) :
    (sumLanes lg).Independent (R := R) (n, (P, ())) (x, ()) [G] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => (Internal.sum_group lg n P x G g).1) ?_
  rw [Internal.outStores_sum]
  refine Stores.Lemmas.independent_of_inj G (fun _ => 1) (fun g _ => (g : Int)) _ fun g s g' s' _ hs _ hs' _ he => ?_
  exact ⟨by exact_mod_cast he, by omega⟩

end Reduce

end NumLean.KernelLang
