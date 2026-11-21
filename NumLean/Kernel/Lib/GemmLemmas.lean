module

public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Run.TensorLemmas

/-!
# The tiled matrix product computes the fold over `k`, in every model

`Gemm.Lemmas.evalGroup_eq`: **what a work-group of `gemmTiled` stores**. The work item `lid` of the group `g` of a
grid of `gyn x gxn` groups has the output `(row, col)` (`Gemm.row`, `Gemm.col`); when it is inside the `I x J`
product it stores, at `row * J + col`, the value `Gemm.entry A B J K row col K`: the sum
`0 + A[row, 0] B[0, col] + A[row, 1] B[1, col] + …` of the `K` terms in the order of `k`, and it stores nothing
otherwise. This holds in every model, so on the floats and on the device the kernel does these operations in this
order: it is NumLean's fold of the product.

The proof is one invariant of the loop over the tiles of `k` (`Gemm.Inv`): after `t` tiles nothing is stored to
the output, the two shared tiles have their sizes, and every work item holds its indices and the fold of the first
`min (t ts) K` terms. A step of the loop first stores the tiles (`get_sh_step` and the unique writer of every
slot say what a work item then reads), then runs the inner loop, which has its own invariant.

`Gemm.Lemmas.independent`: **the launch is independent**, for every tile size, extents, inputs and grid of groups,
so `Kernel.run` can be called. Every step is safe (`stepsSafe`), and the destination `row * J + col` of an output
determines the group and the work item (`dest_inj`).

`Gemm.Lemmas.slot_row` and `Gemm.Lemmas.slot_col` are the arithmetic of the slots of a tile.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- The private variables of a work item: `(acc, j, i, ty, tx)`. -/
abbrev Priv : List Ty := [.real, .int, .int, .int, .int]

/-- The state of a group after `t` tiles of `k`: nothing stored to the output yet, the shared tiles have their
sizes, and every work item holds its indices and, when its output is inside the product, the fold of the first
`min (t ts) K` terms of its entry. -/
def Inv (ts I J K : Nat) (A B : BufView R .real) (gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.real, .real] [.real] (ts * ts) Priv) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st.sh).size = ts * ts ∧
  (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st.sh).size = ts * ts ∧
  ∀ (lid : Nat) (h : lid < ts * ts), ∃ acc : R,
    st.pv[lid] = (acc, ((col ts gxn g lid : Nat) : Int), ((row ts gyn gxn g lid : Nat) : Int),
      ((ty ts lid : Nat) : Int), ((tx ts lid : Nat) : Int), ()) ∧
    (row ts gyn gxn g lid < I → col ts gxn g lid < J →
      acc = entry A B J K (row ts gyn gxn g lid) (col ts gxn g lid) (min (t * ts) K))

namespace Lemmas

/-- One more term of the fold: a fused multiply-add onto the fold of the terms before it. -/
theorem entry_succ (A B : BufView R .real) (J K i j n : Nat) :
    entry A B J K i j (n + 1)
      = ROps.fma (A.read (((i * K + n : Nat) : Int))) (B.read (((n * J + j : Nat) : Int))) (entry A B J K i j n) := rfl


/-- The slot `(ty, kk)` of a tile: its position is inside the tile, and it is the slot of the work item with the
same row and the column `kk`. -/
theorem slot_row (ts lid kk : Nat) (hts : 0 < ts) (hk : kk < ts) :
    ty ts lid * ts + kk < ts * ts ∧ ty ts (ty ts lid * ts + kk) = ty ts lid ∧ tx ts (ty ts lid * ts + kk) = kk := by
  have hq : ty ts lid < ts := Nat.mod_lt _ hts
  refine ⟨?_, ?_, ?_⟩
  · calc ty ts lid * ts + kk < ty ts lid * ts + ts := by omega
      _ = (ty ts lid + 1) * ts := by rw [Nat.succ_mul]
      _ ≤ ts * ts := Nat.mul_le_mul_right ts hq
  · show (ty ts lid * ts + kk) / ts % ts = ty ts lid
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hts, Nat.div_eq_of_lt hk, Nat.zero_add, Nat.mod_eq_of_lt hq]
  · show (ty ts lid * ts + kk) / 1 % ts = kk
    rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- The slot `(kk, tx)` of a tile. -/
theorem slot_col (ts lid kk : Nat) (hts : 0 < ts) (hk : kk < ts) :
    kk * ts + tx ts lid < ts * ts ∧ ty ts (kk * ts + tx ts lid) = kk ∧ tx ts (kk * ts + tx ts lid) = tx ts lid := by
  have hm : tx ts lid < ts := Nat.mod_lt _ hts
  refine ⟨?_, ?_, ?_⟩
  · calc kk * ts + tx ts lid < kk * ts + ts := by omega
      _ = (kk + 1) * ts := by rw [Nat.succ_mul]
      _ ≤ ts * ts := Nat.mul_le_mul_right ts hk
  · show (kk * ts + tx ts lid) / ts % ts = kk
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hts, Nat.div_eq_of_lt hm, Nat.zero_add, Nat.mod_eq_of_lt hk]
  · show (kk * ts + tx ts lid) / 1 % ts = tx ts lid
    rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- A position `a n + b` with `b < n` gives `a` and `b`. -/
theorem pos_inj {n a b a' b' : Nat} (hb : b < n) (hb' : b' < n) (h : a * n + b = a' * n + b') : a = a' ∧ b = b' := by
  have hn : 0 < n := by omega
  have e1 : (a * n + b) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (a' * n + b') / n = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb', Nat.zero_add]
  have ha : a = a' := by rw [← e1, ← e2, h]
  subst ha
  exact ⟨rfl, by omega⟩

/-- **The destination of an output determines the group and the work item**: two work items whose outputs are
inside the product and have the same position are the same work item of the same group. -/
theorem dest_inj (ts J gyn gxn : Nat) {g g' lid lid' : Nat} (h : lid < ts * ts) (h' : lid' < ts * ts)
    (hg : g < gyn * gxn) (hg' : g' < gyn * gxn)
    (hc : col ts gxn g lid < J) (hc' : col ts gxn g' lid' < J)
    (he : row ts gyn gxn g lid * J + col ts gxn g lid = row ts gyn gxn g' lid' * J + col ts gxn g' lid') :
    g = g' ∧ lid = lid' := by
  have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by subst e; simp at h)
  have hgx : 0 < gxn := Nat.pos_of_ne_zero (fun e => by subst e; simp at hg)
  obtain ⟨hr, hcol⟩ := pos_inj hc hc' he
  obtain ⟨hgy, hty⟩ := pos_inj (b := ty ts lid) (b' := ty ts lid') (Nat.mod_lt _ hts) (Nat.mod_lt _ hts) hr
  obtain ⟨hgxe, htx⟩ := pos_inj (b := tx ts lid) (b' := tx ts lid') (Nat.mod_lt _ hts) (Nat.mod_lt _ hts) hcol
  change lid / ts % ts = lid' / ts % ts at hty
  change lid / 1 % ts = lid' / 1 % ts at htx
  change g / gxn % gyn = g' / gxn % gyn at hgy
  change g / 1 % gxn = g' / 1 % gxn at hgxe
  rw [Nat.div_one, Nat.div_one] at htx hgxe
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h')] at hty
  rw [Nat.mul_comm] at hg hg'
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hg), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hg')] at hgy
  refine ⟨?_, ?_⟩
  · rw [← Nat.div_add_mod g gxn, ← Nat.div_add_mod g' gxn, hgy, hgxe]
  · rw [← Nat.div_add_mod lid ts, ← Nat.div_add_mod lid' ts, hty, htx]

end Lemmas

end Gemm

open Gemm Gemm.Lemmas in
/-- **What a group of the tiled product stores**: every work item whose output `(row, col)` is inside the
product stores, at `row * J + col`, the fold of the `K` terms `A[row, k] * B[k, col]` in the order of `k`
(`Gemm.entry`); the others store nothing. In every model, for every grid of `gyn x gxn` groups. -/
theorem Gemm.Lemmas.evalGroup_eq (ts I J K gyn gxn : Nat) (A B : BufView R .real) (g : Nat) :
    (gemmTiled ts).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] g
      = (List.finRange (ts * ts)).flatMap fun (lid : Fin (ts * ts)) =>
          if row ts gyn gxn g lid.val < I ∧ col ts gxn g lid.val < J then
            [({ τ := .real, target := .here,
                idx := ((row ts gyn gxn g lid.val * J + col ts gxn g lid.val : Nat) : Int),
                val := entry A B J K (row ts gyn gxn g lid.val) (col ts gxn g lid.val) K } : Write R [.real])]
          else [] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.gparams Kernel.lsize
  simp only [gemmTiled, out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  -- the size of the group and the number of axes, as numbers
  rw [show axesSize [ts, ts] = ts * ts from rfl]
  generalize hst0 : Prog.eval (R := R) _ _ _ _ (Prog.step _) _ _ = st0
  have h0 : Inv ts I J K A B gyn gxn g 0 st0 := by
    subst hst0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ (by simp [Prog.noOut, Stmt.storesTo])]
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · intro lid h
      refine ⟨0, ?_, fun _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ lid h]
        simp [Stmt.eval, Expr.eval, Env.set, Env.get, IBin.eval, wctx, Env.append, col, row, gx, gy, tx, ty,
          litNatVal, axisEnv, axisEnvFrom, axesSize]
      · simp [entry]
  clear hst0
  generalize hstL : Prog.eval (R := R) _ _ _ _ (Prog.forRange _ _ _) _ _ = stL
  have hL : Inv ts I J K A B gyn gxn g ((((K : Int) + (ts : Int) - 1).tdiv (ts : Int) - 0).toNat) stL := by
    subst hstL
    refine eval_forRange_inv
      (S := { params := counters [ts, ts].length ++ [Ty.int, Ty.int, Ty.int], bufs := [Ty.real, Ty.real],
              outs := [Ty.real] })
      _ _ _ _ _ _ _ _ _ (Inv ts I J K A B gyn gxn g) h0 ?_
    intro t st' ht hinv
    simp only [eval_seq, eval_skip]
    obtain ⟨hout, hA, hB, hpv⟩ := hinv
    -- the step that loads the tiles: the private variables and the output do not change
    generalize hst1 : Prog.eval (R := R) _ _ _ _ (Prog.step (Stmt.seq _ _)) _ st' = st1
    have h1o : st1.out = [] := by
      subst hst1
      exact (out_eval_of_noOut _ _ _ _ _ (by simp [Prog.noOut, Stmt.storesTo, Var.idx]) _ _).trans hout
    have h1A : (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st1.sh).size = ts * ts := by
      subst hst1; rw [size_sh_eval]; exact hA
    have h1B : (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st1.sh).size = ts * ts := by
      subst hst1; rw [size_sh_eval]; exact hB
    have h1pv : ∀ (lid : Nat) (h : lid < ts * ts), st1.pv[lid] = st'.pv[lid] := by
      intro lid h
      subst hst1
      rw [pv_eval_step _ _ _ _ _ _ _ lid h]
      rfl
    have h1As : ∀ (p : Nat) (hp : p < ts * ts),
        (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st1.sh).get p
          = bif decide (((row ts gyn gxn g p : Nat) : Int) < (I : Int))
              && decide ((t : Int) * (ts : Int) + ((tx ts p : Nat) : Int) < (K : Int))
            then A.read (((row ts gyn gxn g p : Nat) : Int) * (K : Int) + ((t : Int) * (ts : Int) + ((tx ts p : Nat) : Int)))
            else litSciVal 0 true 1 := by
      intro p hp
      subst hst1
      rw [(get_sh_step _ _ _ _ _ _ _ Var.here p (by rw [hA]; exact hp)).2]
      refine valueAt_of_forall _ _ _ _ ?_ ?_ _
      · intro w hw y hy
        obtain ⟨lid, _, hw⟩ := List.mem_flatMap.mp hw
        simp only [Stmt.writes, Stmt.eval, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, wctx, Env.get] at hy
          obtain ⟨hlp, hy⟩ := hy
          subst hlp
          obtain ⟨acc, he, _⟩ := hpv lid.val hp
          rw [← hy]
          simp [he, Expr.loadN, Expr.eval, Env.get, Env.append, Cmp.evalInt, IBin.eval, Bufs.get, Bufs.append,
            axisEnv, axisEnvFrom]
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, wctx, Env.get] at hy
      · refine ⟨_, List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_finRange _, List.mem_cons_self ..⟩, ?_⟩
        simp [Write.at?, Var.split, Var.castTo?, Expr.eval, wctx, Env.get]
    have h1Bs : ∀ (p : Nat) (hp : p < ts * ts),
        (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st1.sh).get p
          = bif decide ((t : Int) * (ts : Int) + ((ty ts p : Nat) : Int) < (K : Int))
              && decide (((col ts gxn g p : Nat) : Int) < (J : Int))
            then B.read (((t : Int) * (ts : Int) + ((ty ts p : Nat) : Int)) * (J : Int) + ((col ts gxn g p : Nat) : Int))
            else litSciVal 0 true 1 := by
      intro p hp
      subst hst1
      rw [(get_sh_step _ _ _ _ _ _ _ (Var.there Var.here) p (by rw [hB]; exact hp)).2]
      refine valueAt_of_forall _ _ _ _ ?_ ?_ _
      · intro w hw y hy
        obtain ⟨lid, _, hw⟩ := List.mem_flatMap.mp hw
        simp only [Stmt.writes, Stmt.eval, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, wctx, Env.get] at hy
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, wctx, Env.get] at hy
          obtain ⟨hlp, hy⟩ := hy
          subst hlp
          obtain ⟨acc, he, _⟩ := hpv lid.val hp
          rw [← hy]
          simp [he, Expr.loadN, Expr.eval, Env.get, Env.append, Cmp.evalInt, IBin.eval, Bufs.get, Bufs.append,
            axisEnv, axisEnvFrom]
      · refine ⟨_, List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_finRange _,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
        simp [Write.at?, Var.split, Var.castTo?, Expr.eval, wctx, Env.get]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (out_eval_of_noOut _ _ _ _ _ (by simp [Prog.noOut, Stmt.storesTo]) _ _).trans h1o
    · rw [size_sh_eval]; exact h1A
    · rw [size_sh_eval]; exact h1B
    · intro lid h
      obtain ⟨acc, he, hacc⟩ := hpv lid h
      rw [pv_eval_step _ _ _ _ _ _ _ lid h, h1pv lid h, he]
      simp only [Stmt.eval, Expr.eval]
      have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by subst e; simp at h)
      generalize hF : (fun (i : Int) (ρ : Env R Priv) => (cond _ _ _ : Env R (Ty.int :: Priv)).2) = F
      have key := Lemmas.forLoop_inv_count
        (fun (k : Nat) (ρ : Env R Priv) => ∃ a : R,
          ρ = (a, ((col ts gxn g lid : Nat) : Int), ((row ts gyn gxn g lid : Nat) : Int),
            ((ty ts lid : Nat) : Int), ((tx ts lid : Nat) : Int), ()) ∧
          (row ts gyn gxn g lid < I → col ts gxn g lid < J →
            a = entry A B J K (row ts gyn gxn g lid) (col ts gxn g lid) (min (t * ts + k) K)))
        0 ((ts : Int) - 0).toNat F
        (acc, ((col ts gxn g lid : Nat) : Int), ((row ts gyn gxn g lid : Nat) : Int),
          ((ty ts lid : Nat) : Int), ((tx ts lid : Nat) : Int), ())
        ⟨acc, rfl, by simpa using hacc⟩ ?_
      · obtain ⟨a, ha, hfa⟩ := key
        refine ⟨a, ha, fun h1 h2 => ?_⟩
        rw [hfa h1 h2]
        congr 2
        simp [Nat.succ_mul]
      · intro k ρ hk hP
        obtain ⟨a, rfl, hfa⟩ := hP
        subst hF
        simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, Env.get, Env.set, IBin.eval, Cmp.evalInt, wctx,
          Env.append, Expr.loadN, Expr.eval, Bufs.get, Bufs.append]
        have hk' : k < ts := by simpa using hk
        simp only [Int.zero_add]
        by_cases hc : (t : Int) * (ts : Int) + (k : Int) < (K : Int)
        · simp only [hc, decide_true, Bool.cond_true]
          refine ⟨_, rfl, fun h1 h2 => ?_⟩
          have hcN : t * ts + k < K := by exact_mod_cast hc
          have h1' : ((row ts gyn gxn g lid : Nat) : Int) < (I : Int) := by exact_mod_cast h1
          have h2' : ((col ts gxn g lid : Nat) : Int) < (J : Int) := by exact_mod_cast h2
          -- the entry of the tile of `A`: stored by the work item of the same row and the column `k`
          obtain ⟨hp, hpty, hptx⟩ := slot_row ts lid k hts hk'
          have eA : ((ty ts lid : Nat) : Int) * (ts : Int) + (k : Int) = ((ty ts lid * ts + k : Nat) : Int) := by
            push_cast; rfl
          have hrow : row ts gyn gxn g (ty ts lid * ts + k) = row ts gyn gxn g lid := by
            unfold row; rw [hpty]
          have hA' : st1.sh.1.read (((ty ts lid : Nat) : Int) * (ts : Int) + (k : Int))
              = A.read (((row ts gyn gxn g lid : Nat) : Int) * (K : Int) + ((t : Int) * (ts : Int) + (k : Int))) := by
            rw [eA, BufView.Lemmas.read_natCast _ _ (by rw [show st1.sh.1.size = ts * ts from h1A]; exact hp)]
            rw [show st1.sh.1.get (ty ts lid * ts + k) = _ from h1As _ hp, hrow, hptx]
            simp only [h1', hc, decide_true, Bool.and_self, Bool.cond_true]
          -- the entry of the tile of `B`: stored by the work item of the row `k` and the same column
          obtain ⟨hq, hqty, hqtx⟩ := slot_col ts lid k hts hk'
          have eB : (k : Int) * (ts : Int) + ((tx ts lid : Nat) : Int) = ((k * ts + tx ts lid : Nat) : Int) := by
            push_cast; rfl
          have hcol : col ts gxn g (k * ts + tx ts lid) = col ts gxn g lid := by
            unfold col; rw [hqtx]
          have hB' : st1.sh.2.1.read ((k : Int) * (ts : Int) + ((tx ts lid : Nat) : Int))
              = B.read (((t : Int) * (ts : Int) + (k : Int)) * (J : Int) + ((col ts gxn g lid : Nat) : Int)) := by
            rw [eB, BufView.Lemmas.read_natCast _ _ (by rw [show st1.sh.2.1.size = ts * ts from h1B]; exact hq)]
            rw [show st1.sh.2.1.get (k * ts + tx ts lid) = _ from h1Bs _ hq, hcol, hqty]
            simp only [h2', hc, decide_true, Bool.and_self, Bool.cond_true]
          rw [hA', hB', hfa h1 h2]
          have hmin1 : min (t * ts + k) K = t * ts + k := by omega
          have hmin2 : min (t * ts + (k + 1)) K = t * ts + k + 1 := by omega
          rw [hmin1, hmin2]
          rw [entry_succ]
          push_cast
          rfl
        · simp only [hc, decide_false, Bool.cond_false]
          refine ⟨a, rfl, fun h1 h2 => ?_⟩
          have hcN : ¬(t * ts + k < K) := fun hh => hc (by exact_mod_cast hh)
          rw [hfa h1 h2]
          congr 1
          omega
  obtain ⟨hLo, _, _, hLpv⟩ := hL
  rw [hLo, List.nil_append]
  refine List.flatMap_congr fun lid _ => ?_
  obtain ⟨acc, he, hacc⟩ := hLpv lid.val lid.isLt
  have he' : stL.pv[lid] = _ := he
  rw [he']
  simp [Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, Write.toOuts, wctx, Env.append, axisEnv, axisEnvFrom]
  by_cases hc : row ts gyn gxn g lid.val < I ∧ col ts gxn g lid.val < J
  · simp only [hc.1, hc.2, and_self, ↓reduceIte]
    have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by have := lid.isLt; subst e; simp at this)
    -- all the tiles of `k` are done: the fold has its `K` terms
    have hN : (((K : Int) + (ts : Int) - 1).tdiv (ts : Int) - 0).toNat = (K + ts - 1) / ts := by
      rw [Int.sub_zero, show ((K : Int) + (ts : Int) - 1) = ((K + ts - 1 : Nat) : Int) by omega,
        Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv, Int.toNat_natCast]
    have hmin : min ((((K : Int) + (ts : Int) - 1).tdiv (ts : Int) - 0).toNat * ts) K = K := by
      rw [hN]
      have h1 := Nat.div_add_mod (K + ts - 1) ts
      have h2 := Nat.mod_lt (K + ts - 1) hts
      rw [Nat.mul_comm] at h1
      omega
    have hacc' := hacc hc.1 hc.2
    rw [hmin] at hacc'
    rw [hacc']
    rfl
  · simp only [hc, ↓reduceIte]
    rfl

open Gemm Gemm.Lemmas in
/-- Every step of the tiled product is safe: the step that loads the tiles stores `As[lid]` and `Bs[lid]`, the
others store to no shared array. -/
theorem Gemm.Lemmas.stepsSafe (ts I J K gyn gxn : Nat) (A B : BufView R .real) (g : Nat) :
    (gemmTiled ts).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (ts * ts)
        ((gemmTiled ts).gparams ((I : Int), ((J : Int), ((K : Int), ()))) [gyn, gxn] g) (A, (B, ())) g s) := by
  simp only [gemmTiled, Prog.AllSteps]
  refine ⟨stepSafe_of_noShared _ _ _ _ _ (by simp [Stmt.sharedStores, Stmt.storesTo]),
    ⟨?_, stepSafe_of_noShared _ _ _ _ _ (by simp [Stmt.sharedStores, Stmt.storesTo]), trivial⟩,
    stepSafe_of_noShared _ _ _ _ _ (by simp [Stmt.sharedStores, Stmt.storesTo, Var.idx]), trivial⟩
  refine stepSafe_of_disjoint _ _ _ _ _ ?_ ?_
  · intro δ sh ρ lid
    rw [sharedKeysAll_eq]
    simp [Stmt.writes, Var.idx]
  · intro δ sh ρ ρ' lid lid' k hk hk'
    rw [sharedKeysAll_eq] at hk hk'
    simp [Stmt.writes, Var.idx, Expr.eval, wctx, Env.get] at hk hk'
    rcases hk with rfl | rfl <;> rcases hk' with hk' | hk' <;>
      simp only [Prod.mk.injEq, true_and, Nat.zero_ne_one, Nat.one_ne_zero, false_and] at hk' <;>
      exact Fin.ext (by exact_mod_cast hk')

/-- An element of a list that is one element under a condition, and empty otherwise. -/
theorem Gemm.Lemmas.mem_ite_singleton {α : Type} {c : Prop} [Decidable c] {x a : α}
    (h : a ∈ (if c then [x] else [])) : c ∧ a = x := by
  split at h
  · exact ⟨‹c›, List.mem_singleton.mp h⟩
  · cases h

open Gemm Gemm.Lemmas in
/-- **The launch of the tiled product is independent**, for every tile size, extents, inputs, grid of
`gyn x gxn` groups and output size: the proposition that `Kernel.run` demands. -/
theorem Gemm.Lemmas.independent (ts I J K gyn gxn : Nat) (A B : BufView R .real) (m : Nat) :
    (gemmTiled ts).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] m := by
  refine ⟨fun g _ => raceFree_of_allSteps _ _ _ _ _ (stepsSafe ts I J K gyn gxn A B g) () _, ?_⟩
  unfold Kernel.outStores Kernel.stores
  rw [List.filterMap_flatMap]
  -- the stores of a group, as pairs of a destination and a value
  have hgrp : (fun g => ((gemmTiled ts).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ()))
        [gyn, gxn] g).filterMap (Write.realAt 0))
      = fun g => (List.finRange (ts * ts)).flatMap fun (lid : Fin (ts * ts)) =>
          if row ts gyn gxn g lid.val < I ∧ col ts gxn g lid.val < J then
            [(((row ts gyn gxn g lid.val * J + col ts gxn g lid.val : Nat) : Int),
              entry A B J K (row ts gyn gxn g lid.val) (col ts gxn g lid.val) K)]
          else [] := by
    funext g
    rw [evalGroup_eq]
    show List.filterMap (Write.realAt (R := R) (outs := [Ty.real]) 0) (List.flatMap _ _) = _
    rw [List.filterMap_flatMap]
    refine List.flatMap_congr fun lid _ => ?_
    split <;> simp [Write.realAt, Var.idx]
  rw [hgrp]
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g hg => ?_) (fun i hi j hj a ha b hb _ hab => ?_)
  · refine Stores.Lemmas.independent_flatMap _ _ (List.nodup_finRange _) (fun lid _ => ?_)
      (fun l _ l' _ a ha b hb _ hab => ?_)
    · unfold Stores.Independent
      refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
      split <;> simp
    · have hg' : g < gyn * gxn := List.mem_range.mp hg
      obtain ⟨hc, rfl⟩ := mem_ite_singleton ha
      obtain ⟨hc', rfl⟩ := mem_ite_singleton hb
      exact Fin.ext (dest_inj ts J gyn gxn l.isLt l'.isLt hg' hg' hc.2 hc'.2 (Int.ofNat.inj hab)).2
  · have hi' : i < gyn * gxn := List.mem_range.mp hi
    have hj' : j < gyn * gxn := List.mem_range.mp hj
    obtain ⟨l, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨l', _, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨hc, rfl⟩ := mem_ite_singleton ha
    obtain ⟨hc', rfl⟩ := mem_ite_singleton hb
    exact (dest_inj ts J gyn gxn l.isLt l'.isLt hi' hj' hc.2 hc'.2 (Int.ofNat.inj hab)).1

/-- Every position inside the grid of groups is the output of a work item of a group. -/
theorem Gemm.Lemmas.dest_surj (ts gyn gxn i j : Nat) (hi : i < gyn * ts) (hj : j < gxn * ts) :
    ∃ g lid, g < gyn * gxn ∧ lid < ts * ts ∧ Gemm.row ts gyn gxn g lid = i ∧ Gemm.col ts gxn g lid = j := by
  have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by subst e; simp at hi)
  have hiq : i / ts < gyn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hjq : j / ts < gxn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have him := Nat.mod_lt i hts
  have hjm := Nat.mod_lt j hts
  refine ⟨i / ts * gxn + j / ts, i % ts * ts + j % ts, ?_, ?_, ?_, ?_⟩
  · calc i / ts * gxn + j / ts < i / ts * gxn + gxn := by omega
      _ = (i / ts + 1) * gxn := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ gyn * gxn := Nat.mul_le_mul_right _ hiq
  · calc i % ts * ts + j % ts < i % ts * ts + ts := by omega
      _ = (i % ts + 1) * ts := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ ts * ts := Nat.mul_le_mul_right _ him
  · unfold Gemm.row Gemm.gy Gemm.ty
    have e1 : (i / ts * gxn + j / ts) / gxn = i / ts := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hjq), Nat.div_eq_of_lt hjq, Nat.zero_add]
    have e2 : (i % ts * ts + j % ts) / ts = i % ts := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hts, Nat.div_eq_of_lt hjm, Nat.zero_add]
    rw [e1, e2, Nat.mod_eq_of_lt hiq, Nat.mod_mod]
    exact Nat.div_add_mod' i ts
  · unfold Gemm.col Gemm.gx Gemm.tx
    have e1 : (i / ts * gxn + j / ts) % gxn = j / ts := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
    have e2 : (i % ts * ts + j % ts) % ts = j % ts := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [Nat.div_one, Nat.div_one, e1, e2]
    exact Nat.div_add_mod' j ts

/-- **The launch stores every entry of the product**: for a position `(i, j)` of the product inside the grid of
groups, the store of `Gemm.entry A B J K i j K` at `i * J + j` is one of the stores of the launch to the output. -/
theorem Gemm.Lemmas.store_mem (ts I J K gyn gxn : Nat) (A B : BufView R .real) (i j : Nat) (hi : i < I) (hj : j < J)
    (hgi : i < gyn * ts) (hgj : j < gxn * ts) :
    ((((i * J + j : Nat)) : Int), Gemm.entry A B J K i j K)
      ∈ (gemmTiled ts).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] 0 := by
  obtain ⟨g, lid, hg, hl, hr, hc⟩ := Gemm.Lemmas.dest_surj ts gyn gxn i j hgi hgj
  unfold Kernel.outStores Kernel.stores
  refine List.mem_filterMap.mpr
    ⟨{ τ := .real, target := .here, idx := ((i * J + j : Nat) : Int), val := Gemm.entry A B J K i j K }, ?_, ?_⟩
  rotate_left
  · simp [Write.realAt, Var.idx]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩
  rw [Gemm.Lemmas.evalGroup_eq]
  refine List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _, ?_⟩
  simp only [hr, hc, hi, hj, and_self, ↓reduceIte]
  exact List.mem_singleton.mpr rfl

end NumLean.KernelLang
