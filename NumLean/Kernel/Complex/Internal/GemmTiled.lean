/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.Internal.Lanes
public import NumLean.Kernel.Complex.Lib.GemmTiled
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.Internal.Gemm.Tiled
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# The batched complex tiled product computes the fold over `k`, in every model

The proofs of the theorems of `Complex/Lib/GemmTiledLemmas.lean`, in the namespace `Cx.Tile.Internal`: the proofs of
`Lib/Internal/Gemm/Tiled.lean` for shared tiles of `real[2]`, the accumulation `Cx.muladd`, the conjugation at the
staging of a tile, the factor `alpha` at the store, and the batch as the first axis of the grid of groups.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Cx.Tile

namespace Internal

/-- One more term of the fold: `Cx.muladd` onto the fold of the terms before it. -/
theorem entry_succ (conjA conjB : Bool) (A B : BufView R (.vec 2)) (I J K b i j n : Nat) :
    entry conjA conjB A B I J K b i j (n + 1)
      = Cx.muladd (entry conjA conjB A B I J K b i j n)
          (Cx.conjIf conjA (A.read (((b * (I * K) + i * K + n : Nat) : Int))))
          (Cx.conjIf conjB (B.read (((b * (K * J) + n * J + j : Nat) : Int)))) := rfl

/-- The batch element of a group is its position divided by the number of groups of a batch element. -/
theorem gb_eq (nb gyn gxn g : Nat) : gb nb gyn gxn g = g / (gyn * gxn) := by
  simp [gb, axisIndex, axisStride, List.range']

/-- The row of a group. -/
theorem gy_eq (nb gyn gxn g : Nat) : gy nb gyn gxn g = g / gxn % gyn := by
  simp [gy, axisIndex, axisStride]

/-- The column of a group. -/
theorem gx_eq (nb gyn gxn g : Nat) : gx nb gyn gxn g = g % gxn := by
  simp [gx, axisIndex, axisStride]

/-- A group is given by its batch element, its row and its column. -/
theorem group_ext {gyn gxn g g' : Nat} (hb : g / (gyn * gxn) = g' / (gyn * gxn))
    (hy : g / gxn % gyn = g' / gxn % gyn) (hx : g % gxn = g' % gxn) : g = g' := by
  have e : g / gxn = g' / gxn := by
    rw [← Nat.div_add_mod (g / gxn) gyn, ← Nat.div_add_mod (g' / gxn) gyn, hy, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm gxn gyn, hb]
  rw [← Nat.div_add_mod g gxn, ← Nat.div_add_mod g' gxn, e, hx]

/-- **The destination of an entry determines the group and the work item**: two work items whose entries are
inside the product and have the same position are the same work item of the same group. -/
theorem dest_inj (ts I J nb gyn gxn : Nat) {g g' lid lid' : Nat} (h : lid < ts * ts) (h' : lid' < ts * ts)
    (hr : row ts nb gyn gxn g lid < I) (hr' : row ts nb gyn gxn g' lid' < I)
    (hc : col ts nb gyn gxn g lid < J) (hc' : col ts nb gyn gxn g' lid' < J)
    (he : (gb nb gyn gxn g * I + row ts nb gyn gxn g lid) * J + col ts nb gyn gxn g lid
      = (gb nb gyn gxn g' * I + row ts nb gyn gxn g' lid') * J + col ts nb gyn gxn g' lid') :
    g = g' ∧ lid = lid' := by
  have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by subst e; simp at h)
  obtain ⟨hbr, hcol⟩ := Gemm.Internal.pos_inj hc hc' he
  obtain ⟨hb, hrow⟩ := Gemm.Internal.pos_inj hr hr' hbr
  obtain ⟨hgy, hty⟩ := Gemm.Internal.pos_inj (b := Gemm.ty ts lid) (b' := Gemm.ty ts lid') (Nat.mod_lt _ hts)
    (Nat.mod_lt _ hts) hrow
  obtain ⟨hgx, htx⟩ := Gemm.Internal.pos_inj (b := Gemm.tx ts lid) (b' := Gemm.tx ts lid') (Nat.mod_lt _ hts)
    (Nat.mod_lt _ hts) hcol
  change lid / ts % ts = lid' / ts % ts at hty
  change lid / 1 % ts = lid' / 1 % ts at htx
  rw [gb_eq, gb_eq] at hb
  rw [gy_eq, gy_eq] at hgy
  rw [gx_eq, gx_eq] at hgx
  rw [Nat.div_one, Nat.div_one] at htx
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h')] at hty
  refine ⟨group_ext hb hgy hgx, ?_⟩
  rw [← Nat.div_add_mod lid ts, ← Nat.div_add_mod lid' ts, hty, htx]

/-- **What a group of the tiled complex product stores**: every work item whose entry `(row, col)` is inside the
product stores, at `(b I + row) J + col`, `alpha` times the fold of the `K` terms
`op(A[b, row, k]) * op(B[b, k, col])` in the order of `k` (`Cx.Tile.entry`); the others store nothing. In every
model, for every grid of `nb x gyn x gxn` groups. -/
theorem evalGroup_tiled (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmTiled conjA conjB ts).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
        [nb, gyn, gxn] g
      = (List.finRange (ts * ts)).flatMap fun (lid : Fin (ts * ts)) =>
          if row ts nb gyn gxn g lid.val < I ∧ col ts nb gyn gxn g lid.val < J then
            [({ τ := .vec 2, target := .here,
                idx := (((gb nb gyn gxn g * I + row ts nb gyn gxn g lid.val) * J + col ts nb gyn gxn g lid.val
                  : Nat) : Int),
                val := Cx.mul alpha (entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g lid.val)
                  (col ts nb gyn gxn g lid.val) K) } : Write R [.vec 2])]
          else [] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [cgemmTiled, step0, step1, step2, step3, tiles, out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  rw [show axesSize [ts, ts] = ts * ts from rfl]
  generalize hst0 : Prog.eval (R := R) _ _ _ _ _ (Prog.step _) _ _ = st0
  have h0 : Inv conjA conjB ts I J K A B nb gyn gxn g 0 st0 := by
    subst hst0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (by simp [Prog.noOut, Stmt.storesTo])]
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · intro lid h
      refine ⟨SmallTensor.const (litNatVal 0), ?_, fun _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ _ lid h]
        simp [Stmt.eval, Expr.eval, Env.set, Env.get, IBin.eval, stepCtx, Env.append, col, row, gx, gy, Gemm.tx,
          Gemm.ty, Gemm.wtx, Gemm.wty, axisIndex, axisStride, axisEnv, axisEnvFrom, axesSize]
      · rw [Nat.zero_mul, Nat.zero_min]; rfl
  clear hst0
  generalize hstL : Prog.eval (R := R) _ _ _ _ _ (Prog.forRange _ _ _) _ _ = stL
  have hL : Inv conjA conjB ts I J K A B nb gyn gxn g ((((K : Int) + (ts : Int) - 1).tdiv (ts : Int) - 0).toNat)
      stL := by
    subst hstL
    refine eval_forRange_inv (S := sig)
      _ _ _ _ _ _ _ _ _ _ (Inv conjA conjB ts I J K A B nb gyn gxn g) h0 ?_
    intro t st' ht hinv
    simp only [eval_seq, eval_skip]
    obtain ⟨hout, hA, hB, hpv⟩ := hinv
    generalize hst1 : Prog.eval (R := R) _ _ _ _ _ (Prog.step (Stmt.seq _ _)) _ st' = st1
    have h1o : st1.out = [] := by
      subst hst1
      exact (out_eval_of_noOut _ _ _ _ _ _ (by simp [Prog.noOut, Stmt.storesTo, Var.idx]) _ _).trans hout
    have h1A : (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st1.sh).size = ts * ts := by
      subst hst1; rw [size_sh_eval]; exact hA
    have h1B : (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st1.sh).size = ts * ts := by
      subst hst1; rw [size_sh_eval]; exact hB
    have h1pv : ∀ (lid : Nat) (h : lid < ts * ts), st1.pv[lid] = st'.pv[lid] := by
      intro lid h
      subst hst1
      rw [pv_eval_step _ _ _ _ _ _ _ _ lid h]
      rfl
    have h1As : ∀ (p : Nat) (hp : p < ts * ts),
        (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st1.sh).get p
          = bif decide (((row ts nb gyn gxn g p : Nat) : Int) < (I : Int))
              && decide ((t : Int) * (ts : Int) + ((Gemm.tx ts p : Nat) : Int) < (K : Int))
            then Cx.conjIf conjA (A.read (((gb nb gyn gxn g : Nat) : Int) * ((I : Int) * (K : Int))
              + ((row ts nb gyn gxn g p : Nat) : Int) * (K : Int)
              + ((t : Int) * (ts : Int) + ((Gemm.tx ts p : Nat) : Int))))
            else SmallTensor.const (litNatVal 0) := by
      intro p hp
      subst hst1
      rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here p (by rw [hA]; exact hp)).2]
      refine valueAt_of_forall _ _ _ _ ?_ ?_ _
      · intro w hw y hy
        obtain ⟨lid, _, hw⟩ := List.mem_flatMap.mp hw
        simp only [Stmt.writes, Stmt.eval, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, stepCtx, Env.get] at hy
          obtain ⟨hlp, hy⟩ := hy
          subst hlp
          obtain ⟨acc, he, _⟩ := hpv lid.val hp
          rw [← hy]
          simp [he, Expr.Lemmas.eval_cconjIf, Expr.eval, Env.get, Env.append, Cmp.evalInt, IBin.eval, Bufs.get,
            Bufs.append, gb]
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, stepCtx, Env.get] at hy
      · refine ⟨_, List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_finRange _, List.mem_cons_self ..⟩, ?_⟩
        simp [Write.at?, Var.split, Var.castTo?, Expr.eval, stepCtx, Env.get]
    have h1Bs : ∀ (p : Nat) (hp : p < ts * ts),
        (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st1.sh).get p
          = bif decide ((t : Int) * (ts : Int) + ((Gemm.ty ts p : Nat) : Int) < (K : Int))
              && decide (((col ts nb gyn gxn g p : Nat) : Int) < (J : Int))
            then Cx.conjIf conjB (B.read (((gb nb gyn gxn g : Nat) : Int) * ((K : Int) * (J : Int))
              + ((t : Int) * (ts : Int) + ((Gemm.ty ts p : Nat) : Int)) * (J : Int)
              + ((col ts nb gyn gxn g p : Nat) : Int)))
            else SmallTensor.const (litNatVal 0) := by
      intro p hp
      subst hst1
      rw [(get_sh_step _ _ _ _ _ _ _ _ (Var.there Var.here) p (by rw [hB]; exact hp)).2]
      refine valueAt_of_forall _ _ _ _ ?_ ?_ _
      · intro w hw y hy
        obtain ⟨lid, _, hw⟩ := List.mem_flatMap.mp hw
        simp only [Stmt.writes, Stmt.eval, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, stepCtx, Env.get] at hy
        · simp [Write.at?, Var.split, Var.castTo?, Expr.eval, stepCtx, Env.get] at hy
          obtain ⟨hlp, hy⟩ := hy
          subst hlp
          obtain ⟨acc, he, _⟩ := hpv lid.val hp
          rw [← hy]
          simp [he, Expr.Lemmas.eval_cconjIf, Expr.eval, Env.get, Env.append, Cmp.evalInt, IBin.eval, Bufs.get,
            Bufs.append, gb]
      · refine ⟨_, List.mem_flatMap.mpr ⟨⟨p, hp⟩, List.mem_finRange _,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, ?_⟩
        simp [Write.at?, Var.split, Var.castTo?, Expr.eval, stepCtx, Env.get]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (out_eval_of_noOut _ _ _ _ _ _ (by simp [Prog.noOut, Stmt.storesTo]) _ _).trans h1o
    · rw [size_sh_eval]; exact h1A
    · rw [size_sh_eval]; exact h1B
    · intro lid h
      obtain ⟨acc, he, hacc⟩ := hpv lid h
      rw [pv_eval_step _ _ _ _ _ _ _ _ lid h, h1pv lid h, he]
      simp only [Stmt.eval, Expr.eval]
      have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by subst e; simp at h)
      generalize hF : (fun (i : Int) (ρ : Env R Priv) => (cond _ _ _ : Env R (Ty.int :: Priv)).2) = F
      have key := KernelLang.Lemmas.forLoop_inv_count
        (fun (k : Nat) (ρ : Env R Priv) => ∃ a : SmallTensor R h(2),
          ρ = (a, ((col ts nb gyn gxn g lid : Nat) : Int), ((row ts nb gyn gxn g lid : Nat) : Int),
            ((Gemm.ty ts lid : Nat) : Int), ((Gemm.tx ts lid : Nat) : Int), ()) ∧
          (row ts nb gyn gxn g lid < I → col ts nb gyn gxn g lid < J →
            a = entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g lid) (col ts nb gyn gxn g lid)
              (min (t * ts + k) K)))
        0 ((ts : Int) - 0).toNat F
        (acc, ((col ts nb gyn gxn g lid : Nat) : Int), ((row ts nb gyn gxn g lid : Nat) : Int),
          ((Gemm.ty ts lid : Nat) : Int), ((Gemm.tx ts lid : Nat) : Int), ())
        ⟨acc, rfl, by simpa using hacc⟩ ?_
      · obtain ⟨a, ha, hfa⟩ := key
        refine ⟨a, ha, fun h1 h2 => ?_⟩
        rw [hfa h1 h2]
        congr 2
        simp [Nat.succ_mul]
      · intro k ρ hk hP
        obtain ⟨a, rfl, hfa⟩ := hP
        subst hF
        simp only [Expr.Lemmas.eval_cmuladd, Env.get, Env.set, IBin.eval, Cmp.evalInt, stepCtx,
          Env.append, Expr.eval, Bufs.get, Bufs.append]
        have hk' : k < ts := by simpa using hk
        simp only [Int.zero_add]
        by_cases hc : (t : Int) * (ts : Int) + (k : Int) < (K : Int)
        · simp only [hc, decide_true, Bool.cond_true]
          refine ⟨_, rfl, fun h1 h2 => ?_⟩
          have hcN : t * ts + k < K := by exact_mod_cast hc
          have h1' : ((row ts nb gyn gxn g lid : Nat) : Int) < (I : Int) := by exact_mod_cast h1
          have h2' : ((col ts nb gyn gxn g lid : Nat) : Int) < (J : Int) := by exact_mod_cast h2
          obtain ⟨hp, hpty, hptx⟩ := Gemm.Internal.slot_row ts lid k hts hk'
          have eA : ((Gemm.ty ts lid : Nat) : Int) * (ts : Int) + (k : Int)
              = ((Gemm.ty ts lid * ts + k : Nat) : Int) := by
            push_cast; rfl
          have hrow : row ts nb gyn gxn g (Gemm.ty ts lid * ts + k) = row ts nb gyn gxn g lid := by
            unfold row; rw [hpty]
          have hA' : st1.sh.1.read (((Gemm.ty ts lid : Nat) : Int) * (ts : Int) + (k : Int))
              = Cx.conjIf conjA (A.read (((gb nb gyn gxn g * (I * K) + row ts nb gyn gxn g lid * K
                  + (t * ts + k) : Nat) : Int))) := by
            rw [eA, BufView.Lemmas.read_natCast _ _ (by rw [show st1.sh.1.size = ts * ts from h1A]; exact hp)]
            rw [show st1.sh.1.get (Gemm.ty ts lid * ts + k) = _ from h1As _ hp, hrow, hptx]
            simp only [h1', hc, decide_true, Bool.and_self, Bool.cond_true]
            congr 2
          obtain ⟨hq, hqty, hqtx⟩ := Gemm.Internal.slot_col ts lid k hts hk'
          have eB : (k : Int) * (ts : Int) + ((Gemm.tx ts lid : Nat) : Int)
              = ((k * ts + Gemm.tx ts lid : Nat) : Int) := by
            push_cast; rfl
          have hcol : col ts nb gyn gxn g (k * ts + Gemm.tx ts lid) = col ts nb gyn gxn g lid := by
            unfold col; rw [hqtx]
          have hB' : st1.sh.2.1.read ((k : Int) * (ts : Int) + ((Gemm.tx ts lid : Nat) : Int))
              = Cx.conjIf conjB (B.read (((gb nb gyn gxn g * (K * J) + (t * ts + k) * J
                  + col ts nb gyn gxn g lid : Nat) : Int))) := by
            rw [eB, BufView.Lemmas.read_natCast _ _ (by rw [show st1.sh.2.1.size = ts * ts from h1B]; exact hq)]
            rw [show st1.sh.2.1.get (k * ts + Gemm.tx ts lid) = _ from h1Bs _ hq, hcol, hqty]
            simp only [h2', hc, decide_true, Bool.and_self, Bool.cond_true]
            congr 2
          rw [hA', hB', hfa h1 h2]
          have hmin1 : min (t * ts + k) K = t * ts + k := by omega
          have hmin2 : min (t * ts + (k + 1)) K = t * ts + k + 1 := by omega
          rw [hmin1, hmin2]
          rw [entry_succ]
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
  simp [Stmt.writes, Expr.eval, Expr.Lemmas.eval_cmul, Env.get, Cmp.evalInt, IBin.eval, Write.toOuts, stepCtx,
    Env.append]
  by_cases hc : row ts nb gyn gxn g lid.val < I ∧ col ts nb gyn gxn g lid.val < J
  · simp only [hc.1, hc.2, and_self, ↓reduceIte]
    have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by have := lid.isLt; subst e; simp at this)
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

/-- Every step of the tiled complex product is safe: the step that stages the tiles stores `As[lid]` and
`Bs[lid]`, the others store to no shared array. -/
theorem stepsSafe (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmTiled conjA conjB ts).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (ts * ts) [nb, gyn, gxn]
        ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) g s) := by
  simp only [cgemmTiled, step0, step1, step2, step3, Prog.AllSteps]
  refine ⟨stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores, Stmt.storesTo]),
    ⟨?_, stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores, Stmt.storesTo]), trivial⟩,
    stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores, Stmt.storesTo, Var.idx]), trivial⟩
  refine stepSafe_of_disjoint _ _ _ _ _ _ ?_ ?_
  · intro δ sh ρ lid
    rw [sharedKeysAll_eq]
    simp [Stmt.writes, Var.idx]
  · intro δ sh ρ ρ' lid lid' k hk hk'
    rw [sharedKeysAll_eq] at hk hk'
    simp [Stmt.writes, Var.idx, Expr.eval, stepCtx, Env.get] at hk hk'
    rcases hk with rfl | rfl <;> rcases hk' with hk' | hk' <;>
      simp only [Prod.mk.injEq, true_and, Nat.zero_ne_one, Nat.one_ne_zero, false_and] at hk' <;>
      exact Fin.ext (by exact_mod_cast hk')

/-- **The stores of a launch of the tiled complex product to the flat output**: for every group and every work
item whose entry is inside the product, the two parts of `alpha` times the fold, at `2 p` and `2 p + 1` for the
position `p = (b I + row) J + col` of the entry. -/
theorem outStores_tiled (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) :
    (cgemmTiled conjA conjB ts).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
        [nb, gyn, gxn] 0
      = (List.range (nb * (gyn * gxn))).flatMap fun g => (List.finRange (ts * ts)).flatMap fun lid =>
          if row ts nb gyn gxn g lid.val < I ∧ col ts nb gyn gxn g lid.val < J then
            (List.range 2).map fun c : Nat =>
              ((2 : Int) * (((gb nb gyn gxn g * I + row ts nb gyn gxn g lid.val) * J + col ts nb gyn gxn g lid.val
                  : Nat) : Int) + (c : Int),
                Cx.part c (Cx.mul alpha (entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g lid.val)
                  (col ts nb gyn gxn g lid.val) K)))
          else [] := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup_tiled]
  show List.flatMap (Write.scalarsAt (R := R) (outs := [Ty.vec 2]) 0) (List.flatMap _ _) = _
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun lid _ => ?_
  split
  · exact (List.flatMap_singleton _ _).trans (Cx.Lanes.Internal.scalarsAt_pair _ _)
  · rfl

omit [ROps R] in
/-- An element of the two scalars of a pair stored at the position `p`. -/
theorem mem_pair {p : Int} {v : SmallTensor R h(2)} {a : Int × R}
    (h : a ∈ (List.range 2).map fun c : Nat => ((2 : Int) * p + (c : Int), Cx.part c v)) :
    a.1 = 2 * p ∨ a.1 = 2 * p + 1 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hc
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · left; simp
  · right; simp

/-- **The launch of the tiled complex product is independent**, for every tile size, extents, inputs, grid of
`nb x gyn x gxn` groups and output size: the proposition that `Kernel.runNew` demands. -/
theorem independent (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (m : Nat) :
    (cgemmTiled conjA conjB ts).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
      [nb, gyn, gxn] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _ (stepsSafe conjA conjB ts I J K nb gyn gxn alpha A B g) () _) ?_
  rw [outStores_tiled]
  have key : ∀ {g g' : Nat} {l l' : Fin (ts * ts)} {a b : Int × R},
      a ∈ (if row ts nb gyn gxn g l.val < I ∧ col ts nb gyn gxn g l.val < J then
        (List.range 2).map fun c : Nat =>
          ((2 : Int) * (((gb nb gyn gxn g * I + row ts nb gyn gxn g l.val) * J + col ts nb gyn gxn g l.val
              : Nat) : Int) + (c : Int),
            Cx.part c (Cx.mul alpha (entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g l.val)
              (col ts nb gyn gxn g l.val) K)))
        else []) →
      b ∈ (if row ts nb gyn gxn g' l'.val < I ∧ col ts nb gyn gxn g' l'.val < J then
        (List.range 2).map fun c : Nat =>
          ((2 : Int) * (((gb nb gyn gxn g' * I + row ts nb gyn gxn g' l'.val) * J + col ts nb gyn gxn g' l'.val
              : Nat) : Int) + (c : Int),
            Cx.part c (Cx.mul alpha (entry conjA conjB A B I J K (gb nb gyn gxn g') (row ts nb gyn gxn g' l'.val)
              (col ts nb gyn gxn g' l'.val) K)))
        else []) → a.1 = b.1 → g = g' ∧ l.val = l'.val := by
    intro g g' l l' a b ha hb hab
    split at ha
    · rename_i hc
      split at hb
      · rename_i hc'
        have h1 := mem_pair ha
        have h2 := mem_pair hb
        exact dest_inj ts I J nb gyn gxn l.isLt l'.isLt hc.1 hc'.1 hc.2 hc'.2 (by omega)
      · cases hb
    · cases ha
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g _ => ?_) (fun i _ j _ a ha b hb _ hab => ?_)
  · refine Stores.Lemmas.independent_flatMap _ _ (List.nodup_finRange _) (fun lid _ => ?_)
      (fun l _ l' _ a ha b hb _ hab => Fin.ext (key ha hb hab).2)
    unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    split
    · simp [List.range, List.range.loop]
    · simp
  · obtain ⟨l, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨l', _, hb⟩ := List.mem_flatMap.mp hb
    exact (key ha hb hab).1

/-- Every entry of the batched product inside the grid of groups is the entry of a work item of a group. -/
theorem dest_surj (ts nb gyn gxn b i j : Nat) (hb : b < nb) (hi : i < gyn * ts) (hj : j < gxn * ts) :
    ∃ g lid, g < nb * (gyn * gxn) ∧ lid < ts * ts ∧ gb nb gyn gxn g = b ∧ row ts nb gyn gxn g lid = i ∧
      col ts nb gyn gxn g lid = j := by
  have hts : 0 < ts := Nat.pos_of_ne_zero (fun e => by subst e; simp at hi)
  have hiq : i / ts < gyn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hjq : j / ts < gxn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have him := Nat.mod_lt i hts
  have hjm := Nat.mod_lt j hts
  have hin : i / ts * gxn + j / ts < gyn * gxn := by
    calc i / ts * gxn + j / ts < i / ts * gxn + gxn := by omega
      _ = (i / ts + 1) * gxn := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ gyn * gxn := Nat.mul_le_mul_right _ hiq
  have e0 : (b * (gyn * gxn) + (i / ts * gxn + j / ts)) / (gyn * gxn) = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hin), Nat.div_eq_of_lt hin, Nat.zero_add]
  have eq : (b * (gyn * gxn) + (i / ts * gxn + j / ts)) / gxn = b * gyn + i / ts := by
    rw [show b * (gyn * gxn) + (i / ts * gxn + j / ts) = j / ts + (b * gyn + i / ts) * gxn by ring,
      Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hjq), Nat.div_eq_of_lt hjq, Nat.zero_add]
  have e1 : (b * (gyn * gxn) + (i / ts * gxn + j / ts)) / gxn % gyn = i / ts := by
    rw [eq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiq]
  have e2 : (b * (gyn * gxn) + (i / ts * gxn + j / ts)) % gxn = j / ts := by
    rw [show b * (gyn * gxn) + (i / ts * gxn + j / ts) = j / ts + (b * gyn + i / ts) * gxn by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
  refine ⟨b * (gyn * gxn) + (i / ts * gxn + j / ts), i % ts * ts + j % ts, ?_, ?_, ?_, ?_, ?_⟩
  · calc b * (gyn * gxn) + (i / ts * gxn + j / ts) < b * (gyn * gxn) + gyn * gxn := by omega
      _ = (b + 1) * (gyn * gxn) := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ nb * (gyn * gxn) := Nat.mul_le_mul_right _ hb
  · calc i % ts * ts + j % ts < i % ts * ts + ts := by omega
      _ = (i % ts + 1) * ts := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ ts * ts := Nat.mul_le_mul_right _ him
  · rw [gb_eq, e0]
  · rw [row, gy_eq, e1, Gemm.ty, Gemm.wty]
    have e3 : (i % ts * ts + j % ts) / ts = i % ts := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hts, Nat.div_eq_of_lt hjm, Nat.zero_add]
    rw [e3, Nat.mod_mod]
    exact Nat.div_add_mod' i ts
  · rw [col, gx_eq, e2, Gemm.tx, Gemm.wtx]
    have e3 : (i % ts * ts + j % ts) % ts = j % ts := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    rw [Nat.div_one, e3]
    exact Nat.div_add_mod' j ts

/-- **The launch stores every entry of the batched product**: for an entry `(b, i, j)` of the product inside the
grid of groups, the store of the part `c` of `alpha` times `Cx.Tile.entry … b i j K` at `2 ((b I + i) J + j) + c`
is one of the stores of the launch to the flat output. -/
theorem store_mem (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (b i j c : Nat) (hb : b < nb) (hi : i < I) (hj : j < J)
    (hgi : i < gyn * ts) (hgj : j < gxn * ts) (hc : c < 2) :
    ((2 : Int) * (((b * I + i) * J + j : Nat) : Int) + (c : Int),
        Cx.part c (Cx.mul alpha (entry conjA conjB A B I J K b i j K)))
      ∈ (cgemmTiled conjA conjB ts).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
          (A, (B, ())) [nb, gyn, gxn] 0 := by
  obtain ⟨g, lid, hg, hl, hgb, hr, hcl⟩ := dest_surj ts nb gyn gxn b i j hb hgi hgj
  rw [outStores_tiled]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _, ?_⟩⟩
  simp only [hgb, hr, hcl, hi, hj, and_self, ↓reduceIte]
  exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩

end Internal

end Cx.Tile

end NumLean.KernelLang
