/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.GemmFused
public import NumLean.Kernel.Complex.Internal.GemmRegB

/-!
# The fused register-blocked complex product computes `alpha` times four fused sums, in every model

The proofs about `cgemmRegBF` (`Complex/Lib/GemmFused.lean`), listed in `Complex/Lib/GemmFusedLemmas.lean`, in the
namespace `Cx.RegBF.Internal`: the proof of `cgemmRegB` (`Complex/Internal/GemmRegB.lean`) with four private
matrices of reals (the four fused sums of `Cx.fusedDot`) in place of the two parts of a complex fold. The staging
of the tiles is the one of `cgemmRegB` (`Cx.RegB.tileA`, `Cx.RegB.tileB`, `Cx.RegB.storeA`, `Cx.RegB.storeB`); the
step that adds the terms adds every term to each sum by one fused multiply-add (`add_term`: one more term of
`Rounding.fmaSum`); the last step stores the two parts of `alpha * (P - Q, S + T)`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Cx.RegBF


/-! ### The invariants of the proof -/

/-- The private variables of a work item of `cgemmRegBF`: `(accT, accS, accQ, accP, col0, row0, gb, ty, tx)`. -/
abbrev Priv (tm tn : Nat) : List Ty :=
  [.mat tm tn, .mat tm tn, .mat tm tn, .mat tm tn, .int, .int, .int, .int, .int]

/-- The locals of a work item with the sums `P`, `Q`, `S`, `T`. -/
abbrev locals (wy wx tm tn GY gyn gxn g lid : Nat) (P Q S T : SmallTensor R h(tm, tn)) : Env R (Priv tm tn) :=
  (T, S, Q, P, ((Gemm.gx gxn g * (wx * tn) : Nat) : Int), ((Gemm.gyr GY gyn gxn g * (wy * tm) : Nat) : Int),
    ((Gemm.gyb GY gyn gxn g : Nat) : Int), ((Gemm.wty wy wx lid : Nat) : Int), ((Gemm.wtx wx lid : Nat) : Int), ())

/-- The term `k` of `op(A)` of the entry in the row `i` of the batch element `b`. -/
def termA (conjA : Bool) (A : BufView R (.vec 2)) (I K b i : Nat) (k : Nat) : SmallTensor R h(2) :=
  Cx.conjIf conjA (A.read (((b * (I * K) + i * K + k : Nat) : Int)))

/-- The term `k` of `op(B)` of the entry in the column `j` of the batch element `b`. -/
def termB (conjB : Bool) (B : BufView R (.vec 2)) (J K b j : Nat) (k : Nat) : SmallTensor R h(2) :=
  Cx.conjIf conjB (B.read (((b * (K * J) + k * J + j : Nat) : Int)))

/-- The sums of a work item after `n` terms: for every entry inside the product, the four fused sums of the first
`n` terms of the product of its batch element. -/
def Acc (conjA conjB : Bool) (wy wx tm tn I J K GY : Nat) (A B : BufView R (.vec 2)) (gyn gxn g lid n : Nat)
    (P Q S T : SmallTensor R h(tm, tn)) : Prop :=
  ∀ (m : Fin tm) (c : Fin tn), RegB.row wy wx tm GY gyn gxn g lid m.val < I → RegB.col wx tn gxn g lid c.val < J →
    P[(m, c)] = Rounding.fmaSum
        (fun k => Cx.re (termA conjA A I K (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val) k))
        (fun k => Cx.re (termB conjB B J K (Gemm.gyb GY gyn gxn g) (RegB.col wx tn gxn g lid c.val) k)) 0 n ∧
    Q[(m, c)] = Rounding.fmaSum
        (fun k => Cx.im (termA conjA A I K (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val) k))
        (fun k => Cx.im (termB conjB B J K (Gemm.gyb GY gyn gxn g) (RegB.col wx tn gxn g lid c.val) k)) 0 n ∧
    S[(m, c)] = Rounding.fmaSum
        (fun k => Cx.re (termA conjA A I K (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val) k))
        (fun k => Cx.im (termB conjB B J K (Gemm.gyb GY gyn gxn g) (RegB.col wx tn gxn g lid c.val) k)) 0 n ∧
    T[(m, c)] = Rounding.fmaSum
        (fun k => Cx.im (termA conjA A I K (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val) k))
        (fun k => Cx.re (termB conjB B J K (Gemm.gyb GY gyn gxn g) (RegB.col wx tn gxn g lid c.val) k)) 0 n

/-- The state of a group after `t` tiles of `k`: nothing stored to the output, the shared tiles have their sizes,
and every work item holds its position and the four sums of the first `min (t bk) K` terms. -/
def Inv (conjA conjB : Bool) (wy wx tm tn bk I J K GY : Nat) (A B : BufView R (.vec 2)) (gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.vec 2, .vec 2] [.real] (wy * wx) (Priv tm tn)) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wy * tm) ∧
  (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wx * tn) ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ P Q S T, st.pv[lid] = locals wy wx tm tn GY gyn gxn g lid P Q S T ∧
    Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (min (t * bk) K) P Q S T

namespace Internal

/-! ### The steps -/

/-- **The stores of the step that stages the tiles**, for the whole group: one per slot of the two tiles. -/
theorem step1_mem (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn g t : Nat) (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2])
    (pv : Vector (Env R (Priv tm tn)) (wy * wx))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ P Q S T, pv[lid] = locals wy wx tm tn GY gyn gxn g lid P Q S T)
    (w : Write R ([Ty.vec 2, Ty.vec 2] ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid =>
        (cgemmRegBF.step1 conjA conjB wy wx tm tn bk).writes (RegB.ctx I J K GY alpha gyn gxn g A B t sh lid.val) pv[lid]) ↔
      (∃ (e : Nat) (_ : e < wy * tm * bk) (_ : 0 < wy * wx),
          w = RegB.storeA conjA wy tm bk I K GY gyn gxn g A t e) ∨
      (∃ (e : Nat) (_ : e < bk * (wx * tn)) (_ : 0 < wy * wx),
          w = RegB.storeB conjB wx tn bk J K GY gyn gxn g B t e) := by
  unfold cgemmRegBF.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  refine (Stmt.Lemmas.mem_flatMap_writes_seq _
    (fun (l : Fin (wy * wx)) => RegB.ctx I J K GY alpha gyn gxn g A B t sh l.val)
    (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign) w).trans (or_congr ?_ ?_)
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => RegB.ctx I J K GY alpha gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨P, Q, S, T, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold RegB.storeA RegB.tileA
    congr 1
    erw [Expr.Lemmas.eval_cmk]
    rw [← RegB.Internal.stage_val conjA, RegB.Internal.eval_select]
    erw [Expr.Lemmas.eval_cmk (e₀ := Expr.litSci 0 true 1)]
    simp only [RegB.ctx, locals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt, Expr.loadN, Bufs.get,
      Bufs.append, RegB.Internal.vcomp_zero, RegB.Internal.vcomp_one, RUn.eval, RegB.pad]
    simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt]
    by_cases hc : Gemm.gyr GY gyn gxn g * (wy * tm) + e / bk < I ∧ t * bk + e % bk < K
    · simp only [hc, decide_true, Bool.and_self, Bool.cond_true, and_self, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      rw [show (decide (Gemm.gyr GY gyn gxn g * (wy * tm) + e / bk < I) && decide (t * bk + e % bk < K)) = false
        by simpa using hc]
      rfl
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => RegB.ctx I J K GY alpha gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨P, Q, S, T, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold RegB.storeB RegB.tileB
    congr 1
    erw [Expr.Lemmas.eval_cmk]
    rw [← RegB.Internal.stage_val conjB, RegB.Internal.eval_select]
    erw [Expr.Lemmas.eval_cmk (e₀ := Expr.litSci 0 true 1)]
    simp only [RegB.ctx, locals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt, Expr.loadN, Bufs.get,
      Bufs.append, RegB.Internal.vcomp_zero, RegB.Internal.vcomp_one, RUn.eval, RegB.pad]
    simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt]
    by_cases hc : t * bk + e / (wx * tn) < K ∧ Gemm.gx gxn g * (wx * tn) + e % (wx * tn) < J
    · simp only [hc, decide_true, Bool.and_self, Bool.cond_true, and_self, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      rw [show (decide (t * bk + e / (wx * tn) < K) && decide (Gemm.gx gxn g * (wx * tn) + e % (wx * tn) < J)) = false
        by simpa using hc]
      rfl

/-- **The tile of `op(A)` after the step that stages the tiles**: the slot `(k, r)` holds `RegB.tileA … t k r`. -/
theorem tileA_get (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn g t : Nat) (A B : BufView R (.vec 2))
    (st : GroupState R [Ty.vec 2, Ty.vec 2] [Ty.real] (wy * wx) (Priv tm tn))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ P Q S T, st.pv[lid] = locals wy wx tm tn GY gyn gxn g lid P Q S T)
    (hA : (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wy * tm))
    (k r : Nat) (hk : k < bk) (hr : r < wy * tm) (hL : 0 < wy * wx) :
    (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2))
        ((Prog.step (cgemmRegBF.step1 conjA conjB wy wx tm tn bk)).eval (wy * wx)
          [gyn, gxn] (RegB.params I J K GY alpha) (A, (B, ())) g ((t : Int), ()) st).sh).get (k * (wy * tm) + r)
      = RegB.tileA conjA wy tm bk I K GY gyn gxn g A t k r := by
  rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here _ (by rw [hA]; exact Gemm.Internal.slot_lt hk hr)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, rfl⟩ | ⟨e, he, _, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, RegB.storeA] at hy
      obtain ⟨hidx, rfl⟩ := hy
      have her : e / bk < wy * tm := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
      obtain ⟨hk', hr'⟩ := Gemm.Internal.pos_inj her hr (by exact_mod_cast hidx)
      rw [hk', hr']
    · simp [Write.at?, Var.split, Var.castTo?, RegB.storeB] at hy
  case hex =>
    have he : r * bk + k < wy * tm * bk := Gemm.Internal.slot_lt hr hk
    refine ⟨RegB.storeA conjA wy tm bk I K GY gyn gxn g A t (r * bk + k),
      (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv _).mpr
        (Or.inl ⟨_, he, hL, rfl⟩), ?_⟩
    have hdiv : (r * bk + k) / bk = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbk, Nat.div_eq_of_lt hk, Nat.zero_add]
    have hmod : (r * bk + k) % bk = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp [Write.at?, Var.split, Var.castTo?, RegB.storeA, hdiv, hmod]

/-- **The tile of `op(B)` after the step that stages the tiles**: the slot `(k, c)` holds `RegB.tileB … t k c`. -/
theorem tileB_get (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn g t : Nat) (A B : BufView R (.vec 2))
    (st : GroupState R [Ty.vec 2, Ty.vec 2] [Ty.real] (wy * wx) (Priv tm tn))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ P Q S T, st.pv[lid] = locals wy wx tm tn GY gyn gxn g lid P Q S T)
    (hB : (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wx * tn))
    (k c : Nat) (hk : k < bk) (hc : c < wx * tn) (hL : 0 < wy * wx) :
    (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2))
        ((Prog.step (cgemmRegBF.step1 conjA conjB wy wx tm tn bk)).eval (wy * wx)
          [gyn, gxn] (RegB.params I J K GY alpha) (A, (B, ())) g ((t : Int), ()) st).sh).get (k * (wx * tn) + c)
      = RegB.tileB conjB wx tn bk J K GY gyn gxn g B t k c := by
  have hpos : 0 < wx * tn := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  have hdiv : (k * (wx * tn) + c) / (wx * tn) = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc, Nat.zero_add]
  have hmod : (k * (wx * tn) + c) % (wx * tn) = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [(get_sh_step _ _ _ _ _ _ _ _ (Var.there Var.here) _ (by rw [hB]; exact Gemm.Internal.slot_lt hk hc)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, rfl⟩ | ⟨e, he, _, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, RegB.storeA] at hy
    · simp [Write.at?, Var.split, Var.castTo?, RegB.storeB] at hy
      obtain ⟨hidx, rfl⟩ := hy
      have he' : e = k * (wx * tn) + c := by exact_mod_cast hidx
      rw [he', hdiv, hmod]
  case hex =>
    refine ⟨RegB.storeB conjB wx tn bk J K GY gyn gxn g B t (k * (wx * tn) + c),
      (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv _).mpr
        (Or.inr ⟨_, Gemm.Internal.slot_lt hk hc, hL, rfl⟩), ?_⟩
    simp [Write.at?, Var.split, Var.castTo?, RegB.storeB]

/-- **One term of the fused sums, for every entry of a work item**: with the tiles in the shared arrays, adding the
products of the parts of `As[k, row]` and `Bs[k, col]` to the four sums by one fused multiply-add each takes them
from `n = t bk + k` terms to `n + 1`. -/
theorem add_term (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY gyn gxn g t : Nat)
    (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2])
    (hA : sh.1.size = bk * (wy * tm)) (hB : sh.2.1.size = bk * (wx * tn))
    (hAs : ∀ (k r : Nat), k < bk → r < wy * tm →
      sh.1.get (k * (wy * tm) + r) = RegB.tileA conjA wy tm bk I K GY gyn gxn g A t k r)
    (hBs : ∀ (k c : Nat), k < bk → c < wx * tn →
      sh.2.1.get (k * (wx * tn) + c) = RegB.tileB conjB wx tn bk J K GY gyn gxn g B t k c)
    (lid : Nat) (hlid : lid < wy * wx) (k : Nat) (hk : k < bk) (hkK : t * bk + k < K)
    (P Q S T : SmallTensor R h(tm, tn))
    (hacc : Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + k) P Q S T)
    (m : Fin tm) (c : Fin tn)
    (h1 : RegB.row wy wx tm GY gyn gxn g lid m.val < I) (h2 : RegB.col wx tn gxn g lid c.val < J) :
    let a := sh.1.read (((k * (wy * tm) + (Gemm.wty wy wx lid + m.val * wy) : Nat)) : Int)
    let b := sh.2.1.read (((k * (wx * tn) + (Gemm.wtx wx lid + c.val * wx) : Nat)) : Int)
    let ta := termA conjA A I K (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val)
    let tb := termB conjB B J K (Gemm.gyb GY gyn gxn g) (RegB.col wx tn gxn g lid c.val)
    ROps.fma (Cx.re a) (Cx.re b) P[(m, c)]
        = Rounding.fmaSum (fun k => Cx.re (ta k)) (fun k => Cx.re (tb k)) 0 (t * bk + k + 1) ∧
      ROps.fma (Cx.im a) (Cx.im b) Q[(m, c)]
        = Rounding.fmaSum (fun k => Cx.im (ta k)) (fun k => Cx.im (tb k)) 0 (t * bk + k + 1) ∧
      ROps.fma (Cx.re a) (Cx.im b) S[(m, c)]
        = Rounding.fmaSum (fun k => Cx.re (ta k)) (fun k => Cx.im (tb k)) 0 (t * bk + k + 1) ∧
      ROps.fma (Cx.im a) (Cx.re b) T[(m, c)]
        = Rounding.fmaSum (fun k => Cx.im (ta k)) (fun k => Cx.re (tb k)) 0 (t * bk + k + 1) := by
  intro a b ta tb
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hlid)
  have hwx : 0 < wx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hlid)
  have hrr : Gemm.wty wy wx lid + m.val * wy < wy * tm := RegB.Internal.lane_lt (Nat.mod_lt _ hwy) m.isLt
  have hrc : Gemm.wtx wx lid + c.val * wx < wx * tn := RegB.Internal.lane_lt (Nat.mod_lt _ hwx) c.isLt
  have ha : a = ta (t * bk + k) := by
    show sh.1.read _ = _
    rw [BufView.Lemmas.read_natCast _ _ (by rw [hA]; exact Gemm.Internal.slot_lt hk hrr), hAs k _ hk hrr]
    unfold RegB.tileA
    rw [ite_eq_left ⟨h1, hkK⟩]
    rfl
  have hb : b = tb (t * bk + k) := by
    show sh.2.1.read _ = _
    rw [BufView.Lemmas.read_natCast _ _ (by rw [hB]; exact Gemm.Internal.slot_lt hk hrc), hBs k _ hk hrc]
    unfold RegB.tileB
    rw [ite_eq_left ⟨hkK, h2⟩]
    rfl
  obtain ⟨hP, hQ, hS, hT⟩ := hacc m c h1 h2
  rw [ha, hb, hP, hQ, hS, hT]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The step that adds the terms of a tile of `k`**, for one work item: with the tiles in the shared arrays,
the sums go from `min (t bk) K` terms to `min ((t + 1) bk) K`; the other locals do not change. -/
theorem step2_eval (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn g t : Nat) (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2])
    (hA : sh.1.size = bk * (wy * tm)) (hB : sh.2.1.size = bk * (wx * tn))
    (hAs : ∀ (k r : Nat), k < bk → r < wy * tm →
      sh.1.get (k * (wy * tm) + r) = RegB.tileA conjA wy tm bk I K GY gyn gxn g A t k r)
    (hBs : ∀ (k c : Nat), k < bk → c < wx * tn →
      sh.2.1.get (k * (wx * tn) + c) = RegB.tileB conjB wx tn bk J K GY gyn gxn g B t k c)
    (lid : Nat) (hlid : lid < wy * wx) (htK : t * bk < K) (P Q S T : SmallTensor R h(tm, tn))
    (hacc : Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (min (t * bk) K) P Q S T) :
    ∃ P' Q' S' T', (cgemmRegBF.step2 conjA conjB wy wx tm tn bk).eval
          (RegB.ctx I J K GY alpha gyn gxn g A B t sh lid) (locals wy wx tm tn GY gyn gxn g lid P Q S T)
        = locals wy wx tm tn GY gyn gxn g lid P' Q' S' T' ∧
      Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (min ((t + 1) * bk) K) P' Q' S' T' := by
  rw [Nat.min_eq_left (Nat.le_of_lt htK)] at hacc
  unfold cgemmRegBF.step2
  simp only [Stmt.eval]
  simp only [RegB.ctx, Expr.eval, stepCtx, Env.get, Env.append, IBin.eval, Cmp.evalInt]
  by_cases hfull : ((bk : Nat) : Int) ≤ (K : Int) - (t : Int) * ((bk : Nat) : Int)
  · simp only [hfull, decide_true, Bool.cond_true]
    have hfullN : (t + 1) * bk ≤ K := by
      have : ((t + 1) * bk : Int) ≤ K := by linarith
      exact_mod_cast this
    rw [Stmt.Lemmas.eval_seqOf_ofFn, Nat.min_eq_left hfullN, Nat.succ_mul]
    refine Lemmas.Fin.foldl_inv
      (fun (j : Nat) (ρ : Env R (Priv tm tn)) => ∃ aP aQ aS aT,
        ρ = locals wy wx tm tn GY gyn gxn g lid aP aQ aS aT ∧
        Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + j) aP aQ aS aT)
      bk _ _ ⟨P, Q, S, T, rfl, hacc⟩ ?_
    intro kk ρ hP
    obtain ⟨aP, aQ, aS, aT, rfl, hfa⟩ := hP
    simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, locals, Stmt.eval, Env.set, Env.get, Expr.eval,
      Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval,
      Expr.loadN, RegB.Internal.vcomp_zero, RegB.Internal.vcomp_one]
    refine ⟨_, _, _, _, rfl, fun m c h1 h2 => ?_⟩
    simp only [SmallTensor.Lemmas.getElem_fin₂, SmallTensor.Lemmas.getElem_fin, SmallTensor.Lemmas.getElem_ofFn1,
      Fin.is_lt, SmallTensor.Lemmas.getElem_ofFn2]
    have eiA : ((kk.val : Int) * ((wy * tm : Nat) : Int) + ((Gemm.wty wy wx lid : Nat) : Int) + (m.val : Int) * wy)
        = ((kk.val * (wy * tm) + (Gemm.wty wy wx lid + m.val * wy) : Nat) : Int) := by
      push_cast; ring
    have eiB : ((kk.val : Int) * ((wx * tn : Nat) : Int) + ((Gemm.wtx wx lid : Nat) : Int) + (c.val : Int) * wx)
        = ((kk.val * (wx * tn) + (Gemm.wtx wx lid + c.val * wx) : Nat) : Int) := by
      push_cast; ring
    rw [eiA, eiB]
    simp only [Bufs.get, Bufs.append]
    exact add_term conjA conjB wy wx tm tn bk I J K GY gyn gxn g t A B sh hA hB hAs hBs lid hlid kk.val kk.isLt
      (by have := kk.isLt; nlinarith) aP aQ aS aT hfa m c h1 h2
  · simp only [hfull, decide_false, Bool.cond_false]
    have hn : ((K : Int) - (t : Int) * (bk : Int) - 0).toNat = K - t * bk := by
      rw [Int.sub_zero, ← Int.natCast_mul, ← Int.natCast_sub (Nat.le_of_lt htK), Int.toNat_natCast]
    have hlast : K < (t + 1) * bk := by
      have : (K : Int) < ((t + 1) * bk : Int) := by linarith
      exact_mod_cast this
    have hK : t * bk + (K - t * bk) = K := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hlast), hn]
    suffices h : ∃ aP aQ aS aT, forLoop 0 (K - t * bk) _ (locals wy wx tm tn GY gyn gxn g lid P Q S T)
          = locals wy wx tm tn GY gyn gxn g lid aP aQ aS aT ∧
        Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + (K - t * bk)) aP aQ aS aT by
      rw [hK] at h; exact h
    refine Lemmas.forLoop_inv_count
      (fun (j : Nat) (ρ : Env R (Priv tm tn)) => ∃ aP aQ aS aT,
        ρ = locals wy wx tm tn GY gyn gxn g lid aP aQ aS aT ∧
        Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + j) aP aQ aS aT)
      0 _ _ _ ⟨P, Q, S, T, rfl, hacc⟩ ?_
    intro j ρ hj hP
    obtain ⟨aP, aQ, aS, aT, rfl, hfa⟩ := hP
    simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, locals, Env.set, Env.get, Expr.eval,
      Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval,
      Expr.loadN, RegB.Internal.vcomp_zero, RegB.Internal.vcomp_one]
    refine ⟨_, _, _, _, rfl, fun m c h1 h2 => ?_⟩
    simp only [SmallTensor.Lemmas.getElem_fin₂, SmallTensor.Lemmas.getElem_fin, SmallTensor.Lemmas.getElem_ofFn1,
      Fin.is_lt, SmallTensor.Lemmas.getElem_ofFn2]
    have eiA : ((0 + (j : Int)) * ((wy * tm : Nat) : Int) + ((Gemm.wty wy wx lid : Nat) : Int) + (m.val : Int) * wy)
        = ((j * (wy * tm) + (Gemm.wty wy wx lid + m.val * wy) : Nat) : Int) := by
      push_cast; ring
    have eiB : ((0 + (j : Int)) * ((wx * tn : Nat) : Int) + ((Gemm.wtx wx lid : Nat) : Int) + (c.val : Int) * wx)
        = ((j * (wx * tn) + (Gemm.wtx wx lid + c.val * wx) : Nat) : Int) := by
      push_cast; ring
    rw [eiA, eiB]
    simp only [Bufs.get, Bufs.append]
    have hjlt : j < bk := by rw [Nat.succ_mul] at hlast; omega
    exact add_term conjA conjB wy wx tm tn bk I J K GY gyn gxn g t A B sh hA hB hAs hBs lid hlid j hjlt
      (by omega) aP aQ aS aT hfa m c h1 h2

/-- **The stores of the last step**, for one work item: for every entry inside the product of its batch element,
the two parts of `alpha * (P - Q, S + T)`, at `2 p` and `2 p + 1`. -/
theorem step3_writes (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn g : Nat) (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2]) (lid : Nat)
    (P Q S T : SmallTensor R h(tm, tn)) :
    Write.toOuts (S := RegB.sig)
        ((cgemmRegBF.step3 conjA conjB wy wx tm tn bk).writes
          (stepCtx [gyn, gxn] (RegB.params I J K GY alpha) (A, (B, ())) g () sh lid)
          (locals wy wx tm tn GY gyn gxn g lid P Q S T))
      = (List.finRange tm).flatMap fun (m : Fin tm) =>
          (List.finRange tn).flatMap fun (n : Fin tn) =>
            if RegB.row wy wx tm GY gyn gxn g lid m.val < I ∧ RegB.col wx tn gxn g lid n.val < J then
              [({ τ := .real, target := .here,
                  idx := ((2 * RegB.pos I J (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val)
                    (RegB.col wx tn gxn g lid n.val) : Nat) : Int),
                  val := Cx.re alpha * (P[(m, n)] - Q[(m, n)]) - Cx.im alpha * (S[(m, n)] + T[(m, n)]) } :
                  Write R [.real]),
               ({ τ := .real, target := .here,
                  idx := ((2 * RegB.pos I J (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid m.val)
                    (RegB.col wx tn gxn g lid n.val) + 1 : Nat) : Int),
                  val := Cx.re alpha * (S[(m, n)] + T[(m, n)]) + Cx.im alpha * (P[(m, n)] - Q[(m, n)]) } :
                  Write R [.real])]
            else [] := by
  unfold cgemmRegBF.step3
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [Write.toOuts, List.filterMap_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [List.filterMap_flatMap]
  refine List.flatMap_congr fun n _ => ?_
  simp [locals, Stmt.writes, Stmt.eval, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, RBin.eval, stepCtx, Env.append,
    RegB.params]
  have er : ((Gemm.gyr GY gyn gxn g : Nat) : Int) * ((wy : Int) * (tm : Int)) + ((Gemm.wty wy wx lid : Nat) : Int)
        + ((m.val : Nat) : Int) * (wy : Int)
      = ((RegB.row wy wx tm GY gyn gxn g lid m.val : Nat) : Int) := by
    unfold RegB.row; push_cast; ring
  have ec : ((Gemm.gx gxn g : Nat) : Int) * ((wx : Int) * (tn : Int)) + ((Gemm.wtx wx lid : Nat) : Int)
        + ((n.val : Nat) : Int) * (wx : Int)
      = ((RegB.col wx tn gxn g lid n.val : Nat) : Int) := by
    unfold RegB.col; push_cast; ring
  rw [er, ec]
  simp only [Nat.cast_lt]
  split
  · simp only [List.filterMap_cons, List.filterMap_nil, Var.split, Expr.Lemmas.eval_matGet, Expr.eval, Env.get,
      SmallTensor.Lemmas.getElem_fin₂]
  · rfl

/-- The first step stores nothing to the output. -/
theorem step0_noOut (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (Prog.step (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegBF.step0 conjA conjB wy wx tm tn bk)).noOut = true := by
  simp only [Prog.noOut]; unfold cgemmRegBF.step0; rfl
/-- The step that stages the tiles stores nothing to the output. -/
theorem step1_noOut (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (Prog.step (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegBF.step1 conjA conjB wy wx tm tn bk)).noOut = true := by
  simp only [Prog.noOut]; unfold cgemmRegBF.step1; stmt_stores
/-- The step that adds the terms of a tile stores nothing to the output. -/
theorem step2_noOut (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (Prog.step (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegBF.step2 conjA conjB wy wx tm tn bk)).noOut = true := by
  simp only [Prog.noOut]; unfold cgemmRegBF.step2; stmt_stores
/-- The step that stages the tiles assigns no private variable. -/
theorem step1_noAssign (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (cgemmRegBF.step1 conjA conjB wy wx tm tn bk).noAssign = true := by unfold cgemmRegBF.step1; stmt_noassign

/-- The number of tiles of `k` that the kernel computes: `(K + (bk - 1)) / bk`. -/
theorem tiles_eq (K bk : Nat) :
    ((K : Int) + ((bk : Int) - 1)).tdiv (bk : Int) = ((K : Int) + (bk : Int) - 1).tdiv (bk : Int) := by
  rw [Int.add_sub_assoc]

/-- **What a group of `cgemmRegBF` stores**: for every work item and every entry it owns inside the product of its
batch element `gyb`, the two parts of `alpha` times the fused sums of the `K` terms of the entry
(`Cx.Fused.entry`), at `2 p` and `2 p + 1` for its position `p = gyb (I J) + row J + col`; nothing else. -/
theorem evalGroup (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmRegBF conjA conjB wy wx tm tn bk).evalGroup (R := R) (RegB.params I J K GY alpha) (A, (B, ()))
        [gyn, gxn] g
      = (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange tm).flatMap fun (m : Fin tm) =>
            (List.finRange tn).flatMap fun (n : Fin tn) =>
              if RegB.row wy wx tm GY gyn gxn g lid.val m.val < I ∧ RegB.col wx tn gxn g lid.val n.val < J then
                let v := Cx.mul alpha (Cx.Fused.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
                  (RegB.row wy wx tm GY gyn gxn g lid.val m.val) (RegB.col wx tn gxn g lid.val n.val) K)
                [({ τ := .real, target := .here,
                    idx := ((2 * RegB.pos I J (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid.val m.val)
                      (RegB.col wx tn gxn g lid.val n.val) : Nat) : Int), val := Cx.re v } : Write R [.real]),
                 ({ τ := .real, target := .here,
                    idx := ((2 * RegB.pos I J (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid.val m.val)
                      (RegB.col wx tn gxn g lid.val n.val) + 1 : Nat) : Int), val := Cx.im v } : Write R [.real])]
              else [] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  rw [cgemmRegBF.body_eq]
  dsimp only [cgemmRegBF]
  simp only [out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  generalize hst0 : Prog.eval (R := R) _ _ _ _ _ (Prog.step _) _ _ = st0
  have h0 : Inv conjA conjB wy wx tm tn bk I J K GY A B gyn gxn g 0 st0 := by
    subst hst0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (step0_noOut ..)]
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · intro lid h
      refine ⟨SmallTensor.ofFn2 fun _ _ => litNatVal 0, SmallTensor.ofFn2 fun _ _ => litNatVal 0,
        SmallTensor.ofFn2 fun _ _ => litNatVal 0, SmallTensor.ofFn2 fun _ _ => litNatVal 0, ?_,
        fun m n _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ _ lid h]
        unfold cgemmRegBF.step0
        have eg : ((g : Int) / (gxn : Int)).tmod (GY : Int) = ((Gemm.gyr GY gyn gxn g : Nat) : Int) := by
          rw [Gemm.gyr, Gemm.Internal.gy_eq]; norm_cast
        have eb : ((g : Int) / (gxn : Int)).tdiv (GY : Int) = ((Gemm.gyb GY gyn gxn g : Nat) : Int) := by
          rw [Gemm.gyb, Gemm.Internal.gy_eq]; norm_cast
        simp [Env.get, eg, eb, locals, Stmt.eval, Expr.Lemmas.eval_ofFn2, Expr.eval, Env.set, IBin.eval, stepCtx,
          Env.append, Gemm.wty, Gemm.wtx, Gemm.gx, axisIndex, axisStride, axisEnv, axisEnvFrom, axesSize, RegB.params]
      · rw [Nat.zero_mul, Nat.zero_min]
        simp [Rounding.fmaSum, litNatVal]
  clear hst0
  generalize hstL : Prog.eval (R := R) _ _ _ _ _ (Prog.forRange _ _ _) _ _ = stL
  have hL : Inv conjA conjB wy wx tm tn bk I J K GY A B gyn gxn g
      ((((K : Int) + ((bk : Int) - 1)).tdiv (bk : Int) - 0).toNat) stL := by
    subst hstL
    refine eval_forRange_inv (S := RegB.sig) _ _ _ _ _ _ _ _ _ _
      (Inv conjA conjB wy wx tm tn bk I J K GY A B gyn gxn g) h0 ?_
    intro t st' ht hinv
    have ht' : (t : Int) < ((K : Int) + (bk : Int) - 1).tdiv (bk : Int) := by
      rw [← tiles_eq K bk]
      simpa [Expr.eval, uniformCtx, Env.get, Env.append, IBin.eval] using ht
    have htK : t * bk < K := Gemm.Internal.tile_lt hbk ht'
    simp only [eval_seq, eval_skip, Expr.eval, Int.zero_add]
    obtain ⟨hout, hA, hB, hpv⟩ := hinv
    have hpv' : ∀ (lid : Nat) (h : lid < wy * wx),
        ∃ P Q S T, st'.pv[lid] = locals wy wx tm tn GY gyn gxn g lid P Q S T :=
      fun lid h => (hpv lid h).imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.imp fun _ h => h.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (step2_noOut ..), out_eval_of_noOut _ _ _ _ _ _ (step1_noOut ..)]
      exact hout
    · rw [size_sh_eval, size_sh_eval]; exact hA
    · rw [size_sh_eval, size_sh_eval]; exact hB
    · intro lid h
      obtain ⟨P, Q, S, T, he, hacc⟩ := hpv lid h
      have hLpos : 0 < wy * wx := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      rw [pv_eval_step _ _ _ _ _ _ _ _ lid h, pv_eval_step _ _ _ _ _ _ _ _ lid h,
        Stmt.Lemmas.eval_of_noAssign _ _ (step1_noAssign ..), he]
      exact step2_eval conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B _
        (by show (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) _).size = _; rw [size_sh_eval]; exact hA)
        (by show (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) _).size = _
            rw [size_sh_eval]; exact hB)
        (fun k r hk hr => tileA_get conjA conjB wy wx tm tn bk hbk I J K GY alpha gyn gxn g t A B st' hpv' hA k r hk hr
          hLpos)
        (fun k c hk hc => tileB_get conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st' hpv' hB k c hk hc
          hLpos)
        lid h htK P Q S T hacc
  obtain ⟨hLo, _, _, hLpv⟩ := hL
  rw [hLo, List.nil_append]
  refine List.flatMap_congr fun lid _ => ?_
  obtain ⟨P, Q, S, T, he, hacc⟩ := hLpv lid.val lid.isLt
  rw [show stL.pv[lid] = _ from he]
  refine (step3_writes conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g A B stL.sh lid.val P Q S T).trans ?_
  refine List.flatMap_congr fun m _ => List.flatMap_congr fun n _ => ?_
  rw [tiles_eq K bk, Gemm.Internal.tiles_cover hbk] at hacc
  split
  · rename_i hc
    obtain ⟨hP, hQ, hS, hT⟩ := hacc m n hc.1 hc.2
    rw [hP, hQ, hS, hT]
    simp only [Cx.mul, Cx.Fused.entry, Cx.fusedDot, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk]
    rfl
  · rfl

/-! ### Independence -/

/-- **The step that stages the tiles is safe**: its stores go to different slots of the shared tiles. -/
theorem step1_safe (conjA conjB : Bool) (wy wx tm tn bk : Nat) (gdims : List Nat)
    (prm : Env R RegB.sig.params) (bufs : Bufs R RegB.sig.bufs) (g : Nat) :
    Stmt.StepSafe (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2]) (wy * wx) gdims prm bufs g
      (cgemmRegBF.step1 conjA conjB wy wx tm tn bk) := by
  intro δ sh pv
  rcases Nat.eq_zero_or_pos (wy * wx) with h0 | hL
  · have hnil : List.finRange (wy * wx) = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [hnil]
    exact List.nodup_nil
  unfold cgemmRegBF.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  unfold Write.sharedKeysAll
  rw [← List.filterMap_flatMap]
  refine (List.Perm.nodup_iff (List.Perm.filterMap _
    ((Stmt.Lemmas.perm_flatMap_writes_seq _ (fun (l : Fin (wy * wx)) => stepCtx gdims prm bufs g δ sh l.val)
        (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign)).trans
      (List.Perm.append
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL
          (fun (l : Fin (wy * wx)) => stepCtx gdims prm bufs g δ sh l.val)
          (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign))
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL
          (fun (l : Fin (wy * wx)) => stepCtx gdims prm bufs g δ sh l.val)
          (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign)))))).mpr ?_
  rw [List.filterMap_append, List.filterMap_flatMap, List.filterMap_flatMap]
  simp [Stmt.writes, Var.split, Var.idx, Expr.eval, Env.get, IBin.eval]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine RegB.Internal.nodup_flatMap_single _ _ List.nodup_range fun a ha a' ha' e => ?_
    have ha := List.mem_range.mp ha
    have ha' := List.mem_range.mp ha'
    have e' : a % bk * (wy * tm) + a / bk = a' % bk * (wy * tm) + a' / bk := by
      have := (Prod.mk.inj e).2
      rw [← Int.ofNat_tmod, ← Int.ofNat_tmod, ← Int.natCast_ediv, ← Int.natCast_ediv] at this
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := Gemm.Internal.pos_inj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha')) e'
    rw [← Nat.div_add_mod a bk, ← Nat.div_add_mod a' bk, h1, h2]
  · exact RegB.Internal.nodup_flatMap_single _ _ List.nodup_range fun a _ a' _ e => by exact_mod_cast (Prod.mk.inj e).2
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a', _, hy⟩ := List.mem_flatMap.mp hy
    rw [List.mem_singleton] at hx hy
    subst hx; subst hy
    simp

/-- The first step stores to no shared array. -/
theorem step0_noShared (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    Stmt.sharedStores (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegBF.step0 conjA conjB wy wx tm tn bk) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold cgemmRegBF.step0; rfl
/-- The step that adds the terms of a tile stores to no shared array. -/
theorem step2_noShared (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    Stmt.sharedStores (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegBF.step2 conjA conjB wy wx tm tn bk) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold cgemmRegBF.step2
  stmt_stores
/-- The last step stores to no shared array. -/
theorem step3_noShared (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    Stmt.sharedStores (S := RegB.sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegBF.step3 conjA conjB wy wx tm tn bk) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold cgemmRegBF.step3
  stmt_stores

/-- Every step of `cgemmRegB` is safe: the step that stages the tiles stores to different slots, the others store
to no shared array. -/
theorem stepsSafe (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn : Nat) (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmRegBF conjA conjB wy wx tm tn bk).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (wy * wx) [gyn, gxn] (RegB.params I J K GY alpha) (A, (B, ())) g s) := by
  rw [cgemmRegBF.body_eq]
  simp only [Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _ (step0_noShared ..),
    ⟨step1_safe conjA conjB wy wx tm tn bk _ _ _ g,
      stepSafe_of_noShared _ _ _ _ _ _ (step2_noShared ..), trivial⟩,
    stepSafe_of_noShared _ _ _ _ _ _ (step3_noShared ..), trivial⟩

/-- **The stores of a launch to the flat output**: for every group, work item and entry inside the product, the
two parts of `alpha` times the fold at `2 p` and `2 p + 1`. -/
theorem outStores (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) :
    (cgemmRegBF conjA conjB wy wx tm tn bk).outStores (R := R) (RegB.params I J K GY alpha) (A, (B, ())) [gyn, gxn] 0
      = (List.range (gyn * gxn)).flatMap fun g => (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange tm).flatMap fun (m : Fin tm) => (List.finRange tn).flatMap fun (n : Fin tn) =>
            if RegB.row wy wx tm GY gyn gxn g lid.val m.val < I ∧ RegB.col wx tn gxn g lid.val n.val < J then
              let v := Cx.mul alpha (Cx.Fused.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
                (RegB.row wy wx tm GY gyn gxn g lid.val m.val) (RegB.col wx tn gxn g lid.val n.val) K)
              [(((2 * RegB.pos I J (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid.val m.val)
                  (RegB.col wx tn gxn g lid.val n.val) : Nat) : Int), Cx.re v),
               (((2 * RegB.pos I J (Gemm.gyb GY gyn gxn g) (RegB.row wy wx tm GY gyn gxn g lid.val m.val)
                  (RegB.col wx tn gxn g lid.val n.val) + 1 : Nat) : Int), Cx.im v)]
            else [] := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup conjA conjB wy wx tm tn bk hbk I J K GY alpha gyn gxn A B g]
  show List.flatMap (Write.scalarsAt (R := R) (outs := [Ty.real]) 0) (List.flatMap _ _) = _
  simp only [List.flatMap_assoc]
  refine List.flatMap_congr fun lid _ => List.flatMap_congr fun m _ => List.flatMap_congr fun n _ => ?_
  split <;> simp [Write.scalarsAt, Var.idx]

/-- **The launch of `cgemmRegB` is independent**, for every shape of the work-group and of the entries of a work
item, extents, `alpha`, inputs, grid of groups and output size. -/
theorem independent (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) (M : Nat) :
    (cgemmRegBF conjA conjB wy wx tm tn bk).Independent (R := R) (RegB.params I J K GY alpha) (A, (B, ())) [gyn, gxn] M := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _
    (stepsSafe conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn A B g) () _) ?_
  rw [outStores conjA conjB wy wx tm tn bk hbk, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product,
    Lemmas.flatMap_flatMap_product]
  refine RegB.Internal.independent_flatMap_pair _
    (((List.nodup_range.product (List.nodup_finRange _)).product (List.nodup_finRange _)).product
      (List.nodup_finRange _)) _ _ _ _ ?_
  intro p _ q _ hcp hcq hd
  obtain ⟨h1, h2, h3, h4⟩ := RegB.Internal.dest_inj wy wx tm tn I J GY gyn gxn p.1.1.2.isLt q.1.1.2.isLt
    hcp.1 hcq.1 hcp.2 hcq.2 hd
  exact Prod.ext (Prod.ext (Prod.ext h1 (Fin.ext h2)) h3) h4

/-- **The launch stores every entry of the product of every batch element**: for the batch element `b < NB` and
an entry `(i, j)` of its product inside the grid of groups, the part `c` of `alpha` times `Cx.Fused.entry … b i j K`
at `2 ((b I + i) J + j) + c` is one of the stores of the launch to the flat output. -/
theorem store_mem (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY NB gxn : Nat)
    (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2)) (b i j c : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * tm)) (hgj : j < gxn * (wx * tn)) (hc : c < 2) :
    ((2 : Int) * (((b * I + i) * J + j : Nat) : Int) + (c : Int),
        Cx.part c (Cx.mul alpha (Cx.Fused.entry conjA conjB A B I J K b i j K)))
      ∈ (cgemmRegBF conjA conjB wy wx tm tn bk).outStores (R := R) (RegB.params I J K GY alpha) (A, (B, ()))
          [NB * GY, gxn] 0 := by
  obtain ⟨g, lid, m, n, hg, hl, hgb, hr, hcl⟩ := RegB.Internal.dest_surj wy wx tm tn GY NB gxn b i j hb hgi hgj
  rw [outStores conjA conjB wy wx tm tn bk hbk]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨m, List.mem_finRange _, List.mem_flatMap.mpr ⟨n, List.mem_finRange _, ?_⟩⟩⟩⟩
  simp only [hgb, hr, hcl, hi, hj, and_self, ↓reduceIte]
  have ep : RegB.pos I J b i j = (b * I + i) * J + j := by unfold RegB.pos; ring
  rw [ep]
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact List.mem_cons.mpr (Or.inl (by simp [Cx.part]))
  · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by simp [Cx.part])))

/-- **The launch stores every scalar of its flat output** of `NB` batch elements of `I x J` pairs, when the groups
cover the product (`I ≤ GY bm`, `J ≤ gxn bn`): the hypothesis of `Kernel.runNewCovered`. -/
theorem covers (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY NB gxn : Nat)
    (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2))
    (hgI : I ≤ GY * (wy * tm)) (hgJ : J ≤ gxn * (wx * tn)) (d : Fin (NB * (I * J) * 2)) :
    ∃ x : R, ((d.val : Int), x) ∈ (cgemmRegBF conjA conjB wy wx tm tn bk).outStores (R := R)
      (RegB.params I J K GY alpha) (A, (B, ())) [NB * GY, gxn] 0 := by
  obtain ⟨d, hd⟩ := d
  have he : d / 2 < NB * (I * J) := by omega
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero fun h => by rw [h] at he; simp at he
  have hI : 0 < I := Nat.pos_of_mul_pos_right hIJ
  have hJ : 0 < J := Nat.pos_of_mul_pos_left hIJ
  have hb : d / 2 / (I * J) < NB := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : d / 2 / J % I < I := Nat.mod_lt _ hI
  have hj : d / 2 % J < J := Nat.mod_lt _ hJ
  have hpos : (d / 2 / (I * J) * I + d / 2 / J % I) * J + d / 2 % J = d / 2 := by
    have h1 : d / 2 / (I * J) = d / 2 / J / I := by rw [Nat.div_div_eq_div_mul (d / 2) J I, Nat.mul_comm J I]
    rw [h1, Nat.div_add_mod' (d / 2 / J) I, Nat.div_add_mod' (d / 2) J]
  have h := store_mem conjA conjB wy wx tm tn bk hbk I J K GY NB gxn alpha A B (d / 2 / (I * J)) (d / 2 / J % I)
    (d / 2 % J) (d % 2) hb hi hj (Nat.lt_of_lt_of_le hi hgI) (Nat.lt_of_lt_of_le hj hgJ) (Nat.mod_lt _ (by decide))
  rw [hpos] at h
  have e : (2 : Int) * ((d / 2 : Nat) : Int) + ((d % 2 : Nat) : Int) = ((d : Nat) : Int) := by omega
  rw [e] at h
  exact ⟨_, h⟩

end Internal

end Cx.RegBF

end NumLean.KernelLang
