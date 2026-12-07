/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.GemmRegB
public import NumLean.Kernel.Complex.Internal.GemmTiled
public import NumLean.Kernel.Lib.Internal.Gemm.RegB

/-!
# The register-blocked complex product computes `alpha` times the fold over `k`, in every model

The proofs about `cgemmRegB` (`Complex/Lib/GemmRegB.lean`), listed in `Complex/Lib/GemmRegBLemmas.lean`, in the
namespace `Cx.RegB.Internal`: the proof of `gemmRegB` (`Lib/Internal/Gemm/RegB.lean`) for shared tiles of
`real[2]`, vectors of one entry, two private matrices of reals (the parts of the sums) and the accumulation
`Cx.muladd` written on the parts.

The invariant of the loop over the tiles of `k` is `Cx.RegB.Inv`: every work item holds, for every entry inside
the product, the two parts of the fold of the first `min (t bk) K` terms (`Cx.RegB.Acc`). A step of the loop:

* **stages the tiles**: the stores of the two shared loops are characterised by `Stmt.Lemmas.mem_writes_groupFor'`
  (one store per slot, `step1_mem`), and their values are the entries of the operands of the batch element,
  conjugated under the flags, `Cx.RegB.tileA`, `Cx.RegB.tileB` (`tileA_get`, `tileB_get`);
* **adds the terms**, by an unrolled full slice or the loop of the last slice: one term of the fold per `k`, for
  every entry of the work item, on the two parts (`add_term`, `step2_eval`);

and the last step stores the two parts of `alpha` times every sum (`step3_writes`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Cx.RegB

/-! ### The invariants of the proof -/

/-- The private variables of a work item of `cgemmRegB`: `(accI, accR, col0, row0, gb, ty, tx)`. -/
abbrev Priv (tm tn : Nat) : List Ty := [.mat tm tn, .mat tm tn, .int, .int, .int, .int, .int]

/-- The context of the work item `lid` of the group `g` of a grid of `gyn x gxn` groups, in the tile `t` of `k`. -/
abbrev ctx (I J K GY : Nat) (alpha : SmallTensor R h(2)) (gyn gxn g : Nat) (A B : BufView R (.vec 2)) (t : Int)
    (sh : Bufs R [Ty.vec 2, Ty.vec 2]) (lid : Nat) : Ctx R (stepSig sig [Ty.vec 2, Ty.vec 2] 1) :=
  stepCtx [gyn, gxn] (params I J K GY alpha) (A, (B, ())) g (t, ()) sh lid

/-- The locals of a work item with the sums `accR`, `accI`. -/
abbrev locals (wy wx tm tn GY gyn gxn g lid : Nat) (accR accI : SmallTensor R h(tm, tn)) : Env R (Priv tm tn) :=
  (accI, accR, ((Gemm.gx gxn g * (wx * tn) : Nat) : Int), ((Gemm.gyr GY gyn gxn g * (wy * tm) : Nat) : Int),
    ((Gemm.gyb GY gyn gxn g : Nat) : Int), ((Gemm.wty wy wx lid : Nat) : Int), ((Gemm.wtx wx lid : Nat) : Int), ())

/-- The pair a tile holds outside the operand: the pair of two zeros. -/
def pad : SmallTensor R h(2) := Cx.mk (litSciVal 0 true 1) (litSciVal 0 true 1)

/-- The slot `(k, r)` of the tile of `op(A)` of the group `g` in the tile `t` of `k`: the entry
`A[b, row0 + r, t bk + k]` of the batch element `b` of the group, conjugated under the flag, `pad` outside. -/
def tileA (conjA : Bool) (wy tm bk I K GY gyn gxn g : Nat) (A : BufView R (.vec 2)) (t k r : Nat) :
    SmallTensor R h(2) :=
  Cx.conjIf conjA (if Gemm.gyr GY gyn gxn g * (wy * tm) + r < I ∧ t * bk + k < K then
      A.read ((Gemm.gyb GY gyn gxn g * (I * K) + (Gemm.gyr GY gyn gxn g * (wy * tm) + r) * K + (t * bk + k) : Nat)
        : Int)
    else pad)

/-- The slot `(k, c)` of the tile of `op(B)`: the entry `B[b, t bk + k, col0 + c]`, conjugated under the flag. -/
def tileB (conjB : Bool) (wx tn bk J K GY gyn gxn g : Nat) (B : BufView R (.vec 2)) (t k c : Nat) :
    SmallTensor R h(2) :=
  Cx.conjIf conjB (if t * bk + k < K ∧ Gemm.gx gxn g * (wx * tn) + c < J then
      B.read ((Gemm.gyb GY gyn gxn g * (K * J) + (t * bk + k) * J + (Gemm.gx gxn g * (wx * tn) + c) : Nat) : Int)
    else pad)

/-- The store of the iteration `e` of the loop that stages the tile of `op(A)`. -/
def storeA (conjA : Bool) (wy tm bk I K GY gyn gxn g : Nat) (A : BufView R (.vec 2)) (t e : Nat) :
    Write R ([Ty.vec 2, Ty.vec 2] ++ [Ty.real]) :=
  { τ := .vec 2, target := .here, idx := ((e % bk * (wy * tm) + e / bk : Nat) : Int),
    val := tileA conjA wy tm bk I K GY gyn gxn g A t (e % bk) (e / bk) }

/-- The store of the iteration `e` of the loop that stages the tile of `op(B)`. -/
def storeB (conjB : Bool) (wx tn bk J K GY gyn gxn g : Nat) (B : BufView R (.vec 2)) (t e : Nat) :
    Write R ([Ty.vec 2, Ty.vec 2] ++ [Ty.real]) :=
  { τ := .vec 2, target := .there .here, idx := ((e : Nat) : Int),
    val := tileB conjB wx tn bk J K GY gyn gxn g B t (e / (wx * tn)) (e % (wx * tn)) }

/-- The sums of a work item after `n` terms: for every entry inside the product, the two parts of the fold of the
first `n` terms of the product of its batch element. -/
def Acc (conjA conjB : Bool) (wy wx tm tn I J K GY : Nat) (A B : BufView R (.vec 2)) (gyn gxn g lid n : Nat)
    (accR accI : SmallTensor R h(tm, tn)) : Prop :=
  ∀ (m : Fin tm) (c : Fin tn), row wy wx tm GY gyn gxn g lid m.val < I → col wx tn gxn g lid c.val < J →
    accR[(m, c)] = Cx.re (Cx.Tile.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
      (row wy wx tm GY gyn gxn g lid m.val) (col wx tn gxn g lid c.val) n) ∧
    accI[(m, c)] = Cx.im (Cx.Tile.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
      (row wy wx tm GY gyn gxn g lid m.val) (col wx tn gxn g lid c.val) n)

/-- The state of a group after `t` tiles of `k`: nothing stored to the output, the shared tiles have their sizes,
and every work item holds its position and the parts of the folds of the first `min (t bk) K` terms. -/
def Inv (conjA conjB : Bool) (wy wx tm tn bk I J K GY : Nat) (A B : BufView R (.vec 2)) (gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.vec 2, .vec 2] [.real] (wy * wx) (Priv tm tn)) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wy * tm) ∧
  (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wx * tn) ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ accR accI, st.pv[lid] = locals wy wx tm tn GY gyn gxn g lid accR accI ∧
    Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (min (t * bk) K) accR accI

namespace Internal

/-! ### The steps -/

/-- The staged pair: `vec(p[0], select(flag, -p[1], p[1]))` is the conjugate of `p` under the flag. -/
theorem stage_val (c : Bool) (p : SmallTensor R h(2)) :
    Cx.mk (Cx.re p) (bif (((if c = true then 1 else 0 : Nat) : Int) == 1) then -Cx.im p else Cx.im p)
      = Cx.conjIf c p := by
  cases c
  · simp [Cx.conjIf]
  · simp [Cx.conjIf, Cx.conj]

/-- The component `0` of a pair is its real part. -/
@[simp] theorem vcomp_zero (v : SmallTensor R h(2)) : vcomp v 0 = Cx.re v := by
  unfold vcomp
  split
  · rfl
  · rename_i h
    exact absurd ⟨Int.le_refl 0, by decide⟩ h

/-- The component `1` of a pair is its imaginary part. -/
@[simp] theorem vcomp_one (v : SmallTensor R h(2)) : vcomp v 1 = Cx.im v := by
  unfold vcomp
  split
  · rfl
  · rename_i h
    exact absurd ⟨by decide, by decide⟩ h

/-- A selection, evaluated. -/
theorem eval_select {S : Sig} {Γ : List Ty} {τ : Ty} (c : Ctx R S) (ρ : Env R Γ) (k : Expr S Γ .bool)
    (a b : Expr S Γ τ) : (Expr.select k a b).eval c ρ = bif k.eval c ρ then a.eval c ρ else b.eval c ρ := rfl

/-- **The stores of the step that stages the tiles**, for the whole group: one per slot of the two tiles. -/
theorem step1_mem (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn g t : Nat) (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2])
    (pv : Vector (Env R (Priv tm tn)) (wy * wx))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ accR accI, pv[lid] = locals wy wx tm tn GY gyn gxn g lid accR accI)
    (w : Write R ([Ty.vec 2, Ty.vec 2] ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid =>
        (cgemmRegB.step1 conjA conjB wy wx tm tn bk).writes (ctx I J K GY alpha gyn gxn g A B t sh lid.val) pv[lid]) ↔
      (∃ (e : Nat) (_ : e < wy * tm * bk) (_ : 0 < wy * wx),
          w = storeA conjA wy tm bk I K GY gyn gxn g A t e) ∨
      (∃ (e : Nat) (_ : e < bk * (wx * tn)) (_ : 0 < wy * wx),
          w = storeB conjB wx tn bk J K GY gyn gxn g B t e) := by
  unfold cgemmRegB.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  refine (Stmt.Lemmas.mem_flatMap_writes_seq _
    (fun (l : Fin (wy * wx)) => ctx I J K GY alpha gyn gxn g A B t sh l.val)
    (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign) w).trans (or_congr ?_ ?_)
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => ctx I J K GY alpha gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨accR, accI, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold storeA tileA
    congr 1
    erw [Expr.Lemmas.eval_cmk]
    rw [← stage_val conjA, eval_select]
    erw [Expr.Lemmas.eval_cmk (e₀ := Expr.litSci 0 true 1)]
    simp only [ctx, locals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt, Expr.loadN, Bufs.get,
      Bufs.append, vcomp_zero, vcomp_one, RUn.eval, pad]
    simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt]
    by_cases hc : Gemm.gyr GY gyn gxn g * (wy * tm) + e / bk < I ∧ t * bk + e % bk < K
    · simp only [hc, decide_true, Bool.and_self, Bool.cond_true, and_self, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      rw [show (decide (Gemm.gyr GY gyn gxn g * (wy * tm) + e / bk < I) && decide (t * bk + e % bk < K)) = false
        by simpa using hc]
      rfl
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => ctx I J K GY alpha gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨accR, accI, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold storeB tileB
    congr 1
    erw [Expr.Lemmas.eval_cmk]
    rw [← stage_val conjB, eval_select]
    erw [Expr.Lemmas.eval_cmk (e₀ := Expr.litSci 0 true 1)]
    simp only [ctx, locals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt, Expr.loadN, Bufs.get,
      Bufs.append, vcomp_zero, vcomp_one, RUn.eval, pad]
    simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt]
    by_cases hc : t * bk + e / (wx * tn) < K ∧ Gemm.gx gxn g * (wx * tn) + e % (wx * tn) < J
    · simp only [hc, decide_true, Bool.and_self, Bool.cond_true, and_self, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      rw [show (decide (t * bk + e / (wx * tn) < K) && decide (Gemm.gx gxn g * (wx * tn) + e % (wx * tn) < J)) = false
        by simpa using hc]
      rfl

/-- The row `ty + m wy` of an entry inside the tile of the group. -/
theorem lane_lt {wy tm ty m : Nat} (hty : ty < wy) (hm : m < tm) : ty + m * wy < wy * tm := by
  calc ty + m * wy < wy + m * wy := by omega
    _ = (m + 1) * wy := by rw [Nat.succ_mul, Nat.add_comm]
    _ ≤ tm * wy := Nat.mul_le_mul_right _ hm
    _ = wy * tm := Nat.mul_comm _ _

/-- The row `ty + m wy` determines `ty` and `m`. -/
theorem lane_inj {wy ty m ty' m' : Nat} (hty : ty < wy) (hty' : ty' < wy) (h : ty + m * wy = ty' + m' * wy) :
    ty = ty' ∧ m = m' := by
  rw [Nat.add_comm ty, Nat.add_comm ty'] at h
  obtain ⟨h1, h2⟩ := Gemm.Internal.pos_inj hty hty' h
  exact ⟨h2, h1⟩

/-- **The tile of `op(A)` after the step that stages the tiles**: the slot `(k, r)` holds `tileA … t k r`. -/
theorem tileA_get (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn g t : Nat) (A B : BufView R (.vec 2))
    (st : GroupState R [Ty.vec 2, Ty.vec 2] [Ty.real] (wy * wx) (Priv tm tn))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ accR accI, st.pv[lid] = locals wy wx tm tn GY gyn gxn g lid accR accI)
    (hA : (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wy * tm))
    (k r : Nat) (hk : k < bk) (hr : r < wy * tm) (hL : 0 < wy * wx) :
    (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2))
        ((Prog.step (cgemmRegB.step1 conjA conjB wy wx tm tn bk)).eval (wy * wx)
          [gyn, gxn] (params I J K GY alpha) (A, (B, ())) g ((t : Int), ()) st).sh).get (k * (wy * tm) + r)
      = tileA conjA wy tm bk I K GY gyn gxn g A t k r := by
  rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here _ (by rw [hA]; exact Gemm.Internal.slot_lt hk hr)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, rfl⟩ | ⟨e, he, _, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, storeA] at hy
      obtain ⟨hidx, rfl⟩ := hy
      have her : e / bk < wy * tm := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
      obtain ⟨hk', hr'⟩ := Gemm.Internal.pos_inj her hr (by exact_mod_cast hidx)
      rw [hk', hr']
    · simp [Write.at?, Var.split, Var.castTo?, storeB] at hy
  case hex =>
    have he : r * bk + k < wy * tm * bk := Gemm.Internal.slot_lt hr hk
    refine ⟨storeA conjA wy tm bk I K GY gyn gxn g A t (r * bk + k),
      (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv _).mpr
        (Or.inl ⟨_, he, hL, rfl⟩), ?_⟩
    have hdiv : (r * bk + k) / bk = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hbk, Nat.div_eq_of_lt hk, Nat.zero_add]
    have hmod : (r * bk + k) % bk = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp [Write.at?, Var.split, Var.castTo?, storeA, hdiv, hmod]

/-- **The tile of `op(B)` after the step that stages the tiles**: the slot `(k, c)` holds `tileB … t k c`. -/
theorem tileB_get (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn g t : Nat) (A B : BufView R (.vec 2))
    (st : GroupState R [Ty.vec 2, Ty.vec 2] [Ty.real] (wy * wx) (Priv tm tn))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ accR accI, st.pv[lid] = locals wy wx tm tn GY gyn gxn g lid accR accI)
    (hB : (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = bk * (wx * tn))
    (k c : Nat) (hk : k < bk) (hc : c < wx * tn) (hL : 0 < wy * wx) :
    (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2))
        ((Prog.step (cgemmRegB.step1 conjA conjB wy wx tm tn bk)).eval (wy * wx)
          [gyn, gxn] (params I J K GY alpha) (A, (B, ())) g ((t : Int), ()) st).sh).get (k * (wx * tn) + c)
      = tileB conjB wx tn bk J K GY gyn gxn g B t k c := by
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
    · simp [Write.at?, Var.split, Var.castTo?, storeA] at hy
    · simp [Write.at?, Var.split, Var.castTo?, storeB] at hy
      obtain ⟨hidx, rfl⟩ := hy
      have he' : e = k * (wx * tn) + c := by exact_mod_cast hidx
      rw [he', hdiv, hmod]
  case hex =>
    refine ⟨storeB conjB wx tn bk J K GY gyn gxn g B t (k * (wx * tn) + c),
      (step1_mem conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g t A B st.sh st.pv hpv _).mpr
        (Or.inr ⟨_, Gemm.Internal.slot_lt hk hc, hL, rfl⟩), ?_⟩
    simp [Write.at?, Var.split, Var.castTo?, storeB]

/-- The real part of `acc + a * b`. -/
theorem re_muladd (acc a b : SmallTensor R h(2)) :
    Cx.re (Cx.muladd acc a b) = Cx.re acc + (Cx.re a * Cx.re b - Cx.im a * Cx.im b) := by
  simp [Cx.muladd, Cx.add, Cx.mul]

/-- The imaginary part of `acc + a * b`. -/
theorem im_muladd (acc a b : SmallTensor R h(2)) :
    Cx.im (Cx.muladd acc a b) = Cx.im acc + (Cx.re a * Cx.im b + Cx.im a * Cx.re b) := by
  simp [Cx.muladd, Cx.add, Cx.mul]

/-- **One term of the fold, for every entry of a work item**: with the tiles in the shared arrays, adding the
term `As[k, row] * Bs[k, col]` to the parts of every sum takes the sums from `n = t bk + k` terms to `n + 1`. -/
theorem add_term (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY gyn gxn g t : Nat)
    (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2])
    (hA : sh.1.size = bk * (wy * tm)) (hB : sh.2.1.size = bk * (wx * tn))
    (hAs : ∀ (k r : Nat), k < bk → r < wy * tm →
      sh.1.get (k * (wy * tm) + r) = tileA conjA wy tm bk I K GY gyn gxn g A t k r)
    (hBs : ∀ (k c : Nat), k < bk → c < wx * tn →
      sh.2.1.get (k * (wx * tn) + c) = tileB conjB wx tn bk J K GY gyn gxn g B t k c)
    (lid : Nat) (hlid : lid < wy * wx) (k : Nat) (hk : k < bk) (hkK : t * bk + k < K)
    (accR accI : SmallTensor R h(tm, tn))
    (hacc : Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + k) accR accI)
    (m : Fin tm) (c : Fin tn)
    (h1 : row wy wx tm GY gyn gxn g lid m.val < I) (h2 : col wx tn gxn g lid c.val < J) :
    let a := sh.1.read (((k * (wy * tm) + (Gemm.wty wy wx lid + m.val * wy) : Nat)) : Int)
    let b := sh.2.1.read (((k * (wx * tn) + (Gemm.wtx wx lid + c.val * wx) : Nat)) : Int)
    accR[(m, c)] + (Cx.re a * Cx.re b - Cx.im a * Cx.im b)
        = Cx.re (Cx.Tile.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
          (row wy wx tm GY gyn gxn g lid m.val) (col wx tn gxn g lid c.val) (t * bk + k + 1)) ∧
      accI[(m, c)] + (Cx.re a * Cx.im b + Cx.im a * Cx.re b)
        = Cx.im (Cx.Tile.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
          (row wy wx tm GY gyn gxn g lid m.val) (col wx tn gxn g lid c.val) (t * bk + k + 1)) := by
  intro a b
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hlid)
  have hwx : 0 < wx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hlid)
  have hrr : Gemm.wty wy wx lid + m.val * wy < wy * tm := lane_lt (Nat.mod_lt _ hwy) m.isLt
  have hrc : Gemm.wtx wx lid + c.val * wx < wx * tn := lane_lt (Nat.mod_lt _ hwx) c.isLt
  have ha : a = Cx.conjIf conjA (A.read (((Gemm.gyb GY gyn gxn g * (I * K)
      + row wy wx tm GY gyn gxn g lid m.val * K + (t * bk + k) : Nat)) : Int)) := by
    show sh.1.read _ = _
    rw [BufView.Lemmas.read_natCast _ _ (by rw [hA]; exact Gemm.Internal.slot_lt hk hrr), hAs k _ hk hrr]
    unfold tileA
    rw [ite_eq_left ⟨h1, hkK⟩]
    rfl
  have hb : b = Cx.conjIf conjB (B.read (((Gemm.gyb GY gyn gxn g * (K * J) + (t * bk + k) * J
      + col wx tn gxn g lid c.val : Nat)) : Int)) := by
    show sh.2.1.read _ = _
    rw [BufView.Lemmas.read_natCast _ _ (by rw [hB]; exact Gemm.Internal.slot_lt hk hrc), hBs k _ hk hrc]
    unfold tileB
    rw [ite_eq_left ⟨hkK, h2⟩]
    rfl
  obtain ⟨hR, hI⟩ := hacc m c h1 h2
  rw [Cx.Tile.Internal.entry_succ, re_muladd, im_muladd, ← hR, ← hI, ← ha, ← hb]
  exact ⟨rfl, rfl⟩

/-- **The step that adds the terms of a tile of `k`**, for one work item: with the tiles in the shared arrays,
the sums go from `min (t bk) K` terms to `min ((t + 1) bk) K`; the other locals do not change. -/
theorem step2_eval (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn g t : Nat) (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2])
    (hA : sh.1.size = bk * (wy * tm)) (hB : sh.2.1.size = bk * (wx * tn))
    (hAs : ∀ (k r : Nat), k < bk → r < wy * tm →
      sh.1.get (k * (wy * tm) + r) = tileA conjA wy tm bk I K GY gyn gxn g A t k r)
    (hBs : ∀ (k c : Nat), k < bk → c < wx * tn →
      sh.2.1.get (k * (wx * tn) + c) = tileB conjB wx tn bk J K GY gyn gxn g B t k c)
    (lid : Nat) (hlid : lid < wy * wx) (htK : t * bk < K) (accR accI : SmallTensor R h(tm, tn))
    (hacc : Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (min (t * bk) K) accR accI) :
    ∃ accR' accI', (cgemmRegB.step2 conjA conjB wy wx tm tn bk).eval (ctx I J K GY alpha gyn gxn g A B t sh lid)
          (locals wy wx tm tn GY gyn gxn g lid accR accI) = locals wy wx tm tn GY gyn gxn g lid accR' accI' ∧
      Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (min ((t + 1) * bk) K) accR' accI' := by
  rw [Nat.min_eq_left (Nat.le_of_lt htK)] at hacc
  unfold cgemmRegB.step2
  simp only [Stmt.eval]
  simp only [ctx, Expr.eval, stepCtx, Env.get, Env.append, IBin.eval, Cmp.evalInt]
  by_cases hfull : ((bk : Nat) : Int) ≤ (K : Int) - (t : Int) * ((bk : Nat) : Int)
  · simp only [hfull, decide_true, Bool.cond_true]
    have hfullN : (t + 1) * bk ≤ K := by
      have : ((t + 1) * bk : Int) ≤ K := by linarith
      exact_mod_cast this
    rw [Stmt.Lemmas.eval_seqOf_ofFn, Nat.min_eq_left hfullN, Nat.succ_mul]
    refine Lemmas.Fin.foldl_inv
      (fun (j : Nat) (ρ : Env R (Priv tm tn)) => ∃ aR aI, ρ = locals wy wx tm tn GY gyn gxn g lid aR aI ∧
        Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + j) aR aI)
      bk _ _ ⟨accR, accI, rfl, hacc⟩ ?_
    intro kk ρ hP
    obtain ⟨aR, aI, rfl, hfa⟩ := hP
    simp only [locals, Stmt.eval, Env.set, Env.get, Expr.eval, Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1,
      Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval, RBin.eval, Expr.loadN, vcomp_zero, vcomp_one]
    refine ⟨_, _, rfl, fun m c h1 h2 => ?_⟩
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
      (by have := kk.isLt; nlinarith) aR aI hfa m c h1 h2
  · simp only [hfull, decide_false, Bool.cond_false]
    have hn : ((K : Int) - (t : Int) * (bk : Int) - 0).toNat = K - t * bk := by
      rw [Int.sub_zero, ← Int.natCast_mul, ← Int.natCast_sub (Nat.le_of_lt htK), Int.toNat_natCast]
    have hlast : K < (t + 1) * bk := by
      have : (K : Int) < ((t + 1) * bk : Int) := by linarith
      exact_mod_cast this
    have hK : t * bk + (K - t * bk) = K := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hlast), hn]
    suffices h : ∃ aR aI, forLoop 0 (K - t * bk) _ (locals wy wx tm tn GY gyn gxn g lid accR accI)
          = locals wy wx tm tn GY gyn gxn g lid aR aI ∧
        Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + (K - t * bk)) aR aI by
      rw [hK] at h; exact h
    refine Lemmas.forLoop_inv_count
      (fun (j : Nat) (ρ : Env R (Priv tm tn)) => ∃ aR aI, ρ = locals wy wx tm tn GY gyn gxn g lid aR aI ∧
        Acc conjA conjB wy wx tm tn I J K GY A B gyn gxn g lid (t * bk + j) aR aI)
      0 _ _ _ ⟨accR, accI, rfl, hacc⟩ ?_
    intro j ρ hj hP
    obtain ⟨aR, aI, rfl, hfa⟩ := hP
    simp only [locals, Env.set, Env.get, Expr.eval, Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1,
      Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval, RBin.eval, Expr.loadN, vcomp_zero, vcomp_one]
    refine ⟨_, _, rfl, fun m c h1 h2 => ?_⟩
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
      (by omega) aR aI hfa m c h1 h2

/-- **The stores of the last step**, for one work item: for every entry inside the product of its batch element,
the two parts of `alpha` times its sum, at `2 p` and `2 p + 1`. -/
theorem step3_writes (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn g : Nat) (A B : BufView R (.vec 2)) (sh : Bufs R [Ty.vec 2, Ty.vec 2]) (lid : Nat)
    (accR accI : SmallTensor R h(tm, tn)) :
    Write.toOuts (S := sig)
        ((cgemmRegB.step3 conjA conjB wy wx tm tn bk).writes
          (stepCtx [gyn, gxn] (params I J K GY alpha) (A, (B, ())) g () sh lid)
          (locals wy wx tm tn GY gyn gxn g lid accR accI))
      = (List.finRange tm).flatMap fun (m : Fin tm) =>
          (List.finRange tn).flatMap fun (n : Fin tn) =>
            if row wy wx tm GY gyn gxn g lid m.val < I ∧ col wx tn gxn g lid n.val < J then
              [({ τ := .real, target := .here,
                  idx := ((2 * pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid m.val)
                    (col wx tn gxn g lid n.val) : Nat) : Int),
                  val := Cx.re alpha * accR[(m, n)] - Cx.im alpha * accI[(m, n)] } : Write R [.real]),
               ({ τ := .real, target := .here,
                  idx := ((2 * pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid m.val)
                    (col wx tn gxn g lid n.val) + 1 : Nat) : Int),
                  val := Cx.re alpha * accI[(m, n)] + Cx.im alpha * accR[(m, n)] } : Write R [.real])]
            else [] := by
  unfold cgemmRegB.step3
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [Write.toOuts, List.filterMap_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [List.filterMap_flatMap]
  refine List.flatMap_congr fun n _ => ?_
  simp [locals, Stmt.writes, Stmt.eval, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, RBin.eval, stepCtx, Env.append,
    params]
  have er : ((Gemm.gyr GY gyn gxn g : Nat) : Int) * ((wy : Int) * (tm : Int)) + ((Gemm.wty wy wx lid : Nat) : Int)
        + ((m.val : Nat) : Int) * (wy : Int)
      = ((row wy wx tm GY gyn gxn g lid m.val : Nat) : Int) := by
    unfold row; push_cast; ring
  have ec : ((Gemm.gx gxn g : Nat) : Int) * ((wx : Int) * (tn : Int)) + ((Gemm.wtx wx lid : Nat) : Int)
        + ((n.val : Nat) : Int) * (wx : Int)
      = ((col wx tn gxn g lid n.val : Nat) : Int) := by
    unfold col; push_cast; ring
  rw [er, ec]
  simp only [Nat.cast_lt]
  split
  · simp only [List.filterMap_cons, List.filterMap_nil, Var.split, Expr.Lemmas.eval_matGet, Expr.eval, Env.get,
      SmallTensor.Lemmas.getElem_fin₂]
  · rfl

/-- The first step stores nothing to the output. -/
theorem step0_noOut (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (Prog.step (S := sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegB.step0 conjA conjB wy wx tm tn bk)).noOut = true := by
  simp only [Prog.noOut]; unfold cgemmRegB.step0; rfl
/-- The step that stages the tiles stores nothing to the output. -/
theorem step1_noOut (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (Prog.step (S := sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegB.step1 conjA conjB wy wx tm tn bk)).noOut = true := by
  simp only [Prog.noOut]; unfold cgemmRegB.step1; stmt_stores
/-- The step that adds the terms of a tile stores nothing to the output. -/
theorem step2_noOut (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (Prog.step (S := sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegB.step2 conjA conjB wy wx tm tn bk)).noOut = true := by
  simp only [Prog.noOut]; unfold cgemmRegB.step2; stmt_stores
/-- The step that stages the tiles assigns no private variable. -/
theorem step1_noAssign (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    (cgemmRegB.step1 conjA conjB wy wx tm tn bk).noAssign = true := by unfold cgemmRegB.step1; stmt_noassign

/-- The number of tiles of `k` that the kernel computes: `(K + (bk - 1)) / bk`. -/
theorem tiles_eq (K bk : Nat) :
    ((K : Int) + ((bk : Int) - 1)).tdiv (bk : Int) = ((K : Int) + (bk : Int) - 1).tdiv (bk : Int) := by
  rw [Int.add_sub_assoc]

/-- **What a group of `cgemmRegB` stores**: for every work item and every entry it owns inside the product of its
batch element `gyb`, the two parts of `alpha` times the fold of the `K` terms of the entry in the order of `k`
(`Cx.Tile.entry`), at `2 p` and `2 p + 1` for its position `p = gyb (I J) + row J + col`; nothing else. -/
theorem evalGroup (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmRegB conjA conjB wy wx tm tn bk).evalGroup (R := R) (params I J K GY alpha) (A, (B, ())) [gyn, gxn] g
      = (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange tm).flatMap fun (m : Fin tm) =>
            (List.finRange tn).flatMap fun (n : Fin tn) =>
              if row wy wx tm GY gyn gxn g lid.val m.val < I ∧ col wx tn gxn g lid.val n.val < J then
                let v := Cx.mul alpha (Cx.Tile.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
                  (row wy wx tm GY gyn gxn g lid.val m.val) (col wx tn gxn g lid.val n.val) K)
                [({ τ := .real, target := .here,
                    idx := ((2 * pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid.val m.val)
                      (col wx tn gxn g lid.val n.val) : Nat) : Int), val := Cx.re v } : Write R [.real]),
                 ({ τ := .real, target := .here,
                    idx := ((2 * pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid.val m.val)
                      (col wx tn gxn g lid.val n.val) + 1 : Nat) : Int), val := Cx.im v } : Write R [.real])]
              else [] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  rw [cgemmRegB.body_eq]
  dsimp only [cgemmRegB]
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
      refine ⟨SmallTensor.ofFn2 fun _ _ => litNatVal 0, SmallTensor.ofFn2 fun _ _ => litNatVal 0, ?_,
        fun m n _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ _ lid h]
        unfold cgemmRegB.step0
        have eg : ((g : Int) / (gxn : Int)).tmod (GY : Int) = ((Gemm.gyr GY gyn gxn g : Nat) : Int) := by
          rw [Gemm.gyr, Gemm.Internal.gy_eq]; norm_cast
        have eb : ((g : Int) / (gxn : Int)).tdiv (GY : Int) = ((Gemm.gyb GY gyn gxn g : Nat) : Int) := by
          rw [Gemm.gyb, Gemm.Internal.gy_eq]; norm_cast
        simp [Env.get, eg, eb, locals, Stmt.eval, Expr.Lemmas.eval_ofFn2, Expr.eval, Env.set, IBin.eval, stepCtx,
          Env.append, Gemm.wty, Gemm.wtx, Gemm.gx, axisIndex, axisStride, axisEnv, axisEnvFrom, axesSize, params]
      · rw [Nat.zero_mul, Nat.zero_min]
        simp only [Cx.Tile.entry, Cx.mulSum, SmallTensor.Lemmas.getElem_fin₂,
          litNatVal, Cx.Lemmas.zero_eq, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk, and_self]
        simp
  clear hst0
  generalize hstL : Prog.eval (R := R) _ _ _ _ _ (Prog.forRange _ _ _) _ _ = stL
  have hL : Inv conjA conjB wy wx tm tn bk I J K GY A B gyn gxn g
      ((((K : Int) + ((bk : Int) - 1)).tdiv (bk : Int) - 0).toNat) stL := by
    subst hstL
    refine eval_forRange_inv (S := sig) _ _ _ _ _ _ _ _ _ _
      (Inv conjA conjB wy wx tm tn bk I J K GY A B gyn gxn g) h0 ?_
    intro t st' ht hinv
    have ht' : (t : Int) < ((K : Int) + (bk : Int) - 1).tdiv (bk : Int) := by
      rw [← tiles_eq K bk]
      simpa [Expr.eval, uniformCtx, Env.get, Env.append, IBin.eval] using ht
    have htK : t * bk < K := Gemm.Internal.tile_lt hbk ht'
    simp only [eval_seq, eval_skip, Expr.eval, Int.zero_add]
    obtain ⟨hout, hA, hB, hpv⟩ := hinv
    have hpv' : ∀ (lid : Nat) (h : lid < wy * wx),
        ∃ accR accI, st'.pv[lid] = locals wy wx tm tn GY gyn gxn g lid accR accI :=
      fun lid h => (hpv lid h).imp fun _ h => h.imp fun _ h => h.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (step2_noOut ..), out_eval_of_noOut _ _ _ _ _ _ (step1_noOut ..)]
      exact hout
    · rw [size_sh_eval, size_sh_eval]; exact hA
    · rw [size_sh_eval, size_sh_eval]; exact hB
    · intro lid h
      obtain ⟨accR, accI, he, hacc⟩ := hpv lid h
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
        lid h htK accR accI hacc
  obtain ⟨hLo, _, _, hLpv⟩ := hL
  rw [hLo, List.nil_append]
  refine List.flatMap_congr fun lid _ => ?_
  obtain ⟨accR, accI, he, hacc⟩ := hLpv lid.val lid.isLt
  rw [show stL.pv[lid] = _ from he]
  refine (step3_writes conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn g A B stL.sh lid.val accR accI).trans ?_
  refine List.flatMap_congr fun m _ => List.flatMap_congr fun n _ => ?_
  rw [tiles_eq K bk, Gemm.Internal.tiles_cover hbk] at hacc
  split
  · rename_i hc
    obtain ⟨hR, hI⟩ := hacc m n hc.1 hc.2
    rw [hR, hI]
    simp only [Cx.mul, Cx.Lemmas.re_mk, Cx.Lemmas.im_mk]
  · rfl

/-! ### Independence -/

omit [ROps R] in
/-- A list of singletons of an injective function is without repetition. -/
theorem nodup_flatMap_single {α β : Type} (l : List α) (f : α → β) (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.flatMap fun a => [f a]).Nodup := by
  have e : ∀ l' : List α, l'.flatMap (fun a => [f a]) = l'.map f := by
    intro l'
    induction l' with
    | nil => rfl
    | cons a t ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl
  rw [e]
  exact List.Nodup.map_on hf hl

/-- **The step that stages the tiles is safe**: its stores go to different slots of the shared tiles. -/
theorem step1_safe (conjA conjB : Bool) (wy wx tm tn bk : Nat) (gdims : List Nat)
    (prm : Env R sig.params) (bufs : Bufs R sig.bufs) (g : Nat) :
    Stmt.StepSafe (S := sig) (shared := [Ty.vec 2, Ty.vec 2]) (wy * wx) gdims prm bufs g
      (cgemmRegB.step1 conjA conjB wy wx tm tn bk) := by
  intro δ sh pv
  rcases Nat.eq_zero_or_pos (wy * wx) with h0 | hL
  · have hnil : List.finRange (wy * wx) = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [hnil]
    exact List.nodup_nil
  unfold cgemmRegB.step1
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
  · refine nodup_flatMap_single _ _ List.nodup_range fun a ha a' ha' e => ?_
    have ha := List.mem_range.mp ha
    have ha' := List.mem_range.mp ha'
    have e' : a % bk * (wy * tm) + a / bk = a' % bk * (wy * tm) + a' / bk := by
      have := (Prod.mk.inj e).2
      rw [← Int.ofNat_tmod, ← Int.ofNat_tmod, ← Int.natCast_ediv, ← Int.natCast_ediv] at this
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := Gemm.Internal.pos_inj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha')) e'
    rw [← Nat.div_add_mod a bk, ← Nat.div_add_mod a' bk, h1, h2]
  · exact nodup_flatMap_single _ _ List.nodup_range fun a _ a' _ e => by exact_mod_cast (Prod.mk.inj e).2
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨a', _, hy⟩ := List.mem_flatMap.mp hy
    rw [List.mem_singleton] at hx hy
    subst hx; subst hy
    simp

/-- The first step stores to no shared array. -/
theorem step0_noShared (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    Stmt.sharedStores (S := sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegB.step0 conjA conjB wy wx tm tn bk) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold cgemmRegB.step0; rfl
/-- The step that adds the terms of a tile stores to no shared array. -/
theorem step2_noShared (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    Stmt.sharedStores (S := sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegB.step2 conjA conjB wy wx tm tn bk) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold cgemmRegB.step2
  stmt_stores
/-- The last step stores to no shared array. -/
theorem step3_noShared (conjA conjB : Bool) (wy wx tm tn bk : Nat) :
    Stmt.sharedStores (S := sig) (shared := [Ty.vec 2, Ty.vec 2])
      (cgemmRegB.step3 conjA conjB wy wx tm tn bk) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold cgemmRegB.step3
  stmt_stores

/-- Every step of `cgemmRegB` is safe: the step that stages the tiles stores to different slots, the others store
to no shared array. -/
theorem stepsSafe (conjA conjB : Bool) (wy wx tm tn bk : Nat) (I J K GY : Nat) (alpha : SmallTensor R h(2))
    (gyn gxn : Nat) (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmRegB conjA conjB wy wx tm tn bk).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (wy * wx) [gyn, gxn] (params I J K GY alpha) (A, (B, ())) g s) := by
  rw [cgemmRegB.body_eq]
  simp only [Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _ (step0_noShared ..),
    ⟨step1_safe conjA conjB wy wx tm tn bk _ _ _ g,
      stepSafe_of_noShared _ _ _ _ _ _ (step2_noShared ..), trivial⟩,
    stepSafe_of_noShared _ _ _ _ _ _ (step3_noShared ..), trivial⟩

/-- **The destination of an entry determines the group, the work item and the entry.** -/
theorem dest_inj (wy wx tm tn I J GY gyn gxn : Nat) {g g' lid lid' : Nat} {m m' : Fin tm} {n n' : Fin tn}
    (hl : lid < wy * wx) (hl' : lid' < wy * wx)
    (hrI : row wy wx tm GY gyn gxn g lid m.val < I) (hrI' : row wy wx tm GY gyn gxn g' lid' m'.val < I)
    (hc : col wx tn gxn g lid n.val < J) (hc' : col wx tn gxn g' lid' n'.val < J)
    (he0 : pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid m.val) (col wx tn gxn g lid n.val)
      = pos I J (Gemm.gyb GY gyn gxn g') (row wy wx tm GY gyn gxn g' lid' m'.val) (col wx tn gxn g' lid' n'.val)) :
    g = g' ∧ lid = lid' ∧ m = m' ∧ n = n' := by
  unfold pos at he0
  rw [Nat.add_assoc, Nat.add_assoc] at he0
  obtain ⟨hbat, he⟩ := Gemm.Internal.pos_inj (Gemm.Internal.slot_lt hrI hc) (Gemm.Internal.slot_lt hrI' hc') he0
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  have hwx : 0 < wx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  obtain ⟨hr, hcol⟩ := Gemm.Internal.pos_inj hc hc' he
  obtain ⟨hgyr, hrr⟩ := Gemm.Internal.pos_inj (lane_lt (Nat.mod_lt _ hwy) m.isLt)
    (lane_lt (Nat.mod_lt _ hwy) m'.isLt) hr
  have hgy : Gemm.gy gyn gxn g = Gemm.gy gyn gxn g' := by
    rw [← Nat.div_add_mod (Gemm.gy gyn gxn g) GY, ← Nat.div_add_mod (Gemm.gy gyn gxn g') GY]
    exact congrArg₂ (fun a b => GY * a + b) hbat hgyr
  obtain ⟨hty, hm⟩ := lane_inj (Nat.mod_lt _ hwy) (Nat.mod_lt _ hwy) hrr
  obtain ⟨hgx, hrc⟩ := Gemm.Internal.pos_inj (lane_lt (Nat.mod_lt _ hwx) n.isLt)
    (lane_lt (Nat.mod_lt _ hwx) n'.isLt) hcol
  obtain ⟨htx, hn⟩ := lane_inj (Nat.mod_lt _ hwx) (Nat.mod_lt _ hwx) hrc
  rw [Gemm.Internal.gy_eq, Gemm.Internal.gy_eq] at hgy
  change g / 1 % gxn = g' / 1 % gxn at hgx
  change lid / wx % wy = lid' / wx % wy at hty
  change lid / 1 % wx = lid' / 1 % wx at htx
  rw [Nat.div_one, Nat.div_one] at hgx htx
  rw [Nat.mul_comm] at hl hl'
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hl), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hl')] at hty
  refine ⟨?_, ?_, Fin.ext hm, Fin.ext hn⟩
  · rw [← Nat.div_add_mod g gxn, ← Nat.div_add_mod g' gxn, hgy, hgx]
  · rw [← Nat.div_add_mod lid wx, ← Nat.div_add_mod lid' wx, hty, htx]

/-- Stores given as the two parts of one pair per index under a condition are independent when the position of
the pair determines the index. -/
theorem independent_flatMap_pair {α ι : Type} {M : Nat} (l : List ι) (hl : l.Nodup) (c : ι → Prop)
    [DecidablePred c] (d : ι → Nat) (x y : ι → α)
    (hinj : ∀ i ∈ l, ∀ j ∈ l, c i → c j → d i = d j → i = j) :
    Stores.Independent M (l.flatMap fun i =>
      if c i then [(((2 * d i : Nat) : Int), x i), (((2 * d i + 1 : Nat) : Int), y i)] else []) := by
  refine Stores.Lemmas.independent_flatMap l _ hl (fun i _ => ?_) (fun i hi j hj a ha b hb _ hab => ?_)
  · unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    split
    · simp
    · simp
  · split at ha
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        refine hinj i hi j hj ‹_› ‹_› ?_
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab <;> omega
      · cases hb
    · cases ha

/-- **The stores of a launch to the flat output**: for every group, work item and entry inside the product, the
two parts of `alpha` times the fold at `2 p` and `2 p + 1`. -/
theorem outStores (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) :
    (cgemmRegB conjA conjB wy wx tm tn bk).outStores (R := R) (params I J K GY alpha) (A, (B, ())) [gyn, gxn] 0
      = (List.range (gyn * gxn)).flatMap fun g => (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange tm).flatMap fun (m : Fin tm) => (List.finRange tn).flatMap fun (n : Fin tn) =>
            if row wy wx tm GY gyn gxn g lid.val m.val < I ∧ col wx tn gxn g lid.val n.val < J then
              let v := Cx.mul alpha (Cx.Tile.entry conjA conjB A B I J K (Gemm.gyb GY gyn gxn g)
                (row wy wx tm GY gyn gxn g lid.val m.val) (col wx tn gxn g lid.val n.val) K)
              [(((2 * pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid.val m.val)
                  (col wx tn gxn g lid.val n.val) : Nat) : Int), Cx.re v),
               (((2 * pos I J (Gemm.gyb GY gyn gxn g) (row wy wx tm GY gyn gxn g lid.val m.val)
                  (col wx tn gxn g lid.val n.val) + 1 : Nat) : Int), Cx.im v)]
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
    (cgemmRegB conjA conjB wy wx tm tn bk).Independent (R := R) (params I J K GY alpha) (A, (B, ())) [gyn, gxn] M := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _
    (stepsSafe conjA conjB wy wx tm tn bk I J K GY alpha gyn gxn A B g) () _) ?_
  rw [outStores conjA conjB wy wx tm tn bk hbk, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product,
    Lemmas.flatMap_flatMap_product]
  refine independent_flatMap_pair _
    (((List.nodup_range.product (List.nodup_finRange _)).product (List.nodup_finRange _)).product
      (List.nodup_finRange _)) _ _ _ _ ?_
  intro p _ q _ hcp hcq hd
  obtain ⟨h1, h2, h3, h4⟩ := dest_inj wy wx tm tn I J GY gyn gxn p.1.1.2.isLt q.1.1.2.isLt
    hcp.1 hcq.1 hcp.2 hcq.2 hd
  exact Prod.ext (Prod.ext (Prod.ext h1 (Fin.ext h2)) h3) h4

/-! ### Every entry of the product is stored -/

/-- **Every position of the product of every batch element is the output of an entry of a work item of a
group**, in a launch of `NB` batch elements of `GY` rows of groups each. -/
theorem dest_surj (wy wx tm tn GY NB gxn b i j : Nat) (hb : b < NB)
    (hi : i < GY * (wy * tm)) (hj : j < gxn * (wx * tn)) :
    ∃ (g lid : Nat) (m : Fin tm) (n : Fin tn), g < NB * GY * gxn ∧ lid < wy * wx ∧
      Gemm.gyb GY (NB * GY) gxn g = b ∧
      row wy wx tm GY (NB * GY) gxn g lid m.val = i ∧ col wx tn gxn g lid n.val = j := by
  have hbm : 0 < wy * tm := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have hbn : 0 < wx * tn := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right hbm
  have hwx : 0 < wx := Nat.pos_of_mul_pos_right hbn
  have hgy : i / (wy * tm) < GY := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hGY : 0 < GY := Nat.lt_of_le_of_lt (Nat.zero_le _) hgy
  have hgx : j / (wx * tn) < gxn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have hG : b * GY + i / (wy * tm) < NB * GY := Gemm.Internal.slot_lt hb hgy
  have hr := Nat.mod_lt i hbm
  have hc := Nat.mod_lt j hbn
  have hm : i % (wy * tm) / wy < tm := Nat.div_lt_of_lt_mul hr
  have hn : j % (wx * tn) / wx < tn := Nat.div_lt_of_lt_mul hc
  have hty := Nat.mod_lt (i % (wy * tm)) hwy
  have htx := Nat.mod_lt (j % (wx * tn)) hwx
  have e1 : Gemm.gy (NB * GY) gxn ((b * GY + i / (wy * tm)) * gxn + j / (wx * tn)) = b * GY + i / (wy * tm) := by
    rw [Gemm.Internal.gy_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hgx),
      Nat.div_eq_of_lt hgx, Nat.zero_add]
  refine ⟨(b * GY + i / (wy * tm)) * gxn + j / (wx * tn), i % (wy * tm) % wy * wx + j % (wx * tn) % wx,
    ⟨_, hm⟩, ⟨_, hn⟩, Gemm.Internal.slot_lt hG hgx, Gemm.Internal.slot_lt hty htx, ?_, ?_, ?_⟩
  · unfold Gemm.gyb
    rw [e1, Nat.add_comm, Nat.add_mul_div_right _ _ hGY, Nat.div_eq_of_lt hgy, Nat.zero_add]
  · have e2 : Gemm.wty wy wx (i % (wy * tm) % wy * wx + j % (wx * tn) % wx) = i % (wy * tm) % wy := by
      unfold Gemm.wty
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwx, Nat.div_eq_of_lt htx, Nat.zero_add, Nat.mod_eq_of_lt hty]
    unfold row Gemm.gyr
    rw [e1, e2, Nat.add_comm (b * GY), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgy]
    show i / (wy * tm) * (wy * tm) + (i % (wy * tm) % wy + i % (wy * tm) / wy * wy) = i
    rw [Nat.add_comm (i % (wy * tm) % wy), Nat.mul_comm (i % (wy * tm) / wy), Nat.div_add_mod]
    exact Nat.div_add_mod' i _
  · have e1 : Gemm.gx gxn ((b * GY + i / (wy * tm)) * gxn + j / (wx * tn)) = j / (wx * tn) := by
      unfold Gemm.gx
      rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgx]
    have e2 : Gemm.wtx wx (i % (wy * tm) % wy * wx + j % (wx * tn) % wx) = j % (wx * tn) % wx := by
      unfold Gemm.wtx
      rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    unfold col
    rw [e1, e2]
    show j / (wx * tn) * (wx * tn) + (j % (wx * tn) % wx + j % (wx * tn) / wx * wx) = j
    rw [Nat.add_comm (j % (wx * tn) % wx), Nat.mul_comm (j % (wx * tn) / wx), Nat.div_add_mod]
    exact Nat.div_add_mod' j _

/-- **The launch stores every entry of the product of every batch element**: for the batch element `b < NB` and
an entry `(i, j)` of its product inside the grid of groups, the part `c` of `alpha` times `Cx.Tile.entry … b i j K`
at `2 ((b I + i) J + j) + c` is one of the stores of the launch to the flat output. -/
theorem store_mem (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY NB gxn : Nat)
    (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2)) (b i j c : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * tm)) (hgj : j < gxn * (wx * tn)) (hc : c < 2) :
    ((2 : Int) * (((b * I + i) * J + j : Nat) : Int) + (c : Int),
        Cx.part c (Cx.mul alpha (Cx.Tile.entry conjA conjB A B I J K b i j K)))
      ∈ (cgemmRegB conjA conjB wy wx tm tn bk).outStores (R := R) (params I J K GY alpha) (A, (B, ()))
          [NB * GY, gxn] 0 := by
  obtain ⟨g, lid, m, n, hg, hl, hgb, hr, hcl⟩ := dest_surj wy wx tm tn GY NB gxn b i j hb hgi hgj
  rw [outStores conjA conjB wy wx tm tn bk hbk]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨m, List.mem_finRange _, List.mem_flatMap.mpr ⟨n, List.mem_finRange _, ?_⟩⟩⟩⟩
  simp only [hgb, hr, hcl, hi, hj, and_self, ↓reduceIte]
  have ep : pos I J b i j = (b * I + i) * J + j := by unfold pos; ring
  rw [ep]
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact List.mem_cons.mpr (Or.inl (by simp [Cx.part]))
  · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (by simp [Cx.part])))

/-- **The launch stores every scalar of its flat output** of `NB` batch elements of `I x J` pairs, when the groups
cover the product (`I ≤ GY bm`, `J ≤ gxn bn`): the hypothesis of `Kernel.runNewCovered`. -/
theorem covers (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY NB gxn : Nat)
    (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2))
    (hgI : I ≤ GY * (wy * tm)) (hgJ : J ≤ gxn * (wx * tn)) (d : Fin (NB * (I * J) * 2)) :
    ∃ x : R, ((d.val : Int), x) ∈ (cgemmRegB conjA conjB wy wx tm tn bk).outStores (R := R)
      (params I J K GY alpha) (A, (B, ())) [NB * GY, gxn] 0 := by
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

end Cx.RegB

end NumLean.KernelLang
