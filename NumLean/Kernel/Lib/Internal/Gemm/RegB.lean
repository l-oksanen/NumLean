/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.RegB
public import NumLean.Kernel.Lib.Internal.Gemm

/-!
# The register-blocked product of a batch computes `alpha` times the fold over `k`, in every model

The proofs about `gemmRegB` (`Lib/Gemm/RegB.lean`), listed in `Lib/Gemm/RegBLemmas.lean`, in the namespace
`Gemm.Internal`.

The proof is the invariant `Gemm.RegInv` of the loop over the tiles of `k`, with the definitions it needs:
`Gemm.padRead` (an entry of a matrix, zero outside it), `Gemm.RegPriv`, `Gemm.regCtx`, `Gemm.regLocals`, the
stores of the tiles `Gemm.tileAStore`, `Gemm.tileBStore`, and the sums of a work item `Gemm.RegAcc`. A step of the loop:

* **loads the tiles.** The stores of the two shared loops are characterised by
  `Stmt.Lemmas.of_mem_writes_groupFor` (a store is one of the body for some vector `e`), so every slot of a tile
  has exactly one writer, and its value is the entry of the matrix of the batch element, by the vector load or
  element by element (`regB_tileA`, `regB_tileB`, `tileB_val`);
* **adds the terms**, by an unrolled full slice or the loop of the last slice: one term of the fold per `k`, for
  every entry of the work item (`regB_add_term`, `regB_step2_eval`);
* **the batch**: the group in the row `gy` of the launch works on the batch element `gyb = gy / GY`, on its row of
  groups `gyr = gy % GY`; `batA`, `batB` are the buffers from the offset of the matrices of that batch element
  (`Gemm.drop`, read by `Gemm.Internal.read_drop`). The stores go to `gyb (I J) + row J + col`, and the destination
  determines the group, since `gy = GY gyb + gyr` (`regB_dest_inj`);
* **`alpha`**: the last step stores `alpha * acc` (`regB_step3_writes`);
* **the aligned loads** (`al = true`): a vector of a tile is one vector load when it is inside the
  matrix and zero otherwise (`tileB_val_al`); that is `padRead` when the number of columns is a multiple of `v`,
  so every theorem from the loads up takes `hal : al = true → K % v = 0 ∧ J % v = 0`;
* **the exact loads** (`ex = true`): a vector of a tile is one vector load (`tileB_val_ex`), which is `padRead`
  when the vector is inside the matrix: every theorem from the loads up takes
  `hex : ex = true → ExactOK …`, and the step that loads a tile also the bound `(t + 1) bk ≤ K` of its tile, which
  the `K / bk` tiles give (`regB_tile_full`; `regB_tile_lt`, `regB_tiles_cover` count the tiles with `regPad`).

`Gemm.Internal.evalGroup_regB`: **what a group stores**: for every work item and entry inside the product of its
batch element, `alpha * Gemm.entry (batA …) (batB …) J K rrow rcol K` at `gyb (I J) + rrow J + rcol`.
`Gemm.Internal.regB_independent`: the launch is independent. `Gemm.Internal.regB_store_mem`: every entry of every
batch element inside the grid is stored; `Gemm.Internal.regB_covers`: so every position of an output of `NB` batch
elements is stored, when the groups cover the product.

The arithmetic of the tiles (`regRow_lt`, `slot_lt`, `pos_inj`, `regRow_inj`, `regRow_surj`, `tile_lt`,
`tiles_cover`, …) is in `Lib/Internal/Gemm.lean`, in `Gemm.Internal`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-! ### The invariants of the proof -/

/-- The element `(i, j)` of a row-major matrix with rows of `m`, and zero outside `n x m`: what a tile of a
register-blocked product (`gemmRegB`, `Lib/Gemm/RegB.lean`) holds. -/
def padRead (X : BufView R .real) (n m i j : Nat) : R :=
  if i < n ∧ j < m then X.read (((i * m + j : Nat)) : Int) else litSciVal 0 true 1

/-- The private variables of a work item of `gemmRegB`: `(acc, col0, row0, bat, ty, tx)`. -/
abbrev RegPriv (gm gn v : Nat) : List Ty := [.mat (gm * v) (gn * v), .int, .int, .int, .int, .int]

/-- The context of the work item `lid` of the group `g` of a grid of `gyn x gxn` groups of `gemmRegB`, in the
tile `t` of `k`. -/
abbrev regCtx (I J K GY : Nat) (alpha : R) (gyn gxn g : Nat) (A B : BufView R .real) (t : Int)
    (sh : Bufs R [Ty.real, Ty.real]) (lid : Nat) : Ctx R (stepSig regSig [Ty.real, Ty.real] 1) :=
  stepCtx [gyn, gxn] ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g (t, ()) sh lid

/-- The locals of a work item of `gemmRegB` with the sums `acc`. -/
abbrev regLocals (wy wx gm gn v GY gyn gxn g lid : Nat) (acc : SmallTensor R h(gm * v, gn * v)) :
    Env R (RegPriv gm gn v) :=
  (acc, ((gx gxn g * (wx * (gn * v)) : Nat) : Int), ((gyr GY gyn gxn g * (wy * (gm * v)) : Nat) : Int),
    ((gyb GY gyn gxn g : Nat) : Int), ((wty wy wx lid : Nat) : Int), ((wtx wx lid : Nat) : Int), ())

/-- The store of the component `c` of the vector `e` of the tile of `A`, in the tile `t` of `k`. -/
def tileAStore (wy gm kv v GY I K gyn gxn g : Nat) (A : BufView R .real) (t e c : Nat) :
    Write R ([Ty.real, Ty.real] ++ [Ty.real]) :=
  { τ := .real, target := .here, idx := (((e % kv * v + c) * (wy * (gm * v)) + e / kv : Nat) : Int),
    val := padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + e / kv)
      (t * (kv * v) + (e % kv * v + c)) }

/-- The store of the component `c` of the vector `e` of the tile of `B`. -/
def tileBStore (wx gn kv v GY J K gyn gxn g : Nat) (B : BufView R .real) (t e c : Nat) :
    Write R ([Ty.real, Ty.real] ++ [Ty.real]) :=
  { τ := .real, target := .there .here, idx := ((e * v + c : Nat) : Int),
    val := padRead (batB GY J K gyn gxn g B) K J (t * (kv * v) + e / (wx * gn))
      (gx gxn g * (wx * (gn * v)) + (e % (wx * gn) * v + c)) }

/-- The sums of a work item after `n` terms: for every entry inside the product, the fold of the first `n` terms
of the product of its batch element. -/
def RegAcc (wy wx gm gn v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g lid : Nat) (n : Nat)
    (acc : SmallTensor R h(gm * v, gn * v)) : Prop :=
  ∀ (m : Fin (gm * v)) (c : Fin (gn * v)),
    rrow wy wx gm v GY gyn gxn g lid m.val < I → rcol wx gn v gxn g lid c.val < J →
      acc[(m, c)] = entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K
        (rrow wy wx gm v GY gyn gxn g lid m.val) (rcol wx gn v gxn g lid c.val) n

/-- The state of a group of `gemmRegB` after `t` tiles of `k`: nothing stored to the output, the shared tiles
have their sizes, and every work item holds its position and the folds of the first `min (t bk) K` terms. -/
def RegInv (wy wx gm gn kv v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.real, .real] [.real] (wy * wx) (RegPriv gm gn v)) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc ∧
    RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (min (t * (kv * v)) K) acc

/-! ### The steps -/

/-- A load from a view without its first `off` elements is the load at the offset. -/
theorem Internal.read_drop {τ : Ty} (b : BufView R τ) (off i : Nat) :
    (drop b off).read (i : Int) = b.read ((off + i : Nat) : Int) := by
  unfold BufView.read drop
  simp only [Int.natCast_nonneg, Int.toNat_natCast, true_and]
  by_cases h : off + i < b.size
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **The value of a component of a tile vector**, for the matrix of the batch element `b` (matrices of `lim x N`
one after the other in the buffer), loads of `al = false`: the vector load when the vector is whole inside the
matrix and aligned, the elements one by one otherwise; in both cases the element of the matrix, zero outside. -/
theorem Internal.tileB_val (X : BufView R .real) (v : Nat) (hv : 0 < v) (b row lim N n0 : Nat) (hn0 : v ∣ n0)
    (c : Fin v) :
    (if row < lim ∧ n0 + (v - 1) < N ∧ N % v = 0 then
        SmallTensor.ofFlat (s := h(v)) fun k : Fin (h(v) : Shape _).numel =>
          X.read (((v * (b * (lim * (N / v)) + row * (N / v) + n0 / v) + k.val : Nat)) : Int)
      else SmallTensor.ofFn1 fun i : Fin v =>
        if row < lim ∧ n0 + i.val < N then X.read (((b * (lim * N) + row * N + (n0 + i.val) : Nat)) : Int)
        else litSciVal 0 true 1)[c.val]'c.isLt
      = padRead (drop X (b * (lim * N))) lim N row (n0 + c.val) := by
  unfold padRead
  simp only [Internal.read_drop]
  split
  · rename_i hc
    have hck : n0 + c.val < N := by have := c.isLt; omega
    refine (Expr.Lemmas.getElem_ofFlat_vec _ c).trans (Eq.trans ?_ (ite_eq_left ⟨hc.1, hck⟩).symm)
    congr 2
    obtain ⟨q, rfl⟩ : ∃ q, N = v * q := ⟨N / v, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2.2)).symm⟩
    obtain ⟨p, rfl⟩ := hn0
    rw [Nat.mul_div_cancel_left _ hv, Nat.mul_div_cancel_left _ hv]
    ring
  · refine (SmallTensor.Lemmas.getElem_ofFn1 _ _ c.isLt).trans ?_
    simp only [Nat.add_assoc]

/-- **The value of a component of a tile vector, aligned loads**: when `N` and the first column `n0` are multiples
of `v`, the vector load when the vector is inside the matrix, and zero otherwise, is the element of the
matrix of the batch element `b`, zero outside (a vector is inside the matrix entirely or not at all). -/
theorem Internal.tileB_val_al (X : BufView R .real) (v : Nat) (hv : 0 < v) (b row lim N n0 : Nat) (hn0 : v ∣ n0)
    (hN : N % v = 0) (c : Fin v) :
    (if row < lim ∧ n0 + (v - 1) < N then
        SmallTensor.ofFlat (s := h(v)) fun k : Fin (h(v) : Shape _).numel =>
          X.read (((v * (b * (lim * (N / v)) + row * (N / v) + n0 / v) + k.val : Nat)) : Int)
      else SmallTensor.ofFn1 fun _ : Fin v => litSciVal 0 true 1)[c.val]'c.isLt
      = padRead (drop X (b * (lim * N))) lim N row (n0 + c.val) := by
  obtain ⟨q, rfl⟩ : ∃ q, N = v * q := ⟨N / v, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hN)).symm⟩
  obtain ⟨p, rfl⟩ := hn0
  have hiff : v * p + (v - 1) < v * q ↔ v * p + c.val < v * q := by
    constructor
    · intro h
      have := c.isLt
      omega
    · intro h
      have hpq : p < q := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
      have := Nat.mul_le_mul_left v (Nat.succ_le_of_lt hpq)
      rw [Nat.mul_succ] at this
      omega
  unfold padRead
  simp only [Internal.read_drop]
  split
  · rename_i hc
    refine (Expr.Lemmas.getElem_ofFlat_vec _ c).trans (Eq.trans ?_ (ite_eq_left ⟨hc.1, hiff.mp hc.2⟩).symm)
    congr 2
    rw [Nat.mul_div_cancel_left _ hv, Nat.mul_div_cancel_left _ hv]
    ring
  · rename_i hc
    refine (SmallTensor.Lemmas.getElem_ofFn1 _ _ c.isLt).trans (ite_eq_right ?_).symm
    intro h
    exact hc ⟨h.1, hiff.mpr h.2⟩

/-- **The value of a component of a tile vector, exact loads**: when the vector is inside the matrix of the batch
element `b` (`row < lim`, `n0 + v ≤ N`, `N` and `n0` multiples of `v`), the vector load is the element of that
matrix. -/
theorem Internal.tileB_val_ex (X : BufView R .real) (v : Nat) (hv : 0 < v) (b row lim N n0 : Nat) (hn0 : v ∣ n0)
    (hN : N % v = 0) (hrow : row < lim) (hn : n0 + v ≤ N) (c : Fin v) :
    (SmallTensor.ofFlat (s := h(v)) fun k : Fin (h(v) : Shape _).numel =>
          X.read (((v * (b * (lim * (N / v)) + row * (N / v) + n0 / v) + k.val : Nat)) : Int))[c.val]'c.isLt
      = padRead (drop X (b * (lim * N))) lim N row (n0 + c.val) := by
  have h := Internal.tileB_val_al X v hv b row lim N n0 hn0 hN c
  have hc : row < lim ∧ n0 + (v - 1) < N := ⟨hrow, by omega⟩
  simp only [hc, and_self, ↓reduceIte] at h
  exact h

/-- **The stores of the step that loads the tiles**, for the whole group: one per component of every vector of
the two tiles, of the value `padRead` of the matrices of the batch element of the group (with `al = true` when `K`
and `J` are multiples of `v`). -/
theorem Internal.regB_step1_mem (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (I J K GY : Nat) (alpha : R)
    (gyn gxn g t : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hin : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn ∧ (t + 1) * (kv * v) ≤ K)
    (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real]) (pv : Vector (Env R (RegPriv gm gn v)) (wy * wx))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc)
    (w : Write R ([Ty.real, Ty.real] ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid =>
        (gemmRegB.step1 wy wx gm gn kv v al ex).writes (regCtx I J K GY alpha gyn gxn g A B t sh lid.val) pv[lid]) ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = tileAStore wy gm kv v GY I K gyn gxn g A t e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = tileBStore wx gn kv v GY J K gyn gxn g B t e c.val) := by
  unfold gemmRegB.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  refine (Stmt.Lemmas.mem_flatMap_writes_seq _
    (fun (l : Fin (wy * wx)) => regCtx I J K GY alpha gyn gxn g A B t sh l.val)
    (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign) w).trans (or_congr ?_ ?_)
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => regCtx I J K GY alpha gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes]
    rw [Stmt.Lemmas.mem_writes_seqOf_ofFn _ _ _ (fun _ => rfl)]
    refine exists_congr fun c => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨acc, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold tileAStore
    congr 1
    cases ex
    · cases al
      · simp only [regCtx, regLocals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt,
          Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
          Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Int.reduceBEq, Bool.false_or,
          Bool.and_eq_true, Bool.cond_eq_ite]
        have hv1 : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
        simp only [hv1, ← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
          Nat.cast_eq_zero, decide_eq_true_eq]
        simp only [true_and]
        refine (Internal.tileB_val A v hv (gyb GY gyn gxn g) _ I K (t * (kv * v) + e % kv * v)
          ⟨t * kv + e % kv, by ring⟩ c).trans ?_
        rw [Nat.add_assoc]
        rfl
      · simp only [regCtx, regLocals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt,
          Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
          Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Int.reduceBEq, Bool.false_or,
          Bool.and_eq_true, Bool.cond_eq_ite]
        have hv1 : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
        simp only [hv1, ← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
          Nat.cast_eq_zero, decide_eq_true_eq]
        simp only [Nat.cast_one, Int.reduceBEq, Bool.true_or, and_true, one_ne_zero, false_and,
          ↓reduceIte]
        refine (Internal.tileB_val_al A v hv (gyb GY gyn gxn g) _ I K (t * (kv * v) + e % kv * v)
          ⟨t * kv + e % kv, by ring⟩ (hal rfl).1 c).trans ?_
        rw [Nat.add_assoc]
        rfl
    · obtain ⟨⟨hKb, _, hGY, hGI, _, _⟩, ht⟩ := hin rfl
      simp only [regCtx, regLocals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt,
        Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
        Bool.and_eq_true, Bool.cond_eq_ite, ↓reduceIte]
      simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
        Nat.cast_eq_zero, decide_eq_true_eq]
      simp only [Nat.cast_one, Int.reduceBEq, Bool.true_or, ↓reduceIte]
      have hKv : K % v = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Dvd.intro_left kv rfl) (Nat.dvd_of_mod_eq_zero hKb))
      have hekv : e % kv < kv := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at he)
      have hgyr : gyr GY gyn gxn g < GY := Nat.mod_lt _ hGY
      have her : e / kv < wy * (gm * v) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
      refine (Internal.tileB_val_ex A v hv (gyb GY gyn gxn g) _ I K (t * (kv * v) + e % kv * v)
        ⟨t * kv + e % kv, by ring⟩ hKv ?_ ?_ c).trans ?_
      · calc gyr GY gyn gxn g * (wy * (gm * v)) + e / kv < (gyr GY gyn gxn g + 1) * (wy * (gm * v)) := by
              rw [Nat.succ_mul]; omega
          _ ≤ GY * (wy * (gm * v)) := Nat.mul_le_mul_right _ hgyr
          _ ≤ I := hGI
      · have : e % kv * v + v ≤ kv * v := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hekv
        rw [Nat.succ_mul] at ht
        omega
      rw [Nat.add_assoc]
      rfl
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => regCtx I J K GY alpha gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes]
    rw [Stmt.Lemmas.mem_writes_seqOf_ofFn _ _ _ (fun _ => rfl)]
    refine exists_congr fun c => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Gemm.Lemmas.eq_iff_of_eq ?_
    obtain ⟨acc, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold tileBStore
    congr 1
    cases ex
    · cases al
      · simp only [regCtx, regLocals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt,
          Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
          Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Int.reduceBEq, Bool.false_or,
          Bool.and_eq_true, Bool.cond_eq_ite]
        have hv1 : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
        simp only [hv1, ← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
          Nat.cast_eq_zero, decide_eq_true_eq]
        simp only [true_and]
        refine (Internal.tileB_val B v hv (gyb GY gyn gxn g) _ K J (gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v)
          ⟨gx gxn g * (wx * gn) + e % (wx * gn), by ring⟩ c).trans ?_
        rw [Nat.add_assoc]
        rfl
      · simp only [regCtx, regLocals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt,
          Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
          Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, Int.reduceBEq, Bool.false_or,
          Bool.and_eq_true, Bool.cond_eq_ite]
        have hv1 : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
        simp only [hv1, ← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
          Nat.cast_eq_zero, decide_eq_true_eq]
        simp only [Nat.cast_one, Int.reduceBEq, Bool.true_or, and_true, one_ne_zero, false_and,
          ↓reduceIte]
        refine (Internal.tileB_val_al B v hv (gyb GY gyn gxn g) _ K J (gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v)
          ⟨gx gxn g * (wx * gn) + e % (wx * gn), by ring⟩ (hal rfl).2 c).trans ?_
        rw [Nat.add_assoc]
        rfl
    · obtain ⟨⟨hKb, hJv, _, _, hgx, hgJ⟩, ht⟩ := hin rfl
      simp only [regCtx, regLocals, Expr.eval, Env.get, stepCtx, Env.append, IBin.eval, Cmp.evalInt,
        Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
        Bool.and_eq_true, Bool.cond_eq_ite, ↓reduceIte]
      simp only [← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
        Nat.cast_eq_zero, decide_eq_true_eq]
      simp only [Nat.cast_one, Int.reduceBEq, Bool.true_or, ↓reduceIte]
      have hwg : 0 < wx * gn := Nat.pos_of_ne_zero fun h0 => by simp [h0] at he
      have hem : e % (wx * gn) < wx * gn := Nat.mod_lt _ hwg
      have hgxl : gx gxn g < gxn := by unfold gx; exact Nat.mod_lt _ hgx
      have hek : e / (wx * gn) < kv * v := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
      refine (Internal.tileB_val_ex B v hv (gyb GY gyn gxn g) _ K J (gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v)
        ⟨gx gxn g * (wx * gn) + e % (wx * gn), by ring⟩ hJv ?_ ?_ c).trans ?_
      · rw [Nat.succ_mul] at ht
        omega
      · have h1 : e % (wx * gn) * v + v ≤ wx * (gn * v) := by
          rw [← Nat.succ_mul, show wx * (gn * v) = wx * gn * v by ring]; exact Nat.mul_le_mul_right _ hem
        have h2 : (gx gxn g + 1) * (wx * (gn * v)) ≤ gxn * (wx * (gn * v)) := Nat.mul_le_mul_right _ hgxl
        rw [Nat.succ_mul] at h2
        omega
      rw [Nat.add_assoc]
      rfl

/-- **The tile of `A` after the step that loads the tiles**: the slot `(k, r)` holds `A[row0 + r, t bk + k]`,
zero outside `A`. -/
theorem Internal.regB_tileA (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat) (alpha : R) (gyn gxn g t : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hin : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn ∧ (t + 1) * (kv * v) ≤ K)
    (A B : BufView R .real) (st : GroupState R [Ty.real, Ty.real] [Ty.real] (wy * wx) (RegPriv gm gn v))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc)
    (hA : (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wy * (gm * v)))
    (k r : Nat) (hk : k < kv * v) (hr : r < wy * (gm * v)) (hL : 0 < wy * wx) :
    (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real)
        ((Prog.step (gemmRegB.step1 wy wx gm gn kv v al ex)).eval (wy * wx)
          [gyn, gxn] ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g
          ((t : Int), ()) st).sh).get (k * (wy * (gm * v)) + r)
      = padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + r) (t * (kv * v) + k) := by
  rw [(get_sh_step _ _ _ _ _ _ _ _ Var.here _ (by rw [hA]; exact Internal.slot_lt hk hr)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (Internal.regB_step1_mem wy wx gm gn kv v al ex hv I J K GY alpha gyn gxn g t hal hin A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, c, rfl⟩ | ⟨e, he, _, c, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, tileAStore] at hy
      obtain ⟨hidx, rfl⟩ := hy
      have her : e / kv < wy * (gm * v) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
      obtain ⟨hk', hr'⟩ := Internal.pos_inj her hr (by exact_mod_cast hidx)
      rw [hk', hr']
    · simp [Write.at?, Var.split, Var.castTo?, tileBStore] at hy
  case hex =>
    have hkv' : k / v < kv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have he : r * kv + k / v < wy * (gm * v) * kv := Internal.slot_lt hr hkv'
    refine ⟨tileAStore wy gm kv v GY I K gyn gxn g A t (r * kv + k / v) (k % v),
      (Internal.regB_step1_mem wy wx gm gn kv v al ex hv I J K GY alpha gyn gxn g t hal hin A B st.sh st.pv hpv _).mpr
        (Or.inl ⟨_, he, hL, ⟨k % v, Nat.mod_lt _ hv⟩, rfl⟩), ?_⟩
    have hdiv : (r * kv + k / v) / kv = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkv, Nat.div_eq_of_lt hkv', Nat.zero_add]
    have hkk : k / v * v + k % v = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k v
    simp [Write.at?, Var.split, Var.castTo?, tileAStore]
    norm_cast
    rw [Nat.mod_eq_of_lt hkv', hdiv, hkk]

/-- **The tile of `B` after the step that loads the tiles**: the slot `(kk, j)` holds `B[t bk + kk, col0 + j]`,
zero outside `B`. -/
theorem Internal.regB_tileB (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (I J K GY : Nat) (alpha : R) (gyn gxn g t : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hin : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn ∧ (t + 1) * (kv * v) ≤ K)
    (A B : BufView R .real) (st : GroupState R [Ty.real, Ty.real] [Ty.real] (wy * wx) (RegPriv gm gn v))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc)
    (hB : (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wx * (gn * v)))
    (kk j : Nat) (hk : kk < kv * v) (hj : j < wx * (gn * v)) (hL : 0 < wy * wx) :
    (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real)
        ((Prog.step (gemmRegB.step1 wy wx gm gn kv v al ex)).eval (wy * wx)
          [gyn, gxn] ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g
          ((t : Int), ()) st).sh).get (kk * (wx * (gn * v)) + j)
      = padRead (batB GY J K gyn gxn g B) K J (t * (kv * v) + kk) (gx gxn g * (wx * (gn * v)) + j) := by
  have hjv : j / v * v + j % v = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j v
  have hjq : j / v < wx * gn :=
    Nat.div_lt_of_lt_mul (by rw [show v * (wx * gn) = wx * (gn * v) by ring]; exact hj)
  have hpos : 0 < wx * gn := Nat.lt_of_le_of_lt (Nat.zero_le _) hjq
  have hslot : (kk * (wx * gn) + j / v) * v + j % v = kk * (wx * (gn * v)) + j := by
    calc (kk * (wx * gn) + j / v) * v + j % v = kk * (wx * (gn * v)) + (j / v * v + j % v) := by ring
      _ = kk * (wx * (gn * v)) + j := by rw [hjv]
  rw [(get_sh_step _ _ _ _ _ _ _ _ (Var.there Var.here) _ (by rw [hB]; exact Internal.slot_lt hk hj)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (Internal.regB_step1_mem wy wx gm gn kv v al ex hv I J K GY alpha gyn gxn g t hal hin A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, c, rfl⟩ | ⟨e, he, _, c, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, tileAStore] at hy
    · simp [Write.at?, Var.split, Var.castTo?, tileBStore] at hy
      obtain ⟨hidx, rfl⟩ := hy
      -- the slot determines the vector `e` and the component `c`
      obtain ⟨he', hc'⟩ := Internal.pos_inj c.isLt (Nat.mod_lt _ hv)
        (show e * v + c.val = (kk * (wx * gn) + j / v) * v + j % v by rw [hslot]; exact_mod_cast hidx)
      have hediv : e / (wx * gn) = kk := by
        rw [he', Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hjq, Nat.zero_add]
      have hemod : e % (wx * gn) = j / v := by
        rw [he', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
      rw [hediv, hemod, hc', hjv]
  case hex =>
    refine ⟨tileBStore wx gn kv v GY J K gyn gxn g B t (kk * (wx * gn) + j / v) (j % v),
      (Internal.regB_step1_mem wy wx gm gn kv v al ex hv I J K GY alpha gyn gxn g t hal hin A B st.sh st.pv hpv _).mpr
        (Or.inr ⟨_, Internal.slot_lt hk hjq, hL, ⟨j % v, Nat.mod_lt _ hv⟩, rfl⟩), ?_⟩
    simp [Write.at?, Var.split, Var.castTo?, tileBStore]
    exact_mod_cast hslot

/-- **One term of the fold, for every entry of a work item**: with the tiles of `A` and `B` in the shared arrays,
adding the term `As[k, row] * Bs[k, col]` to every sum by one fused multiply-add takes the sums from `n = t bk + k` terms to `n + 1`. -/
theorem Internal.regB_add_term (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K GY gyn gxn g t : Nat)
    (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real])
    (hA : sh.1.size = kv * v * (wy * (gm * v))) (hB : sh.2.1.size = kv * v * (wx * (gn * v)))
    (hAs : ∀ (k r : Nat), k < kv * v → r < wy * (gm * v) →
      sh.1.get (k * (wy * (gm * v)) + r) = padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + r) (t * (kv * v) + k))
    (hBs : ∀ (k j : Nat), k < kv * v → j < wx * (gn * v) →
      sh.2.1.get (k * (wx * (gn * v)) + j) = padRead (batB GY J K gyn gxn g B) K J (t * (kv * v) + k) (gx gxn g * (wx * (gn * v)) + j))
    (lid : Nat) (hlid : lid < wy * wx) (k : Nat) (hk : k < kv * v) (hkK : t * (kv * v) + k < K)
    (acc : SmallTensor R h(gm * v, gn * v))
    (hacc : RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (t * (kv * v) + k) acc)
    (m : Fin (gm * v)) (c : Fin (gn * v))
    (h1 : rrow wy wx gm v GY gyn gxn g lid m.val < I) (h2 : rcol wx gn v gxn g lid c.val < J) :
    ROps.fma (sh.1.read (((k * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val : Nat)) : Int))
        (sh.2.1.read (((k * (wx * (gn * v)) + regCol wx v (wtx wx lid) c.val : Nat)) : Int)) acc[(m, c)]
      = entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K (rrow wy wx gm v GY gyn gxn g lid m.val) (rcol wx gn v gxn g lid c.val) (t * (kv * v) + (k + 1)) := by
  have hL : 0 < wy * wx := Nat.lt_of_le_of_lt (Nat.zero_le _) hlid
  have hrr : regRow wy v (wty wy wx lid) m.val < wy * (gm * v) :=
    Internal.regRow_lt wy v gm _ _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_right hL)) m.isLt hv
  have hrc : regCol wx v (wtx wx lid) c.val < wx * (gn * v) :=
    Internal.regCol_lt wx v gn _ _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left hL)) c.isLt hv
  rw [BufView.Lemmas.read_natCast _ _ (by rw [hA]; exact Internal.slot_lt hk hrr),
    BufView.Lemmas.read_natCast _ _ (by rw [hB]; exact Internal.slot_lt hk hrc), hAs k _ hk hrr, hBs k _ hk hrc,
    hacc m c h1 h2]
  unfold padRead
  rw [ite_eq_left ⟨h1, hkK⟩, ite_eq_left ⟨hkK, h2⟩]
  rfl

/-- **The step that adds the terms of a tile of `k`**, for one work item: with the tiles in the shared arrays,
the sums go from `min (t bk) K` terms to `min ((t + 1) bk) K`; the other locals do not change. -/
theorem Internal.regB_step2_eval (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (I J K GY : Nat) (alpha : R) (gyn gxn g t : Nat)
    (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real])
    (hA : sh.1.size = kv * v * (wy * (gm * v))) (hB : sh.2.1.size = kv * v * (wx * (gn * v)))
    (hAs : ∀ (k r : Nat), k < kv * v → r < wy * (gm * v) →
      sh.1.get (k * (wy * (gm * v)) + r) = padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + r) (t * (kv * v) + k))
    (hBs : ∀ (k j : Nat), k < kv * v → j < wx * (gn * v) →
      sh.2.1.get (k * (wx * (gn * v)) + j) = padRead (batB GY J K gyn gxn g B) K J (t * (kv * v) + k) (gx gxn g * (wx * (gn * v)) + j))
    (lid : Nat) (hlid : lid < wy * wx) (htK : t * (kv * v) < K) (acc : SmallTensor R h(gm * v, gn * v))
    (hacc : RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (min (t * (kv * v)) K) acc) :
    ∃ acc', (gemmRegB.step2 wy wx gm gn kv v al ex).eval (regCtx I J K GY alpha gyn gxn g A B t sh lid)
          (regLocals wy wx gm gn v GY gyn gxn g lid acc) = regLocals wy wx gm gn v GY gyn gxn g lid acc' ∧
      RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (min ((t + 1) * (kv * v)) K) acc' := by
  rw [Nat.min_eq_left (Nat.le_of_lt htK)] at hacc
  unfold gemmRegB.step2
  simp only [Stmt.eval]
  simp only [regCtx, Expr.eval, stepCtx, Env.get, Env.append, IBin.eval, Cmp.evalInt]
  by_cases hfull : ((kv * v : Nat) : Int) ≤ (K : Int) - (t : Int) * ((kv * v : Nat) : Int)
  · simp only [hfull, decide_true, Bool.cond_true]
    have hfullN : (t + 1) * (kv * v) ≤ K := by
      have : ((t + 1) * (kv * v) : Int) ≤ K := by push_cast at hfull ⊢; linarith
      exact_mod_cast this
    rw [Stmt.Lemmas.eval_seqOf_ofFn, Nat.min_eq_left hfullN, Nat.succ_mul]
    refine Lemmas.Fin.foldl_inv
      (fun (j : Nat) (ρ : Env R (RegPriv gm gn v)) => ∃ a, ρ = regLocals wy wx gm gn v GY gyn gxn g lid a ∧
        RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (t * (kv * v) + j) a)
      (kv * v) _ _ ⟨acc, rfl, hacc⟩ ?_
    intro kk ρ hP
    obtain ⟨a, rfl, hfa⟩ := hP
    simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, regLocals, Stmt.eval, Env.set, Env.get, Expr.eval, Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1,
      Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval]
    refine ⟨_, rfl, fun m c h1 h2 => ?_⟩
    simp only [SmallTensor.Lemmas.getElem_fin₂, SmallTensor.Lemmas.getElem_fin, SmallTensor.Lemmas.getElem_ofFn1,
      Fin.is_lt, SmallTensor.Lemmas.getElem_ofFn2]
    rw [Internal.vcomp_tile _ v hv, Internal.vcomp_tile _ v hv]
    have eiA : ((v : Int) * (↑↑kk * (↑wy * ↑gm) + ↑(wty wy wx lid) + ↑↑m / ↑v * ↑wy) + ((m.val % v : Nat) : Int))
        = ((kk.val * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val : Nat) : Int) := by
      unfold regRow; push_cast; ring
    have eiB : ((v : Int) * (↑↑kk * (↑wx * ↑gn) + ↑(wtx wx lid) + ↑↑c / ↑v * ↑wx) + ((c.val % v : Nat) : Int))
        = ((kk.val * (wx * (gn * v)) + regCol wx v (wtx wx lid) c.val : Nat) : Int) := by
      unfold regCol; push_cast; ring
    rw [eiA, eiB]
    simp only [Bufs.get, Bufs.append]
    have := Internal.regB_add_term wy wx gm gn kv v hv I J K GY gyn gxn g t A B sh hA hB hAs hBs lid hlid kk.val kk.isLt
      (by have := kk.isLt; nlinarith) a hfa m c h1 h2
    simpa only [SmallTensor.Lemmas.getElem_fin₂] using this
  · simp only [hfull, decide_false, Bool.cond_false]
    have hn : ((K : Int) - (t : Int) * ((kv * v : Nat) : Int) - 0).toNat = K - t * (kv * v) := by
      rw [Int.sub_zero, ← Int.natCast_mul, ← Int.natCast_sub (Nat.le_of_lt htK), Int.toNat_natCast]
    have hlast : K < (t + 1) * (kv * v) := by
      have : (K : Int) < ((t + 1) * (kv * v) : Int) := by push_cast at hfull ⊢; linarith
      exact_mod_cast this
    have hK : t * (kv * v) + (K - t * (kv * v)) = K := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt hlast), hn]
    suffices h : ∃ acc', forLoop 0 (K - t * (kv * v)) _ (regLocals wy wx gm gn v GY gyn gxn g lid acc)
          = regLocals wy wx gm gn v GY gyn gxn g lid acc' ∧
        RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (t * (kv * v) + (K - t * (kv * v))) acc' by
      rw [hK] at h; exact h
    refine Lemmas.forLoop_inv_count
      (fun (j : Nat) (ρ : Env R (RegPriv gm gn v)) => ∃ a, ρ = regLocals wy wx gm gn v GY gyn gxn g lid a ∧
        RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (t * (kv * v) + j) a)
      0 _ _ _ ⟨acc, rfl, hacc⟩ ?_
    intro j ρ hj hP
    obtain ⟨a, rfl, hfa⟩ := hP
    simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, regLocals, Env.set, Env.get, Expr.eval, Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1,
      Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval, Expr.loadN]
    refine ⟨_, rfl, fun m c h1 h2 => ?_⟩
    simp only [SmallTensor.Lemmas.getElem_fin₂, SmallTensor.Lemmas.getElem_fin, SmallTensor.Lemmas.getElem_ofFn1,
      Fin.is_lt, SmallTensor.Lemmas.getElem_ofFn2]
    have eiA : ((0 + (j : Int)) * ((wy * (gm * v) : Nat) : Int) + ↑(wty wy wx lid) * ↑v
          + (↑↑m / ↑v * (↑v * ↑wy) + ↑↑m % ↑v))
        = ((j * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val : Nat) : Int) := by
      unfold regRow; push_cast; ring
    have eiB : ((0 + (j : Int)) * ((wx * (gn * v) : Nat) : Int) + ↑(wtx wx lid) * ↑v
          + (↑↑c / ↑v * (↑v * ↑wx) + ↑↑c % ↑v))
        = ((j * (wx * (gn * v)) + regCol wx v (wtx wx lid) c.val : Nat) : Int) := by
      unfold regCol; push_cast; ring
    rw [eiA, eiB]
    simp only [Bufs.get, Bufs.append]
    have hjlt : j < kv * v := by rw [Nat.succ_mul] at hlast; omega
    have := Internal.regB_add_term wy wx gm gn kv v hv I J K GY gyn gxn g t A B sh hA hB hAs hBs lid hlid j hjlt
      (by omega) a hfa m c h1 h2
    simpa only [SmallTensor.Lemmas.getElem_fin₂] using this

/-- **The stores of the last step**, for one work item: every entry inside the product of its batch element, at
its position in the output, `alpha` times its sum. -/
theorem Internal.regB_step3_writes (wy wx gm gn kv v : Nat) (al ex : Bool) (I J K GY : Nat) (alpha : R)
    (gyn gxn g : Nat) (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real]) (lid : Nat) (acc : SmallTensor R h(gm * v, gn * v)) :
    Write.toOuts (S := regSig)
        ((gemmRegB.step3 wy wx gm gn kv v al ex).writes
          (stepCtx [gyn, gxn] ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g () sh lid)
          (regLocals wy wx gm gn v GY gyn gxn g lid acc))
      = (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
          (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
            if rrow wy wx gm v GY gyn gxn g lid m.val < I ∧ rcol wx gn v gxn g lid n.val < J then
              [({ τ := .real, target := .here,
                  idx := ((gyb GY gyn gxn g * (I * J) + rrow wy wx gm v GY gyn gxn g lid m.val * J
                    + rcol wx gn v gxn g lid n.val : Nat) : Int),
                  val := alpha * acc[(m, n)] } : Write R [.real])]
            else [] := by
  unfold gemmRegB.step3
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [Write.toOuts, List.filterMap_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [List.filterMap_flatMap]
  refine List.flatMap_congr fun n _ => ?_
  simp [regLocals, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, RBin.eval, stepCtx, Env.append]
  have er : ((gyr GY gyn gxn g : Int) * (↑wy * (↑gm * ↑v)) + ↑(wty wy wx lid) * ↑v
        + (↑↑m / ↑v * (↑v * ↑wy) + ↑↑m % ↑v))
      = ((rrow wy wx gm v GY gyn gxn g lid m.val : Nat) : Int) := by
    unfold rrow regRow; push_cast; ring
  have ec : ((gx gxn g : Int) * (↑wx * (↑gn * ↑v)) + ↑(wtx wx lid) * ↑v
        + (↑↑n / ↑v * (↑v * ↑wx) + ↑↑n % ↑v))
      = ((rcol wx gn v gxn g lid n.val : Nat) : Int) := by
    unfold rcol regCol; push_cast; ring
  rw [er, ec]
  simp only [Nat.cast_lt]
  split <;> simp [Var.split, Expr.Lemmas.eval_matGet, Expr.eval, Env.get]

/-- The first step of `gemmRegB` stores nothing to the output. -/
theorem Internal.regB_step0_noOut (wy wx gm gn kv v : Nat) (al ex : Bool) :
    (Prog.step (S := regSig) (shared := [Ty.real, Ty.real]) (gemmRegB.step0 wy wx gm gn kv v al ex)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmRegB.step0; rfl
/-- The step that loads the tiles stores nothing to the output. -/
theorem Internal.regB_step1_noOut (wy wx gm gn kv v : Nat) (al ex : Bool) :
    (Prog.step (S := regSig) (shared := [Ty.real, Ty.real]) (gemmRegB.step1 wy wx gm gn kv v al ex)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmRegB.step1; stmt_stores
/-- The step that adds the terms of a tile stores nothing to the output. -/
theorem Internal.regB_step2_noOut (wy wx gm gn kv v : Nat) (al ex : Bool) :
    (Prog.step (S := regSig) (shared := [Ty.real, Ty.real]) (gemmRegB.step2 wy wx gm gn kv v al ex)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmRegB.step2
  stmt_stores
/-- The step that loads the tiles assigns no private variable. -/
theorem Internal.regB_step1_noAssign (wy wx gm gn kv v : Nat) (al ex : Bool) :
    (gemmRegB.step1 wy wx gm gn kv v al ex).noAssign = true := by unfold gemmRegB.step1; stmt_noassign

/-! ### The number of tiles of `k` -/

/-- The tiles of `k` counted with `regPad`: a tile starts below `K`. -/
theorem Internal.regB_tile_lt {K b t : Nat} (ex : Bool) (hb : 0 < b)
    (ht : (t : Int) < ((K : Int) + ((regPad ex b : Nat) : Int)).tdiv (b : Int)) : t * b < K := by
  have hp : regPad ex b ≤ b - 1 := by unfold regPad; split <;> omega
  have h2 : t < (K + regPad ex b) / b := by
    rw [show ((K : Int) + ((regPad ex b : Nat) : Int)) = ((K + regPad ex b : Nat) : Int) by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)] at ht
    exact_mod_cast ht
  have h3 : (t + 1) * b ≤ K + regPad ex b := (Nat.le_div_iff_mul_le hb).mp h2
  rw [Nat.succ_mul] at h3
  omega

/-- With the exact loads every tile of `k` ends at `K` at the latest. -/
theorem Internal.regB_tile_full {K b t : Nat} (hb : 0 < b)
    (ht : (t : Int) < ((K : Int) + ((regPad true b : Nat) : Int)).tdiv (b : Int)) : (t + 1) * b ≤ K := by
  have h2 : t < K / b := by
    rw [show regPad true b = 0 from rfl, Nat.cast_zero, Int.add_zero,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)] at ht
    exact_mod_cast ht
  exact (Nat.le_div_iff_mul_le hb).mp h2

/-- After all the tiles of `k` the folds have their `K` terms (with the exact loads `K` is a multiple of `b`). -/
theorem Internal.regB_tiles_cover {K b : Nat} (ex : Bool) (hb : 0 < b) (hK : ex = true → K % b = 0) :
    min ((((K : Int) + ((regPad ex b : Nat) : Int)).tdiv (b : Int) - 0).toNat * b) K = K := by
  have hN : (((K : Int) + ((regPad ex b : Nat) : Int)).tdiv (b : Int) - 0).toNat = (K + regPad ex b) / b := by
    rw [Int.sub_zero, show ((K : Int) + ((regPad ex b : Nat) : Int)) = ((K + regPad ex b : Nat) : Int) by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv, Int.toNat_natCast]
  rw [hN]
  cases ex
  · have h1 := Nat.div_add_mod (K + regPad false b) b
    have h2 := Nat.mod_lt (K + regPad false b) hb
    rw [Nat.mul_comm] at h1
    simp only [regPad, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    omega
  · simp only [regPad, ↓reduceIte, Nat.add_zero]
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hK rfl)), Nat.min_self]

/-- **What a group of `gemmRegB` stores**: every entry of every work item whose output `(row, col)` is inside the
product of its batch element `gyb` is stored, at `gyb (I J) + row * J + col`, as `alpha` times the fold of the `K`
terms `A[row, k] * B[k, col]` of the matrices of that batch element in the order of `k` (`Gemm.entry` of `batA`,
`batB`); nothing else is stored. In every model, for every shape of the work-group, of the entries of a work item,
every vector width and every grid of groups; with `al = true` when `K` and `J` are multiples of `v`. -/
theorem Internal.evalGroup_regB (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat)
    (alpha : R) (gyn gxn : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn) (A B : BufView R .real) (g : Nat) :
    (gemmRegB wy wx gm gn kv v al ex).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))
        (A, (B, ())) [gyn, gxn] g
      = (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
            (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
              let row := rrow wy wx gm v GY gyn gxn g lid.val m.val
              let col := rcol wx gn v gxn g lid.val n.val
              if row < I ∧ col < J then
                [({ τ := .real, target := .here, idx := ((gyb GY gyn gxn g * (I * J) + row * J + col : Nat) : Int),
                    val := alpha * entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K row col K } :
                  Write R [.real])]
              else [] := by
  have hb : 0 < kv * v := Nat.mul_pos hkv hv
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  rw [gemmRegB.body_eq]
  dsimp only [gemmRegB]
  simp only [out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  generalize hst0 : Prog.eval (R := R) _ _ _ _ _ (Prog.step _) _ _ = st0
  have h0 : RegInv wy wx gm gn kv v I J K GY A B gyn gxn g 0 st0 := by
    subst hst0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (Internal.regB_step0_noOut ..)]
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · intro lid h
      refine ⟨SmallTensor.ofFn2 fun _ _ => litNatVal 0, ?_, fun m n _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ _ lid h]
        unfold gemmRegB.step0
        have eg : ((g : Int) / (gxn : Int)).tmod (GY : Int) = ((gyr GY gyn gxn g : Nat) : Int) := by
          rw [gyr, Gemm.Internal.gy_eq]; norm_cast
        have eb : ((g : Int) / (gxn : Int)).tdiv (GY : Int) = ((gyb GY gyn gxn g : Nat) : Int) := by
          rw [gyb, Gemm.Internal.gy_eq]; norm_cast
        simp [Env.get, eg, eb, regLocals, Stmt.eval, Expr.Lemmas.eval_ofFn2, Expr.eval, Env.set, IBin.eval, stepCtx, Env.append,
          wty, wtx, gx, axisIndex, axisStride, axisEnv, axisEnvFrom, axesSize]
      · simp [entry, litNatVal]
  clear hst0
  generalize hstL : Prog.eval (R := R) _ _ _ _ _ (Prog.forRange _ _ _) _ _ = stL
  have hL : RegInv wy wx gm gn kv v I J K GY A B gyn gxn g
      ((((K : Int) + ((regPad ex (kv * v) : Nat) : Int)).tdiv ((kv * v : Nat) : Int) - 0).toNat) stL := by
    subst hstL
    refine eval_forRange_inv (S := regSig) _ _ _ _ _ _ _ _ _ _ (RegInv wy wx gm gn kv v I J K GY A B gyn gxn g) h0 ?_
    intro t st' ht hinv
    have ht' : (t : Int) < ((K : Int) + ((regPad ex (kv * v) : Nat) : Int)).tdiv ((kv * v : Nat) : Int) := by
      simpa [Expr.eval, uniformCtx, Env.get, Env.append, IBin.eval] using ht
    have htK : t * (kv * v) < K := Internal.regB_tile_lt ex hb ht'
    have hin : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn ∧ (t + 1) * (kv * v) ≤ K := by
      intro he; subst he; exact ⟨hex rfl, Internal.regB_tile_full hb ht'⟩
    simp only [eval_seq, eval_skip, Expr.eval, Int.zero_add]
    obtain ⟨hout, hA, hB, hpv⟩ := hinv
    have hpv' : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st'.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc :=
      fun lid h => (hpv lid h).imp fun _ h => h.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ _ (Internal.regB_step2_noOut ..), out_eval_of_noOut _ _ _ _ _ _ (Internal.regB_step1_noOut ..)]
      exact hout
    · rw [size_sh_eval, size_sh_eval]; exact hA
    · rw [size_sh_eval, size_sh_eval]; exact hB
    · intro lid h
      obtain ⟨acc, he, hacc⟩ := hpv lid h
      have hLpos : 0 < wy * wx := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      rw [pv_eval_step _ _ _ _ _ _ _ _ lid h, pv_eval_step _ _ _ _ _ _ _ _ lid h,
        Stmt.Lemmas.eval_of_noAssign _ _ (Internal.regB_step1_noAssign ..), he]
      exact Internal.regB_step2_eval wy wx gm gn kv v al ex hv I J K GY alpha gyn gxn g t A B _
        (by show (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) _).size = _; rw [size_sh_eval]; exact hA)
        (by show (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) _).size = _; rw [size_sh_eval]; exact hB)
        (fun k r hk hr => Internal.regB_tileA wy wx gm gn kv v al ex hv hkv I J K GY alpha gyn gxn g t hal hin A B st' hpv' hA k r hk hr hLpos)
        (fun k j hk hj => Internal.regB_tileB wy wx gm gn kv v al ex hv I J K GY alpha gyn gxn g t hal hin A B st' hpv' hB k j hk hj hLpos)
        lid h htK acc hacc
  obtain ⟨hLo, _, _, hLpv⟩ := hL
  rw [hLo, List.nil_append]
  refine List.flatMap_congr fun lid _ => ?_
  obtain ⟨acc, he, hacc⟩ := hLpv lid.val lid.isLt
  rw [show stL.pv[lid] = _ from he]
  refine (Internal.regB_step3_writes wy wx gm gn kv v al ex I J K GY alpha gyn gxn g A B stL.sh lid.val acc).trans ?_
  refine List.flatMap_congr fun m _ => List.flatMap_congr fun n _ => ?_
  rw [Internal.regB_tiles_cover ex hb (fun he => (hex he).1)] at hacc
  split
  · rename_i hc
    rw [hacc m n hc.1 hc.2]
  · rfl

/-! ### Independence -/

/-- **The step that loads the tiles is safe**: its stores go to different slots of the shared tiles, whatever
the state. -/
theorem Internal.regB_step1_safe (wy wx gm gn kv v : Nat) (al ex : Bool) (gdims : List Nat) (params : Env R regSig.params)
    (bufs : Bufs R regSig.bufs) (g : Nat) :
    Stmt.StepSafe (S := regSig) (shared := [Ty.real, Ty.real]) (wy * wx) gdims params bufs g
      (gemmRegB.step1 wy wx gm gn kv v al ex) := by
  intro δ sh pv
  rcases Nat.eq_zero_or_pos (wy * wx) with h0 | hL
  · have hnil : List.finRange (wy * wx) = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [hnil]
    exact List.nodup_nil
  unfold gemmRegB.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  unfold Write.sharedKeysAll
  rw [← List.filterMap_flatMap]
  refine (List.Perm.nodup_iff (List.Perm.filterMap _
    ((Stmt.Lemmas.perm_flatMap_writes_seq _ (fun (l : Fin (wy * wx)) => stepCtx gdims params bufs g δ sh l.val)
        (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign)).trans
      (List.Perm.append
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL
          (fun (l : Fin (wy * wx)) => stepCtx gdims params bufs g δ sh l.val)
          (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign))
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL
          (fun (l : Fin (wy * wx)) => stepCtx gdims params bufs g δ sh l.val)
          (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign)))))).mpr ?_
  rw [List.filterMap_append, List.filterMap_flatMap, List.filterMap_flatMap]
  simp only [Stmt.writes]
  simp only [Stmt.Lemmas.writes_seqOf_ofFn_store, List.filterMap_map]
  simp [Function.comp_def, Var.split, Var.idx, Expr.eval, Env.get, IBin.eval]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine Lemmas.nodup_flatMap_map _ _ _ List.nodup_range (List.nodup_finRange _) ?_
    intro a ha a' ha' c _ c' _ e
    have ha := List.mem_range.mp ha
    have ha' := List.mem_range.mp ha'
    have e' : (a % kv * v + c.val) * (wy * (gm * v)) + a / kv = (a' % kv * v + c'.val) * (wy * (gm * v)) + a' / kv := by
      have := (Prod.mk.inj e).2
      rw [← Int.ofNat_tmod, ← Int.ofNat_tmod] at this
      exact_mod_cast this
    obtain ⟨h1, h2⟩ := Internal.pos_inj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha')) e'
    obtain ⟨h3, h4⟩ := Internal.pos_inj c.isLt c'.isLt h1
    exact ⟨by rw [← Nat.div_add_mod a kv, ← Nat.div_add_mod a' kv, h2, h3], Fin.ext h4⟩
  · refine Lemmas.nodup_flatMap_map _ _ _ List.nodup_range (List.nodup_finRange _) ?_
    intro a _ a' _ c _ c' _ e
    have e' : a * v + c.val = a' * v + c'.val := by exact_mod_cast (Prod.mk.inj e).2
    obtain ⟨h1, h2⟩ := Internal.pos_inj c.isLt c'.isLt e'
    exact ⟨h1, Fin.ext h2⟩
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a', _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
    simp

/-- **The destination of an output of `gemmRegB` determines the group, the work item and the entry**: the batch
element and the row of the group inside it give the row of the group in the launch (`gy = GY gyb + gyr`). -/
theorem Internal.regB_dest_inj (wy wx gm gn v I J GY gyn gxn : Nat) (hv : 0 < v) {g g' lid lid' : Nat}
    {m m' : Fin (gm * v)} {n n' : Fin (gn * v)}
    (hl : lid < wy * wx) (hl' : lid' < wy * wx)
    (hrI : rrow wy wx gm v GY gyn gxn g lid m.val < I) (hrI' : rrow wy wx gm v GY gyn gxn g' lid' m'.val < I)
    (hc : rcol wx gn v gxn g lid n.val < J) (hc' : rcol wx gn v gxn g' lid' n'.val < J)
    (he0 : gyb GY gyn gxn g * (I * J) + rrow wy wx gm v GY gyn gxn g lid m.val * J + rcol wx gn v gxn g lid n.val
      = gyb GY gyn gxn g' * (I * J) + rrow wy wx gm v GY gyn gxn g' lid' m'.val * J
        + rcol wx gn v gxn g' lid' n'.val) :
    g = g' ∧ lid = lid' ∧ m = m' ∧ n = n' := by
  rw [Nat.add_assoc, Nat.add_assoc] at he0
  obtain ⟨hbat, he⟩ := Gemm.Internal.pos_inj (Gemm.Internal.slot_lt hrI hc) (Gemm.Internal.slot_lt hrI' hc') he0
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  have hwx : 0 < wx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  obtain ⟨hr, hcol⟩ := Gemm.Internal.pos_inj hc hc' he
  -- rows: the group's row, the work item's row and the entry
  obtain ⟨hgyr, hrr⟩ := Gemm.Internal.pos_inj
    (Gemm.Internal.regRow_lt wy v gm _ _ (Nat.mod_lt _ hwy) m.isLt hv)
    (Gemm.Internal.regRow_lt wy v gm _ _ (Nat.mod_lt _ hwy) m'.isLt hv) hr
  have hgy : gy gyn gxn g = gy gyn gxn g' := by
    rw [← Nat.div_add_mod (gy gyn gxn g) GY, ← Nat.div_add_mod (gy gyn gxn g') GY]
    exact congrArg₂ (fun a b => GY * a + b) hbat hgyr
  obtain ⟨hty, hm⟩ := Gemm.Internal.regRow_inj (Nat.mod_lt _ hwy) (Nat.mod_lt _ hwy) hv hrr
  -- columns
  obtain ⟨hgx, hrc⟩ := Gemm.Internal.pos_inj
    (Gemm.Internal.regCol_lt wx v gn _ _ (Nat.mod_lt _ hwx) n.isLt hv)
    (Gemm.Internal.regCol_lt wx v gn _ _ (Nat.mod_lt _ hwx) n'.isLt hv) hcol
  obtain ⟨htx, hn⟩ := Gemm.Internal.regRow_inj (Nat.mod_lt _ hwx) (Nat.mod_lt _ hwx) hv hrc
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

/-- The first step of `gemmRegB` stores to no shared array. -/
theorem Internal.regB_step0_noShared (wy wx gm gn kv v : Nat) (al ex : Bool) :
    Stmt.sharedStores (S := regSig) (shared := [Ty.real, Ty.real]) (gemmRegB.step0 wy wx gm gn kv v al ex) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold gemmRegB.step0; rfl
/-- The step that adds the terms of a tile stores to no shared array. -/
theorem Internal.regB_step2_noShared (wy wx gm gn kv v : Nat) (al ex : Bool) :
    Stmt.sharedStores (S := regSig) (shared := [Ty.real, Ty.real]) (gemmRegB.step2 wy wx gm gn kv v al ex) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold gemmRegB.step2
  stmt_stores
/-- The last step of `gemmRegB` stores to no shared array. -/
theorem Internal.regB_step3_noShared (wy wx gm gn kv v : Nat) (al ex : Bool) :
    Stmt.sharedStores (S := regSig) (shared := [Ty.real, Ty.real]) (gemmRegB.step3 wy wx gm gn kv v al ex) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold gemmRegB.step3
  stmt_stores

/-- Every step of `gemmRegB` is safe: the step that loads the tiles stores to different slots, the others store
to no shared array. -/
theorem Internal.regB_stepsSafe (wy wx gm gn kv v : Nat) (al ex : Bool) (I J K GY : Nat) (alpha : R) (gyn gxn : Nat)
    (A B : BufView R .real) (g : Nat) :
    (gemmRegB wy wx gm gn kv v al ex).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (wy * wx) [gyn, gxn]
        ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g s) := by
  rw [gemmRegB.body_eq]
  simp only [Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _ (Internal.regB_step0_noShared ..),
    ⟨Internal.regB_step1_safe wy wx gm gn kv v al ex _ _ _ g,
      stepSafe_of_noShared _ _ _ _ _ _ (Internal.regB_step2_noShared ..), trivial⟩,
    stepSafe_of_noShared _ _ _ _ _ _ (Internal.regB_step3_noShared ..), trivial⟩

/-- **The launch of `gemmRegB` is independent**, for every shape of the work-group and of the entries of a work
item, every vector width, extents, number of rows of groups per batch element, `alpha`, inputs, grid of groups and
output size (with `al = true` when `K` and `J` are multiples of `v`): the proposition that `Kernel.run` demands. -/
theorem Internal.regB_independent (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv)
    (I J K GY : Nat) (alpha : R) (gyn gxn : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn)
    (A B : BufView R .real) (m : Nat) :
    (gemmRegB wy wx gm gn kv v al ex).Independent (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [gyn, gxn] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _
    (Internal.regB_stepsSafe wy wx gm gn kv v al ex I J K GY alpha gyn gxn A B g) () _) ?_
  · unfold Kernel.outStores Kernel.stores
    rw [List.flatMap_assoc]
    have hgrp : (fun g => ((gemmRegB wy wx gm gn kv v al ex).evalGroup (R := R)
          ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))
          (A, (B, ())) [gyn, gxn] g).flatMap (Write.scalarsAt 0))
        = fun g => (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
            (List.finRange (gm * v)).flatMap fun (i : Fin (gm * v)) =>
              (List.finRange (gn * v)).flatMap fun (j : Fin (gn * v)) =>
                if rrow wy wx gm v GY gyn gxn g lid.val i.val < I ∧ rcol wx gn v gxn g lid.val j.val < J then
                  [(((gyb GY gyn gxn g * (I * J) + rrow wy wx gm v GY gyn gxn g lid.val i.val * J
                      + rcol wx gn v gxn g lid.val j.val : Nat) : Int),
                    alpha * entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K
                      (rrow wy wx gm v GY gyn gxn g lid.val i.val) (rcol wx gn v gxn g lid.val j.val) K)]
                else [] := by
      funext g
      rw [Internal.evalGroup_regB wy wx gm gn kv v al ex hv hkv I J K GY alpha gyn gxn hal hex]
      show List.flatMap (Write.scalarsAt (R := R) (outs := [Ty.real]) 0) (List.flatMap _ _) = _
      simp only [List.flatMap_assoc]
      refine List.flatMap_congr fun lid _ => List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => ?_
      split <;> simp [Write.scalarsAt, Var.idx]
    rw [hgrp, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product]
    refine Stores.Lemmas.independent_flatMap_ite _
      (((List.nodup_range.product (List.nodup_finRange _)).product (List.nodup_finRange _)).product
        (List.nodup_finRange _)) _ _ _ ?_
    intro p _ q _ hcp hcq hd
    obtain ⟨h1, h2, h3, h4⟩ := Internal.regB_dest_inj wy wx gm gn v I J GY gyn gxn hv p.1.1.2.isLt q.1.1.2.isLt
      hcp.1 hcq.1 hcp.2 hcq.2 (Int.ofNat.inj hd)
    exact Prod.ext (Prod.ext (Prod.ext h1 (Fin.ext h2)) h3) h4

/-! ### Every entry of the product is stored -/

/-- **Every position of the product of every batch element is the output of an entry of a work item of a
group**, in a launch of `NB` batch elements of `GY` rows of groups each. -/
theorem Internal.regB_dest_surj (wy wx gm gn v GY NB gxn b i j : Nat) (hv : 0 < v) (hb : b < NB)
    (hi : i < GY * (wy * (gm * v))) (hj : j < gxn * (wx * (gn * v))) :
    ∃ (g lid : Nat) (m : Fin (gm * v)) (n : Fin (gn * v)), g < NB * GY * gxn ∧ lid < wy * wx ∧
      gyb GY (NB * GY) gxn g = b ∧
      rrow wy wx gm v GY (NB * GY) gxn g lid m.val = i ∧ rcol wx gn v gxn g lid n.val = j := by
  have hbm : 0 < wy * (gm * v) := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have hbn : 0 < wx * (gn * v) := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
  have hgy : i / (wy * (gm * v)) < GY := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hGY : 0 < GY := Nat.lt_of_le_of_lt (Nat.zero_le _) hgy
  have hgx : j / (wx * (gn * v)) < gxn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  have hG : b * GY + i / (wy * (gm * v)) < NB * GY := Gemm.Internal.slot_lt hb hgy
  obtain ⟨ty, m, hty, hm, hrr⟩ := Gemm.Internal.regRow_surj wy v gm (i % (wy * (gm * v))) hv (Nat.mod_lt _ hbm)
  obtain ⟨tx, n, htx, hn, hrc⟩ := Gemm.Internal.regRow_surj wx v gn (j % (wx * (gn * v))) hv (Nat.mod_lt _ hbn)
  have e1 : gy (NB * GY) gxn ((b * GY + i / (wy * (gm * v))) * gxn + j / (wx * (gn * v)))
      = b * GY + i / (wy * (gm * v)) := by
    rw [Gemm.Internal.gy_eq, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hgx),
      Nat.div_eq_of_lt hgx, Nat.zero_add]
  refine ⟨(b * GY + i / (wy * (gm * v))) * gxn + j / (wx * (gn * v)), ty * wx + tx, ⟨m, hm⟩, ⟨n, hn⟩,
    Gemm.Internal.slot_lt hG hgx, Gemm.Internal.slot_lt hty htx, ?_, ?_, ?_⟩
  · unfold gyb
    rw [e1, Nat.add_comm, Nat.add_mul_div_right _ _ hGY, Nat.div_eq_of_lt hgy, Nat.zero_add]
  · have e2 : wty wy wx (ty * wx + tx) = ty := by
      unfold wty
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) htx), Nat.div_eq_of_lt htx,
        Nat.zero_add, Nat.mod_eq_of_lt hty]
    unfold rrow gyr
    rw [e1, e2, hrr, Nat.add_comm (b * GY), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgy]
    exact Nat.div_add_mod' i _
  · have e1 : gx gxn ((b * GY + i / (wy * (gm * v))) * gxn + j / (wx * (gn * v))) = j / (wx * (gn * v)) := by
      unfold gx
      rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgx]
    have e2 : wtx wx (ty * wx + tx) = tx := by
      unfold wtx
      rw [Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt htx]
    unfold rcol
    rw [e1, e2]
    show j / (wx * (gn * v)) * (wx * (gn * v)) + regCol wx v tx n = j
    rw [show regCol wx v tx n = j % (wx * (gn * v)) from hrc]
    exact Nat.div_add_mod' j _

/-- **The launch stores every entry of the product of every batch element**: in a launch of `NB` batch elements
of `GY` rows of groups each, for the batch element `b` and a position `(i, j)` of its product inside the grid of
groups, the store of `alpha` times `Gemm.entry` of the matrices of that batch element (the fold of its `K` terms)
at `b (I J) + i J + j` is one of the stores of the launch to the output. -/
theorem Internal.regB_store_mem (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R)
    (A B : BufView R .real) (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * (gm * v))) (hgj : j < gxn * (wx * (gn * v))) :
    ((((b * (I * J) + i * J + j : Nat)) : Int),
        alpha * entry (drop A (b * (I * K))) (drop B (b * (K * J))) J K i j K)
      ∈ (gemmRegB wy wx gm gn kv v al ex).outStores (R := R)
          ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 := by
  obtain ⟨g, lid, m, n, hg, hl, hgb, hr, hc⟩ :=
    Internal.regB_dest_surj wy wx gm gn v GY NB gxn b i j hv hb hgi hgj
  unfold Kernel.outStores Kernel.stores
  refine List.mem_flatMap.mpr
    ⟨{ τ := .real, target := .here, idx := ((b * (I * J) + i * J + j : Nat) : Int),
       val := alpha * entry (drop A (b * (I * K))) (drop B (b * (K * J))) J K i j K }, ?_, ?_⟩
  rotate_left
  · simp [Write.scalarsAt, Var.idx]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩
  rw [Internal.evalGroup_regB wy wx gm gn kv v al ex hv hkv I J K GY alpha (NB * GY) gxn hal hex]
  refine List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _, List.mem_flatMap.mpr ⟨m, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨n, List.mem_finRange _, ?_⟩⟩⟩
  simp only [batA, batB, hgb, hr, hc, hi, hj, and_self, ↓reduceIte]
  exact List.mem_singleton.mpr rfl

/-- **The launch stores to every position of its output** of `NB` batch elements of `I x J`, when the groups cover
the product (`I ≤ GY bm`, `J ≤ gxn bn`): the hypothesis of `Kernel.Lemmas.run_eq_runNew_of_covers` and of
`Kernel.runNewCovered`. -/
theorem Internal.regB_covers (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R) (A B : BufView R .real)
    (hgI : I ≤ GY * (wy * (gm * v))) (hgJ : J ≤ gxn * (wx * (gn * v))) (d : Fin (NB * (I * J))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmRegB wy wx gm gn kv v al ex).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 := by
  obtain ⟨d, hd⟩ := d
  show ∃ x : R, ((d : Int), x) ∈ _
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hd; omega
  have hI : 0 < I := Nat.pos_of_mul_pos_right hIJ
  have hJ : 0 < J := Nat.pos_of_mul_pos_left hIJ
  have hb : d / (I * J) < NB := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hd (Nat.mul_comm _ _))
  have hi : d / J % I < I := Nat.mod_lt _ hI
  have hj : d % J < J := Nat.mod_lt _ hJ
  have hpos : d / (I * J) * (I * J) + d / J % I * J + d % J = d := by
    have h1 := Nat.div_add_mod d J
    have h2 := Nat.div_add_mod (d / J) I
    have h3 : d / (I * J) = d / J / I := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm J I]
    rw [h3]
    calc d / J / I * (I * J) + d / J % I * J + d % J
        = J * (I * (d / J / I) + d / J % I) + d % J := by ring
      _ = d := by rw [h2, h1]
  have := Internal.regB_store_mem wy wx gm gn kv v al ex hv hkv I J K GY NB gxn hal hex alpha A B _ _ _ hb hi hj
    (Nat.lt_of_lt_of_le hi hgI) (Nat.lt_of_lt_of_le hj hgJ)
  rw [hpos] at this
  exact ⟨_, this⟩

end Gemm

end NumLean.KernelLang
