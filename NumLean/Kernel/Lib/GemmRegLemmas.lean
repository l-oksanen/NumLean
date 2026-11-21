module

public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.GemmLemmas
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.IR.WPLemmas

/-!
# The register-blocked matrix product computes the fold over `k`, in every model

`Gemm.Lemmas.evalGroup_reg`: **what a work-group of `gemmReg` stores**, for every shape of the work-group
(`wy x wx`), of the entries of a work item (`gm x gn` groups of `v`), every number `kv` of vectors of `k` per tile,
and every `I`, `J`, `K` and grid of groups. The entry `(m, n)` of the work item `lid` of the group `g` has the
output `(rrow, rcol)`; when it is inside the product the group stores, at `rrow * J + rcol`, the value
`Gemm.entry A B J K rrow rcol K`: the sum `0 + A[rrow, 0] B[0, rcol] + A[rrow, 1] B[1, rcol] + …` of the `K` terms
in the order of `k`, in every model. So the register-blocked kernel, with its vector loads, shared loops and two
kinds of slices, computes NumLean's fold of the product, the same as `gemmTiled`
(`Gemm.Lemmas.evalGroup_eq`); a tile shape for which the kernel would load part of a tile cannot satisfy this
statement.

The proof is the invariant `Gemm.RegInv` of the loop over the tiles of `k`. A step of the loop:

* **loads the tiles.** The stores of the two shared loops are characterised by
  `Stmt.Lemmas.of_mem_writes_groupFor` (a store is one of the body for some vector `e`), so every slot of a tile
  has exactly one writer (`valueAt_of_forall`), and its value is the entry of `A` or `B`, by the vector load or
  element by element (`reg_tileA`, `reg_tileB`);
* **adds the terms**, by an unrolled full slice (`Lemmas.Fin.foldl_inv`) or the loop of the last slice
  (`Lemmas.forLoop_inv_count`): one term of the fold per `k`, for every entry of the work item.

`Gemm.Lemmas.reg_independent`: **the launch is independent**, for every shape, extents, inputs and grid, so
`Kernel.run` can be called. The step that loads the tiles is safe (`reg_step1_safe`): its stores are those of the
bodies of its two shared loops, each iteration once (`Stmt.Lemmas.perm_writes_groupFor`), and the slots are
different (`Lemmas.nodup_flatMap_map`). The destination of an output determines the group, the work item and the
entry (`reg_dest_inj`, `regRow_inj`).

`Gemm.Lemmas.reg_store_mem`: **every entry of the product is stored** (`reg_dest_surj`, `regRow_surj`: every
position inside the grid is the output of an entry of a work item). With independence this gives the entries of
the result of `Kernel.run` (`Kernel.Lemmas.getElem_run_of_store`).

`Gemm.Lemmas.regRow_lt`, `regCol_lt`, `slot_lt`, `vcomp_tile` are the arithmetic of the tiles.

The steps of the kernel have names (`gemmReg.step0`, …, from `derive_steps`), so each has its own lemmas and the
theorem is their assembly:

* `reg_step1_mem`: the stores of the step that loads the tiles, for the whole group (a store of the component `c`
  of the vector `e` of a tile, `Gemm.tileAStore`, `Gemm.tileBStore`); `reg_tileA`, `reg_tileB`: the contents of
  the tiles after it; `tile_val`: a vector load or its elements one by one are the elements of the matrix;
* `reg_add_term`: one more term of the fold for every entry of a work item; `reg_step2_eval`: the step that adds
  the terms of a tile, by a full slice or by the last one;
* `reg_step3_writes`: the stores of the last step.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor
open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- Over `ℝ` the fold is the sum of the terms in the order of `k`: a fused multiply-add is the product followed
by the sum. -/
theorem Lemmas.entry_real (A B : BufView ℝ .real) (J K i j n : Nat) :
    entry A B J K i j n
      = accSum 0 (fun k => A.read (((i * K + k : Nat) : Int)) * B.read (((k * J + j : Nat) : Int))) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold entry; rw [ih, NumLean.KernelLang.Lemmas.accSum_succ]
    show _ * _ + _ = _; rw [add_comm]


/-- The row of an entry of a work item is inside the tile of its group. -/
theorem Lemmas.regRow_lt (wy v gm ty m : Nat) (hty : ty < wy) (hm : m < gm * v) (hv : 0 < v) :
    regRow wy v ty m < wy * (gm * v) := by
  have hq : m / v < gm := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
  have h1 : ty + m / v * wy + 1 ≤ gm * wy := by
    calc ty + m / v * wy + 1 ≤ m / v * wy + wy := by omega
      _ = (m / v + 1) * wy := by rw [Nat.succ_mul]
      _ ≤ gm * wy := Nat.mul_le_mul_right _ hq
  have h2 := Nat.mod_lt m hv
  calc regRow wy v ty m = (ty + m / v * wy) * v + m % v := by unfold regRow; ring
    _ < (ty + m / v * wy + 1) * v := by rw [Nat.succ_mul]; omega
    _ ≤ gm * wy * v := Nat.mul_le_mul_right _ h1
    _ = wy * (gm * v) := by ring

/-- The column of an entry of a work item is inside the tile of its group. -/
theorem Lemmas.regCol_lt (wx v gn tx n : Nat) (htx : tx < wx) (hn : n < gn * v) (hv : 0 < v) :
    regCol wx v tx n < wx * (gn * v) :=
  Lemmas.regRow_lt wx v gn tx n htx hn hv

/-- A slot `k m + r` of an `n x m` array. -/
theorem Lemmas.slot_lt {k r n m : Nat} (hk : k < n) (hr : r < m) : k * m + r < n * m :=
  calc k * m + r < k * m + m := by omega
    _ = (k + 1) * m := by rw [Nat.succ_mul]
    _ ≤ n * m := Nat.mul_le_mul_right _ hk

/-- A component of a vector load, at an index known when the kernel is built. -/
theorem Lemmas.vcomp_tile (X : BufView R .real) (v : Nat) (hv : 0 < v) (q : Int) (m : Nat) :
    vcomp (SmallTensor.ofFlat (s := h(v)) fun k : Fin (h(v) : Shape _).numel => X.read (↑v * q + ↑↑k))
        ((m : Int) % (v : Int))
      = X.read ((v : Int) * q + ((m % v : Nat) : Int)) := by
  rw [← Int.natCast_mod]
  exact NumLean.KernelLang.Lemmas.vcomp_ofFlat _ ⟨m % v, Nat.mod_lt _ hv⟩

/-- **The value of a component of a tile vector**: the vector load when the vector is whole inside the matrix and
aligned, the elements one by one otherwise; in both cases the element of the matrix, zero outside. -/
theorem Lemmas.tile_val (X : BufView R .real) (v : Nat) (hv : 0 < v) (row lim N n0 : Nat) (hn0 : v ∣ n0)
    (c : Fin v) :
    (if row < lim ∧ n0 + (v - 1) < N ∧ N % v = 0 then
        SmallTensor.ofFlat (s := h(v)) fun k : Fin (h(v) : Shape _).numel =>
          X.read (((v * (row * (N / v) + n0 / v) + k.val : Nat)) : Int)
      else SmallTensor.ofFn1 fun i : Fin v =>
        if row < lim ∧ n0 + i.val < N then X.read (((row * N + (n0 + i.val) : Nat)) : Int)
        else litSciVal 0 true 1)[c.val]'c.isLt
      = padRead X lim N row (n0 + c.val) := by
  unfold padRead
  split
  · rename_i hc
    have hck : n0 + c.val < N := by have := c.isLt; omega
    refine (Expr.Lemmas.getElem_ofFlat_vec _ c).trans (Eq.trans ?_ (ite_eq_left ⟨hc.1, hck⟩).symm)
    congr 2
    obtain ⟨q, rfl⟩ : ∃ q, N = v * q := ⟨N / v, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2.2)).symm⟩
    obtain ⟨p, rfl⟩ := hn0
    rw [Nat.mul_div_cancel_left _ hv, Nat.mul_div_cancel_left _ hv]
    ring
  · exact SmallTensor.Lemmas.getElem_ofFn1 _ _ c.isLt

theorem Lemmas.eq_iff_of_eq {α : Type} {w a b : α} (h : a = b) : (w = a ↔ w = b) := by rw [h]

/-- **The stores of the step that loads the tiles**, for the whole group: one per component of every vector of
the two tiles. -/
theorem Lemmas.reg_step1_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K gyn gxn g t : Nat)
    (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real]) (pv : Vector (Env R (RegPriv gm gn v)) (wy * wx))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, pv[lid] = regLocals wy wx gm gn v gyn gxn g lid acc)
    (w : Write R ([Ty.real, Ty.real] ++ [Ty.real])) :
    (w ∈ (List.finRange (wy * wx)).flatMap fun lid =>
        (gemmReg.step1 wy wx gm gn kv v).writes (regCtx wy wx I J K gyn gxn g A B t sh lid.val) pv[lid]) ↔
      (∃ (e : Nat) (_ : e < wy * (gm * v) * kv) (_ : 0 < wy * wx) (c : Fin v),
          w = tileAStore wy gm kv v I K gyn gxn g A t e c.val) ∨
      (∃ (e : Nat) (_ : e < kv * v * (wx * gn)) (_ : 0 < wy * wx) (c : Fin v),
          w = tileBStore wx gn kv v J K gxn g B t e c.val) := by
  unfold gemmReg.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  refine (Stmt.Lemmas.mem_flatMap_writes_seq _ (fun (l : Fin (wy * wx)) => regCtx wy wx I J K gyn gxn g A B t sh l.val)
    (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign) w).trans (or_congr ?_ ?_)
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _ (fun (l : Fin (wy * wx)) => regCtx wy wx I J K gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes]
    rw [Stmt.Lemmas.mem_writes_seqOf_ofFn _ _ _ (fun _ => rfl)]
    refine exists_congr fun c => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Lemmas.eq_iff_of_eq ?_
    obtain ⟨acc, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold tileAStore
    congr 1
    simp only [regCtx, regLocals, Expr.eval, Env.get, wctx, Env.append, IBin.eval, Cmp.evalInt, axisEnv, axisEnvFrom,
      Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
      Bool.and_eq_true, Bool.cond_eq_ite]
    have hv1 : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
    simp only [hv1, ← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
      Nat.cast_eq_zero, decide_eq_true_eq]
    refine (Lemmas.tile_val A v hv _ I K (t * (kv * v) + e % kv * v) ⟨t * kv + e % kv, by ring⟩ c).trans ?_
    rw [Nat.add_assoc]
  · refine (Stmt.Lemmas.mem_writes_groupFor' (wy * wx) _
      (fun (l : Fin (wy * wx)) => regCtx wy wx I J K gyn gxn g A B t sh l.val)
      (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign) w).trans ?_
    refine exists_congr fun e => exists_congr fun he => exists_congr fun hL => ?_
    simp only [Stmt.writes]
    rw [Stmt.Lemmas.mem_writes_seqOf_ofFn _ _ _ (fun _ => rfl)]
    refine exists_congr fun c => ?_
    simp only [Stmt.writes, List.mem_singleton]
    refine Lemmas.eq_iff_of_eq ?_
    obtain ⟨acc, hρ⟩ := hpv (e % (wy * wx)) (Nat.mod_lt _ hL)
    simp only [Fin.getElem_fin, hρ]
    unfold tileBStore
    congr 1
    simp only [regCtx, regLocals, Expr.eval, Env.get, wctx, Env.append, IBin.eval, Cmp.evalInt, axisEnv, axisEnvFrom,
      Expr.Lemmas.eval_ofFn1, Expr.Lemmas.eval_vecGet, Expr.loadN, Bufs.get, Bufs.append,
      Bool.and_eq_true, Bool.cond_eq_ite]
    have hv1 : ((v : Int) - 1) = ((v - 1 : Nat) : Int) := by omega
    simp only [hv1, ← Int.ofNat_tdiv, ← Int.ofNat_tmod, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_lt, beq_iff_eq,
      Nat.cast_eq_zero, decide_eq_true_eq]
    refine (Lemmas.tile_val B v hv _ K J (gx gxn g * (wx * (gn * v)) + e % (wx * gn) * v)
      ⟨gx gxn g * (wx * gn) + e % (wx * gn), by ring⟩ c).trans ?_
    rw [Nat.add_assoc]

/-- **The tile of `A` after the step that loads the tiles**: the slot `(k, r)` holds `A[row0 + r, t bk + k]`,
zero outside `A`. -/
theorem Lemmas.reg_tileA (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K gyn gxn g t : Nat)
    (A B : BufView R .real) (st : GroupState R [Ty.real, Ty.real] [Ty.real] (wy * wx) (RegPriv gm gn v))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v gyn gxn g lid acc)
    (hA : (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wy * (gm * v)))
    (k r : Nat) (hk : k < kv * v) (hr : r < wy * (gm * v)) (hL : 0 < wy * wx) :
    (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real)
        ((Prog.step (gemmReg.step1 wy wx gm gn kv v)).eval (wy * wx)
          ((axisEnv 2 [gyn, gxn] g).append ((I : Int), ((J : Int), ((K : Int), ())))) (A, (B, ())) g
          ((t : Int), ()) st).sh).get (k * (wy * (gm * v)) + r)
      = padRead A I K (gy gyn gxn g * (wy * (gm * v)) + r) (t * (kv * v) + k) := by
  rw [(get_sh_step _ _ _ _ _ _ _ Var.here _ (by rw [hA]; exact Lemmas.slot_lt hk hr)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (Lemmas.reg_step1_mem wy wx gm gn kv v hv I J K gyn gxn g t A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, c, rfl⟩ | ⟨e, he, _, c, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, tileAStore] at hy
      obtain ⟨hidx, rfl⟩ := hy
      have her : e / kv < wy * (gm * v) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
      obtain ⟨hk', hr'⟩ := Lemmas.pos_inj her hr (by exact_mod_cast hidx)
      rw [hk', hr']
    · simp [Write.at?, Var.split, Var.castTo?, tileBStore] at hy
  case hex =>
    have hkv' : k / v < kv := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    have he : r * kv + k / v < wy * (gm * v) * kv := Lemmas.slot_lt hr hkv'
    refine ⟨tileAStore wy gm kv v I K gyn gxn g A t (r * kv + k / v) (k % v),
      (Lemmas.reg_step1_mem wy wx gm gn kv v hv I J K gyn gxn g t A B st.sh st.pv hpv _).mpr
        (Or.inl ⟨_, he, hL, ⟨k % v, Nat.mod_lt _ hv⟩, rfl⟩), ?_⟩
    have hdiv : (r * kv + k / v) / kv = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hkv, Nat.div_eq_of_lt hkv', Nat.zero_add]
    have hkk : k / v * v + k % v = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k v
    simp [Write.at?, Var.split, Var.castTo?, tileAStore]
    norm_cast
    rw [Nat.mod_eq_of_lt hkv', hdiv, hkk]

/-- **The tile of `B` after the step that loads the tiles**: the slot `(kk, j)` holds `B[t bk + kk, col0 + j]`,
zero outside `B`. -/
theorem Lemmas.reg_tileB (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K gyn gxn g t : Nat)
    (A B : BufView R .real) (st : GroupState R [Ty.real, Ty.real] [Ty.real] (wy * wx) (RegPriv gm gn v))
    (hpv : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v gyn gxn g lid acc)
    (hB : (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wx * (gn * v)))
    (kk j : Nat) (hk : kk < kv * v) (hj : j < wx * (gn * v)) (hL : 0 < wy * wx) :
    (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real)
        ((Prog.step (gemmReg.step1 wy wx gm gn kv v)).eval (wy * wx)
          ((axisEnv 2 [gyn, gxn] g).append ((I : Int), ((J : Int), ((K : Int), ())))) (A, (B, ())) g
          ((t : Int), ()) st).sh).get (kk * (wx * (gn * v)) + j)
      = padRead B K J (t * (kv * v) + kk) (gx gxn g * (wx * (gn * v)) + j) := by
  have hjv : j / v * v + j % v = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j v
  have hjq : j / v < wx * gn :=
    Nat.div_lt_of_lt_mul (by rw [show v * (wx * gn) = wx * (gn * v) by ring]; exact hj)
  have hpos : 0 < wx * gn := Nat.lt_of_le_of_lt (Nat.zero_le _) hjq
  have hslot : (kk * (wx * gn) + j / v) * v + j % v = kk * (wx * (gn * v)) + j := by
    calc (kk * (wx * gn) + j / v) * v + j % v = kk * (wx * (gn * v)) + (j / v * v + j % v) := by ring
      _ = kk * (wx * (gn * v)) + j := by rw [hjv]
  rw [(get_sh_step _ _ _ _ _ _ _ (Var.there Var.here) _ (by rw [hB]; exact Lemmas.slot_lt hk hj)).2]
  refine valueAt_of_forall _ _ _ _ ?hall ?hex _
  case hall =>
    intro w hw y hy
    rcases (Lemmas.reg_step1_mem wy wx gm gn kv v hv I J K gyn gxn g t A B st.sh st.pv hpv w).mp hw with
      ⟨e, he, _, c, rfl⟩ | ⟨e, he, _, c, rfl⟩
    · simp [Write.at?, Var.split, Var.castTo?, tileAStore] at hy
    · simp [Write.at?, Var.split, Var.castTo?, tileBStore] at hy
      obtain ⟨hidx, rfl⟩ := hy
      -- the slot determines the vector `e` and the component `c`
      obtain ⟨he', hc'⟩ := Lemmas.pos_inj c.isLt (Nat.mod_lt _ hv)
        (show e * v + c.val = (kk * (wx * gn) + j / v) * v + j % v by rw [hslot]; exact_mod_cast hidx)
      have hediv : e / (wx * gn) = kk := by
        rw [he', Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hjq, Nat.zero_add]
      have hemod : e % (wx * gn) = j / v := by
        rw [he', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
      rw [hediv, hemod, hc', hjv]
  case hex =>
    refine ⟨tileBStore wx gn kv v J K gxn g B t (kk * (wx * gn) + j / v) (j % v),
      (Lemmas.reg_step1_mem wy wx gm gn kv v hv I J K gyn gxn g t A B st.sh st.pv hpv _).mpr
        (Or.inr ⟨_, Lemmas.slot_lt hk hjq, hL, ⟨j % v, Nat.mod_lt _ hv⟩, rfl⟩), ?_⟩
    simp [Write.at?, Var.split, Var.castTo?, tileBStore]
    exact_mod_cast hslot

/-- **One term of the fold, for every entry of a work item**: with the tiles of `A` and `B` in the shared arrays,
adding the term `As[k, row] * Bs[k, col]` to every sum by one fused multiply-add takes the sums from `n = t bk + k` terms to `n + 1`. -/
theorem Lemmas.reg_add_term (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K gyn gxn g t : Nat)
    (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real])
    (hA : sh.1.size = kv * v * (wy * (gm * v))) (hB : sh.2.1.size = kv * v * (wx * (gn * v)))
    (hAs : ∀ (k r : Nat), k < kv * v → r < wy * (gm * v) →
      sh.1.get (k * (wy * (gm * v)) + r) = padRead A I K (gy gyn gxn g * (wy * (gm * v)) + r) (t * (kv * v) + k))
    (hBs : ∀ (k j : Nat), k < kv * v → j < wx * (gn * v) →
      sh.2.1.get (k * (wx * (gn * v)) + j) = padRead B K J (t * (kv * v) + k) (gx gxn g * (wx * (gn * v)) + j))
    (lid : Nat) (hlid : lid < wy * wx) (k : Nat) (hk : k < kv * v) (hkK : t * (kv * v) + k < K)
    (acc : SmallTensor R h(gm * v, gn * v))
    (hacc : RegAcc wy wx gm gn v I J K A B gyn gxn g lid (t * (kv * v) + k) acc)
    (m : Fin (gm * v)) (c : Fin (gn * v))
    (h1 : rrow wy wx gm v gyn gxn g lid m.val < I) (h2 : rcol wx gn v gxn g lid c.val < J) :
    ROps.fma (sh.1.read (((k * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val : Nat)) : Int))
        (sh.2.1.read (((k * (wx * (gn * v)) + regCol wx v (wtx wx lid) c.val : Nat)) : Int)) acc[(m, c)]
      = entry A B J K (rrow wy wx gm v gyn gxn g lid m.val) (rcol wx gn v gxn g lid c.val) (t * (kv * v) + (k + 1)) := by
  have hL : 0 < wy * wx := Nat.lt_of_le_of_lt (Nat.zero_le _) hlid
  have hrr : regRow wy v (wty wy wx lid) m.val < wy * (gm * v) :=
    Lemmas.regRow_lt wy v gm _ _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_right hL)) m.isLt hv
  have hrc : regCol wx v (wtx wx lid) c.val < wx * (gn * v) :=
    Lemmas.regCol_lt wx v gn _ _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left hL)) c.isLt hv
  rw [BufView.Lemmas.read_natCast _ _ (by rw [hA]; exact Lemmas.slot_lt hk hrr),
    BufView.Lemmas.read_natCast _ _ (by rw [hB]; exact Lemmas.slot_lt hk hrc), hAs k _ hk hrr, hBs k _ hk hrc,
    hacc m c h1 h2]
  unfold padRead
  rw [ite_eq_left ⟨h1, hkK⟩, ite_eq_left ⟨hkK, h2⟩]
  rfl

/-- **The step that adds the terms of a tile of `k`**, for one work item: with the tiles in the shared arrays,
the sums go from `min (t bk) K` terms to `min ((t + 1) bk) K`; the other locals do not change. -/
theorem Lemmas.reg_step2_eval (wy wx gm gn kv v : Nat) (hv : 0 < v) (I J K gyn gxn g t : Nat)
    (A B : BufView R .real) (sh : Bufs R [Ty.real, Ty.real])
    (hA : sh.1.size = kv * v * (wy * (gm * v))) (hB : sh.2.1.size = kv * v * (wx * (gn * v)))
    (hAs : ∀ (k r : Nat), k < kv * v → r < wy * (gm * v) →
      sh.1.get (k * (wy * (gm * v)) + r) = padRead A I K (gy gyn gxn g * (wy * (gm * v)) + r) (t * (kv * v) + k))
    (hBs : ∀ (k j : Nat), k < kv * v → j < wx * (gn * v) →
      sh.2.1.get (k * (wx * (gn * v)) + j) = padRead B K J (t * (kv * v) + k) (gx gxn g * (wx * (gn * v)) + j))
    (lid : Nat) (hlid : lid < wy * wx) (htK : t * (kv * v) < K) (acc : SmallTensor R h(gm * v, gn * v))
    (hacc : RegAcc wy wx gm gn v I J K A B gyn gxn g lid (min (t * (kv * v)) K) acc) :
    ∃ acc', (gemmReg.step2 wy wx gm gn kv v).eval (regCtx wy wx I J K gyn gxn g A B t sh lid)
          (regLocals wy wx gm gn v gyn gxn g lid acc) = regLocals wy wx gm gn v gyn gxn g lid acc' ∧
      RegAcc wy wx gm gn v I J K A B gyn gxn g lid (min ((t + 1) * (kv * v)) K) acc' := by
  rw [Nat.min_eq_left (Nat.le_of_lt htK)] at hacc
  unfold gemmReg.step2
  simp only [Stmt.eval]
  simp only [regCtx, Expr.eval, wctx, Env.get, Env.append, IBin.eval, Cmp.evalInt]
  by_cases hfull : ((kv * v : Nat) : Int) ≤ (K : Int) - (t : Int) * ((kv * v : Nat) : Int)
  · simp only [hfull, decide_true, Bool.cond_true]
    have hfullN : (t + 1) * (kv * v) ≤ K := by
      have : ((t + 1) * (kv * v) : Int) ≤ K := by push_cast at hfull ⊢; linarith
      exact_mod_cast this
    rw [Stmt.Lemmas.eval_seqOf_ofFn, Nat.min_eq_left hfullN, Nat.succ_mul]
    refine Lemmas.Fin.foldl_inv
      (fun (j : Nat) (ρ : Env R (RegPriv gm gn v)) => ∃ a, ρ = regLocals wy wx gm gn v gyn gxn g lid a ∧
        RegAcc wy wx gm gn v I J K A B gyn gxn g lid (t * (kv * v) + j) a)
      (kv * v) _ _ ⟨acc, rfl, hacc⟩ ?_
    intro kk ρ hP
    obtain ⟨a, rfl, hfa⟩ := hP
    simp only [Prim.Lemmas.eval_call, EArgs.eval, Lib.fma, regLocals, Stmt.eval, Env.set, Env.get, Expr.eval, Expr.Lemmas.eval_ofFn2, Expr.Lemmas.eval_ofFn1,
      Expr.Lemmas.eval_matGet, Expr.Lemmas.eval_vecGet, IBin.eval]
    refine ⟨_, rfl, fun m c h1 h2 => ?_⟩
    simp only [SmallTensor.Lemmas.getElem_fin₂, SmallTensor.Lemmas.getElem_fin, SmallTensor.Lemmas.getElem_ofFn1,
      Fin.is_lt, SmallTensor.Lemmas.getElem_ofFn2]
    rw [Lemmas.vcomp_tile _ v hv, Lemmas.vcomp_tile _ v hv]
    have eiA : ((v : Int) * (↑↑kk * (↑wy * ↑gm) + ↑(wty wy wx lid) + ↑↑m / ↑v * ↑wy) + ((m.val % v : Nat) : Int))
        = ((kk.val * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m.val : Nat) : Int) := by
      unfold regRow; push_cast; ring
    have eiB : ((v : Int) * (↑↑kk * (↑wx * ↑gn) + ↑(wtx wx lid) + ↑↑c / ↑v * ↑wx) + ((c.val % v : Nat) : Int))
        = ((kk.val * (wx * (gn * v)) + regCol wx v (wtx wx lid) c.val : Nat) : Int) := by
      unfold regCol; push_cast; ring
    rw [eiA, eiB]
    simp only [Bufs.get, Bufs.append]
    have := Lemmas.reg_add_term wy wx gm gn kv v hv I J K gyn gxn g t A B sh hA hB hAs hBs lid hlid kk.val kk.isLt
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
    suffices h : ∃ acc', forLoop 0 (K - t * (kv * v)) _ (regLocals wy wx gm gn v gyn gxn g lid acc)
          = regLocals wy wx gm gn v gyn gxn g lid acc' ∧
        RegAcc wy wx gm gn v I J K A B gyn gxn g lid (t * (kv * v) + (K - t * (kv * v))) acc' by
      rw [hK] at h; exact h
    refine Lemmas.forLoop_inv_count
      (fun (j : Nat) (ρ : Env R (RegPriv gm gn v)) => ∃ a, ρ = regLocals wy wx gm gn v gyn gxn g lid a ∧
        RegAcc wy wx gm gn v I J K A B gyn gxn g lid (t * (kv * v) + j) a)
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
    have := Lemmas.reg_add_term wy wx gm gn kv v hv I J K gyn gxn g t A B sh hA hB hAs hBs lid hlid j hjlt
      (by omega) a hfa m c h1 h2
    simpa only [SmallTensor.Lemmas.getElem_fin₂] using this

/-- **The stores of the last step**, for one work item: every entry inside the product, at its position. -/
theorem Lemmas.reg_step3_writes (wy wx gm gn kv v : Nat) (I J K gyn gxn g : Nat) (A B : BufView R .real)
    (sh : Bufs R [Ty.real, Ty.real]) (lid : Nat) (acc : SmallTensor R h(gm * v, gn * v)) :
    Write.toOuts (S := regSig)
        ((gemmReg.step3 wy wx gm gn kv v).writes
          (wctx (wy * wx) ((axisEnv 2 [gyn, gxn] g).append ((I : Int), ((J : Int), ((K : Int), ())))) (A, (B, ())) g ()
            sh lid)
          (regLocals wy wx gm gn v gyn gxn g lid acc))
      = (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
          (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
            if rrow wy wx gm v gyn gxn g lid m.val < I ∧ rcol wx gn v gxn g lid n.val < J then
              [({ τ := .real, target := .here,
                  idx := ((rrow wy wx gm v gyn gxn g lid m.val * J + rcol wx gn v gxn g lid n.val : Nat) : Int),
                  val := acc[(m, n)] } : Write R [.real])]
            else [] := by
  unfold gemmReg.step3
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [Write.toOuts, List.filterMap_flatMap]
  refine List.flatMap_congr fun m _ => ?_
  rw [Stmt.Lemmas.writes_seqOf_ofFn _ _ _ (fun _ => by stmt_noassign)]
  simp only [List.filterMap_flatMap]
  refine List.flatMap_congr fun n _ => ?_
  simp [regLocals, Stmt.writes, Expr.eval, Env.get, Cmp.evalInt, IBin.eval, wctx, Env.append, axisEnv, axisEnvFrom]
  have er : ((gy gyn gxn g : Int) * (↑wy * (↑gm * ↑v)) + ↑(wty wy wx lid) * ↑v
        + (↑↑m / ↑v * (↑v * ↑wy) + ↑↑m % ↑v))
      = ((rrow wy wx gm v gyn gxn g lid m.val : Nat) : Int) := by
    unfold rrow regRow; push_cast; ring
  have ec : ((gx gxn g : Int) * (↑wx * (↑gn * ↑v)) + ↑(wtx wx lid) * ↑v
        + (↑↑n / ↑v * (↑v * ↑wx) + ↑↑n % ↑v))
      = ((rcol wx gn v gxn g lid n.val : Nat) : Int) := by
    unfold rcol regCol; push_cast; ring
  rw [er, ec]
  simp only [Nat.cast_lt]
  split <;> simp [Var.split, Expr.Lemmas.eval_matGet, Expr.eval, Env.get]

/-- A tile of `k` that the loop over the tiles runs starts inside `K`. -/
theorem Lemmas.tile_lt {K b t : Nat} (hb : 0 < b)
    (ht : (t : Int) < ((K : Int) + (b : Int) - 1).tdiv (b : Int)) : t * b < K := by
  have h2 : t < (K + b - 1) / b := by
    have e : ((K : Int) + (b : Int) - 1) = ((K + b - 1 : Nat) : Int) := by omega
    rw [e, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)] at ht
    exact_mod_cast ht
  have h3 : (t + 1) * b ≤ K + b - 1 := (Nat.le_div_iff_mul_le hb).mp h2
  rw [Nat.succ_mul] at h3
  omega

/-- After all the tiles of `k` the folds have their `K` terms. -/
theorem Lemmas.tiles_cover {K b : Nat} (hb : 0 < b) :
    min ((((K : Int) + (b : Int) - 1).tdiv (b : Int) - 0).toNat * b) K = K := by
  have hN : (((K : Int) + (b : Int) - 1).tdiv (b : Int) - 0).toNat = (K + b - 1) / b := by
    rw [Int.sub_zero, show ((K : Int) + (b : Int) - 1) = ((K + b - 1 : Nat) : Int) by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv, Int.toNat_natCast]
  rw [hN]
  have h1 := Nat.div_add_mod (K + b - 1) b
  have h2 := Nat.mod_lt (K + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

theorem Lemmas.reg_step0_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := [Ty.real, Ty.real]) (gemmReg.step0 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmReg.step0; rfl
theorem Lemmas.reg_step1_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := [Ty.real, Ty.real]) (gemmReg.step1 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmReg.step1; stmt_stores
theorem Lemmas.reg_step2_noOut (wy wx gm gn kv v : Nat) :
    (Prog.step (S := regSig) (shared := [Ty.real, Ty.real]) (gemmReg.step2 wy wx gm gn kv v)).noOut = true := by
  simp only [Prog.noOut]; unfold gemmReg.step2
  stmt_stores
theorem Lemmas.reg_step1_noAssign (wy wx gm gn kv v : Nat) :
    (gemmReg.step1 wy wx gm gn kv v).noAssign = true := by unfold gemmReg.step1; stmt_noassign

/-- **What a group of the register-blocked product stores**: every entry of every work item whose output
`(row, col)` is inside the product is stored, at `row * J + col`, as the fold of the `K` terms
`A[row, k] * B[k, col]` in the order of `k` (`Gemm.entry`); nothing else is stored. In every model, for every shape
of the work-group, of the entries of a work item, every vector width and every grid of groups. -/
theorem Lemmas.evalGroup_reg (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K gyn gxn : Nat)
    (A B : BufView R .real) (g : Nat) :
    (gemmReg wy wx gm gn kv v).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] g
      = (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
          (List.finRange (gm * v)).flatMap fun (m : Fin (gm * v)) =>
            (List.finRange (gn * v)).flatMap fun (n : Fin (gn * v)) =>
              let row := rrow wy wx gm v gyn gxn g lid.val m.val
              let col := rcol wx gn v gxn g lid.val n.val
              if row < I ∧ col < J then
                [({ τ := .real, target := .here, idx := ((row * J + col : Nat) : Int),
                    val := entry A B J K row col K } : Write R [.real])]
              else [] := by
  have hb : 0 < kv * v := Nat.mul_pos hkv hv
  unfold Kernel.evalGroup Kernel.initState Kernel.gparams Kernel.lsize
  rw [gemmReg.body_eq]
  dsimp only [gemmReg]
  simp only [out_eval_letMut, eval_seq, eval_skip]
  rw [out_eval_step]
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  generalize hst0 : Prog.eval (R := R) _ _ _ _ (Prog.step _) _ _ = st0
  have h0 : RegInv wy wx gm gn kv v I J K A B gyn gxn g 0 st0 := by
    subst hst0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ (Lemmas.reg_step0_noOut ..)]
    · rw [size_sh_eval]; rfl
    · rw [size_sh_eval]; rfl
    · intro lid h
      refine ⟨SmallTensor.ofFn2 fun _ _ => litNatVal 0, ?_, fun m n _ _ => ?_⟩
      · rw [pv_eval_step _ _ _ _ _ _ _ lid h]
        unfold gemmReg.step0
        simp [regLocals, Stmt.eval, Expr.Lemmas.eval_ofFn2, Expr.eval, Env.set, Env.get, IBin.eval, wctx, Env.append,
          wty, wtx, gx, gy, axisEnv, axisEnvFrom, axesSize]
      · simp [entry, litNatVal]
  clear hst0
  generalize hstL : Prog.eval (R := R) _ _ _ _ (Prog.forRange _ _ _) _ _ = stL
  have hL : RegInv wy wx gm gn kv v I J K A B gyn gxn g
      ((((K : Int) + ((kv * v : Nat) : Int) - 1).tdiv ((kv * v : Nat) : Int) - 0).toNat) stL := by
    subst hstL
    refine eval_forRange_inv (S := regSig) _ _ _ _ _ _ _ _ _ (RegInv wy wx gm gn kv v I J K A B gyn gxn g) h0 ?_
    intro t st' ht hinv
    have htK : t * (kv * v) < K :=
      Lemmas.tile_lt hb (by simpa [Expr.eval, uctx, Env.get, Env.append, IBin.eval] using ht)
    simp only [eval_seq, eval_skip, Expr.eval, Int.zero_add]
    obtain ⟨hout, hA, hB, hpv⟩ := hinv
    have hpv' : ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st'.pv[lid] = regLocals wy wx gm gn v gyn gxn g lid acc :=
      fun lid h => (hpv lid h).imp fun _ h => h.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [out_eval_of_noOut _ _ _ _ _ (Lemmas.reg_step2_noOut ..), out_eval_of_noOut _ _ _ _ _ (Lemmas.reg_step1_noOut ..)]
      exact hout
    · rw [size_sh_eval, size_sh_eval]; exact hA
    · rw [size_sh_eval, size_sh_eval]; exact hB
    · intro lid h
      obtain ⟨acc, he, hacc⟩ := hpv lid h
      have hLpos : 0 < wy * wx := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      rw [pv_eval_step _ _ _ _ _ _ _ lid h, pv_eval_step _ _ _ _ _ _ _ lid h,
        Stmt.Lemmas.eval_of_noAssign _ _ (Lemmas.reg_step1_noAssign ..), he]
      exact Lemmas.reg_step2_eval wy wx gm gn kv v hv I J K gyn gxn g t A B _
        (by show (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) _).size = _; rw [size_sh_eval]; exact hA)
        (by show (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) _).size = _; rw [size_sh_eval]; exact hB)
        (fun k r hk hr => Lemmas.reg_tileA wy wx gm gn kv v hv hkv I J K gyn gxn g t A B st' hpv' hA k r hk hr hLpos)
        (fun k j hk hj => Lemmas.reg_tileB wy wx gm gn kv v hv I J K gyn gxn g t A B st' hpv' hB k j hk hj hLpos)
        lid h htK acc hacc
  obtain ⟨hLo, _, _, hLpv⟩ := hL
  rw [hLo, List.nil_append]
  refine List.flatMap_congr fun lid _ => ?_
  obtain ⟨acc, he, hacc⟩ := hLpv lid.val lid.isLt
  rw [show stL.pv[lid] = _ from he]
  refine (Lemmas.reg_step3_writes wy wx gm gn kv v I J K gyn gxn g A B stL.sh lid.val acc).trans ?_
  refine List.flatMap_congr fun m _ => List.flatMap_congr fun n _ => ?_
  rw [Lemmas.tiles_cover hb] at hacc
  split
  · rename_i hc
    rw [hacc m n hc.1 hc.2]
  · rfl

/-! ### Independence -/

/-- **The step that loads the tiles is safe**: its stores go to different slots of the shared tiles, whatever
the state. -/
theorem Lemmas.reg_step1_safe (wy wx gm gn kv v : Nat) (params : Env R regSig.params)
    (bufs : Bufs R regSig.bufs) (g : Nat) :
    Stmt.StepSafe (S := regSig) (shared := [Ty.real, Ty.real]) (wy * wx) params bufs g
      (gemmReg.step1 wy wx gm gn kv v) := by
  intro δ sh pv
  rcases Nat.eq_zero_or_pos (wy * wx) with h0 | hL
  · have hnil : List.finRange (wy * wx) = [] := List.eq_nil_of_length_eq_zero (by simp [h0])
    rw [hnil]
    exact List.nodup_nil
  unfold gemmReg.step1
  rw [show axesSize [wy, wx] = wy * wx from rfl]
  unfold Write.sharedKeysAll
  rw [← List.filterMap_flatMap]
  refine (List.Perm.nodup_iff (List.Perm.filterMap _
    ((Stmt.Lemmas.perm_flatMap_writes_seq _ (fun (l : Fin (wy * wx)) => wctx (wy * wx) params bufs g δ sh l.val)
        (fun (l : Fin (wy * wx)) => pv[l]) _ _ (by stmt_noassign)).trans
      (List.Perm.append
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL
          (fun (l : Fin (wy * wx)) => wctx (wy * wx) params bufs g δ sh l.val)
          (fun (l : Fin (wy * wx)) => pv[l]) _ _ (fun l => rfl) (by stmt_noassign))
        (Stmt.Lemmas.perm_writes_groupFor (wy * wx) _ hL
          (fun (l : Fin (wy * wx)) => wctx (wy * wx) params bufs g δ sh l.val)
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
    obtain ⟨h1, h2⟩ := Lemmas.pos_inj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha))
      (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha')) e'
    obtain ⟨h3, h4⟩ := Lemmas.pos_inj c.isLt c'.isLt h1
    exact ⟨by rw [← Nat.div_add_mod a kv, ← Nat.div_add_mod a' kv, h2, h3], Fin.ext h4⟩
  · refine Lemmas.nodup_flatMap_map _ _ _ List.nodup_range (List.nodup_finRange _) ?_
    intro a _ a' _ c _ c' _ e
    have e' : a * v + c.val = a' * v + c'.val := by exact_mod_cast (Prod.mk.inj e).2
    obtain ⟨h1, h2⟩ := Lemmas.pos_inj c.isLt c'.isLt e'
    exact ⟨h1, Fin.ext h2⟩
  · intro x hx y hy
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a', _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hy
    simp

/-- The position of an entry in the tile of its group determines the work item's row and the entry. -/
theorem Lemmas.regRow_inj {wy v ty m ty' m' : Nat} (hty : ty < wy) (hty' : ty' < wy) (hv : 0 < v)
    (h : regRow wy v ty m = regRow wy v ty' m') : ty = ty' ∧ m = m' := by
  have e : ∀ t k : Nat, regRow wy v t k = (k / v * wy + t) * v + k % v := by intro t k; unfold regRow; ring
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := Lemmas.pos_inj (Nat.mod_lt _ hv) (Nat.mod_lt _ hv) h
  obtain ⟨h3, h4⟩ := Lemmas.pos_inj hty hty' h1
  exact ⟨h4, by rw [← Nat.div_add_mod m v, ← Nat.div_add_mod m' v, h3, h2]⟩

/-- **The destination of an output of `gemmReg` determines the group, the work item and the entry.** -/
theorem Lemmas.reg_dest_inj (wy wx gm gn v J gyn gxn : Nat) (hv : 0 < v) {g g' lid lid' : Nat}
    {m m' : Fin (gm * v)} {n n' : Fin (gn * v)} (hg : g < gyn * gxn) (hg' : g' < gyn * gxn)
    (hl : lid < wy * wx) (hl' : lid' < wy * wx)
    (hc : rcol wx gn v gxn g lid n.val < J) (hc' : rcol wx gn v gxn g' lid' n'.val < J)
    (he : rrow wy wx gm v gyn gxn g lid m.val * J + rcol wx gn v gxn g lid n.val
      = rrow wy wx gm v gyn gxn g' lid' m'.val * J + rcol wx gn v gxn g' lid' n'.val) :
    g = g' ∧ lid = lid' ∧ m = m' ∧ n = n' := by
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  have hwx : 0 < wx := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hl)
  have hgxn : 0 < gxn := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hg)
  obtain ⟨hr, hcol⟩ := Lemmas.pos_inj hc hc' he
  -- rows: the group's row, the work item's row and the entry
  obtain ⟨hgy, hrr⟩ := Lemmas.pos_inj
    (Lemmas.regRow_lt wy v gm _ _ (Nat.mod_lt _ hwy) m.isLt hv)
    (Lemmas.regRow_lt wy v gm _ _ (Nat.mod_lt _ hwy) m'.isLt hv) hr
  obtain ⟨hty, hm⟩ := Lemmas.regRow_inj (Nat.mod_lt _ hwy) (Nat.mod_lt _ hwy) hv hrr
  -- columns
  obtain ⟨hgx, hrc⟩ := Lemmas.pos_inj
    (Lemmas.regCol_lt wx v gn _ _ (Nat.mod_lt _ hwx) n.isLt hv)
    (Lemmas.regCol_lt wx v gn _ _ (Nat.mod_lt _ hwx) n'.isLt hv) hcol
  obtain ⟨htx, hn⟩ := Lemmas.regRow_inj (Nat.mod_lt _ hwx) (Nat.mod_lt _ hwx) hv hrc
  change g / gxn % gyn = g' / gxn % gyn at hgy
  change g / 1 % gxn = g' / 1 % gxn at hgx
  change lid / wx % wy = lid' / wx % wy at hty
  change lid / 1 % wx = lid' / 1 % wx at htx
  rw [Nat.div_one, Nat.div_one] at hgx htx
  rw [Nat.mul_comm] at hg hg' hl hl'
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hg), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hg')] at hgy
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hl), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hl')] at hty
  refine ⟨?_, ?_, Fin.ext hm, Fin.ext hn⟩
  · rw [← Nat.div_add_mod g gxn, ← Nat.div_add_mod g' gxn, hgy, hgx]
  · rw [← Nat.div_add_mod lid wx, ← Nat.div_add_mod lid' wx, hty, htx]

theorem Lemmas.reg_step0_noShared (wy wx gm gn kv v : Nat) :
    Stmt.sharedStores (S := regSig) (shared := [Ty.real, Ty.real]) (gemmReg.step0 wy wx gm gn kv v) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold gemmReg.step0; rfl
theorem Lemmas.reg_step2_noShared (wy wx gm gn kv v : Nat) :
    Stmt.sharedStores (S := regSig) (shared := [Ty.real, Ty.real]) (gemmReg.step2 wy wx gm gn kv v) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold gemmReg.step2
  stmt_stores
theorem Lemmas.reg_step3_noShared (wy wx gm gn kv v : Nat) :
    Stmt.sharedStores (S := regSig) (shared := [Ty.real, Ty.real]) (gemmReg.step3 wy wx gm gn kv v) = [] := by
  refine sharedStores_eq_nil _ ?_
  unfold gemmReg.step3
  stmt_stores

/-- Every step of the register-blocked product is safe: the step that loads the tiles stores to different slots,
the others store to no shared array. -/
theorem Lemmas.reg_stepsSafe (wy wx gm gn kv v I J K gyn gxn : Nat) (A B : BufView R .real) (g : Nat) :
    (gemmReg wy wx gm gn kv v).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (wy * wx)
        ((gemmReg wy wx gm gn kv v).gparams ((I : Int), ((J : Int), ((K : Int), ()))) [gyn, gxn] g) (A, (B, ())) g s) := by
  rw [gemmReg.body_eq]
  simp only [Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ (Lemmas.reg_step0_noShared ..),
    ⟨Lemmas.reg_step1_safe wy wx gm gn kv v _ _ g, stepSafe_of_noShared _ _ _ _ _ (Lemmas.reg_step2_noShared ..), trivial⟩,
    stepSafe_of_noShared _ _ _ _ _ (Lemmas.reg_step3_noShared ..), trivial⟩

/-- **The launch of the register-blocked product is independent**, for every shape of the work-group and of the
entries of a work item, every vector width, extents, inputs, grid of groups and output size: the proposition that
`Kernel.run` demands. -/
theorem Lemmas.reg_independent (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K gyn gxn : Nat)
    (A B : BufView R .real) (m : Nat) :
    (gemmReg wy wx gm gn kv v).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ()))
      [gyn, gxn] m := by
  refine ⟨fun g _ => raceFree_of_allSteps _ _ _ _ _ (Lemmas.reg_stepsSafe wy wx gm gn kv v I J K gyn gxn A B g) () _, ?_⟩
  · unfold Kernel.outStores Kernel.stores
    rw [List.filterMap_flatMap]
    have hgrp : (fun g => ((gemmReg wy wx gm gn kv v).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ())))
          (A, (B, ())) [gyn, gxn] g).filterMap (Write.realAt 0))
        = fun g => (List.finRange (wy * wx)).flatMap fun (lid : Fin (wy * wx)) =>
            (List.finRange (gm * v)).flatMap fun (i : Fin (gm * v)) =>
              (List.finRange (gn * v)).flatMap fun (j : Fin (gn * v)) =>
                if rrow wy wx gm v gyn gxn g lid.val i.val < I ∧ rcol wx gn v gxn g lid.val j.val < J then
                  [(((rrow wy wx gm v gyn gxn g lid.val i.val * J + rcol wx gn v gxn g lid.val j.val : Nat) : Int),
                    entry A B J K (rrow wy wx gm v gyn gxn g lid.val i.val) (rcol wx gn v gxn g lid.val j.val) K)]
                else [] := by
      funext g
      rw [Lemmas.evalGroup_reg wy wx gm gn kv v hv hkv]
      show List.filterMap (Write.realAt (R := R) (outs := [Ty.real]) 0) (List.flatMap _ _) = _
      simp only [List.filterMap_flatMap]
      refine List.flatMap_congr fun lid _ => List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => ?_
      split <;> simp [Write.realAt, Var.idx]
    rw [hgrp, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product, Lemmas.flatMap_flatMap_product]
    refine Stores.Lemmas.independent_flatMap_ite _
      (((List.nodup_range.product (List.nodup_finRange _)).product (List.nodup_finRange _)).product
        (List.nodup_finRange _)) _ _ _ ?_
    intro p hp q hq hcp hcq hd
    have hp' := List.mem_range.mp (List.mem_product.mp (List.mem_product.mp (List.mem_product.mp hp).1).1).1
    have hq' := List.mem_range.mp (List.mem_product.mp (List.mem_product.mp (List.mem_product.mp hq).1).1).1
    obtain ⟨h1, h2, h3, h4⟩ := Lemmas.reg_dest_inj wy wx gm gn v J gyn gxn hv hp' hq' p.1.1.2.isLt q.1.1.2.isLt
      hcp.2 hcq.2 (Int.ofNat.inj hd)
    exact Prod.ext (Prod.ext (Prod.ext h1 (Fin.ext h2)) h3) h4

/-! ### Every entry of the product is stored -/

/-- Every position of the tile of a group is the position of an entry of a work item. -/
theorem Lemmas.regRow_surj (wy v gm r : Nat) (hv : 0 < v) (hr : r < wy * (gm * v)) :
    ∃ ty m, ty < wy ∧ m < gm * v ∧ regRow wy v ty m = r := by
  have hwy : 0 < wy := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hr)
  have hq : r / v < wy * gm := Nat.div_lt_of_lt_mul (by rw [show v * (wy * gm) = wy * (gm * v) by ring]; exact hr)
  have hmq : r / v / wy < gm := Nat.div_lt_of_lt_mul hq
  have hc := Nat.mod_lt r hv
  refine ⟨r / v % wy, r / v / wy * v + r % v, Nat.mod_lt _ hwy, Lemmas.slot_lt hmq hc, ?_⟩
  have e1 : (r / v / wy * v + r % v) / v = r / v / wy := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hv, Nat.div_eq_of_lt hc, Nat.zero_add]
  have e2 : (r / v / wy * v + r % v) % v = r % v := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  unfold regRow
  rw [e1, e2]
  have h1 := Nat.div_add_mod (r / v) wy
  have h2 := Nat.div_add_mod r v
  calc r / v % wy * v + (r / v / wy * (v * wy) + r % v)
      = (wy * (r / v / wy) + r / v % wy) * v + r % v := by ring
    _ = r := by rw [h1, Nat.mul_comm]; exact h2

/-- **Every position of the product inside the grid is the output of an entry of a work item of a group.** -/
theorem Lemmas.reg_dest_surj (wy wx gm gn v gyn gxn i j : Nat) (hv : 0 < v)
    (hi : i < gyn * (wy * (gm * v))) (hj : j < gxn * (wx * (gn * v))) :
    ∃ (g lid : Nat) (m : Fin (gm * v)) (n : Fin (gn * v)), g < gyn * gxn ∧ lid < wy * wx ∧
      rrow wy wx gm v gyn gxn g lid m.val = i ∧ rcol wx gn v gxn g lid n.val = j := by
  have hbm : 0 < wy * (gm * v) := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have hbn : 0 < wx * (gn * v) := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
  have hgy : i / (wy * (gm * v)) < gyn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
  have hgx : j / (wx * (gn * v)) < gxn := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)
  obtain ⟨ty, m, hty, hm, hrr⟩ := Lemmas.regRow_surj wy v gm (i % (wy * (gm * v))) hv (Nat.mod_lt _ hbm)
  obtain ⟨tx, n, htx, hn, hrc⟩ := Lemmas.regRow_surj wx v gn (j % (wx * (gn * v))) hv (Nat.mod_lt _ hbn)
  refine ⟨i / (wy * (gm * v)) * gxn + j / (wx * (gn * v)), ty * wx + tx, ⟨m, hm⟩, ⟨n, hn⟩,
    Lemmas.slot_lt hgy hgx, Lemmas.slot_lt hty htx, ?_, ?_⟩
  · have e1 : gy gyn gxn (i / (wy * (gm * v)) * gxn + j / (wx * (gn * v))) = i / (wy * (gm * v)) := by
      unfold gy
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hgx), Nat.div_eq_of_lt hgx,
        Nat.zero_add, Nat.mod_eq_of_lt hgy]
    have e2 : wty wy wx (ty * wx + tx) = ty := by
      unfold wty
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) htx), Nat.div_eq_of_lt htx,
        Nat.zero_add, Nat.mod_eq_of_lt hty]
    unfold rrow
    rw [e1, e2, hrr]
    exact Nat.div_add_mod' i _
  · have e1 : gx gxn (i / (wy * (gm * v)) * gxn + j / (wx * (gn * v))) = j / (wx * (gn * v)) := by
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

/-- **The launch stores every entry of the product**: for a position `(i, j)` of the product inside the grid of
groups, the store of `Gemm.entry A B J K i j K` (the fold of its `K` terms) at `i * J + j` is one of the stores of
the launch to the output. -/
theorem Lemmas.reg_store_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (I J K gyn gxn : Nat)
    (A B : BufView R .real) (i j : Nat) (hi : i < I) (hj : j < J) (hgi : i < gyn * (wy * (gm * v)))
    (hgj : j < gxn * (wx * (gn * v))) :
    ((((i * J + j : Nat)) : Int), entry A B J K i j K)
      ∈ (gemmReg wy wx gm gn kv v).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ()))
          [gyn, gxn] 0 := by
  obtain ⟨g, lid, m, n, hg, hl, hr, hc⟩ := Lemmas.reg_dest_surj wy wx gm gn v gyn gxn i j hv hgi hgj
  unfold Kernel.outStores Kernel.stores
  refine List.mem_filterMap.mpr
    ⟨{ τ := .real, target := .here, idx := ((i * J + j : Nat) : Int), val := entry A B J K i j K }, ?_, ?_⟩
  rotate_left
  · simp [Write.realAt, Var.idx]
  refine List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, ?_⟩
  rw [Lemmas.evalGroup_reg wy wx gm gn kv v hv hkv]
  refine List.mem_flatMap.mpr ⟨⟨lid, hl⟩, List.mem_finRange _, List.mem_flatMap.mpr ⟨m, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨n, List.mem_finRange _, ?_⟩⟩⟩
  simp only [hr, hc, hi, hj, and_self, ↓reduceIte]
  exact List.mem_singleton.mpr rfl

end Gemm

end NumLean.KernelLang
