module

public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.Internal.GemmTiled
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.IR.WPLemmas

/-!
# The arithmetic of the tiles of the register-blocked products

The lemmas about the specification side of `Lib/Gemm.lean` that the register-blocked product of a batch
(`gemmRegB`, `Lib/Internal/GemmRegB.lean`) stands on, in the namespace `Gemm.Lemmas`:

* `entry_real`: over `ℝ` the fold `Gemm.entry` is the sum of the terms in the order of `k`;
* `regRow_lt`, `regCol_lt`, `slot_lt`: an entry of a work item is inside the tile of its group, a slot inside its
  array;
* `regRow_inj`, `regRow_surj`: the position of an entry in the tile of its group determines the work item's row and
  the entry, and every position of the tile is one;
* `vcomp_tile`: a component of a vector load;
* `tile_lt`, `tiles_cover`: a tile of `k` that the loop runs starts inside `K`, and after all of them the folds
  have their `K` terms;
* `eq_iff_of_eq`: rewriting one side of an equation.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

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

/-- Two sides that are equal: an equation with one is an equation with the other. -/
theorem Lemmas.eq_iff_of_eq {α : Type} {w a b : α} (h : a = b) : (w = a ↔ w = b) := by rw [h]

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

/-- The position of an entry in the tile of its group determines the work item's row and the entry. -/
theorem Lemmas.regRow_inj {wy v ty m ty' m' : Nat} (hty : ty < wy) (hty' : ty' < wy) (hv : 0 < v)
    (h : regRow wy v ty m = regRow wy v ty' m') : ty = ty' ∧ m = m' := by
  have e : ∀ t k : Nat, regRow wy v t k = (k / v * wy + t) * v + k % v := by intro t k; unfold regRow; ring
  rw [e, e] at h
  obtain ⟨h1, h2⟩ := Lemmas.pos_inj (Nat.mod_lt _ hv) (Nat.mod_lt _ hv) h
  obtain ⟨h3, h4⟩ := Lemmas.pos_inj hty hty' h1
  exact ⟨h4, by rw [← Nat.div_add_mod m v, ← Nat.div_add_mod m' v, h3, h2]⟩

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

end Gemm

end NumLean.KernelLang
