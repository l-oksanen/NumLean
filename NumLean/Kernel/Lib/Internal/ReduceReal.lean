module

public import NumLean.Kernel.Lib.Internal.Reduce
public import NumLean.Kernel.Lib.Internal.ReduceN
public import NumLean.Kernel.Scatter.Internal.Relation

/-!
# The reductions over `ℝ`: the tree of the lane sums is the sum

Over `ℝ` the fixed tree of `Lib/Reduce.lean` is the sum of what it adds, whatever its shape:

* `Reduce.Lemmas.tree_eq_sum`: the halving tree over `2 ^ lg` lanes is the sum of the lanes;
* `laneSum_real`, `laneDot_real`: a lane is the sum of its entries (of its products);
* `sum_lanes`: **the lanes partition the entries**; hence `sum_laneSum`, `sum_laneDot`: the lane sums of a view
  add up to the sum of its entries (its dot product with another view);
* `sum_groups`: the values the groups store add up to the sum over all lanes;
* `laneSumF_real`, `sum_laneSumF`: the same for the lanes of a layout (`Lib/ReduceN.lean`): the lane sums add up to
  the sum of the entries at the positions of the layout.

With these, the two launches of `sumT` and `dotT` (`Lib/ReduceRun.lean`) are the sum and the dot product:
`Tests/Kernel/Lib/ReduceTheorems.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- A sum over `2 m` indices, by pairs. -/
theorem Lemmas.sum_range_two_mul (g : Nat → ℝ) : ∀ m : Nat,
    ∑ w ∈ Finset.range (2 * m), g w = ∑ u ∈ Finset.range m, (g (2 * u) + g (2 * u + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Lemmas.sum_range_two_mul g m, Finset.sum_range_succ]
    ring

/-- **The halving tree is the sum of its lanes** (over `ℝ`): after `k` levels the lane `v` holds the sum of the
`2 ^ k` lanes `v, v + 2 ^ (lg - k), …`. -/
theorem Lemmas.tree_eq_sum_aux (lg : Nat) (f : Nat → ℝ) : ∀ (k : Nat), k ≤ lg → ∀ v, v < 2 ^ (lg - k) →
    tree lg f k v = ∑ u ∈ Finset.range (2 ^ k), f (v + u * 2 ^ (lg - k))
  | 0, _, v, _ => by simp [tree]
  | k + 1, hk, v, hv => by
    have hs : lg - (k + 1) = lg - 1 - k := by omega
    have h2 : 2 ^ (lg - k) = 2 * 2 ^ (lg - 1 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [hs] at hv
    show (if v < 2 ^ (lg - 1 - k) then tree lg f k v + tree lg f k (v + 2 ^ (lg - 1 - k)) else tree lg f k v) = _
    rw [ite_eq_left hv, Lemmas.tree_eq_sum_aux lg f k (by omega) v (by omega),
      Lemmas.tree_eq_sum_aux lg f k (by omega) (v + 2 ^ (lg - 1 - k)) (by omega), hs, Nat.pow_succ',
      Lemmas.sum_range_two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h2]
    congr 2 <;> ring

/-- **The halving tree is the sum of the lanes** (over `ℝ`). -/
theorem Lemmas.tree_eq_sum (lg : Nat) (f : Nat → ℝ) : tree lg f lg 0 = ∑ v ∈ Finset.range (2 ^ lg), f v := by
  rw [Lemmas.tree_eq_sum_aux lg f lg (Nat.le_refl _) 0 (by simp)]
  simp

/-- A sum over `G L` indices, by `G` blocks of `L`. -/
theorem Lemmas.sum_range_mul (h : Nat → ℝ) (L : Nat) : ∀ G : Nat,
    ∑ g ∈ Finset.range G, ∑ v ∈ Finset.range L, h (g * L + v) = ∑ p ∈ Finset.range (G * L), h p
  | 0 => by simp
  | G + 1 => by
    rw [Finset.sum_range_succ, Lemmas.sum_range_mul h L G, Nat.succ_mul, Finset.sum_range_add]

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]

/-- The number of entries of a lane, for natural numbers. -/
theorem Lemmas.laneCount_nat (n P p : Nat) (hp : p < P) :
    laneCount (n : Int) (P : Int) (p : Int) = (n + P - 1 - p) / P := by
  unfold laneCount
  have : ((n : Int) - (p : Int) + (P : Int) - 1) = ((n + P - 1 - p : Nat) : Int) := by omega
  rw [this, ← Int.ofNat_tdiv, Int.toNat_natCast]

/-- A read beyond the view is zero. -/
theorem Lemmas.read_of_le (x : BufView ℝ .real) (i : Nat) (h : x.size ≤ i) : x.read (i : Int) = 0 := by
  unfold BufView.read
  rw [ite_eq_right (by simp; omega)]
  rfl

/-- **The sum of a lane** over `ℝ`. -/
theorem Lemmas.laneSum_real (x : BufView ℝ .real) (n P p : Int) :
    laneSum x n P p = ∑ j ∈ Finset.range (laneCount n P p), x.read (p + (j : Int) * P) := by
  unfold laneSum
  rw [NumLean.KernelLang.Lemmas.forLoop_acc, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add]
  simp

/-- **The dot product of a lane** over `ℝ`. -/
theorem Lemmas.laneDot_real (x y : BufView ℝ .real) (n P p : Int) :
    laneDot x y n P p
      = ∑ j ∈ Finset.range (laneCount n P p), x.read (p + (j : Int) * P) * y.read (p + (j : Int) * P) := by
  unfold laneDot
  have : (fun (i : Int) (acc : ℝ) => ROps.fma (x.read (p + i * P)) (y.read (p + i * P)) acc)
      = fun i acc => acc + x.read (p + i * P) * y.read (p + i * P) := by
    funext i acc; show _ * _ + _ = _; ring
  rw [this, NumLean.KernelLang.Lemmas.forLoop_acc, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add]
  simp

/-- **The lanes partition the entries**: the sums over the `P` lanes `p, p + P, …` of a function that is zero
from `n` on add up to its sum over the `n` entries. -/
theorem Lemmas.sum_lanes (r : Nat → ℝ) (n P : Nat) (hP : 0 < P) (hr : ∀ i, n ≤ i → r i = 0) :
    ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range ((n + P - 1 - p) / P), r (p + j * P) = ∑ i ∈ Finset.range n, r i := by
  -- every lane has at most `M` entries, and `M P` positions hold all entries
  let M := (n + P - 1) / P + 1
  have hMP : n ≤ M * P := by
    have h1 := Nat.div_add_mod (n + P - 1) P
    have h2 := Nat.mod_lt (n + P - 1) hP
    show n ≤ ((n + P - 1) / P + 1) * P
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hlane : ∀ p ∈ Finset.range P, ∑ j ∈ Finset.range ((n + P - 1 - p) / P), r (p + j * P)
      = ∑ j ∈ Finset.range M, r (j * P + p) := by
    intro p hp
    have hp' : p < P := Finset.mem_range.mp hp
    have hle : (n + P - 1 - p) / P ≤ M := Nat.le_succ_of_le (Nat.div_le_div_right (by omega))
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hle) (fun j _ hj => ?_)]
    · exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
    · -- beyond the lane the entries are beyond `n`
      have hj' : (n + P - 1 - p) / P ≤ j := by simpa using hj
      refine hr _ ?_
      have h1 := Nat.div_add_mod (n + P - 1 - p) P
      have h2 := Nat.mod_lt (n + P - 1 - p) hP
      have h3 : (n + P - 1 - p) / P * P ≤ j * P := Nat.mul_le_mul_right _ hj'
      rw [Nat.mul_comm] at h1
      omega
  rw [Finset.sum_congr rfl hlane, Finset.sum_comm, Lemmas.sum_range_mul]
  exact (Finset.sum_subset (Finset.range_subset_range.mpr hMP) (fun i _ hi => hr i (by simpa using hi))).symm

/-- **The lane sums of a view add up to the sum of its entries** (over `ℝ`). -/
theorem Lemmas.sum_laneSum (x : BufView ℝ .real) (n P : Nat) (hP : 0 < P) (hsz : x.size = n) :
    ∑ p ∈ Finset.range P, laneSum x (n : Int) (P : Int) (p : Int) = ∑ i ∈ Finset.range n, x.get i := by
  have h1 : ∀ p ∈ Finset.range P, laneSum x (n : Int) (P : Int) (p : Int)
      = ∑ j ∈ Finset.range ((n + P - 1 - p) / P), x.read ((p + j * P : Nat) : Int) := by
    intro p hp
    rw [Lemmas.laneSum_real, Lemmas.laneCount_nat n P p (Finset.mem_range.mp hp)]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rfl
  rw [Finset.sum_congr rfl h1, Lemmas.sum_lanes (fun i => x.read (i : Int)) n P hP
    (fun i hi => Lemmas.read_of_le x i (by omega))]
  exact Finset.sum_congr rfl fun i hi =>
    BufView.Lemmas.read_natCast x i (by rw [hsz]; exact Finset.mem_range.mp hi)

/-- **The lane dot products of two views add up to their dot product** (over `ℝ`). -/
theorem Lemmas.sum_laneDot (x y : BufView ℝ .real) (n P : Nat) (hP : 0 < P) (hx : x.size = n) (hy : y.size = n) :
    ∑ p ∈ Finset.range P, laneDot x y (n : Int) (P : Int) (p : Int)
      = ∑ i ∈ Finset.range n, x.get i * y.get i := by
  have h1 : ∀ p ∈ Finset.range P, laneDot x y (n : Int) (P : Int) (p : Int)
      = ∑ j ∈ Finset.range ((n + P - 1 - p) / P),
          x.read ((p + j * P : Nat) : Int) * y.read ((p + j * P : Nat) : Int) := by
    intro p hp
    rw [Lemmas.laneDot_real, Lemmas.laneCount_nat n P p (Finset.mem_range.mp hp)]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rfl
  rw [Finset.sum_congr rfl h1, Lemmas.sum_lanes (fun i => x.read (i : Int) * y.read (i : Int)) n P hP
    (fun i hi => by show x.read (i : Int) * y.read (i : Int) = 0; rw [Lemmas.read_of_le x i (by omega)]; ring)]
  exact Finset.sum_congr rfl fun i hi => by
    show x.read (i : Int) * y.read (i : Int) = _
    rw [BufView.Lemmas.read_natCast x i (by rw [hx]; exact Finset.mem_range.mp hi),
      BufView.Lemmas.read_natCast y i (by rw [hy]; exact Finset.mem_range.mp hi)]

/-- **The partial values of the groups add up to the sum over all lanes** (over `ℝ`): the value a group stores,
the tree over its lanes, summed over the `G` groups. -/
theorem Lemmas.sum_groups (lg : Nat) (h : Int → ℝ) (G : Nat) :
    ∑ g ∈ Finset.range G, tree lg (fun v => h ((g : Int) * 2 ^ lg + (v : Int))) lg 0
      = ∑ p ∈ Finset.range (G * 2 ^ lg), h (p : Int) := by
  rw [← Lemmas.sum_range_mul (fun p => h (p : Int)) (2 ^ lg) G]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Lemmas.tree_eq_sum]
  exact Finset.sum_congr rfl fun v _ => by push_cast; rfl

/-- **The sum of a lane of a layout** over `ℝ`. -/
theorem Lemmas.laneSumF_real (x : BufView ℝ .real) (F : Int → Int) (n P p : Int) :
    laneSumF x F n P p = ∑ j ∈ Finset.range (laneCount n P p), x.read (F (p + (j : Int) * P)) := by
  unfold laneSumF
  rw [NumLean.KernelLang.Lemmas.forLoop_acc, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add]
  simp

/-- **The lane sums of a layout add up to the sum of its entries** (over `ℝ`): the entries at the positions
`F 0, …, F (n - 1)` of `x`. -/
theorem Lemmas.sum_laneSumF (x : BufView ℝ .real) (F : Int → Int) (n P : Nat) (hP : 0 < P) :
    ∑ p ∈ Finset.range P, laneSumF x F (n : Int) (P : Int) (p : Int) = ∑ i ∈ Finset.range n, x.read (F (i : Int)) := by
  -- the entries of the lanes are below `n`: beyond it nothing is read
  have h1 : ∀ p ∈ Finset.range P, laneSumF x F (n : Int) (P : Int) (p : Int)
      = ∑ j ∈ Finset.range ((n + P - 1 - p) / P),
          (fun i : Nat => if i < n then x.read (F (i : Int)) else 0) (p + j * P) := by
    intro p hp
    have hp' : p < P := Finset.mem_range.mp hp
    rw [Lemmas.laneSumF_real, Lemmas.laneCount_nat n P p hp']
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < (n + P - 1 - p) / P := Finset.mem_range.mp hj
    have hlt : p + j * P < n := by
      have h2 := Nat.div_mul_le_self (n + P - 1 - p) P
      have h3 : (j + 1) * P ≤ (n + P - 1 - p) / P * P := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
    show _ = if p + j * P < n then x.read (F ((p + j * P : Nat) : Int)) else 0
    rw [ite_eq_left hlt]
    push_cast
    rfl
  have h2 := Lemmas.sum_lanes (fun i : Nat => if i < n then x.read (F (i : Int)) else 0) n P hP
    (fun i hi => by simp; omega)
  rw [Finset.sum_congr rfl h1]
  exact h2.trans (Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi])

omit [SmallTensorOps ℝ Rt] in
/-- **The lanes partition the row-major positions**: the terms `T (p + j P)` of the `P` lanes, each over its
positions below `n`, add up to the sum of `T` over the `n` positions. -/
theorem Lemmas.sum_laneT (T : Int → ℝ) (n P : Nat) (hP : 0 < P) :
    ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range (laneCount (n : Int) (P : Int) (p : Int)), T ((p : Int) + (j : Int) * (P : Int))
      = ∑ i ∈ Finset.range n, T (i : Int) := by
  have h1 : ∀ p ∈ Finset.range P,
      ∑ j ∈ Finset.range (laneCount (n : Int) (P : Int) (p : Int)), T ((p : Int) + (j : Int) * (P : Int))
      = ∑ j ∈ Finset.range ((n + P - 1 - p) / P), (fun i : Nat => if i < n then T (i : Int) else 0) (p + j * P) := by
    intro p hp
    have hp' : p < P := Finset.mem_range.mp hp
    rw [Lemmas.laneCount_nat n P p hp']
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < (n + P - 1 - p) / P := Finset.mem_range.mp hj
    have hlt : p + j * P < n := by
      have h2 := Nat.div_mul_le_self (n + P - 1 - p) P
      have h3 : (j + 1) * P ≤ (n + P - 1 - p) / P * P := Nat.mul_le_mul_right _ hj'
      rw [Nat.add_mul, Nat.one_mul] at h3
      omega
    show _ = if p + j * P < n then T ((p + j * P : Nat) : Int) else 0
    rw [ite_eq_left hlt]
    push_cast
    rfl
  have h2 := Lemmas.sum_lanes (fun i : Nat => if i < n then T (i : Int) else 0) n P hP (fun i hi => by simp; omega)
  rw [Finset.sum_congr rfl h1]
  exact h2.trans (Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi])

/-- **The dot product of a lane of two layouts** over `ℝ`. -/
theorem Lemmas.laneDotF_real (x y : BufView ℝ .real) (Fx Fy : Int → Int) (n P p : Int) :
    laneDotF x y Fx Fy n P p
      = ∑ j ∈ Finset.range (laneCount n P p), x.read (Fx (p + (j : Int) * P)) * y.read (Fy (p + (j : Int) * P)) := by
  unfold laneDotF
  have : (fun (i : Int) (acc : ℝ) => ROps.fma (x.read (Fx (p + i * P))) (y.read (Fy (p + i * P))) acc)
      = fun i acc => acc + x.read (Fx (p + i * P)) * y.read (Fy (p + i * P)) := by
    funext i acc; show _ * _ + _ = _; ring
  rw [this, NumLean.KernelLang.Lemmas.forLoop_acc, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add]
  simp

/-- **The lane dot products of two layouts add up to the dot product of their entries** (over `ℝ`). -/
theorem Lemmas.sum_laneDotF (x y : BufView ℝ .real) (Fx Fy : Int → Int) (n P : Nat) (hP : 0 < P) :
    ∑ p ∈ Finset.range P, laneDotF x y Fx Fy (n : Int) (P : Int) (p : Int)
      = ∑ i ∈ Finset.range n, x.read (Fx (i : Int)) * y.read (Fy (i : Int)) := by
  rw [← Lemmas.sum_laneT (fun e => x.read (Fx e) * y.read (Fy e)) n P hP]
  exact Finset.sum_congr rfl fun p _ => Lemmas.laneDotF_real x y Fx Fy _ _ _

/-- **A lane of a row of a matrix-vector product** over `ℝ`. -/
theorem Lemmas.rowLane_real (A x : BufView ℝ .real) (F : Int → Int) (K L row v : Int) :
    rowLane A x F K L row v
      = ∑ j ∈ Finset.range (laneCount K L v), A.read (F (row * K + (v + (j : Int) * L))) * x.read (v + (j : Int) * L) := by
  unfold rowLane
  have : (fun (i : Int) (acc : ℝ) => ROps.fma (A.read (F (row * K + (v + i * L)))) (x.read (v + i * L)) acc)
      = fun i acc => acc + A.read (F (row * K + (v + i * L))) * x.read (v + i * L) := by
    funext i acc; show _ * _ + _ = _; ring
  rw [this, NumLean.KernelLang.Lemmas.forLoop_acc, NumLean.KernelLang.Lemmas.accSum_eq_sum, zero_add]
  simp

/-- **The lanes of a row add up to the row of the product** (over `ℝ`): `∑ₖ A[F (row K + k)] * x[k]`. -/
theorem Lemmas.sum_rowLane (A x : BufView ℝ .real) (F : Int → Int) (K L : Nat) (hL : 0 < L) (row : Int) :
    ∑ v ∈ Finset.range L, rowLane A x F (K : Int) (L : Int) row (v : Int)
      = ∑ k ∈ Finset.range K, A.read (F (row * (K : Int) + (k : Int))) * x.read (k : Int) := by
  rw [← Lemmas.sum_laneT (fun k => A.read (F (row * (K : Int) + k)) * x.read k) K L hL]
  exact Finset.sum_congr rfl fun v _ => Lemmas.rowLane_real A x F _ _ _ _

end Reduce

end NumLean.KernelLang
