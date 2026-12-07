/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Reduce.Real

/-!
# Reductions over `ℝ`: the tree of the lane sums is the sum

Over `ℝ` the fixed tree of `Lib/Reduce.lean` is the sum of what it adds, whatever its shape. The theorems are in
the namespace `Reduce.Lemmas`, proved in `Lib/Internal/Reduce/Real.lean`:

* `tree_eq_sum`: the halving tree over `2 ^ lg` lanes is the sum of the lanes;
* `laneSum_real`: a lane is the sum of its entries; `sum_laneSum`: the lane sums of a view add up to the sum of its
  entries;
* `laneSumF_real`, `laneDotF_real`, `rowLane_real`, and `sum_laneSumF`, `sum_laneDotF`, `sum_rowLane`: the same for
  the lanes read through a layout (`Lib/Reduce/Lanes.lean`), by `sum_laneT` (the lanes partition the row-major
  positions);
* `sum_groups`: the values the groups store add up to the sum over all lanes;
* `laneCount_nat`, `sum_range_mul`: the number of entries of a lane for natural numbers, and a sum by blocks.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- **The halving tree is the sum of the lanes** (over `ℝ`). -/
theorem Lemmas.tree_eq_sum (lg : Nat) (f : Nat → ℝ) : tree lg f lg 0 = ∑ v ∈ Finset.range (2 ^ lg), f v :=
  Internal.tree_eq_sum lg f

/-- A sum over `G L` indices, by `G` blocks of `L`. -/
theorem Lemmas.sum_range_mul (h : Nat → ℝ) (L : Nat) : ∀ G : Nat,
    ∑ g ∈ Finset.range G, ∑ v ∈ Finset.range L, h (g * L + v) = ∑ p ∈ Finset.range (G * L), h p :=
  Internal.sum_range_mul h L

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt]

/-- The number of entries of a lane, for natural numbers. -/
theorem Lemmas.laneCount_nat (n P p : Nat) (hp : p < P) :
    laneCount (n : Int) (P : Int) (p : Int) = (n + P - 1 - p) / P :=
  Internal.laneCount_nat n P p hp

/-- **The sum of a lane** over `ℝ`. -/
theorem Lemmas.laneSum_real (x : BufView ℝ .real) (n P p : Int) :
    laneSum x n P p = ∑ j ∈ Finset.range (laneCount n P p), x.read (p + (j : Int) * P) :=
  Internal.laneSum_real x n P p

/-- **The lane sums of a view add up to the sum of its entries** (over `ℝ`). -/
theorem Lemmas.sum_laneSum (x : BufView ℝ .real) (n P : Nat) (hP : 0 < P) (hsz : x.size = n) :
    ∑ p ∈ Finset.range P, laneSum x (n : Int) (P : Int) (p : Int) = ∑ i ∈ Finset.range n, x.get i :=
  Internal.sum_laneSum x n P hP hsz

/-- **The partial values of the groups add up to the sum over all lanes** (over `ℝ`): the value a group stores,
the tree over its lanes, summed over the `G` groups. -/
theorem Lemmas.sum_groups (lg : Nat) (h : Int → ℝ) (G : Nat) :
    ∑ g ∈ Finset.range G, tree lg (fun v => h ((g : Int) * 2 ^ lg + (v : Int))) lg 0
      = ∑ p ∈ Finset.range (G * 2 ^ lg), h (p : Int) :=
  Internal.sum_groups lg h G

/-- **The sum of a lane of a layout** over `ℝ`. -/
theorem Lemmas.laneSumF_real (x : BufView ℝ .real) (F : Int → Int) (n P p : Int) :
    laneSumF x F n P p = ∑ j ∈ Finset.range (laneCount n P p), x.read (F (p + (j : Int) * P)) :=
  Internal.laneSumF_real x F n P p

/-- **The lane sums of a layout add up to the sum of its entries** (over `ℝ`): the entries at the positions
`F 0, …, F (n - 1)` of `x`. -/
theorem Lemmas.sum_laneSumF (x : BufView ℝ .real) (F : Int → Int) (n P : Nat) (hP : 0 < P) :
    ∑ p ∈ Finset.range P, laneSumF x F (n : Int) (P : Int) (p : Int) = ∑ i ∈ Finset.range n, x.read (F (i : Int)) :=
  Internal.sum_laneSumF x F n P hP

omit [SmallTensorOps ℝ Rt] in
/-- **The lanes partition the row-major positions**: the terms `T (p + j P)` of the `P` lanes, each over its
positions below `n`, add up to the sum of `T` over the `n` positions. -/
theorem Lemmas.sum_laneT (T : Int → ℝ) (n P : Nat) (hP : 0 < P) :
    ∑ p ∈ Finset.range P, ∑ j ∈ Finset.range (laneCount (n : Int) (P : Int) (p : Int)), T ((p : Int) + (j : Int) * (P : Int))
      = ∑ i ∈ Finset.range n, T (i : Int) :=
  Internal.sum_laneT T n P hP

/-- **The dot product of a lane of two layouts** over `ℝ`. -/
theorem Lemmas.laneDotF_real (x y : BufView ℝ .real) (Fx Fy : Int → Int) (n P p : Int) :
    laneDotF x y Fx Fy n P p
      = ∑ j ∈ Finset.range (laneCount n P p), x.read (Fx (p + (j : Int) * P)) * y.read (Fy (p + (j : Int) * P)) :=
  Internal.laneDotF_real x y Fx Fy n P p

/-- **The lane dot products of two layouts add up to the dot product of their entries** (over `ℝ`). -/
theorem Lemmas.sum_laneDotF (x y : BufView ℝ .real) (Fx Fy : Int → Int) (n P : Nat) (hP : 0 < P) :
    ∑ p ∈ Finset.range P, laneDotF x y Fx Fy (n : Int) (P : Int) (p : Int)
      = ∑ i ∈ Finset.range n, x.read (Fx (i : Int)) * y.read (Fy (i : Int)) :=
  Internal.sum_laneDotF x y Fx Fy n P hP

/-- **A lane of a row of a matrix-vector product** over `ℝ`. -/
theorem Lemmas.rowLane_real (A x : BufView ℝ .real) (F : Int → Int) (K L row v : Int) :
    rowLane A x F K L row v
      = ∑ j ∈ Finset.range (laneCount K L v), A.read (F (row * K + (v + (j : Int) * L))) * x.read (v + (j : Int) * L) :=
  Internal.rowLane_real A x F K L row v

/-- **The lanes of a row add up to the row of the product** (over `ℝ`): `∑ₖ A[F (row K + k)] * x[k]`. -/
theorem Lemmas.sum_rowLane (A x : BufView ℝ .real) (F : Int → Int) (K L : Nat) (hL : 0 < L) (row : Int) :
    ∑ v ∈ Finset.range L, rowLane A x F (K : Int) (L : Int) row (v : Int)
      = ∑ k ∈ Finset.range K, A.read (F (row * (K : Int) + (k : Int))) * x.read (k : Int) :=
  Internal.sum_rowLane A x F K L hL row

end Reduce

end NumLean.KernelLang
