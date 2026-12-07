/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Reduce.Lanes

/-!
# Reductions on a device: what the lanes through layouts compute

The theorems about `sumLanesN`, `dotLanesN`, `gemvLanesN` and `gemvLanesAN` (`Lib/Reduce/Lanes.lean`), in the
namespace `Reduce.Lemmas`, proved in `Lib/Internal/Reduce/Lanes.lean`; `f` are the integer parameters
(`Env.ints`):

* `sumN_group`, `dotN_group`, `gemvN_group`, `gemvAN_group`: **what a group stores**, in every model: one value, at
  its own index `g`: the halving tree `Reduce.tree` over the values of its lanes (`Reduce.laneSumF`, `laneDotF`,
  `rowLane`, read at the positions `Axes.posZ` of the layout; for `gemvLanesAN`, `alpha` times the tree over
  `Reduce.rowLaneX`); and in every step its stores to the shared array go to different locations;
* `outStores_sumN`, `outStores_dotN`, `outStores_gemvN`, `outStores_gemvAN`: the stores of a launch: for every
  group `g`, its value at `(g : Int)`;
* `sumN_independent`, `dotN_independent`, `gemvN_independent`, `gemvAN_independent`: the launch is independent,
  the proposition that `Kernel.run` demands;
* `rowLaneX_eq`: a lane that reads `x` through a layout is `Reduce.rowLane` of a row-major copy with the same
  entries.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A group of `sumLanesN`**: its stores to the shared array go to different locations in every step, and it
stores one value to the output, at the index of the group: the halving tree over the lane sums of its `2 ^ lg`
lanes, each the sum of the entries of the layout at its row-major positions. In every model. -/
theorem Lemmas.sumN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G g : Nat) :
    (sumLanesN lg r).body.RaceFree (R := R) (sumLanesN lg r).groupSize [G]
      (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () (sumLanesN lg r).initState ∧
    (sumLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.sumN_group lg r n P f x G g

/-- The stores of a launch of `sumLanesN` to the output: for every group, its sum at its index. -/
theorem Lemmas.outStores_sumN (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G : Nat) :
    (sumLanesN lg r).outStores (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0) :=
  Internal.outStores_sumN lg r n P f x G

/-- **The launch of `sumLanesN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Lemmas.sumN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R .real) (G m : Nat) :
    (sumLanesN lg r).Independent (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] m :=
  Internal.sumN_independent lg r n P f x G m

/-- **A group of `dotLanesN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.dotN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G g : Nat) :
    (dotLanesN lg r).body.RaceFree (R := R) (dotLanesN lg r).groupSize [G]
      (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () (dotLanesN lg r).initState ∧
    (dotLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
             ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.dotN_group lg r n P f x y G g

/-- The stores of a launch of `dotLanesN` to the output: for every group, its value at its index. -/
theorem Lemmas.outStores_dotN (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G : Nat) :
    (dotLanesN lg r).outStores (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
            ((g : Int) * 2 ^ lg + (v : Int))) lg 0) :=
  Internal.outStores_dotN lg r n P f x y G

/-- **The launch of `dotLanesN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Lemmas.dotN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R .real) (G m : Nat) :
    (dotLanesN lg r).Independent (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] m :=
  Internal.dotN_independent lg r n P f x y G m

/-- **A group of `gemvLanesN`**: the row of its index: it stores, there, the halving tree over the lanes of the
row. In every model. -/
theorem Lemmas.gemvN_group (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G g : Nat) :
    (gemvLanesN lg r).body.RaceFree (R := R) (gemvLanesN lg r).groupSize [G]
      (K, Env.ints f (3 * r + 1)) (A, (x, ())) g () (gemvLanesN lg r).initState ∧
    (gemvLanesN lg r).evalGroup (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] :=
  Internal.gemvN_group lg r K f A x G g

/-- The stores of a launch of `gemvLanesN` to the output: for every row, its value at its index. -/
theorem Lemmas.outStores_gemvN (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G : Nat) :
    (gemvLanesN lg r).outStores (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), tree lg (fun v => rowLane A x (Axes.posZ f r 0 (2 * r)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) :=
  Internal.outStores_gemvN lg r K f A x G

/-- **The launch of `gemvLanesN` is independent**, for every input, layout, number of rows and output size. -/
theorem Lemmas.gemvN_independent (lg r : Nat) (K : Int) (f : Nat → Int) (A x : BufView R .real) (G m : Nat) :
    (gemvLanesN lg r).Independent (R := R) (K, Env.ints f (3 * r + 1)) (A, (x, ())) [G] m :=
  Internal.gemvN_independent lg r K f A x G m

/-- **A group of `gemvLanesAN`**: the row of its index: it stores, there, `alpha` times the halving tree over the
lanes of the row. In every model. -/
theorem Lemmas.gemvAN_group (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G g : Nat) :
    (gemvLanesAN lg ra rx).body.RaceFree (R := R) (gemvLanesAN lg ra rx).groupSize [G]
      (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () (gemvLanesAN lg ra rx).initState ∧
    (gemvLanesAN lg ra rx).evalGroup (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := alpha * tree lg (fun v => rowLaneX A x (Axes.posZ f ra 0 (2 * ra))
             (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0 }] :=
  Internal.gemvAN_group lg ra rx K alpha f A x G g

/-- The stores of a launch of `gemvLanesAN` to the output: for every row, `alpha` times its value at its index. -/
theorem Lemmas.outStores_gemvAN (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G : Nat) :
    (gemvLanesAN lg ra rx).outStores (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), alpha * tree lg (fun v => rowLaneX A x (Axes.posZ f ra 0 (2 * ra))
            (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) :=
  Internal.outStores_gemvAN lg ra rx K alpha f A x G

/-- **The launch of `gemvLanesAN` is independent**, for every input, layouts, number of rows and output size. -/
theorem Lemmas.gemvAN_independent (lg ra rx : Nat) (K : Int) (alpha : R) (f : Nat → Int) (A x : BufView R .real)
    (G m : Nat) :
    (gemvLanesAN lg ra rx).Independent (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) [G]
      m :=
  Internal.gemvAN_independent lg ra rx K alpha f A x G m

/-- **A lane that reads `x` through a layout is the lane of a row-major copy** `x'` with the same entries:
`x[Fx k] = x'[k]` for the columns `k` below `K`. -/
theorem Lemmas.rowLaneX_eq (A x x' : BufView R .real) (FA Fx : Int → Int) (K L : Nat) (row : Int) (v : Nat)
    (hv : v < L) (hx : ∀ k : Nat, k < K → x.read (Fx (k : Int)) = x'.read (k : Int)) :
    rowLaneX A x FA Fx (K : Int) (L : Int) row (v : Int) = rowLane A x' FA (K : Int) (L : Int) row (v : Int) :=
  Internal.rowLaneX_eq A x x' FA Fx K L row v hv hx

end Reduce

end NumLean.KernelLang
