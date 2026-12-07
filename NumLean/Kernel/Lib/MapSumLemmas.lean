/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.MapSum

/-!
# The sum of an element-wise map by lanes: what it computes

The theorems about `MapExpr.sumLanesN` (`Lib/MapSum.lean`), in the namespace `MapExpr.Lemmas`, proved in
`Lib/Internal/MapSum.lean`, each in every model:

* `sumLanesN_group`, `outStores_sumLanesN`: a group of `sumLanesN k lg r` stores, at its index, the halving tree
  over its lanes, every lane the sum of the tree at the entries of the layout at its row-major positions
  (`MapExpr.laneMapSumF`, with `Axes.posZ` of the integers of the layout);
* `sumLanesN_independent`: the launch is independent, for every input, layout, grid and output size;
* `laneMapSumF_eq`: **a lane of the tree at the loads is the lane of a tensor that holds the tree's values**
  (`Reduce.laneSumF`): the same additions in the same order.
-/

@[expose] public section

namespace NumLean.MapExpr

open NumLean.KernelLang NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nparam : Nat}

variable (k : MapExpr R 1 nparam) (r : Nat) (n P : Int) (f : Nat → Int) (params : Fin nparam → R)

/-- **A group of `sumLanesN`**: its stores to the shared array go to different locations in every step, and it
stores, at its index, the halving tree over its lanes, every lane the sum of the tree at the entries of the layout
at its row-major positions. In every model. -/
theorem Lemmas.sumLanesN_group (lg : Nat) (x : BufView R .real) (G g : Nat) :
    (k.sumLanesN lg r).body.RaceFree (R := R) (k.sumLanesN lg r).groupSize [G] (k.sumParams r n P f params) (x, ()) g ()
      (k.sumLanesN lg r).initState ∧
    (k.sumLanesN lg r).evalGroup (R := R) (k.sumParams r n P f params) (x, ()) [G] g
      = [{ τ := .real, target := .here, idx := (g : Int),
           val := Reduce.tree lg (fun v => laneMapSumF k params x (Axes.posZ f r 0 (2 * r)) n P
             ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.sumLanesN_group k r n P f params lg x G g

/-- The stores of a launch of `sumLanesN` to the output: for every group, its sum at its index. -/
theorem Lemmas.outStores_sumLanesN (lg : Nat) (x : BufView R .real) (G : Nat) :
    (k.sumLanesN lg r).outStores (R := R) (k.sumParams r n P f params) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 1).map fun _ =>
          ((g : Int), Reduce.tree lg (fun v => laneMapSumF k params x (Axes.posZ f r 0 (2 * r)) n P
            ((g : Int) * 2 ^ lg + (v : Int))) lg 0) :=
  Internal.outStores_sumLanesN k r n P f params lg x G

/-- **The launch of `sumLanesN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Lemmas.sumLanesN_independent (lg : Nat) (x : BufView R .real) (G m : Nat) :
    (k.sumLanesN lg r).Independent (R := R) (k.sumParams r n P f params) (x, ()) [G] m :=
  Internal.sumLanesN_independent k r n P f params lg x G m

/-- **A lane of the tree at the loads is the lane of the tensor of the tree's values**: when `y` holds at the
row-major position `e` the tree at `x[F e]`, for every `e < n`. -/
theorem Lemmas.laneMapSumF_eq (x y : BufView R .real) (F G : Int → Int) (nn PP : Nat) (p : Nat) (hp : p < PP)
    (hy : ∀ e : Nat, e < nn → y.read (G (e : Int)) = k.eval (fun _ => x.read (F (e : Int))) params) :
    laneMapSumF k params x F (nn : Int) (PP : Int) (p : Int) = Reduce.laneSumF y G (nn : Int) (PP : Int) (p : Int) :=
  Internal.laneMapSumF_eq k params x y F G nn PP p hp hy

end NumLean.MapExpr
