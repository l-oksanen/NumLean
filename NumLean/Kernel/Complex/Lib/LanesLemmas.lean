/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Lanes

/-!
# Complex reductions as a fixed tree: what the kernels compute

The theorems about the kernels of `Complex/Lib/Lanes.lean`, in the namespace `Cx.Lemmas`, each in every model:

* `csumLanesN_group`, `cdotLanesN_group`, `cgemvLanesN_group`: **what a group stores**: one pair, at its own
  index `g`: the halving tree `Cx.tree` over the values of its `2 ^ lg` lanes (`Cx.laneSumF`, `Cx.laneDotF`,
  `Cx.rowLane`, read at the positions `Axes.posZ` of the layouts), for `cgemvLanesN` times `alpha` (`Cx.mul`); and
  in every step its stores to the shared array go to different locations (`Prog.RaceFree`);
* `outStores_csumLanesN`, `outStores_cdotLanesN`, `outStores_cgemvLanesN`: the stores of a launch to the flat
  output: for every group `g`, the two parts of its value (`Cx.part`) at `2 g` and `2 g + 1`;
* `csumLanesN_independent`, `cdotLanesN_independent`, `cgemvLanesN_independent`: the launch is independent, for
  every input, layout, grid of groups and output size: the proposition that `Kernel.runNew` demands.

The proofs, with the general complex lane program (`Cx.Lanes.body`), the halving tree in a shared array of
`real[2]` and the parts of the tree on pairs (`re_tree`, `im_tree`), are in `Complex/Internal/Lanes.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A group of `csumLanesN`**: its stores to the shared array go to different locations in every step, and it
stores one pair to the output, at the index of the group: the halving tree over the lane sums of its `2 ^ lg`
lanes, each the sum of the entries of the layout at its row-major positions. In every model. -/
theorem Lemmas.csumLanesN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R (.vec 2)) (G g : Nat) :
    (csumLanesN lg r).body.RaceFree (R := R) (csumLanesN lg r).groupSize [G]
      (n, (P, Env.ints f (3 * r + 1))) (x, ()) g () (csumLanesN lg r).initState ∧
    (csumLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] g
      = [{ τ := .vec 2, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.csumLanesN_group lg r n P f x G g

/-- The stores of a launch of `csumLanesN` to the output: for every group, the two parts of its sum at `2 g` and
`2 g + 1`. -/
theorem Lemmas.outStores_csumLanesN (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R (.vec 2)) (G : Nat) :
    (csumLanesN lg r).outStores (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 2).map fun c : Nat =>
          ((2 : Int) * (g : Int) + (c : Int), part c
            (tree lg (fun v => laneSumF x (Axes.posZ f r 0 (2 * r)) n P ((g : Int) * 2 ^ lg + (v : Int))) lg 0)) :=
  Internal.outStores_csumLanesN lg r n P f x G

/-- **The launch of `csumLanesN` is independent**, for every input, layout, grid of groups and output size. -/
theorem Lemmas.csumLanesN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x : BufView R (.vec 2)) (G m : Nat) :
    (csumLanesN lg r).Independent (R := R) (n, (P, Env.ints f (3 * r + 1))) (x, ()) [G] m :=
  Internal.csumLanesN_independent lg r n P f x G m

/-- **A group of `cdotLanesN`**: it stores, at its index, the halving tree over the lane dot products of its
`2 ^ lg` lanes; its stores to the shared array go to different locations in every step. In every model. -/
theorem Lemmas.cdotLanesN_group (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R (.vec 2)) (G g : Nat) :
    (cdotLanesN lg r).body.RaceFree (R := R) (cdotLanesN lg r).groupSize [G]
      (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) g () (cdotLanesN lg r).initState ∧
    (cdotLanesN lg r).evalGroup (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] g
      = [{ τ := .vec 2, target := .here, idx := (g : Int),
           val := tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
             ((g : Int) * 2 ^ lg + (v : Int))) lg 0 }] :=
  Internal.cdotLanesN_group lg r n P f x y G g

/-- The stores of a launch of `cdotLanesN` to the output: for every group, the two parts of its value at `2 g`
and `2 g + 1`. -/
theorem Lemmas.outStores_cdotLanesN (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R (.vec 2)) (G : Nat) :
    (cdotLanesN lg r).outStores (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 2).map fun c : Nat =>
          ((2 : Int) * (g : Int) + (c : Int), part c
            (tree lg (fun v => laneDotF x y (Axes.posZ f r 0 (2 * r)) (Axes.posZ f r 0 (3 * r + 1)) n P
              ((g : Int) * 2 ^ lg + (v : Int))) lg 0)) :=
  Internal.outStores_cdotLanesN lg r n P f x y G

/-- **The launch of `cdotLanesN` is independent**, for every input, layouts, grid of groups and output size. -/
theorem Lemmas.cdotLanesN_independent (lg r : Nat) (n P : Int) (f : Nat → Int) (x y : BufView R (.vec 2)) (G m : Nat) :
    (cdotLanesN lg r).Independent (R := R) (n, (P, Env.ints f (4 * r + 2))) (x, (y, ())) [G] m :=
  Internal.cdotLanesN_independent lg r n P f x y G m

/-- **A group of `cgemvLanesN`**: the row of its index: it stores, there, `alpha` times the halving tree over the
lanes of the row. In every model. `f` gives the integers of the layout of `A` (`3 ra + 1`) followed by those of
the layout of `x` (`3 rx + 1`). -/
theorem Lemmas.cgemvLanesN_group (conjA : Bool) (lg ra rx : Nat) (K : Int) (alpha : SmallTensor R h(2)) (f : Nat → Int)
    (A x : BufView R (.vec 2)) (G g : Nat) :
    (cgemvLanesN conjA lg ra rx).body.RaceFree (R := R) (cgemvLanesN conjA lg ra rx).groupSize [G]
      (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1)))) (A, (x, ())) g () (cgemvLanesN conjA lg ra rx).initState ∧
    (cgemvLanesN conjA lg ra rx).evalGroup (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1))))
        (A, (x, ())) [G] g
      = [{ τ := .vec 2, target := .here, idx := (g : Int),
           val := mul alpha (tree lg (fun v => rowLane conjA A x (Axes.posZ f ra 0 (2 * ra))
             (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0) }] :=
  Internal.cgemvLanesN_group conjA lg ra rx K alpha f A x G g

/-- The stores of a launch of `cgemvLanesN` to the output: for every row, the two parts of its value at `2 g`
and `2 g + 1`. -/
theorem Lemmas.outStores_cgemvLanesN (conjA : Bool) (lg ra rx : Nat) (K : Int) (alpha : SmallTensor R h(2))
    (f : Nat → Int) (A x : BufView R (.vec 2)) (G : Nat) :
    (cgemvLanesN conjA lg ra rx).outStores (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1))))
        (A, (x, ())) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 2).map fun c : Nat =>
          ((2 : Int) * (g : Int) + (c : Int), part c
            (mul alpha (tree lg (fun v => rowLane conjA A x (Axes.posZ f ra 0 (2 * ra))
              (Axes.posZ f rx (3 * ra + 1) (3 * ra + 1 + 2 * rx)) K (2 ^ lg) (g : Int) (v : Int)) lg 0))) :=
  Internal.outStores_cgemvLanesN conjA lg ra rx K alpha f A x G

/-- **The launch of `cgemvLanesN` is independent**, for every input, layouts, number of rows and output size. -/
theorem Lemmas.cgemvLanesN_independent (conjA : Bool) (lg ra rx : Nat) (K : Int) (alpha : SmallTensor R h(2))
    (f : Nat → Int) (A x : BufView R (.vec 2)) (G m : Nat) :
    (cgemvLanesN conjA lg ra rx).Independent (R := R) (K, (alpha, Env.ints f (3 * ra + 1 + (3 * rx + 1))))
      (A, (x, ())) [G] m :=
  Internal.cgemvLanesN_independent conjA lg ra rx K alpha f A x G m

end Cx

end NumLean.KernelLang
