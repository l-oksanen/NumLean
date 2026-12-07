/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.GemmFused

/-!
# The fused register-blocked complex matrix product: what it computes

The theorems about `cgemmRegBF conjA conjB wy wx tm tn bk` (`Complex/Lib/GemmFused.lean`), in the namespace
`Cx.RegBF.Lemmas`, proved in `Complex/Internal/GemmFused.lean`, each in every model, for the parameters
`Cx.RegB.params I J K GY alpha`, the views `A`, `B` of `real[2]` and a grid of `gyn x gxn` groups (`gyn = NB GY`
for `NB` batch elements):

* `evalGroup`: **what a group stores**: for every work item and every entry `(row, col)` it owns inside the product
  of its batch element `gyb`, the two parts of `Cx.mul alpha (Cx.Fused.entry conjA conjB A B I J K gyb row col K)`
  (`alpha` times the four fused sums of the `K` products, `Cx.fusedDot`) at `2 p` and `2 p + 1`,
  `p = gyb (I J) + row J + col`; nothing else;
* `independent`: the launch is independent, for every shape, extents, inputs, grid and output size: the
  proposition that `Kernel.runNew` demands;
* `store_mem`: every entry `(b, i, j)` of the product inside the grid of groups is stored (the part `c` at
  `2 ((b I + i) J + j) + c`);
* `covers`: when the groups cover the product, every scalar of the flat output of `NB I J` pairs is stored: the
  hypothesis of `Kernel.runNewCovered`;

The positions of the entries are those of `cgemmRegB` (`Cx.RegB.Lemmas.dest_inj`, `dest_surj`).

`bk` (the depth of a tile of `k`) is positive in every theorem that follows the loop over the tiles.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Cx.RegBF.Lemmas

/-- **What a group of `cgemmRegBF` stores**: for every work item and every entry it owns inside the product of its
batch element `gyb`, the two parts of `alpha` times the fold of the `K` terms of the entry in the order of `k`
(`Cx.Fused.entry`), at `2 p` and `2 p + 1` for its position `p = gyb (I J) + row J + col`; nothing else. In every
model, for every shape of the work-group and of the entries of a work item and every grid of groups. -/
theorem evalGroup (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmRegBF conjA conjB wy wx tm tn bk).evalGroup (R := R) (RegB.params I J K GY alpha) (A, (B, ())) [gyn, gxn] g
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
              else [] :=
  Internal.evalGroup conjA conjB wy wx tm tn bk hbk I J K GY alpha gyn gxn A B g

/-- **The launch of `cgemmRegBF` is independent**, for every shape of the work-group and of the entries of a work
item, extents, `alpha`, inputs, grid of groups and output size. -/
theorem independent (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY : Nat)
    (alpha : SmallTensor R h(2)) (gyn gxn : Nat) (A B : BufView R (.vec 2)) (M : Nat) :
    (cgemmRegBF conjA conjB wy wx tm tn bk).Independent (R := R) (RegB.params I J K GY alpha) (A, (B, ())) [gyn, gxn] M :=
  Internal.independent conjA conjB wy wx tm tn bk hbk I J K GY alpha gyn gxn A B M

/-- **The launch stores every entry of the product of every batch element**: for the batch element `b < NB` and
an entry `(i, j)` of its product inside the grid of groups, the part `c` of `alpha` times `Cx.Fused.entry … b i j K`
at `2 ((b I + i) J + j) + c` is one of the stores of the launch to the flat output. -/
theorem store_mem (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY NB gxn : Nat)
    (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2)) (b i j c : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * tm)) (hgj : j < gxn * (wx * tn)) (hc : c < 2) :
    ((2 : Int) * (((b * I + i) * J + j : Nat) : Int) + (c : Int),
        Cx.part c (Cx.mul alpha (Cx.Fused.entry conjA conjB A B I J K b i j K)))
      ∈ (cgemmRegBF conjA conjB wy wx tm tn bk).outStores (R := R) (RegB.params I J K GY alpha) (A, (B, ()))
          [NB * GY, gxn] 0 :=
  Internal.store_mem conjA conjB wy wx tm tn bk hbk I J K GY NB gxn alpha A B b i j c hb hi hj hgi hgj hc

/-- **The launch stores every scalar of its flat output** of `NB` batch elements of `I x J` pairs, when the groups
cover the product (`I ≤ GY bm`, `J ≤ gxn bn`): the hypothesis of `Kernel.runNewCovered`. -/
theorem covers (conjA conjB : Bool) (wy wx tm tn bk : Nat) (hbk : 0 < bk) (I J K GY NB gxn : Nat)
    (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2))
    (hgI : I ≤ GY * (wy * tm)) (hgJ : J ≤ gxn * (wx * tn)) (d : Fin (NB * (I * J) * 2)) :
    ∃ x : R, ((d.val : Int), x) ∈ (cgemmRegBF conjA conjB wy wx tm tn bk).outStores (R := R)
      (RegB.params I J K GY alpha) (A, (B, ())) [NB * GY, gxn] 0 :=
  Internal.covers conjA conjB wy wx tm tn bk hbk I J K GY NB gxn alpha A B hgI hgJ d

end Cx.RegBF.Lemmas

end NumLean.KernelLang
