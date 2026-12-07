/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.GemmTiled

/-!
# The batched complex matrix product as a work-group program: what it computes

The theorems about `cgemmTiled conjA conjB ts` (`Complex/Lib/GemmTiled.lean`), in the namespace
`Cx.Tile.Lemmas`, proved in `Complex/Internal/GemmTiled.lean`, each in every model, for
the parameters `(I, J, K, alpha)`, the views `A`, `B` and a grid of `nb x gyn x gxn` groups:

* `evalGroup_tiled`: **what a group stores**: every work item whose entry `(row, col)` is inside the product
  stores, at `(b I + row) J + col`, `Cx.mul alpha (Cx.Tile.entry conjA conjB A B I J K b row col K)`: `alpha` times
  the left fold of the `K` unfused products `op(A[b, row, k]) * op(B[b, k, col])` in the order of `k`; the others
  store nothing;
* `outStores_tiled`: the stores of a launch to the flat output: the two parts of every such value at `2 p` and
  `2 p + 1`;
* `independent`: the launch is independent, for every tile size, extents, inputs, grid and output size: the
  proposition that `Kernel.runNew` demands;
* `stepsSafe`: every step of a group is safe (its stores to the shared tiles go to different slots);
* `store_mem`: every entry `(b, i, j)` of the product inside the grid of groups is stored by the launch;
* `covers`: the launch of `cgemmTiled16` over the grid of `nb x ⌈I / 16⌉ x ⌈J / 16⌉` groups stores every scalar of
  the flat output of `nb I J` pairs: the hypothesis of `Kernel.runNewCovered`;
* `dest_inj`, `dest_surj`: the destination of an entry determines the group and the work item; every entry inside
  the grid is the entry of a work item.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Cx.Tile

namespace Lemmas

/-- **The destination of an entry determines the group and the work item**: two work items whose entries are
inside the product and have the same position are the same work item of the same group. -/
theorem dest_inj (ts I J nb gyn gxn : Nat) {g g' lid lid' : Nat} (h : lid < ts * ts) (h' : lid' < ts * ts)
    (hr : row ts nb gyn gxn g lid < I) (hr' : row ts nb gyn gxn g' lid' < I)
    (hc : col ts nb gyn gxn g lid < J) (hc' : col ts nb gyn gxn g' lid' < J)
    (he : (gb nb gyn gxn g * I + row ts nb gyn gxn g lid) * J + col ts nb gyn gxn g lid
      = (gb nb gyn gxn g' * I + row ts nb gyn gxn g' lid') * J + col ts nb gyn gxn g' lid') :
    g = g' ∧ lid = lid' :=
  Internal.dest_inj ts I J nb gyn gxn h h' hr hr' hc hc' he

/-- **What a group of the tiled complex product stores**: every work item whose entry `(row, col)` is inside the
product stores, at `(b I + row) J + col`, `alpha` times the fold of the `K` terms
`op(A[b, row, k]) * op(B[b, k, col])` in the order of `k` (`Cx.Tile.entry`); the others store nothing. In every
model, for every grid of `nb x gyn x gxn` groups. -/
theorem evalGroup_tiled (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmTiled conjA conjB ts).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
        [nb, gyn, gxn] g
      = (List.finRange (ts * ts)).flatMap fun (lid : Fin (ts * ts)) =>
          if row ts nb gyn gxn g lid.val < I ∧ col ts nb gyn gxn g lid.val < J then
            [({ τ := .vec 2, target := .here,
                idx := (((gb nb gyn gxn g * I + row ts nb gyn gxn g lid.val) * J + col ts nb gyn gxn g lid.val
                  : Nat) : Int),
                val := Cx.mul alpha (entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g lid.val)
                  (col ts nb gyn gxn g lid.val) K) } : Write R [.vec 2])]
          else [] :=
  Internal.evalGroup_tiled conjA conjB ts I J K nb gyn gxn alpha A B g

/-- Every step of the tiled complex product is safe: the step that stages the tiles stores `As[lid]` and
`Bs[lid]`, the others store to no shared array. -/
theorem stepsSafe (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (g : Nat) :
    (cgemmTiled conjA conjB ts).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (ts * ts) [nb, gyn, gxn]
        ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) g s) :=
  Internal.stepsSafe conjA conjB ts I J K nb gyn gxn alpha A B g

/-- **The stores of a launch of the tiled complex product to the flat output**: for every group and every work
item whose entry is inside the product, the two parts of `alpha` times the fold, at `2 p` and `2 p + 1` for the
position `p = (b I + row) J + col` of the entry. -/
theorem outStores_tiled (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) :
    (cgemmTiled conjA conjB ts).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
        [nb, gyn, gxn] 0
      = (List.range (nb * (gyn * gxn))).flatMap fun g => (List.finRange (ts * ts)).flatMap fun lid =>
          if row ts nb gyn gxn g lid.val < I ∧ col ts nb gyn gxn g lid.val < J then
            (List.range 2).map fun c : Nat =>
              ((2 : Int) * (((gb nb gyn gxn g * I + row ts nb gyn gxn g lid.val) * J + col ts nb gyn gxn g lid.val
                  : Nat) : Int) + (c : Int),
                Cx.part c (Cx.mul alpha (entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g lid.val)
                  (col ts nb gyn gxn g lid.val) K)))
          else [] :=
  Internal.outStores_tiled conjA conjB ts I J K nb gyn gxn alpha A B

/-- **The launch of the tiled complex product is independent**, for every tile size, extents, inputs, grid of
`nb x gyn x gxn` groups and output size: the proposition that `Kernel.runNew` demands. -/
theorem independent (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (m : Nat) :
    (cgemmTiled conjA conjB ts).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ()))
      [nb, gyn, gxn] m :=
  Internal.independent conjA conjB ts I J K nb gyn gxn alpha A B m

/-- Every entry of the batched product inside the grid of groups is the entry of a work item of a group. -/
theorem dest_surj (ts nb gyn gxn b i j : Nat) (hb : b < nb) (hi : i < gyn * ts) (hj : j < gxn * ts) :
    ∃ g lid, g < nb * (gyn * gxn) ∧ lid < ts * ts ∧ gb nb gyn gxn g = b ∧ row ts nb gyn gxn g lid = i ∧
      col ts nb gyn gxn g lid = j :=
  Internal.dest_surj ts nb gyn gxn b i j hb hi hj

/-- **The launch stores every entry of the batched product**: for an entry `(b, i, j)` of the product inside the
grid of groups, the store of the part `c` of `alpha` times `Cx.Tile.entry … b i j K` at `2 ((b I + i) J + j) + c`
is one of the stores of the launch to the flat output. -/
theorem store_mem (conjA conjB : Bool) (ts I J K nb gyn gxn : Nat) (alpha : SmallTensor R h(2))
    (A B : BufView R (.vec 2)) (b i j c : Nat) (hb : b < nb) (hi : i < I) (hj : j < J)
    (hgi : i < gyn * ts) (hgj : j < gxn * ts) (hc : c < 2) :
    ((2 : Int) * (((b * I + i) * J + j : Nat) : Int) + (c : Int),
        Cx.part c (Cx.mul alpha (entry conjA conjB A B I J K b i j K)))
      ∈ (cgemmTiled conjA conjB ts).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
          (A, (B, ())) [nb, gyn, gxn] 0 :=
  Internal.store_mem conjA conjB ts I J K nb gyn gxn alpha A B b i j c hb hi hj hgi hgj hc

/-- **The launch over the grid of `⌈I / 16⌉ x ⌈J / 16⌉` tiles of `16` stores every scalar of the flat output of
`nb I J` pairs**: the hypothesis of `Kernel.runNewCovered`. -/
theorem covers (conjA conjB : Bool) (I J K nb : Nat) (alpha : SmallTensor R h(2)) (A B : BufView R (.vec 2))
    (d : Fin (nb * (I * J) * 2)) :
    ∃ x : R, ((d.val : Int), x) ∈ (cgemmTiled conjA conjB 16).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] 0 := by
  obtain ⟨d, hd⟩ := d
  have he : d / 2 < nb * (I * J) := by omega
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero fun h => by rw [h] at he; simp at he
  have hI : 0 < I := Nat.pos_of_mul_pos_right hIJ
  have hJ : 0 < J := Nat.pos_of_mul_pos_left hIJ
  have hb : d / 2 / (I * J) < nb := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : d / 2 / J % I < I := Nat.mod_lt _ hI
  have hj : d / 2 % J < J := Nat.mod_lt _ hJ
  have lt_tiles : ∀ {i n : Nat}, i < n → i < (n + 16 - 1) / 16 * 16 := fun {i n} h => by
    have h1 := Nat.div_add_mod (n + 16 - 1) 16
    have h2 := Nat.mod_lt (n + 16 - 1) (show 0 < 16 by decide)
    omega
  have hpos : (d / 2 / (I * J) * I + d / 2 / J % I) * J + d / 2 % J = d / 2 := by
    have h1 : d / 2 / (I * J) = d / 2 / J / I := by rw [Nat.div_div_eq_div_mul (d / 2) J I, Nat.mul_comm J I]
    rw [h1, Nat.div_add_mod' (d / 2 / J) I, Nat.div_add_mod' (d / 2) J]
  have h := store_mem conjA conjB 16 I J K nb ((I + 16 - 1) / 16) ((J + 16 - 1) / 16) alpha A B
    (d / 2 / (I * J)) (d / 2 / J % I) (d / 2 % J) (d % 2) hb hi hj (lt_tiles hi) (lt_tiles hj) (Nat.mod_lt _ (by decide))
  rw [hpos] at h
  have e : (2 : Int) * ((d / 2 : Nat) : Int) + ((d % 2 : Nat) : Int) = ((d : Nat) : Int) := by omega
  rw [e] at h
  exact ⟨_, h⟩

end Lemmas

end Cx.Tile

end NumLean.KernelLang
