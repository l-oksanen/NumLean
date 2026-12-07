/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.RegB

/-!
# The register-blocked product of a batch: what it computes

The theorems about `gemmRegB` (`Lib/Gemm/RegB.lean`), in the namespace `Gemm.Lemmas`. They are proved step by
step in `Lib/Internal/Gemm/RegB.lean`; the ones to use are

* `evalGroup_regB`: **what a group stores**, in every model: for every work item and every entry it owns inside
  the product of its batch element `gyb`, `alpha * Gemm.entry (batA …) (batB …) J K i j K` (every term added by
  one fused multiply-add, then one product by `alpha`) at `gyb (I J) + i J + j`;
* `regB_independent`: the launch is independent, for every size, extents, `alpha` and grid of groups: the
  proposition that `Kernel.run` demands;
* `regB_store_mem`: every entry of every batch element inside the grid of groups is stored by the launch (a grid
  of `NB * GY` rows of groups);
* `regB_covers`: so every position of an output of `NB` batch elements is stored, when the groups cover the
  product: the hypothesis of `Kernel.runNewCovered`;
* `regB_dest_inj`, `regB_dest_surj`: the destinations of the work items of a launch (the destination determines
  the group and the work item; every position of every batch element inside the grid is a destination);
* `read_drop`: a load from the matrix of a batch element is a load from the buffer at its offset.

With the aligned loads (`al = true`) every theorem from the loads up takes `al = true → K % v = 0 ∧ J % v = 0`:
the launch is made with `al = true` only then (`Ops.gemmNewByBlocks`); with the exact loads (`ex = true`) it takes
`ex = true → ExactOK …` (every tile of every group inside its matrices, `Ops.gemmPickD`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- A load from a view without its first `off` elements is the load at the offset. -/
theorem Lemmas.read_drop {τ : Ty} (b : BufView R τ) (off i : Nat) :
    (drop b off).read (i : Int) = b.read ((off + i : Nat) : Int) :=
  Internal.read_drop b off i

/-- **What a group of `gemmRegB` stores**: every entry of every work item whose output `(row, col)` is inside the
product of its batch element `gyb` is stored, at `gyb (I J) + row * J + col`, as `alpha` times the fold of the `K`
terms `A[row, k] * B[k, col]` of the matrices of that batch element in the order of `k` (`Gemm.entry` of `batA`,
`batB`); nothing else is stored. In every model, for every shape of the work-group, of the entries of a work item,
every vector width and every grid of groups; with `al = true` when `K` and `J` are multiples of `v`. -/
theorem Lemmas.evalGroup_regB (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY : Nat)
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
              else [] :=
  Internal.evalGroup_regB wy wx gm gn kv v al ex hv hkv I J K GY alpha gyn gxn hal hex A B g

/-- **The destination of an output of `gemmRegB` determines the group, the work item and the entry**: the batch
element and the row of the group inside it give the row of the group in the launch (`gy = GY gyb + gyr`). -/
theorem Lemmas.regB_dest_inj (wy wx gm gn v I J GY gyn gxn : Nat) (hv : 0 < v) {g g' lid lid' : Nat}
    {m m' : Fin (gm * v)} {n n' : Fin (gn * v)}
    (hl : lid < wy * wx) (hl' : lid' < wy * wx)
    (hrI : rrow wy wx gm v GY gyn gxn g lid m.val < I) (hrI' : rrow wy wx gm v GY gyn gxn g' lid' m'.val < I)
    (hc : rcol wx gn v gxn g lid n.val < J) (hc' : rcol wx gn v gxn g' lid' n'.val < J)
    (he0 : gyb GY gyn gxn g * (I * J) + rrow wy wx gm v GY gyn gxn g lid m.val * J + rcol wx gn v gxn g lid n.val
      = gyb GY gyn gxn g' * (I * J) + rrow wy wx gm v GY gyn gxn g' lid' m'.val * J
        + rcol wx gn v gxn g' lid' n'.val) :
    g = g' ∧ lid = lid' ∧ m = m' ∧ n = n' :=
  Internal.regB_dest_inj wy wx gm gn v I J GY gyn gxn hv hl hl' hrI hrI' hc hc' he0

/-- **The launch of `gemmRegB` is independent**, for every shape of the work-group and of the entries of a work
item, every vector width, extents, number of rows of groups per batch element, `alpha`, inputs, grid of groups and
output size (with `al = true` when `K` and `J` are multiples of `v`): the proposition that `Kernel.run` demands. -/
theorem Lemmas.regB_independent (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv)
    (I J K GY : Nat) (alpha : R) (gyn gxn : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn)
    (A B : BufView R .real) (m : Nat) :
    (gemmRegB wy wx gm gn kv v al ex).Independent (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [gyn, gxn] m :=
  Internal.regB_independent wy wx gm gn kv v al ex hv hkv I J K GY alpha gyn gxn hal hex A B m

/-- **Every position of the product of every batch element is the output of an entry of a work item of a
group**, in a launch of `NB` batch elements of `GY` rows of groups each. -/
theorem Lemmas.regB_dest_surj (wy wx gm gn v GY NB gxn b i j : Nat) (hv : 0 < v) (hb : b < NB)
    (hi : i < GY * (wy * (gm * v))) (hj : j < gxn * (wx * (gn * v))) :
    ∃ (g lid : Nat) (m : Fin (gm * v)) (n : Fin (gn * v)), g < NB * GY * gxn ∧ lid < wy * wx ∧
      gyb GY (NB * GY) gxn g = b ∧
      rrow wy wx gm v GY (NB * GY) gxn g lid m.val = i ∧ rcol wx gn v gxn g lid n.val = j :=
  Internal.regB_dest_surj wy wx gm gn v GY NB gxn b i j hv hb hi hj

/-- **The launch stores every entry of the product of every batch element**: in a launch of `NB` batch elements
of `GY` rows of groups each, for the batch element `b` and a position `(i, j)` of its product inside the grid of
groups, the store of `alpha` times `Gemm.entry` of the matrices of that batch element (the fold of its `K` terms)
at `b (I J) + i J + j` is one of the stores of the launch to the output. -/
theorem Lemmas.regB_store_mem (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R)
    (A B : BufView R .real) (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * (gm * v))) (hgj : j < gxn * (wx * (gn * v))) :
    ((((b * (I * J) + i * J + j : Nat)) : Int),
        alpha * entry (drop A (b * (I * K))) (drop B (b * (K * J))) J K i j K)
      ∈ (gemmRegB wy wx gm gn kv v al ex).outStores (R := R)
          ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 :=
  Internal.regB_store_mem wy wx gm gn kv v al ex hv hkv I J K GY NB gxn hal hex alpha A B b i j hb hi hj hgi hgj

/-- **The launch stores to every position of its output** of `NB` batch elements of `I x J`, when the groups cover
the product (`I ≤ GY bm`, `J ≤ gxn bn`): the hypothesis of `Kernel.Lemmas.run_eq_runNew_of_covers` and of
`Kernel.runNewCovered`. -/
theorem Lemmas.regB_covers (wy wx gm gn kv v : Nat) (al ex : Bool) (hv : 0 < v) (hkv : 0 < kv) (I J K GY NB gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R) (A B : BufView R .real)
    (hgI : I ≤ GY * (wy * (gm * v))) (hgJ : J ≤ gxn * (wx * (gn * v))) (d : Fin (NB * (I * J))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmRegB wy wx gm gn kv v al ex).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 :=
  Internal.regB_covers wy wx gm gn kv v al ex hv hkv I J K GY NB gxn hal hex alpha A B hgI hgJ d

end Gemm

end NumLean.KernelLang
