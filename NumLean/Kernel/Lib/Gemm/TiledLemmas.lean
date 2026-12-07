/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.Tiled

/-!
# The matrix product as a work-group program: what it computes

The theorems about `gemmTiled` (`Lib/Gemm/Tiled.lean`), in the namespace `Gemm.Lemmas`, proved step by step in
`Lib/Internal/Gemm/Tiled.lean`:

* `evalGroup_tiled`: **what a group stores**, in every model: for every work item and every entry it owns inside the
  product, the fold `Gemm.entry A B J K i j K` (every term added by one fused multiply-add) at the row-major
  position of the entry;
* `tiled_independent`: the launch is independent, for every size, extents and grid of groups: the proposition that
  `Kernel.run` demands;
* `tiled_store_mem`: every entry of the product inside the grid of groups is stored by the launch;
* `tiled_dest_inj`, `tiled_dest_surj`: the destinations of the work items of a launch (the destination determines the group
  and the work item; every position inside the grid is a destination);
* `tiled_stepsSafe`: every step of a group is safe (its stores to the shared tiles go to different slots), which
  independence stands on.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

namespace Lemmas

/-- **The destination of an output determines the group and the work item**: two work items whose outputs are
inside the product and have the same position are the same work item of the same group. The row of a group is
`g / gxn` and its column `g % gxn`, so this holds for every `g`, in the grid or not. -/
theorem tiled_dest_inj (ts J gyn gxn : Nat) {g g' lid lid' : Nat} (h : lid < ts * ts) (h' : lid' < ts * ts)
    (hc : col ts gxn g lid < J) (hc' : col ts gxn g' lid' < J)
    (he : row ts gyn gxn g lid * J + col ts gxn g lid = row ts gyn gxn g' lid' * J + col ts gxn g' lid') :
    g = g' ∧ lid = lid' :=
  Internal.dest_inj ts J gyn gxn h h' hc hc' he

end Lemmas

end Gemm

open Gemm Gemm.Internal in
/-- **What a group of the tiled product stores**: every work item whose output `(row, col)` is inside the
product stores, at `row * J + col`, the fold of the `K` terms `A[row, k] * B[k, col]` in the order of `k`
(`Gemm.entry`); the others store nothing. In every model, for every grid of `gyn x gxn` groups. -/
theorem Gemm.Lemmas.evalGroup_tiled (ts I J K gyn gxn : Nat) (A B : BufView R .real) (g : Nat) :
    (gemmTiled ts).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] g
      = (List.finRange (ts * ts)).flatMap fun (lid : Fin (ts * ts)) =>
          if row ts gyn gxn g lid.val < I ∧ col ts gxn g lid.val < J then
            [({ τ := .real, target := .here,
                idx := ((row ts gyn gxn g lid.val * J + col ts gxn g lid.val : Nat) : Int),
                val := entry A B J K (row ts gyn gxn g lid.val) (col ts gxn g lid.val) K } : Write R [.real])]
          else [] :=
  Gemm.Internal.evalGroup_eq ts I J K gyn gxn A B g

open Gemm Gemm.Internal in
/-- Every step of the tiled product is safe: the step that loads the tiles stores `As[lid]` and `Bs[lid]`, the
others store to no shared array. -/
theorem Gemm.Lemmas.tiled_stepsSafe (ts I J K gyn gxn : Nat) (A B : BufView R .real) (g : Nat) :
    (gemmTiled ts).body.AllSteps
      (fun s => Stmt.StepSafe (R := R) (ts * ts) [gyn, gxn]
        ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) g s) :=
  Gemm.Internal.stepsSafe ts I J K gyn gxn A B g

open Gemm Gemm.Internal in
/-- **The launch of the tiled product is independent**, for every tile size, extents, inputs, grid of
`gyn x gxn` groups and output size: the proposition that `Kernel.run` demands. -/
theorem Gemm.Lemmas.tiled_independent (ts I J K gyn gxn : Nat) (A B : BufView R .real) (m : Nat) :
    (gemmTiled ts).Independent (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] m :=
  Gemm.Internal.independent ts I J K gyn gxn A B m

/-- Every position inside the grid of groups is the output of a work item of a group. -/
theorem Gemm.Lemmas.tiled_dest_surj (ts gyn gxn i j : Nat) (hi : i < gyn * ts) (hj : j < gxn * ts) :
    ∃ g lid, g < gyn * gxn ∧ lid < ts * ts ∧ Gemm.row ts gyn gxn g lid = i ∧ Gemm.col ts gxn g lid = j :=
  Gemm.Internal.dest_surj ts gyn gxn i j hi hj

/-- **The launch stores every entry of the product**: for a position `(i, j)` of the product inside the grid of
groups, the store of `Gemm.entry A B J K i j K` at `i * J + j` is one of the stores of the launch to the output. -/
theorem Gemm.Lemmas.tiled_store_mem (ts I J K gyn gxn : Nat) (A B : BufView R .real) (i j : Nat) (hi : i < I) (hj : j < J)
    (hgi : i < gyn * ts) (hgj : j < gxn * ts) :
    ((((i * J + j : Nat)) : Int), Gemm.entry A B J K i j K)
      ∈ (gemmTiled ts).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ())) [gyn, gxn] 0 :=
  Gemm.Internal.store_mem ts I J K gyn gxn A B i j hi hj hgi hgj

end NumLean.KernelLang
