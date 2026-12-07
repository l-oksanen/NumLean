/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.Pipe

/-!
# The pipelined register-blocked product of a batch: what it computes

The theorems about `gemmPipe` (`Lib/Gemm/Pipe.lean`), in the namespace `Gemm.Lemmas`, proved in
`Lib/Internal/Gemm/Pipe.lean`. For the launches of `Gemm.ExactOK` (every tile of every group inside its matrices)
and a work-group with work items (`0 < wy wx`):

* `evalGroup_pipe`: **what a group stores**: the stores of `gemmRegB … false true` (`Gemm.Lemmas.evalGroup_regB`),
  `alpha` times the fold of the `K` terms of every entry in the order of `k`, in every model;
* `pipe_independent`: the launch is independent (the proposition that `Kernel.run` demands);
* `pipe_store_mem`, `pipe_covers`: every entry of every batch element inside the grid is stored, and every position
  of an output of `NB` batch elements when the groups cover the product (the hypothesis of
  `Kernel.runNewCovered`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace Gemm

/-- **What a group of `gemmPipe` stores**, for the launches of `Gemm.ExactOK`: every entry of every work item, at
`gyb (I J) + row * J + col`, as `alpha` times the fold of the `K` terms `A[row, k] * B[k, col]` of the matrices of
its batch element in the order of `k`; nothing else. In every model: the stores of `gemmRegB … false true`. -/
theorem Lemmas.evalGroup_pipe (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY : Nat) (alpha : R) (gyn gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn)
    (A B : BufView R .real) (g : Nat) :
    (gemmPipe wy wx gm gn kv v).evalGroup (R := R) ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))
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
  Internal.evalGroup_pipe wy wx gm gn kv v hv hkv hL I J K GY alpha gyn gxn hex A B g

/-- **The launch of `gemmPipe` is independent**, for the launches of `Gemm.ExactOK`. -/
theorem Lemmas.pipe_independent (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY : Nat) (alpha : R) (gyn gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn)
    (A B : BufView R .real) (m : Nat) :
    (gemmPipe wy wx gm gn kv v).Independent (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [gyn, gxn] m :=
  Internal.pipe_independent wy wx gm gn kv v hv hkv hL I J K GY alpha gyn gxn hex A B m

/-- **The launch of `gemmPipe` stores every entry of the product of every batch element** inside the grid of
groups: `alpha` times `Gemm.entry` of the matrices of the batch element `b`, at `b (I J) + i J + j`. -/
theorem Lemmas.pipe_store_mem (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY NB gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R)
    (A B : BufView R .real) (b i j : Nat) (hb : b < NB) (hi : i < I) (hj : j < J)
    (hgi : i < GY * (wy * (gm * v))) (hgj : j < gxn * (wx * (gn * v))) :
    ((((b * (I * J) + i * J + j : Nat)) : Int),
        alpha * entry (drop A (b * (I * K))) (drop B (b * (K * J))) J K i j K)
      ∈ (gemmPipe wy wx gm gn kv v).outStores (R := R)
          ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 :=
  Internal.pipe_store_mem wy wx gm gn kv v hv hkv hL I J K GY NB gxn hex alpha A B b i j hb hi hj hgi hgj

/-- **The launch of `gemmPipe` stores to every position of its output** of `NB` batch elements of `I x J`, when the
groups cover the product: the hypothesis of `Kernel.runNewCovered`. -/
theorem Lemmas.pipe_covers (wy wx gm gn kv v : Nat) (hv : 0 < v) (hkv : 0 < kv) (hL : 0 < wy * wx)
    (I J K GY NB gxn : Nat) (hex : ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R) (A B : BufView R .real)
    (hgI : I ≤ GY * (wy * (gm * v))) (hgJ : J ≤ gxn * (wx * (gn * v))) (d : Fin (NB * (I * J))) :
    ∃ x : R, ((d.val : Int), x) ∈ (gemmPipe wy wx gm gn kv v).outStores (R := R)
      ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) [NB * GY, gxn] 0 :=
  Internal.pipe_covers wy wx gm gn kv v hv hkv hL I J K GY NB gxn hex alpha A B hgI hgJ d

end Gemm

end NumLean.KernelLang
