/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.GemmFusedLemmas
public import NumLean.Kernel.Complex.Ops.GemmTiled

/-!
# The batched complex matrix product with fused sums through NumLean's layouts

For a device backend: the matrix product of complex scalars when only the rounding law is promised. Every entry is
`alpha` times `Cx.fusedDot` of its terms (**four chains of fused multiply-adds**, `Complex/Lib/GemmFused.lean`),
not the left fold of the products of `cgemmK`.

* `Cx.blocks b n`: the number of blocks of `b` of `n` entries;
* `Cx.regBFused t ht conjA conjB nb I J K alpha A B N`: one launch of `cgemmRegBFt t` (`16 x 16` work items of
  `t x t` entries, blocks of `16 t`) over the grid of `nb ⌈I / 16 t⌉ x ⌈J / 16 t⌉` groups, into a fresh flat output
  read as `N` pairs; for `N = nb I J` without a fill (`Kernel.runNewCovered`);
* `Cx.fusedTile tune nb I J`: the entries per work item, by the size of the product and the tuning table;
  `Cx.gemmFused`: `Cx.regBFused` with that tile;
* `cgemmNewFusedPairs`, `cgemmNewFused conjA conjB alpha A amap B bmap tune`: the fresh batched product, the
  arguments of `tensorGemmNew`, then the tuning table (the operands as `Ops.operandPairs`: one launch for plain
  operands);
* `cgemmFused … C cmap hc tune`: the product into a destination layout, the arguments of `tensorGemm`: the fresh
  product, then the update `Ops.cscatterOpt`.

The theorems are in `Complex/Ops/GemmFusedLemmas.lean`, proved in `Complex/Internal/GemmFusedOps.lean`: the entries
(`Cx.Lemmas.getElem_regBFused`, `Ops.Lemmas.getElem_cgemmNewFusedPairs`) and the bounds of
`LawfulRoundingComplexTensorRingOps.tensorGemmNew_error_le`, `tensorGemm_error_le`
(`Ops.Lemmas.cgemmNewFused_error_le`, `cgemmFused_error_le`).

Proof obligations kept here: `Cx.Lemmas.le_blocks` (the blocks cover the product: the hypothesis of the launch
without a fill) and `Cx.Lemmas.fusedTile_pos` (the tile of `Cx.gemmFused` has entries). The other proofs the
launches take are `Cx.RegBF.Lemmas.independent` and `Cx.RegBF.Lemmas.covers` (`Complex/Lib/GemmFusedLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The number of blocks of `b` of `n` entries: `⌈n / b⌉`. For `b = 64` it is the number `Cx.blocks64 n` of
`Complex/Ops/GemmTiled.lean`. -/
def Cx.blocks (b n : Nat) : Nat := (n + b - 1) / b

/-- A block of `b > 0` covers what it divides: `n ≤ ⌈n / b⌉ b`. A proof obligation of `Cx.regBFused`. -/
theorem Cx.Lemmas.le_blocks {b : Nat} (hb : 0 < b) (n : Nat) : n ≤ Cx.blocks b n * b := by
  unfold Cx.blocks
  have h1 := Nat.div_add_mod (n + b - 1) b
  have h2 := Nat.mod_lt (n + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

/-- The fused register-blocked product of row-major operands, as `N` pairs: one launch of `cgemmRegBFt t`
over the grid of `nb ⌈I / 16 t⌉ x ⌈J / 16 t⌉` groups into a fresh flat output of `2 N` scalars. For
`N = nb I J` every entry is stored, and the launch carries the proof (`Kernel.runNewCovered`,
`Cx.RegBF.Lemmas.covers`). For `t > 0`. -/
@[jit_unfold]
def Cx.regBFused (t : Nat) (ht : 0 < t) (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) (N : Nat) : Tensor (SmallTensor R h(2)) (Fin N) :=
  if hN : N = nb * (I * J) then
    Cx.pairsOfFlat ((cgemmRegBFt t conjA conjB).runNewCovered
      (Cx.RegB.params I J K (Cx.blocks (16 * t) I) alpha) (A, (B, ()))
      [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J] (N * 2)
      (Cx.RegBF.Lemmas.independent conjA conjB 16 16 t t 8 (by decide) I J K _ alpha _ _ _ _ (N * 2))
      (by
        subst hN
        exact Cx.RegBF.Lemmas.covers conjA conjB 16 16 t t 8 (by decide) I J K _ nb _ alpha _ _
          (Cx.Lemmas.le_blocks (by omega) I) (Cx.Lemmas.le_blocks (by omega) J)))
  else
    Cx.pairsOfFlat ((cgemmRegBFt t conjA conjB).runNew (Cx.RegB.params I J K (Cx.blocks (16 * t) I) alpha)
      (A, (B, ())) [nb * Cx.blocks (16 * t) I, Cx.blocks (16 * t) J] (N * 2)
      (Cx.RegBF.Lemmas.independent conjA conjB 16 16 t t 8 (by decide) I J K _ alpha _ _ _ _ (N * 2)))

/-- The entries per work item of the fused product, `t x t`: the largest tile that leaves at least
`tune.cxMinGroups` groups (`64` unless the table says otherwise). `4` (blocks of `64`) when the product has that
many blocks of `64 x 64` (`Cx.regBPick`), `2` when it has that many blocks of `32 x 32`, else `1` (blocks of `16`).
Always `1` when `tune.cxRegB` is false, as in the tables of an 8-byte real scalar: there a larger tile only adds
private sums to a work item. The measurements are in `docs/performance/device.md`. -/
def Cx.fusedTile (tune : DeviceTune) (nb I J : Nat) : Nat :=
  if !tune.cxRegB then 1
  else if Cx.regBPick tune nb I J then 4
  else if tune.cxMinGroups ≤ nb * Cx.blocks 32 I * Cx.blocks 32 J then 2 else 1

/-- The tile of the fused product has entries. A proof obligation of `Cx.gemmFused`. -/
theorem Cx.Lemmas.fusedTile_pos (tune : DeviceTune) (nb I J : Nat) : 0 < Cx.fusedTile tune nb I J := by
  unfold Cx.fusedTile
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- The batched complex product with fused sums on a device, as `N` pairs: `Cx.regBFused` with the tile
`Cx.fusedTile tune nb I J`. -/
@[jit_unfold]
def Cx.gemmFused (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2))
    (N : Nat) (tune : DeviceTune := {}) : Tensor (SmallTensor R h(2)) (Fin N) :=
  Cx.regBFused (Cx.fusedTile tune nb I J) (Cx.Lemmas.fusedTile_pos tune nb I J) conjA conjB nb I J K alpha A B N

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The fresh batched product with fused sums, as a row-major buffer of `real[2]` over `bs x (is x js)`: an operand
is gathered only when its layout is not plain (`operandPairs`), then one launch of `Cx.gemmFused`. -/
@[jit_unfold]
def cgemmNewFusedPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    Tensor (SmallTensor R h(2)) (Fin (bs.prod (is.prod js)).numel) :=
  Cx.gemmFused conjA conjB bs.numel is.numel js.numel ks.numel (Cx.toPair alpha)
    (operandPairs (R := R) A amap) (operandPairs (R := R) B bmap) (bs.prod (is.prod js)).numel tune

/-- The fresh batched complex matrix product `alpha * op(A[b]) op(B[b])` with fused sums, row-major over
`bs x (is x js)`: what NumLean's `tensorGemmNew` takes when the backend wants fused products. One launch for plain
operands. -/
@[jit_unfold]
def cgemmNewFused {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  Cx.ofPairs (cgemmNewFusedPairs conjA conjB alpha A amap B bmap tune)

/-- `C[b] := alpha * op(A[b]) op(B[b]) + beta * C[b]` with fused sums, through layouts of any rank: the fresh
product, then one update that puts it into `C` through `cmap`. Two launches for plain operands. -/
@[jit_unfold]
def cgemmFused {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    Tensor K (Fin cn) :=
  cscatterOpt beta (cgemmNewFusedPairs conjA conjB alpha A amap B bmap tune) C cmap hc

end Ops

end NumLean.KernelLang
