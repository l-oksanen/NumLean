/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.GemmRegB
public import NumLean.Rounding.Fused

/-!
# The register-blocked complex matrix product with fused sums

`cgemmRegBF conjA conjB wy wx tm tn bk`, for a device backend: the batched product
`C[b] = alpha * op(A[b]) op(B[b])` of `cgemmRegB` (`Complex/Lib/GemmRegB.lean`: the same work-groups, tiles,
staging and stores) where every entry is computed from **four fused sums** instead of one complex fold: for the
terms `a_k = op(A[b, i, k])`, `b_k = op(B[b, k, j])`,

* `P = Σ re a_k re b_k`, `Q = Σ im a_k im b_k`, `S = Σ re a_k im b_k`, `T = Σ im a_k re b_k`, each the left fold
  over `k` in order with every term added by one fused multiply-add (`Rounding.fmaSum`, `fma` of `Lib/Prim.lean`);
* the entry is `alpha * (P - Q, S + T)` (`Cx.mul`, which is not fused).

That is `Cx.fusedDot`: four `fma` per term, the count of a fully fused complex product, but every part of the
entry is two separate chains and one addition, so its error is the one of a sum of `N + 1` roundings of the
products of the part (`γ(N + 1) (Σ |re a re b| + Σ |im a im b|)` for the real part), within the bound of
`LawfulRoundingComplexTensorRingOps` (`√2 γ(N + 1) Σ ‖a‖ ‖b‖ + cdotAbsErr`). A single chain per part
(`acc_re = fma(a_re, b_re, fma(-a_im, b_im, acc_re))`) has `2N` roundings per part and is outside that bound.

This is the one kernel of `Kernel/Complex/` that fuses (`Complex/Pair.lean`). Its value differs from that of
`cgemmRegB` (the order of the roundings), and only the rounding law is promised for it; a backend takes it with
`Cx.tensorRingOpsLanes … (fused := true)`.

Parameters: `I`, `J`, `K`, `GY`, `alpha`. Buffers: `A`, `B` (of `real[2]`). Output: `C` (reals, `2 NB I J`).

* `cgemmRegBF conjA conjB wy wx tm tn bk`: the kernel;
* `Cx.fusedDot`, `Cx.Fused.entry`: the specification, on pairs;
* `cgemmRegBFt t conjA conjB`: the kernel with `16 x 16` work items of `t x t` entries, built once for
  `t = 1, 2, 4`.

The theorems are in `Complex/Lib/GemmFusedLemmas.lean`, proved in `Complex/Internal/GemmFused.lean`. Proof
obligation kept here: `cgemmRegBFt.Lemmas.eq_cached` (the `@[csimp]` equation).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The register-blocked complex product of a batch with fused sums: work-groups of `wy x wx` work items,
`tm x tn` entries per work item, tiles of `bk` values of `k`; four fused sums per entry; `alpha` in the kernel; the
output flat (two reals per entry). Launch it over a grid of `NB GY x ⌈J / (wx tn)⌉` groups. -/
def cgemmRegBF (conjA conjB : Bool) (wy wx tm tn bk : Nat) : Kernel :=
  let bm := wy * tm
  let bn := wx * tn
  let cA : Nat := if conjA then 1 else 0
  let cB : Nat := if conjB then 1 else 0
  kernel% (I J K GY : int) (alpha : real[2]) [A : real[2], B : real[2]] -> [C]
      shared [As[bk * bm] : real[2], Bs[bk * bn] : real[2]] items [ty < wy, tx < wx] groups [gy, gx] =>
    -- the batch element of the group, and its row of groups inside the batch element
    let gb := gy / GY
    let row0 := (gy % GY) * ↑(bm)
    let col0 := gx * ↑(bn)
    let mut accP : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    let mut accQ : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    let mut accS : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    let mut accT : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for t in [0 : (K + ↑(bk - 1)) / ↑(bk)] do
      -- the tile of `op(A[b])`, `bm x bk`: the entry `(r, k)` at the slot `k bm + r`
      for% e in group [0:(bm * bk)] do
        let va : real[2] := select(row0 + e / ↑(bk) < I && t * ↑(bk) + e % ↑(bk) < K,
          A[gb * (I * K) + (row0 + e / ↑(bk)) * K + (t * ↑(bk) + e % ↑(bk))], vec(0.0, 0.0))
        As[(e % ↑(bk)) * ↑(bm) + e / ↑(bk)] := vec(va[0], select(↑(cA) == 1, -va[1], va[1]))
      -- the tile of `op(B[b])`, `bk x bn`: the entry `(k, c)` at the slot `k bn + c`
      for% e in group [0:(bk * bn)] do
        let vb : real[2] := select(t * ↑(bk) + e / ↑(bn) < K && col0 + e % ↑(bn) < J,
          B[gb * (K * J) + (t * ↑(bk) + e / ↑(bn)) * J + (col0 + e % ↑(bn))], vec(0.0, 0.0))
        Bs[e] := vec(vb[0], select(↑(cB) == 1, -vb[1], vb[1]))
      syncgroup
      if K - t * ↑(bk) >= ↑(bk) then
        -- a full slice: the `bk` values of `k` unrolled
        for% kk in [0:bk] do
          let ar : real[tm] := vec% m in [0:tm] => As[↑(kk * bm) + ty + ↑(m * wy)][0]
          let ai : real[tm] := vec% m in [0:tm] => As[↑(kk * bm) + ty + ↑(m * wy)][1]
          let br : real[tn] := vec% n in [0:tn] => Bs[↑(kk * bn) + tx + ↑(n * wx)][0]
          let bi : real[tn] := vec% n in [0:tn] => Bs[↑(kk * bn) + tx + ↑(n * wx)][1]
          accP := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], accP[m, n])
          accQ := mat% m in [0:tm], n in [0:tn] => fma(ai[m], bi[n], accQ[m, n])
          accS := mat% m in [0:tm], n in [0:tn] => fma(ar[m], bi[n], accS[m, n])
          accT := mat% m in [0:tm], n in [0:tn] => fma(ai[m], br[n], accT[m, n])
      else
        -- the last slice: only the `k` below `K`, in increasing order
        for kk in [0 : K - t * ↑(bk)] do
          let ar : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty + ↑(m * wy)][0]
          let ai : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty + ↑(m * wy)][1]
          let br : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx + ↑(n * wx)][0]
          let bi : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx + ↑(n * wx)][1]
          accP := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], accP[m, n])
          accQ := mat% m in [0:tm], n in [0:tn] => fma(ai[m], bi[n], accQ[m, n])
          accS := mat% m in [0:tm], n in [0:tn] => fma(ar[m], bi[n], accS[m, n])
          accT := mat% m in [0:tm], n in [0:tn] => fma(ai[m], br[n], accT[m, n])
    for% m in [0:tm] do
      for% n in [0:tn] do
        if row0 + ty + ↑(m * wy) < I && col0 + tx + ↑(n * wx) < J then
          C[2 * (gb * (I * J) + (row0 + ty + ↑(m * wy)) * J + (col0 + tx + ↑(n * wx)))] :=
            alpha[0] * (accP[m, n] - accQ[m, n]) - alpha[1] * (accS[m, n] + accT[m, n])
          C[2 * (gb * (I * J) + (row0 + ty + ↑(m * wy)) * J + (col0 + tx + ↑(n * wx))) + 1] :=
            alpha[0] * (accS[m, n] + accT[m, n]) + alpha[1] * (accP[m, n] - accQ[m, n])

derive_steps cgemmRegBF

namespace Cx

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The complex sum of the first `n` products `a k * b k` by four fused sums:
`(P - Q, S + T)` with `P = Σ re a re b`, `Q = Σ im a im b`, `S = Σ re a im b`, `T = Σ im a re b`, each the left
fold over `k` in order with every term added by one fused multiply-add (`Rounding.fmaSum`). -/
def fusedDot (a b : Nat → SmallTensor R h(2)) (n : Nat) : SmallTensor R h(2) :=
  mk (Rounding.fmaSum (fun k => re (a k)) (fun k => re (b k)) 0 n
      - Rounding.fmaSum (fun k => im (a k)) (fun k => im (b k)) 0 n)
    (Rounding.fmaSum (fun k => re (a k)) (fun k => im (b k)) 0 n
      + Rounding.fmaSum (fun k => im (a k)) (fun k => re (b k)) 0 n)

/-- The entry `(b, i, j)` of the batched product with fused sums, from its first `n` terms
`op(A[b, i, k]) * op(B[b, k, j])`: `Cx.fusedDot` of the terms of `Cx.Tile.entry`. -/
def Fused.entry (conjA conjB : Bool) (A B : BufView R (.vec 2)) (I J K : Nat) (b i j : Nat) (n : Nat) :
    SmallTensor R h(2) :=
  fusedDot (fun k => conjIf conjA (A.read (((b * (I * K) + i * K + k : Nat) : Int))))
    (fun k => conjIf conjB (B.read (((b * (K * J) + k * J + j : Nat) : Int)))) n

end Cx

/-! ### The kernels, built once -/

/-- The fused register-blocked product with `16 x 16` work items of `t x t` entries (blocks of `16 t x 16 t`
entries), tiles of `8` values of `k`: what `Cx.regBFused` (`Complex/Ops/GemmFused.lean`) launches. -/
def cgemmRegBFt (t : Nat) (conjA conjB : Bool) : Kernel := cgemmRegBF conjA conjB 16 16 t t 8

/-- `cgemmRegBFt 1 false false`, built once. -/
def cgemmRegBFt.k1NN : Kernel := cgemmRegBF false false 16 16 1 1 8
/-- `cgemmRegBFt 1 true false`, built once. -/
def cgemmRegBFt.k1CN : Kernel := cgemmRegBF true false 16 16 1 1 8
/-- `cgemmRegBFt 1 false true`, built once. -/
def cgemmRegBFt.k1NC : Kernel := cgemmRegBF false true 16 16 1 1 8
/-- `cgemmRegBFt 1 true true`, built once. -/
def cgemmRegBFt.k1CC : Kernel := cgemmRegBF true true 16 16 1 1 8
/-- `cgemmRegBFt 2 false false`, built once. -/
def cgemmRegBFt.k2NN : Kernel := cgemmRegBF false false 16 16 2 2 8
/-- `cgemmRegBFt 2 true false`, built once. -/
def cgemmRegBFt.k2CN : Kernel := cgemmRegBF true false 16 16 2 2 8
/-- `cgemmRegBFt 2 false true`, built once. -/
def cgemmRegBFt.k2NC : Kernel := cgemmRegBF false true 16 16 2 2 8
/-- `cgemmRegBFt 2 true true`, built once. -/
def cgemmRegBFt.k2CC : Kernel := cgemmRegBF true true 16 16 2 2 8
/-- `cgemmRegBFt 4 false false`, built once. -/
def cgemmRegBFt.k4NN : Kernel := cgemmRegBF false false 16 16 4 4 8
/-- `cgemmRegBFt 4 true false`, built once. -/
def cgemmRegBFt.k4CN : Kernel := cgemmRegBF true false 16 16 4 4 8
/-- `cgemmRegBFt 4 false true`, built once. -/
def cgemmRegBFt.k4NC : Kernel := cgemmRegBF false true 16 16 4 4 8
/-- `cgemmRegBFt 4 true true`, built once. -/
def cgemmRegBFt.k4CC : Kernel := cgemmRegBF true true 16 16 4 4 8

/-- `cgemmRegBFt t conjA conjB` from the constants for `t = 1, 2, 4`. -/
def cgemmRegBFt.cached (t : Nat) (conjA conjB : Bool) : Kernel :=
  match t, conjA, conjB with
  | 1, false, false => cgemmRegBFt.k1NN
  | 1, true, false => cgemmRegBFt.k1CN
  | 1, false, true => cgemmRegBFt.k1NC
  | 1, true, true => cgemmRegBFt.k1CC
  | 2, false, false => cgemmRegBFt.k2NN
  | 2, true, false => cgemmRegBFt.k2CN
  | 2, false, true => cgemmRegBFt.k2NC
  | 2, true, true => cgemmRegBFt.k2CC
  | 4, false, false => cgemmRegBFt.k4NN
  | 4, true, false => cgemmRegBFt.k4CN
  | 4, false, true => cgemmRegBFt.k4NC
  | 4, true, true => cgemmRegBFt.k4CC
  | t, conjA, conjB => cgemmRegBF conjA conjB 16 16 t t 8

/-- The compiled `cgemmRegBFt` takes the kernel from the constants. -/
@[csimp] theorem cgemmRegBFt.Lemmas.eq_cached : @cgemmRegBFt = @cgemmRegBFt.cached := by
  funext t conjA conjB
  unfold cgemmRegBFt cgemmRegBFt.cached
  split <;> rfl

end NumLean.KernelLang
