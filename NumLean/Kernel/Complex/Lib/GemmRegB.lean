/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.GemmTiled
public import NumLean.Kernel.Lib.Gemm.RegB
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog

/-!
# The register-blocked complex matrix product of a batch

`cgemmRegB conjA conjB wy wx tm tn bk`, for a device backend: the batched product
`C[b] = alpha * op(A[b]) op(B[b])` of row-major complex operands (buffers of `real[2]`) into a flat output of reals
(the parts of every entry, `re` then `im`), computed by work-groups of `wy x wx` work items that each own `tm x tn`
entries of a `bm x bn` tile (`bm = wy tm`, `bn = wx tn`): the entry `m, n` of the work item `(ty, tx)` is the row
`ty + m wy`, the column `tx + n wx` of the tile (the rows and columns of `gemmRegB` with vectors of one entry:
`Gemm.rrow`, `Gemm.rcol` with `v = 1`). For every tile of `bk` values of `k` the group stages the tiles of
`op(A[b])` and `op(B[b])` in two shared arrays of `real[2]` (the conjugation is done once, when the tile is
staged), then every work item adds the terms to its sums, kept as two private matrices of reals (the real and the
imaginary parts). A term is added as `Cx.muladd` adds it, on the parts: `acc_re + (a_re b_re - a_im b_im)`,
`acc_im + (a_re b_im + a_im b_re)`; the terms of every entry in the order of `k`. At the end every entry inside
the product is stored as `alpha` times its sum (`Cx.mul`), its two parts at `2 p` and `2 p + 1`.

So **every entry is the value the work item of `cgemmTiled` computes** (`Cx.Tile.entry`: `alpha` times the left
fold of the products in the order of `k`), in every model: what differs is that an entry of an operand is loaded
from shared memory once per `tm` (`tn`) entries of the product, not once per entry.

The grid is `NB GY x ⌈J / bn⌉` groups: the rows of groups of the batch elements one after the other, `GY` each
(as for `gemmRegB`: `Gemm.gyb`, `Gemm.gyr`).

The conjugation flags are Lean booleans (`Complex/Pair.lean`), written in the kernel as literals (`↑(cA) == 1`)
that the code generator decides.

Parameters: `I`, `J`, `K`, `GY`, `alpha`. Buffers: `A`, `B` (of `real[2]`). Output: `C` (reals, `2 NB I J`).

* `cgemmRegB conjA conjB wy wx tm tn bk`: the kernel; `Cx.RegB.sig`: its signature; `Cx.RegB.params`: the
  parameters of a launch;
* `Cx.RegB.row`, `Cx.RegB.col`, `Cx.RegB.pos`: the positions of the entries of a work item;
* `cgemmRegB64 conjA conjB`: the kernel with blocks of `64 x 64` entries (`16 x 16` work items of `4 x 4`
  entries, `bk = 8`), the same object at every call.

The theorems are in `Complex/Lib/GemmRegBLemmas.lean`, proved in `Complex/Internal/GemmRegB.lean`. Proof obligation
kept here: `cgemmRegB64.Lemmas.eq_cached` (the `@[csimp]` equation).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The register-blocked complex product of a batch: work-groups of `wy x wx` work items, `tm x tn` entries per
work item, tiles of `bk` values of `k`; `alpha` in the kernel; the output flat (two reals per entry). Launch it over
a grid of `NB GY x ⌈J / (wx tn)⌉` groups. -/
def cgemmRegB (conjA conjB : Bool) (wy wx tm tn bk : Nat) : Kernel :=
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
    let mut accR : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    let mut accI : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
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
          accR := mat% m in [0:tm], n in [0:tn] => accR[m, n] + (ar[m] * br[n] - ai[m] * bi[n])
          accI := mat% m in [0:tm], n in [0:tn] => accI[m, n] + (ar[m] * bi[n] + ai[m] * br[n])
      else
        -- the last slice: only the `k` below `K`, in increasing order
        for kk in [0 : K - t * ↑(bk)] do
          let ar : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty + ↑(m * wy)][0]
          let ai : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty + ↑(m * wy)][1]
          let br : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx + ↑(n * wx)][0]
          let bi : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx + ↑(n * wx)][1]
          accR := mat% m in [0:tm], n in [0:tn] => accR[m, n] + (ar[m] * br[n] - ai[m] * bi[n])
          accI := mat% m in [0:tm], n in [0:tn] => accI[m, n] + (ar[m] * bi[n] + ai[m] * br[n])
    for% m in [0:tm] do
      for% n in [0:tn] do
        if row0 + ty + ↑(m * wy) < I && col0 + tx + ↑(n * wx) < J then
          C[2 * (gb * (I * J) + (row0 + ty + ↑(m * wy)) * J + (col0 + tx + ↑(n * wx)))] :=
            alpha[0] * accR[m, n] - alpha[1] * accI[m, n]
          C[2 * (gb * (I * J) + (row0 + ty + ↑(m * wy)) * J + (col0 + tx + ↑(n * wx))) + 1] :=
            alpha[0] * accI[m, n] + alpha[1] * accR[m, n]

derive_steps cgemmRegB

/-- The signature of `cgemmRegB`: `I`, `J`, `K`, `GY`, `alpha`; `A` and `B` of `real[2]`; `C` of reals. -/
abbrev Cx.RegB.sig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.int, Ty.vec 2], bufs := [Ty.vec 2, Ty.vec 2], outs := [Ty.real] }

namespace Cx.RegB

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The parameters of a launch of `cgemmRegB`: the extents, the rows of groups of a batch element, `alpha`. -/
abbrev params (I J K GY : Nat) (alpha : SmallTensor R h(2)) : Env R sig.params :=
  ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ())))))

/-- The position, in the output of pairs, of the entry `(i, j)` of the batch element `b`. -/
abbrev pos (I J b i j : Nat) : Nat := b * (I * J) + i * J + j

/-- The row, in the product of its batch element, of the entry `m` of the work item `lid` of the group `g`: the
row `ty + m wy` of the tile of the group (`Gemm.rrow` with vectors of one entry). -/
def row (wy wx tm GY gyn gxn g lid m : Nat) : Nat :=
  Gemm.gyr GY gyn gxn g * (wy * tm) + (Gemm.wty wy wx lid + m * wy)

/-- The column of the entry `n` of the work item `lid` of the group `g`: the column `tx + n wx` of the tile. -/
def col (wx tn gxn g lid n : Nat) : Nat := Gemm.gx gxn g * (wx * tn) + (Gemm.wtx wx lid + n * wx)

end Cx.RegB

/-! ### The kernels with blocks of `64`, built once -/

/-- The register-blocked complex product with blocks of `64 x 64` entries: work-groups of `16 x 16` work items
of `4 x 4` entries, tiles of `8` values of `k`: what `Cx.regB` (`Complex/Ops/GemmTiled.lean`) launches. -/
def cgemmRegB64 (conjA conjB : Bool) : Kernel := cgemmRegB conjA conjB 16 16 4 4 8

/-- `cgemmRegB64 false false`, built once. -/
def cgemmRegB64.builtNN : Kernel := cgemmRegB false false 16 16 4 4 8
/-- `cgemmRegB64 true false`, built once. -/
def cgemmRegB64.builtCN : Kernel := cgemmRegB true false 16 16 4 4 8
/-- `cgemmRegB64 false true`, built once. -/
def cgemmRegB64.builtNC : Kernel := cgemmRegB false true 16 16 4 4 8
/-- `cgemmRegB64 true true`, built once. -/
def cgemmRegB64.builtCC : Kernel := cgemmRegB true true 16 16 4 4 8

/-- `cgemmRegB64 conjA conjB` from the four constants. -/
def cgemmRegB64.cached (conjA conjB : Bool) : Kernel :=
  match conjA, conjB with
  | false, false => cgemmRegB64.builtNN
  | true, false => cgemmRegB64.builtCN
  | false, true => cgemmRegB64.builtNC
  | true, true => cgemmRegB64.builtCC

/-- The compiled `cgemmRegB64` takes the kernel from the four constants. -/
@[csimp] theorem cgemmRegB64.Lemmas.eq_cached : @cgemmRegB64 = @cgemmRegB64.cached := by
  funext conjA conjB
  cases conjA <;> cases conjB <;> rfl

end NumLean.KernelLang
