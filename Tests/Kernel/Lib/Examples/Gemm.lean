/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Steps

/-!
# The register-blocked matrix product: a kernel used by the tests

`gemmReg wy wx gm gn kv v`: the register-blocked product `C = A B` of an `I x K` and a `K x J` matrix (row-major,
flat), one matrix per launch. The analyses of `Tests/Kernel/Machine/` and the code generation of
`Tests/Kernel/Codegen/`, `Tests/Kernel/Host/` take it as an example of a work-group program with shared memory,
vector loads and private matrices. The product of the library is the batched kernel `gemmRegB`
(`NumLean/Kernel/Lib/Gemm/RegB.lean`), which is this kernel for a batch, with `alpha` in the kernel.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Examples

open NumLean.KernelLang NumLean.Tensor

/-- **The register-blocked product.** A work-group of `wy x wx` work items computes a `bm x bn` tile of
`C`; every work item owns `tm x tn` entries, kept in a private matrix, in `gm x gn` contiguous groups of `v` rows
and `v` columns (`tm = gm v`, `tn = gn v`, `bm = wy tm`, `bn = wx tn`), and the group stages `bk = kv v` values of
`k` of the tiles of `A` and `B` in shared memory. The sizes are given by their factors, so that every division
below is exact for every choice of them; the tiles are loaded in vectors of `v`, a work item loading
`⌈vectors / group size⌉` of them and skipping those beyond the tile. Every entry is still the fold over `k` in
order, every term added by one fused multiply-add (`fma`, `Lib/Prim.lean`). -/
def gemmReg (wy wx gm gn kv : Nat) (v : Nat := 1) : Kernel :=
  let tm := gm * v
  let tn := gn * v
  let bm := wy * tm
  let bn := wx * tn
  let bk := kv * v
  kernel% (I J K : int) [A, B] -> [C] shared [As[bk * bm], Bs[bk * bn]]
      items [ty < wy, tx < wx] groups [gy, gx] =>
    let row0 := gy * ↑(bm)
    let col0 := gx * ↑(bn)
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for t in [0 : (K + ↑(bk) - 1) / ↑(bk)] do
      -- The tile of `A`, `bm x bk`, in `bm * kv` vectors of `v` consecutive `k` of a row (the contiguous axis of
      -- `A`); their entries are stored to `As[k, row]`. A vector that is whole inside `A` and aligned (`K` a
      -- multiple of `v`) is one vector load; otherwise its entries are loaded one by one, zero outside.
      for% e in group [0:(bm * kv)] do
        let r := e / ↑(kv)
        let k0 := t * ↑(bk) + (e % ↑(kv)) * ↑(v)
        let va : real[v] := select(row0 + r < I && k0 + ↑(v - 1) < K && K % ↑(v) == 0,
          vload(A, ↑(v), (row0 + r) * (K / ↑(v)) + k0 / ↑(v)),
          vec% c in [0:v] => select(row0 + r < I && k0 + c < K, A[(row0 + r) * K + (k0 + c)], 0.0))
        for% c in [0:v] do
          As[((e % ↑(kv)) * ↑(v) + c) * ↑(bm) + r] := va[c]
      -- The tile of `B`, `bk x bn`, in `bk * (wx * gn)` vectors of `v` consecutive `j` of a row of `B`.
      for% e in group [0:(bk * (wx * gn))] do
        let kr := t * ↑(bk) + e / ↑(wx * gn)
        let j0 := col0 + (e % ↑(wx * gn)) * ↑(v)
        let vb : real[v] := select(kr < K && j0 + ↑(v - 1) < J && J % ↑(v) == 0,
          vload(B, ↑(v), kr * (J / ↑(v)) + j0 / ↑(v)),
          vec% c in [0:v] => select(kr < K && j0 + c < J, B[kr * J + (j0 + c)], 0.0))
        for% c in [0:v] do
          Bs[e * ↑(v) + c] := vb[c]
      syncgroup
      if K - t * ↑(bk) >= ↑(bk) then
        -- a full slice: the `bk` values of `k` unrolled
        for% kk in [0:bk] do
          -- the `tm` entries of `A` and the `tn` entries of `B` this work item needs for this `k`: `gm` and `gn`
          -- vectors of `v`
          let ar : real[tm] := vec% m in [0:tm] => vload(As, ↑(v), kk * ↑(wy * gm) + ty + ↑((m / v) * wy))[↑(m % v)]
          let br : real[tn] := vec% n in [0:tn] => vload(Bs, ↑(v), kk * ↑(wx * gn) + tx + ↑((n / v) * wx))[↑(n % v)]
          -- every sum takes its term, by one fused multiply-add
          acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
      else
        -- the last slice: only the `k` below `K`, in increasing order
        for kk in [0 : K - t * ↑(bk)] do
          let ar : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)]
          let br : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v)]
          acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
    for% m in [0:tm] do
      for% n in [0:tn] do
        if row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v) < I && col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v) < J then
          C[(row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)) * J + (col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v))] := acc[m, n]

derive_steps gemmReg

end NumLean.Tests.KernelLang.Examples
