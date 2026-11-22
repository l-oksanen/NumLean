module

public import NumLean.Kernel.Lib.Gemm.RegB

/-!
# The pipelined register-blocked product of a batch

`gemmPipe wy wx gm gn kv v`: **`gemmRegB` with the exact loads, pipelined**. The work-group, the entries of a work
item, the tiles in shared memory and the order of the terms of every fold are those of `gemmRegB wy wx gm gn kv v
false true` (`Lib/Gemm/RegB.lean`): a work-group of `wy x wx` work items computes a `bm x bn` tile of a product of a
batch, every work item `tm x tn` entries in `gm x gn` groups of `v x v`, the tiles of `k` of depth `bk = kv v`, every
term added by one `fma`, `alpha * acc` stored. What changes is the order of the loads:

* the tiles of `A` and `B` are kept in **two pairs of shared arrays** (`As0`, `Bs0` and `As1`, `Bs1`) used
  alternately, and the step that adds the terms of the tile `t` (read from one pair) also loads the tile `t + 1`
  (into the other pair). So there is **one barrier per tile** (two in `gemmRegB`: one before the loads of a tile and
  one before its terms), and the device has the loads of the next tile in flight while it adds the terms of this
  one. The loop over the tiles is unrolled by two, since a step may not read a shared array that it stores to
  (`IR/Prog.lean`): the tiles `2 t2` (in `As0`, `Bs0`) and `2 t2 + 1` (in `As1`, `Bs1`) per iteration, and the
  last tile of an odd number of tiles after the loop. The first tile is loaded by a step of its own.
* the loads are the exact loads of `gemmRegB` only (no condition; `K / bk` tiles, `Gemm.ExactOK`), and every entry
  of a work item is inside the product, so the stores have no condition either. The launch is only made when the
  numbers satisfy `Gemm.ExactOK` (`Ops.gemmPickD`); the other launches take `gemmRegB`.

Measured on the RTX 5070 Ti (`Float32`, `128 x 128` blocks, `bk = 8`): `4096³` 4.32 ms against 4.95 for `gemmRegB`
with `bk = 16` (the hand-written `gemm_rc`, which this follows, 4.41; cuBLAS 4.13), `1024³` 85 against 98 µs; the
same bits.

Parameters: `I`, `J`, `K`, `GY`, `alpha`. Buffers: `A`, `B`. Output: `C` (the signature `Gemm.regSig`). The theorems
are in `Lib/Gemm/PipeLemmas.lean`, in the namespace `Gemm.Lemmas` (`evalGroup_pipe`, `pipe_independent`,
`pipe_covers`).

No proof obligation is kept here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The pipelined register-blocked product of a batch, `alpha` in the kernel**: `gemmRegB wy wx gm gn kv v false
true` with two pairs of shared tiles used alternately, one barrier per tile of `k` and the loads of the next tile
in the step that adds the terms of this one. For the launches of `Gemm.ExactOK` only; launch it over a grid of
`NB GY x J / bn` groups. -/
def gemmPipe (wy wx gm gn kv : Nat) (v : Nat := 4) : Kernel :=
  let tm := gm * v
  let tn := gn * v
  let bm := wy * tm
  let bn := wx * tn
  let bk := kv * v
  kernel% (I J K GY : int) (alpha : real) [A, B] -> [C]
      shared [As0[bk * bm], Bs0[bk * bn], As1[bk * bm], Bs1[bk * bn]]
      items [ty < wy, tx < wx] groups [gy, gx] =>
    let bat := gy / GY
    let row0 := (gy % GY) * ↑(bm)
    let col0 := gx * ↑(bn)
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    syncgroup
    -- the tile 0 into `As0`, `Bs0` (read only when `K` has a tile)
    for% e in group [0:(bm * kv)] do
      let va : real[v] := vload(A, ↑(v), bat * (I * (K / ↑(v))) + (row0 + e / ↑(kv)) * (K / ↑(v))
        + 0 / ↑(v) + e % ↑(kv))
      for% c in [0:v] do
        As0[((e % ↑(kv)) * ↑(v) + c) * ↑(bm) + e / ↑(kv)] := va[c]
    for% e in group [0:(bk * (wx * gn))] do
      let vb : real[v] := vload(B, ↑(v), bat * (K * (J / ↑(v))) + (0 + e / ↑(wx * gn)) * (J / ↑(v))
        + gx * ↑(wx * gn) + e % ↑(wx * gn))
      for% c in [0:v] do
        Bs0[e * ↑(v) + c] := vb[c]
    syncgroup
    for t2 in [0 : K / ↑(2 * bk)] do
      -- the terms of the tile `2 t2` (in `As0`, `Bs0`); the tile `2 t2 + 1` into `As1`, `Bs1`
      for% kk in [0:bk] do
        let ar : real[tm] := vec% m in [0:tm] => vload(As0, ↑(v), kk * ↑(wy * gm) + ty + ↑((m / v) * wy))[↑(m % v)]
        let br : real[tn] := vec% n in [0:tn] => vload(Bs0, ↑(v), kk * ↑(wx * gn) + tx + ↑((n / v) * wx))[↑(n % v)]
        acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
      for% e in group [0:(bm * kv)] do
        let va : real[v] := vload(A, ↑(v), bat * (I * (K / ↑(v))) + (row0 + e / ↑(kv)) * (K / ↑(v))
          + (t2 * ↑(2 * bk) + ↑(bk)) / ↑(v) + e % ↑(kv))
        for% c in [0:v] do
          As1[((e % ↑(kv)) * ↑(v) + c) * ↑(bm) + e / ↑(kv)] := va[c]
      for% e in group [0:(bk * (wx * gn))] do
        let vb : real[v] := vload(B, ↑(v), bat * (K * (J / ↑(v))) + (t2 * ↑(2 * bk) + ↑(bk) + e / ↑(wx * gn)) * (J / ↑(v))
          + gx * ↑(wx * gn) + e % ↑(wx * gn))
        for% c in [0:v] do
          Bs1[e * ↑(v) + c] := vb[c]
      syncgroup
      -- the terms of the tile `2 t2 + 1` (in `As1`, `Bs1`); the tile `2 t2 + 2`, if any, into `As0`, `Bs0`
      for% kk in [0:bk] do
        let ar : real[tm] := vec% m in [0:tm] => vload(As1, ↑(v), kk * ↑(wy * gm) + ty + ↑((m / v) * wy))[↑(m % v)]
        let br : real[tn] := vec% n in [0:tn] => vload(Bs1, ↑(v), kk * ↑(wx * gn) + tx + ↑((n / v) * wx))[↑(n % v)]
        acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
      if t2 * ↑(2 * bk) + ↑(3 * bk) <= K then
        for% e in group [0:(bm * kv)] do
          let va : real[v] := vload(A, ↑(v), bat * (I * (K / ↑(v))) + (row0 + e / ↑(kv)) * (K / ↑(v))
            + (t2 * ↑(2 * bk) + ↑(3 * bk) - ↑(bk)) / ↑(v) + e % ↑(kv))
          for% c in [0:v] do
            As0[((e % ↑(kv)) * ↑(v) + c) * ↑(bm) + e / ↑(kv)] := va[c]
        for% e in group [0:(bk * (wx * gn))] do
          let vb : real[v] := vload(B, ↑(v), bat * (K * (J / ↑(v))) + (t2 * ↑(2 * bk) + ↑(3 * bk) - ↑(bk) + e / ↑(wx * gn)) * (J / ↑(v))
            + gx * ↑(wx * gn) + e % ↑(wx * gn))
          for% c in [0:v] do
            Bs0[e * ↑(v) + c] := vb[c]
      syncgroup
    -- an odd number of tiles: the last one is in `As0`, `Bs0`
    if (K / ↑(bk)) % 2 == 1 then
      for% kk in [0:bk] do
        let ar : real[tm] := vec% m in [0:tm] => vload(As0, ↑(v), kk * ↑(wy * gm) + ty + ↑((m / v) * wy))[↑(m % v)]
        let br : real[tn] := vec% n in [0:tn] => vload(Bs0, ↑(v), kk * ↑(wx * gn) + tx + ↑((n / v) * wx))[↑(n % v)]
        acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
    for% m in [0:tm] do
      for% n in [0:tn] do
        C[bat * (I * J) + (row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)) * J
            + (col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v))] := alpha * acc[m, n]

derive_steps gemmPipe

end NumLean.KernelLang
