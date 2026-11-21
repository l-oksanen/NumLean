module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Steps

/-!
# The matrix product as a work-group program

`gemmTiled ts`: the product `C = A B` of an `I x K` and a `K x J` matrix (row-major, flat), computed by
work-groups of `ts * ts` work items that each own one entry of a `ts x ts` tile of `C`.

For every tile of `ts` values of `k`, the group first stores the tiles of `A` and `B` it needs in two shared
arrays (zero outside the matrices), then every work item adds `As[ty, kk] * Bs[kk, tx]` for the `kk` of the tile
that are below `K`, in order, to its private sum. So every entry is the fold `acc + A[i, k] * B[k, j]` over
`k = 0, …, K - 1` in order: NumLean's `tensorGemm`. On the device it gives NumLeanOpenCL's `Tensor.matMul` bit for
bit, at the speed of its `gemm_tiled` (`lake exe gemmBench`).

A work-group is a `ts x ts` square of work items and the launch is a grid of `⌈I / ts⌉ x ⌈J / ts⌉` groups: the
kernel reads its positions `(ty, tx)` and `(gy, gx)` from the device, and divides nothing.

`Gemm.row`, `Gemm.col` and `Gemm.entry` are the specification side. The theorems are in `Lib/GemmLemmas.lean`, in
the namespace `Gemm.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The tiled product with tiles of `ts`: `I`, `J`, `K` are the extents, `A` is `I x K` and `B` is `K x J`,
row-major. A work-group is a `ts x ts` square of work items; the work item `(ty, tx)` of the group `(gy, gx)` owns
the output `(i, j) = (gy ts + ty, gx ts + tx)`. Launch it over a grid of `⌈I / ts⌉ x ⌈J / ts⌉` groups. -/
def gemmTiled (ts : Nat) : Kernel :=
  workgroup% (I J K : int) [A, B] -> [C] shared [As[ts * ts], Bs[ts * ts]] items [ty < ts, tx < ts] groups [gy, gx] =>
    let i := gy * ↑(ts) + ty
    let j := gx * ↑(ts) + tx
    let mut acc : real := 0
    for t in [0 : (K + ↑(ts) - 1) / ↑(ts)] do
      -- the tiles of `A` and `B` for these `ts` values of `k`, zero outside the matrices
      As[lid] := select(i < I && t * ↑(ts) + tx < K, A[i * K + (t * ↑(ts) + tx)], 0.0)
      Bs[lid] := select(t * ↑(ts) + ty < K && j < J, B[(t * ↑(ts) + ty) * J + j], 0.0)
      syncgroup
      for kk in [0 : ↑(ts)] do
        if t * ↑(ts) + kk < K then
          acc := fma(As[ty * ↑(ts) + kk], Bs[kk * ↑(ts) + tx], acc)
    if i < I && j < J then
      C[i * J + j] := acc

/-- **The register-blocked product.** A work-group of `wy x wx` work items computes a `bm x bn` tile of
`C`; every work item owns `tm x tn` entries, kept in a private matrix, in `gm x gn` contiguous groups of `v` rows
and `v` columns (`tm = gm v`, `tn = gn v`, `bm = wy tm`, `bn = wx tn`), and the group stages `bk = kv v` values of
`k` of the tiles of `A` and `B` in shared memory. The sizes are given by their factors, so that every division
below is exact for every choice of them; the tiles are loaded in vectors of `v`, a work item loading
`⌈vectors / group size⌉` of them and skipping those beyond the tile. Every entry is still the fold over `k` in
order, every term added by one fused multiply-add (`fma`, `Lib/Fma.lean`). -/
def gemmReg (wy wx gm gn kv : Nat) (v : Nat := 1) : Kernel :=
  let tm := gm * v
  let tn := gn * v
  let bm := wy * tm
  let bn := wx * tn
  let bk := kv * v
  workgroup% (I J K : int) [A, B] -> [C] shared [As[bk * bm], Bs[bk * bn]]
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

derive_steps gemmTiled
derive_steps gemmReg

/-! ### The specification side

What the kernel computes, as Lean functions: the output `(row, col)` of the work item `lid` of the group `g` of a
grid of `gy x gx` groups, and the entry of the product as the fold over `k`. `Gemm.Lemmas.evalGroup_eq`
(`Lib/GemmLemmas.lean`) says that a group stores exactly these. -/

namespace Gemm

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The row of the work item `lid` in its `ts x ts` group. -/
def ty (ts lid : Nat) : Nat := lid / ts % ts
/-- The column of the work item `lid` in its group. -/
def tx (ts lid : Nat) : Nat := lid / 1 % ts
/-- The row of the group `g` in a grid with `gyn` rows and `gxn` columns of groups. -/
def gy (gyn gxn g : Nat) : Nat := g / gxn % gyn
/-- The column of the group `g` in the grid. -/
def gx (gxn g : Nat) : Nat := g / 1 % gxn
/-- The row of the output of the work item. -/
def row (ts gyn gxn g lid : Nat) : Nat := gy gyn gxn g * ts + ty ts lid
/-- The column of the output of the work item. -/
def col (ts gxn g lid : Nat) : Nat := gx gxn g * ts + tx ts lid

/-- The row of the work item `lid` in a work-group of `wy x wx` work items. -/
def wty (wy wx lid : Nat) : Nat := lid / wx % wy
/-- The column of the work item `lid` in a work-group of `wy x wx`. -/
def wtx (wx lid : Nat) : Nat := lid / 1 % wx
/-- The row, inside the tile of its group, of the entry `m` of a work item in the row `ty` of a work-group with
`wy` rows: the entries come in contiguous groups of `v` rows. -/
def regRow (wy v ty m : Nat) : Nat := ty * v + (m / v * (v * wy) + m % v)
/-- The column, inside the tile, of the entry `n` of a work item in the column `tx`. -/
def regCol (wx v tx n : Nat) : Nat := tx * v + (n / v * (v * wx) + n % v)

/-- The fold of the first `n` terms of the entry `(i, j)` of the product, in the order of `k`, from `0`: every term
`A[i, k] * B[k, j]` is added by one fused multiply-add (`ROps.fma`: one rounding on floats). Over `ℝ` it is the sum
of the terms (`Gemm.Lemmas.entry_real`). -/
def entry (A B : BufView R .real) (J K : Nat) (i j : Nat) : Nat → R
  | 0 => 0
  | n + 1 => ROps.fma (A.read (((i * K + n : Nat) : Int))) (B.read (((n * J + j : Nat) : Int))) (entry A B J K i j n)

/-! ### The specification side of `gemmReg` -/

/-- The private variables of a work item of `gemmReg`: `(acc, col0, row0, ty, tx)`. -/
abbrev RegPriv (gm gn v : Nat) : List Ty := [.mat (gm * v) (gn * v), .int, .int, .int, .int]

/-- The row of the output of the entry `m` of the work item `lid` of the group `g`. -/
def rrow (wy wx gm v gyn gxn g lid m : Nat) : Nat :=
  gy gyn gxn g * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m
/-- The column of the output of the entry `n` of the work item. -/
def rcol (wx gn v gxn g lid n : Nat) : Nat :=
  gx gxn g * (wx * (gn * v)) + regCol wx v (wtx wx lid) n

/-- The signature of the body of `gemmReg`: the indices of the group, then `I`, `J`, `K`; `A` and `B`; `C`. -/
abbrev regSig : Sig :=
  { params := counters 2 ++ [Ty.int, Ty.int, Ty.int], bufs := [Ty.real, Ty.real], outs := [Ty.real] }

/-- The context of the work item `lid` of the group `g` of `gemmReg` in the tile `t` of `k`. -/
abbrev regCtx (wy wx : Nat) (I J K gyn gxn g : Nat) (A B : BufView R .real) (t : Int)
    (sh : Bufs R [Ty.real, Ty.real]) (lid : Nat) :
    Ctx R (wsig { params := counters 2 ++ [Ty.int, Ty.int, Ty.int], bufs := [Ty.real, Ty.real], outs := [Ty.real] }
      [Ty.real, Ty.real] 1) :=
  wctx (wy * wx) ((axisEnv 2 [gyn, gxn] g).append ((I : Int), ((J : Int), ((K : Int), ())))) (A, (B, ())) g (t, ()) sh lid

/-- The locals of a work item of `gemmReg` with the sums `acc`. -/
abbrev regLocals (wy wx gm gn v gyn gxn g lid : Nat) (acc : SmallTensor R h(gm * v, gn * v)) :
    Env R (RegPriv gm gn v) :=
  (acc, ((gx gxn g * (wx * (gn * v)) : Nat) : Int), ((gy gyn gxn g * (wy * (gm * v)) : Nat) : Int),
    ((wty wy wx lid : Nat) : Int), ((wtx wx lid : Nat) : Int), ())

/-- The element `(i, j)` of a row-major matrix with rows of `m`, and zero outside `n x m`. -/
def padRead (X : BufView R .real) (n m i j : Nat) : R :=
  if i < n ∧ j < m then X.read (((i * m + j : Nat)) : Int) else litSciVal 0 true 1

/-- The store of the component `c` of the vector `e` of the tile of `A`, in the tile `t` of `k`. -/
def tileAStore (wy gm kv v I K gyn gxn g : Nat) (A : BufView R .real) (t e c : Nat) :
    Write R ([Ty.real, Ty.real] ++ [Ty.real]) :=
  { τ := .real, target := .here, idx := (((e % kv * v + c) * (wy * (gm * v)) + e / kv : Nat) : Int),
    val := padRead A I K (gy gyn gxn g * (wy * (gm * v)) + e / kv) (t * (kv * v) + (e % kv * v + c)) }

/-- The store of the component `c` of the vector `e` of the tile of `B`. -/
def tileBStore (wx gn kv v J K gxn g : Nat) (B : BufView R .real) (t e c : Nat) :
    Write R ([Ty.real, Ty.real] ++ [Ty.real]) :=
  { τ := .real, target := .there .here, idx := ((e * v + c : Nat) : Int),
    val := padRead B K J (t * (kv * v) + e / (wx * gn)) (gx gxn g * (wx * (gn * v)) + (e % (wx * gn) * v + c)) }

/-- The sums of a work item after `n` terms: for every entry inside the product, the fold of the first `n` terms. -/
def RegAcc (wy wx gm gn v I J K : Nat) (A B : BufView R .real) (gyn gxn g lid : Nat) (n : Nat)
    (acc : SmallTensor R h(gm * v, gn * v)) : Prop :=
  ∀ (m : Fin (gm * v)) (c : Fin (gn * v)),
    rrow wy wx gm v gyn gxn g lid m.val < I → rcol wx gn v gxn g lid c.val < J →
      acc[(m, c)] = entry A B J K (rrow wy wx gm v gyn gxn g lid m.val) (rcol wx gn v gxn g lid c.val) n

/-- The state of a group of `gemmReg` after `t` tiles of `k`: nothing stored to the output, the shared tiles have
their sizes, and every work item holds its position and the folds of the first `min (t bk) K` terms. -/
def RegInv (wy wx gm gn kv v I J K : Nat) (A B : BufView R .real) (gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.real, .real] [.real] (wy * wx) (RegPriv gm gn v)) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v gyn gxn g lid acc ∧
    RegAcc wy wx gm gn v I J K A B gyn gxn g lid (min (t * (kv * v)) K) acc

end Gemm

end NumLean.KernelLang
