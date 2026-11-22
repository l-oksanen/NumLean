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

`Gemm.row`, `Gemm.col` and `Gemm.entry` are the specification side; `Gemm.regRow`, `Gemm.regCol` and
`Gemm.padRead` are those of the register-blocked product of a batch (`Lib/GemmRegB.lean`). The theorems are in
`Lib/GemmLemmas.lean`, in the namespace `Gemm.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The tiled product with tiles of `ts`: `I`, `J`, `K` are the extents, `A` is `I x K` and `B` is `K x J`,
row-major. A work-group is a `ts x ts` square of work items; the work item `(ty, tx)` of the group `(gy, gx)` owns
the output `(i, j) = (gy ts + ty, gx ts + tx)`. Launch it over a grid of `⌈I / ts⌉ x ⌈J / ts⌉` groups. -/
def gemmTiled (ts : Nat) : Kernel :=
  kernel% (I J K : int) [A, B] -> [C] shared [As[ts * ts], Bs[ts * ts]] items [ty < ts, tx < ts] groups [gy, gx] =>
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

derive_steps gemmTiled

/-! ### The specification side

What the kernel computes, as Lean functions: the output `(row, col)` of the work item `lid` of the group `g` of a
grid of `gy x gx` groups, and the entry of the product as the fold over `k`. `Gemm.Lemmas.evalGroup_eq`
(`Lib/GemmLemmas.lean`) says that a group stores exactly these. `wty`, `wtx`, `regRow`, `regCol` and `padRead` are
the positions and the tiles of the register-blocked product of a batch (`gemmRegB`, `Lib/GemmRegB.lean`). -/

namespace Gemm

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The row of the work item `lid` in its `ts x ts` group. -/
def ty (ts lid : Nat) : Nat := lid / ts % ts
/-- The column of the work item `lid` in its group. -/
def tx (ts lid : Nat) : Nat := lid / 1 % ts
/-- The row of the group `g` in a grid with `gyn` rows and `gxn` columns of groups: what the kernel reads
(`Expr.gaxis 2 0`), which is `g / gxn` (`Gemm.Lemmas.gy_eq`). It is below `gyn` for a group of the grid
(`Gemm.Lemmas.gy_lt`). -/
def gy (gyn gxn g : Nat) : Nat := axisIndex [gyn, gxn] g 2 0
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

/-- The element `(i, j)` of a row-major matrix with rows of `m`, and zero outside `n x m`: what a tile of a
register-blocked product (`gemmRegB`, `Lib/GemmRegB.lean`) holds. -/
def padRead (X : BufView R .real) (n m i j : Nat) : R :=
  if i < n ∧ j < m then X.read (((i * m + j : Nat)) : Int) else litSciVal 0 true 1

end Gemm

end NumLean.KernelLang
