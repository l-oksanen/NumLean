module

public import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.Prog

/-!
# The register-blocked matrix product of a batch, with `alpha` in the kernel

`gemmRegB wy wx gm gn kv v al ex`: **the register-blocked product** of a batch, the launch that is the whole of
`tensorGemmNew` on a device. A work-group of `wy x wx` work items computes a `bm x bn` tile of a product `C = A B`;
every work item owns `tm x tn` entries, kept in a private matrix, in `gm x gn` contiguous groups of `v` rows and `v`
columns (`tm = gm v`, `tn = gn v`, `bm = wy tm`, `bn = wx tn`), and the group stages `bk = kv v` values of `k` of
the tiles of `A` and `B` in shared memory. The sizes are given by their factors, so that every division is exact
for every choice of them; the tiles are loaded in vectors of `v`, a work item loading `⌈vectors / group size⌉` of
them and skipping those beyond the tile. Every entry is the fold over `k` in order, every term added by one fused
multiply-add (`fma`, `Lib/Prim.lean`). Besides:

* **a batch of products in one launch**: the buffers hold the matrices of the batch elements one after the other
  (`A`: `I x K` each, `B`: `K x J`, `C`: `I x J`), and the rows of groups of the launch are those of the batch
  elements one after the other, `GY` rows of groups each: the group in the row `gy` works on the batch element
  `gy / GY`, on its row of groups `gy % GY`. One product is a launch of `GY` rows of groups;
* **`alpha` in the kernel**: the entry stored is `alpha * acc`, one product after the fold;
* **aligned loads** (`al = true`): the vector of `v` consecutive entries of a row of `A` (of `B`) is one vector
  load when it is inside the matrix, and zero otherwise, with no element-by-element path. That is the value of the
  loads of `al = false` when `K` and `J` are multiples of `v` (then a vector starts at a multiple of `v` and is
  inside the matrix entirely or not at all), and the launch is only made then (`Ops.gemmNewByBlocks`). The element-by-element
  path of the loads costs a third of the speed of the product on the RTX 5070 Ti even where it is never taken (it
  is code, registers and branches the device compiler cannot drop: 20.2 against 28.3 TFLOP/s at `4096³` in
  `Float32`). The test of the vector is the one of `al = false` (`k0 + (v - 1) < K`), which NumLean's analysis of
  the bounds of a launch (`Kernel.launchInBounds`) uses to run the copy of the code without bounds tests; a test of
  the first entry only, equivalent for `K` a multiple of `v`, leaves that analysis without the bound of the vector,
  and the launch runs the copy with bounds tests (`5870` against `4923` µs at `4096³`). The flag is written with
  literals (`↑(a1) == 1`), which the code generator decides: the text of `al = true` has no element-by-element
  path, and the text of `al = false` loads a vector that is not whole inside the matrix element by element;
* **exact loads** (`ex = true`): every vector is one load **without a condition**, and the number of tiles of `k` is
  `K / bk`. That is the value of the loads above when every tile of every group is inside its matrices
  (`Gemm.ExactOK`: `K` a multiple of `bk`, `J` of `v`, the `GY` rows and the `gxn` columns of groups ending inside
  `I x J`), and the launch is only made then (`Ops.gemmPickD`). The condition is the literal disjunction
  `↑(e1) == 1 || …`, which the code generator drops; with `e1 = 0` it is the condition of the other loads, and
  the analysis of the bounds of a launch reads the disjunction with a first side decided `false` as its second
  side (`InBounds.exprSV`). With `K / bk` tiles that analysis bounds every vector by the numbers of the launch
  (with `⌈K / bk⌉` it cannot: its bound of the last tile is past `K`), so the launch runs the code without bounds
  tests.

Parameters: `I`, `J`, `K`, `GY`, `alpha`. Buffers: `A`, `B`. Output: `C`.

The specification side is in the namespace `Gemm`: `Gemm.drop`, `Gemm.gyr`, `Gemm.gyb`, `Gemm.batA`, `Gemm.batB`,
`Gemm.rrow`, `Gemm.rcol`, `Gemm.regSig`, with those of `Lib/Gemm.lean`. The theorems are in
`Lib/Gemm/RegBLemmas.lean`, in the namespace `Gemm.Lemmas` (`evalGroup_regB`, `regB_independent`, …).

No proof obligation is kept here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- What `gemmRegB` adds to `K` before it divides by the depth `bk` of a tile to count the tiles of `k`: `bk - 1`
(`⌈K / bk⌉` tiles), and `0` with the exact loads (`K` is a multiple of `bk`, and the analysis of the bounds of a
launch then sees that the last tile ends at `K`). -/
def Gemm.regPad (ex : Bool) (bk : Nat) : Nat := if ex then 0 else bk - 1

/-- **The register-blocked product of a batch, `alpha` in the kernel**: work-groups of `wy x wx` work items,
`gm x gn` groups of `v x v` entries per work item, `kv` vectors of `k` per tile, for the batch elements one after
the other (`GY` rows of groups each), every entry stored as `alpha` times its fold; with `al = true` the loads of
the tiles are vector loads only (for `K` and `J` multiples of `v`), with `ex = true` vector loads without a
condition (for the launches of `Gemm.ExactOK`). Launch it over a grid of `NB GY x ⌈J / bn⌉` groups. -/
def gemmRegB (wy wx gm gn kv : Nat) (v : Nat := 1) (al : Bool := false) (ex : Bool := false) : Kernel :=
  let tm := gm * v
  let tn := gn * v
  let bm := wy * tm
  let bn := wx * tn
  let bk := kv * v
  -- the flags of the aligned and of the exact loads, as literals the code generator decides
  let a1 : Nat := if al then 1 else 0
  let e1 : Nat := if ex then 1 else 0
  -- the number of tiles of `k` is `⌈K / bk⌉`, and `K / bk` for the exact loads (`K` a multiple of `bk`)
  let pad : Nat := Gemm.regPad ex bk
  kernel% (I J K GY : int) (alpha : real) [A, B] -> [C] shared [As[bk * bm], Bs[bk * bn]]
      items [ty < wy, tx < wx] groups [gy, gx] =>
    -- the batch element of the group, and its row of groups inside the batch element
    let bat := gy / GY
    let row0 := (gy % GY) * ↑(bm)
    let col0 := gx * ↑(bn)
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for t in [0 : (K + ↑(pad)) / ↑(bk)] do
      -- The tile of `A`, `bm x bk`, in `bm * kv` vectors of `v` consecutive `k` of a row (the contiguous axis of
      -- `A`); their entries are stored to `As[k, row]`.
      for% e in group [0:(bm * kv)] do
        let r := e / ↑(kv)
        let k0 := t * ↑(bk) + (e % ↑(kv)) * ↑(v)
        let va : real[v] := select(↑(e1) == 1 || (row0 + r < I && k0 + ↑(v - 1) < K && (↑(a1) == 1 || K % ↑(v) == 0)),
          vload(A, ↑(v), bat * (I * (K / ↑(v))) + (row0 + r) * (K / ↑(v)) + k0 / ↑(v)),
          vec% c in [0:v] => select(↑(a1) == 0 && row0 + r < I && k0 + c < K,
            A[bat * (I * K) + (row0 + r) * K + (k0 + c)], 0.0))
        for% c in [0:v] do
          As[((e % ↑(kv)) * ↑(v) + c) * ↑(bm) + r] := va[c]
      -- The tile of `B`, `bk x bn`, in `bk * (wx * gn)` vectors of `v` consecutive `j` of a row of `B`.
      for% e in group [0:(bk * (wx * gn))] do
        let kr := t * ↑(bk) + e / ↑(wx * gn)
        let j0 := col0 + (e % ↑(wx * gn)) * ↑(v)
        let vb : real[v] := select(↑(e1) == 1 || (kr < K && j0 + ↑(v - 1) < J && (↑(a1) == 1 || J % ↑(v) == 0)),
          vload(B, ↑(v), bat * (K * (J / ↑(v))) + kr * (J / ↑(v)) + j0 / ↑(v)),
          vec% c in [0:v] => select(↑(a1) == 0 && kr < K && j0 + c < J,
            B[bat * (K * J) + kr * J + (j0 + c)], 0.0))
        for% c in [0:v] do
          Bs[e * ↑(v) + c] := vb[c]
      syncgroup
      if K - t * ↑(bk) >= ↑(bk) then
        -- a full slice: the `bk` values of `k` unrolled
        for% kk in [0:bk] do
          let ar : real[tm] := vec% m in [0:tm] => vload(As, ↑(v), kk * ↑(wy * gm) + ty + ↑((m / v) * wy))[↑(m % v)]
          let br : real[tn] := vec% n in [0:tn] => vload(Bs, ↑(v), kk * ↑(wx * gn) + tx + ↑((n / v) * wx))[↑(n % v)]
          acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
      else
        -- the last slice: only the `k` below `K`, in increasing order
        for kk in [0 : K - t * ↑(bk)] do
          let ar : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)]
          let br : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v)]
          acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
    for% m in [0:tm] do
      for% n in [0:tn] do
        if row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v) < I
            && col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v) < J then
          C[bat * (I * J) + (row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)) * J
              + (col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v))] := alpha * acc[m, n]

derive_steps gemmRegB

/-! ### The specification side -/

namespace Gemm

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The view without its first `off` elements: the element `i` is the element `off + i`. The part of a buffer
that a kernel reads at an offset (a batch element of a batch of matrices). -/
def drop {τ : Ty} (b : BufView R τ) (off : Nat) : BufView R τ :=
  { size := b.size - off, get := fun i => b.get (off + i) }

/-- The row of the group `g` inside its batch element, when a batch element has `GY` rows of groups: the rows of
groups of the launch are those of the batch elements one after the other. -/
def gyr (GY gyn gxn g : Nat) : Nat := gy gyn gxn g % GY
/-- The batch element of the group `g`. -/
def gyb (GY gyn gxn g : Nat) : Nat := gy gyn gxn g / GY
/-- The matrix `A` of the batch element of the group `g`: the buffer from the offset of that matrix. -/
def batA (GY I K gyn gxn g : Nat) (A : BufView R .real) : BufView R .real := drop A (gyb GY gyn gxn g * (I * K))
/-- The matrix `B` of the batch element of the group `g`. -/
def batB (GY J K gyn gxn g : Nat) (B : BufView R .real) : BufView R .real := drop B (gyb GY gyn gxn g * (K * J))

/-- The row of the output of the entry `m` of the work item `lid` of the group `g`, inside its batch element. -/
def rrow (wy wx gm v GY gyn gxn g lid m : Nat) : Nat :=
  gyr GY gyn gxn g * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m
/-- The column of the output of the entry `n` of the work item. -/
def rcol (wx gn v gxn g lid n : Nat) : Nat :=
  gx gxn g * (wx * (gn * v)) + regCol wx v (wtx wx lid) n

/-- **The launch numbers for which the exact loads of `gemmRegB … (ex := true)` read the matrices**: `K` is a
multiple of the depth `kv v` of a tile and `J` of `v`, and every tile of every group is inside its matrices: the
`GY` rows of groups of a batch element and the `gxn` columns of groups end inside its `I x J` (so `I = GY bm` and
`J = gxn bn` when the grid covers the product). -/
def ExactOK (wy wx gm gn kv v I J K GY gxn : Nat) : Prop :=
  K % (kv * v) = 0 ∧ J % v = 0 ∧ 0 < GY ∧ GY * (wy * (gm * v)) ≤ I ∧ 0 < gxn ∧ gxn * (wx * (gn * v)) ≤ J

/-- `ExactOK` is decided by the numbers. -/
instance instDecidableExactOK (wy wx gm gn kv v I J K GY gxn : Nat) :
    Decidable (ExactOK wy wx gm gn kv v I J K GY gxn) := by
  unfold ExactOK; exact inferInstance

/-- The signature of `gemmRegB`: `I`, `J`, `K`, `GY`, `alpha`; `A` and `B`; `C`. -/
abbrev regSig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.int, Ty.real], bufs := [Ty.real, Ty.real], outs := [Ty.real] }

end Gemm

end NumLean.KernelLang
