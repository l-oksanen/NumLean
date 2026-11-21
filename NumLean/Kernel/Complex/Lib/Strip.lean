module

public import NumLean.Kernel.Complex.Fn
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Lib.GemmTile
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.ElemKernel

/-!
# The complex matrix product for a CPU: a strip of a row of the result per work item

`cgemmK` (`Complex/Lib/Dense.lean`) computes one entry of the product per work item: one chain of additions,
which a CPU runs at the latency of an addition, and a walk down a column of `B`. Here a work item computes a
**strip of `tn` consecutive entries of one row** of `C = op(A) op(B)`:

```
for k in [0:K]:   acc[n] := acc[n] + op(A[r, k]) * op(B[k, col0 + n])      for the tn entries n of the strip
```

Every entry is still **the left fold over `k`, from `0`, of the unfused complex products** (`Cx.mulSum`, the fold
of `cgemmK` and of NumLean's `Vector.tensorGemm`): a strip does not reorder the sum of an entry, it runs `tn`
such sums side by side. The `tn` sums of a work item are independent chains over consecutive entries of a row of
`B`, which a C compiler computes with vector instructions; so the result has the bits of `cgemmK`, several times
faster (`Tests/Kernel/Host/ComplexBench.lean`).

* `cgemmStrip conjA conjB tn : ElemKernel (.mat tn 2)`: the strip `gx` of the row `r` of a batch of products,
  for row-major operands `nb x I x K` and `nb x K x J` and a launch over `[nb * I, ⌈J / tn⌉]`: the `tn` entries
  from the column `min (gx tn) (J - tn)` (the last strip is moved inward and overlaps the one before it, as the
  tiles of `gemmTile`, `Lib/GemmTile.lean`: for `J ≥ tn` every load is inside its buffer). The element of the
  work item is the `tn` pairs. The conjugation flags are Lean booleans (four kernels: `cgemmStrip.nn`, `cn`,
  `nc`, `cc`);
* `cuntile tn : ElemKernel (.vec 2)`: the entry `(r, j)` of the row-major product read from the strips, times
  `alpha`;
* `Cx.strips`, `Cx.stripped`: the two launches. `Cx.stripped conjA conjB tn nb I J K alpha A B` is the product,
  over `Fin (nb * I) × Fin J`; **the same tensor as the launch of `cgemmK`** (`Cx.Lemmas.stripped_eq`).

The theorems are listed in `Complex/Lib/StripLemmas.lean` and proved in `Complex/Internal/Strip.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `cgemmStrip false false`: no conjugation. -/
def cgemmStrip.nn (tn : Nat) : ElemKernel (.mat tn 2) :=
  kernel% (I J K : int) [A : real[2], B : real[2]] : real[tn, 2] @[r < _R, gx < _GX] =>
    let b := r / I
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tn, 2] := mat% _n in [0:tn], _c in [0:2] => 0
    for k in [0:K] do
      let a := A[r * K + k]
      acc := mat% n in [0:tn], c in [0:2] => acc[n, c] + select(c == 0,
        a[0] * B[b * (K * J) + k * J + (col0 + n)][0] - a[1] * B[b * (K * J) + k * J + (col0 + n)][1],
        a[0] * B[b * (K * J) + k * J + (col0 + n)][1] + a[1] * B[b * (K * J) + k * J + (col0 + n)][0])
    return acc

/-- `cgemmStrip true false`: the entries of `A` conjugated. -/
def cgemmStrip.cn (tn : Nat) : ElemKernel (.mat tn 2) :=
  kernel% (I J K : int) [A : real[2], B : real[2]] : real[tn, 2] @[r < _R, gx < _GX] =>
    let b := r / I
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tn, 2] := mat% _n in [0:tn], _c in [0:2] => 0
    for k in [0:K] do
      let a := cconj(A[r * K + k])
      acc := mat% n in [0:tn], c in [0:2] => acc[n, c] + select(c == 0,
        a[0] * B[b * (K * J) + k * J + (col0 + n)][0] - a[1] * B[b * (K * J) + k * J + (col0 + n)][1],
        a[0] * B[b * (K * J) + k * J + (col0 + n)][1] + a[1] * B[b * (K * J) + k * J + (col0 + n)][0])
    return acc

/-- `cgemmStrip false true`: the entries of `B` conjugated (the imaginary part of an entry of `B` negated). -/
def cgemmStrip.nc (tn : Nat) : ElemKernel (.mat tn 2) :=
  kernel% (I J K : int) [A : real[2], B : real[2]] : real[tn, 2] @[r < _R, gx < _GX] =>
    let b := r / I
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tn, 2] := mat% _n in [0:tn], _c in [0:2] => 0
    for k in [0:K] do
      let a := A[r * K + k]
      acc := mat% n in [0:tn], c in [0:2] => acc[n, c] + select(c == 0,
        a[0] * B[b * (K * J) + k * J + (col0 + n)][0] - a[1] * (-B[b * (K * J) + k * J + (col0 + n)][1]),
        a[0] * (-B[b * (K * J) + k * J + (col0 + n)][1]) + a[1] * B[b * (K * J) + k * J + (col0 + n)][0])
    return acc

/-- `cgemmStrip true true`: the entries of both operands conjugated. -/
def cgemmStrip.cc (tn : Nat) : ElemKernel (.mat tn 2) :=
  kernel% (I J K : int) [A : real[2], B : real[2]] : real[tn, 2] @[r < _R, gx < _GX] =>
    let b := r / I
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let mut acc : real[tn, 2] := mat% _n in [0:tn], _c in [0:2] => 0
    for k in [0:K] do
      let a := cconj(A[r * K + k])
      acc := mat% n in [0:tn], c in [0:2] => acc[n, c] + select(c == 0,
        a[0] * B[b * (K * J) + k * J + (col0 + n)][0] - a[1] * (-B[b * (K * J) + k * J + (col0 + n)][1]),
        a[0] * (-B[b * (K * J) + k * J + (col0 + n)][1]) + a[1] * B[b * (K * J) + k * J + (col0 + n)][0])
    return acc

/-- **A strip of `tn` consecutive entries of a row of the batched complex matrix product**: the work item
`(r, gx)` of a launch over `[nb * I, ⌈J / tn⌉]` computes, for the row `r = b I + i` of the batch and the `tn`
columns `j` from `min (gx tn) (J - tn)`, the fold of `op(A[b, i, k]) * op(B[b, k, j])` in the order of `k`
(`Cx.mulSum`: the unfused accumulation, the fold of `cgemmK`), for row-major operands; `op` conjugates the entries
of the operand whose flag is set. Its element is the `tn` pairs. Parameters: `I`, `J`, `K`. Buffers: `A`, `B`.
For `tn ≤ J`. -/
def cgemmStrip (conjA conjB : Bool) (tn : Nat) : ElemKernel (.mat tn 2) where
  sig := { params := [.int, .int, .int], bufs := [.vec 2, .vec 2] }
  body :=
    match conjA, conjB with
    | false, false => (cgemmStrip.nn tn).body
    | true, false => (cgemmStrip.cn tn).body
    | false, true => (cgemmStrip.nc tn).body
    | true, true => (cgemmStrip.cc tn).body

/-- **The entry `(r, j)` of the row-major product, read from the strips, times `alpha`**: the pair of the strip
`(r, j / tn)` at the position of `j` in that strip (the strips placed as in `cgemmStrip`; `T` is the flat
storage of their scalars over a grid with `GX` strips a row). -/
def cuntile (tn : Nat) : ElemKernel (.vec 2) :=
  kernel% (GX : int) (alpha : real[2]) [T] : real[2] @[r < _R, j < J] =>
    let gx := j / ↑(tn)
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let q := ((r * GX + gx) * ↑(tn) + (j - col0)) * 2
    let p := vec(T[q], T[q + 1])
    return cmul(alpha, p)

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The scalars of the strips of the batched product of two row-major operands: one launch of `cgemmStrip` over
the grid of `Rn x ⌈J / tn⌉` strips (`Rn = nb * I` rows); the strip `(r, gx)` is the `tn * 2` scalars from the
position `(r ⌈J / tn⌉ + gx) (tn * 2)`. -/
def Cx.strips (conjA conjB : Bool) (tn Rn I J K : Nat) (A B : AnyBuf R (.vec 2)) :
    Tensor R (Fin (axesSize [Rn, (J + tn - 1) / tn] * (tn * 2))) :=
  (cgemmStrip conjA conjB tn).runFlat ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ()))
    [Rn, (J + tn - 1) / tn]

/-- **`alpha` times the batched complex matrix product of two row-major operands, by strips of `tn` entries**:
`A` is `nb x I x K`, `B` is `nb x K x J` (buffers of `real[2]`), and the result is over the `Rn = nb * I` rows
and the `J` columns. Two launches: the strips (`cgemmStrip`), then the matrix read from them (`cuntile`). For
`0 < tn ≤ J`; its entries are `Cx.Lemmas.getElem_stripped`, and it is the launch of `cgemmK`
(`Cx.Lemmas.stripped_eq`). -/
def Cx.stripped (conjA conjB : Bool) (tn Rn I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2)) :
    Tensor (SmallTensor R h(2)) (Fin Rn × Fin J) :=
  (cuntile tn).runArr ((((J + tn - 1) / tn : Nat) : Int), (alpha, ()))
    (AnyBuf.ofTensor (Cx.strips conjA conjB tn Rn I J K A B), ()) (Fin Rn × Fin J)

end

end NumLean.KernelLang
