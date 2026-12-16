/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Fn
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.ElemKernel

/-!
# The complex products for a CPU: a strip of the result per work item

`cgemmK` (`Complex/Lib/Dense.lean`) computes one entry of the product per work item: one chain of additions,
which a CPU runs at the latency of an addition, and a walk down a column of `B`. Here a work item computes a
**strip of `tn` consecutive entries of one row** of `C = op(A) op(B)`:

```
for k in [0:K]:   acc[n] := acc[n] + op(A[r, k]) * op(B[k, col0 + n])      for the tn entries n of the strip
```

Every entry is still the left fold over `k`, from `0`, of the complex products (`Cx.mulSum`, the fold of `cgemmK`
and of NumLean's `Vector.tensorGemm`): a strip does not reorder the sum of an entry, it runs `tn` such sums side
by side. The `tn` sums of a work item are independent chains over consecutive entries of a row of `B`, which a C
compiler computes with vector instructions; so the result has the bits of `cgemmK`, and the host runs the strips
in its place when the product has at least `tn` columns (`Ops.cgemmNewByStrips`, `Complex/Ops/Strips.lean`; the benchmark is
`Benchmarks/Kernel/Host/ComplexBench.lean`, its numbers are in `docs/performance/host.md`).

* `cgemmStrip conjA conjB tn : ElemKernel (.mat tn 2)`: the strip `gx` of the row `r` of a batch of products,
  for row-major operands `nb x I x K` and `nb x K x J` and a launch over `[nb * I, ⌈J / tn⌉]`: the `tn` entries
  from the column `min (gx tn) (J - tn)` (the last strip is moved inward and overlaps the one before it, as the
  tiles of `gemmTileC`, `Lib/Gemm/TileC.lean`: for `J ≥ tn` every load is inside its buffer). The element of the
  work item is the `tn` pairs. The conjugation flags choose one of four kernels: `cgemmStrip.nn`, `cn`, `nc`,
  `cc`;
* `cuntile tn : ElemKernel (.vec 2)`: the entry `(r, j)` of the row-major product read from the strips, times
  `alpha`;
* `Cx.strips`, `Cx.stripped`: the two launches. `Cx.stripped conjA conjB tn nb I J K alpha A B` is the product,
  over `Fin (nb * I) × Fin J`; the same tensor as the launch of `cgemmK` (`Cx.Lemmas.stripped_eq`).

The matrix-vector product has the same form, with strips of rows:

* `cgemvStrip conjA tm : ElemKernel (.mat tm 2)` (the kernels `cgemvStrip.n`, `cgemvStrip.c`): `tm` consecutive
  entries of `op(A) x`, each the fold of `cgemvK`; `cuntileV tm`; `Cx.vstrips`, `Cx.vstripped`, the same tensor as
  the launch of `cgemvK` (`Cx.Lemmas.vstripped_eq`). The `tm` chains read `tm` rows of `A`, so the gain is that of
  independent chains, which is smaller than that of vectors over consecutive entries.

`Cx.Strip`, `Cx.VStrip`: a size of strip with its kernels as constants (`Cx.Strip.s16`, `s32`, `Cx.VStrip.s8`), which a launch
finds the code of.

The theorems are listed in `Complex/Lib/StripLemmas.lean` and proved in `Complex/Internal/Strip.lean`. No theorem
is kept here.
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

/-- A strip of `tn` consecutive entries of a row of the batched complex matrix product: the work item
`(r, gx)` of a launch over `[nb * I, ⌈J / tn⌉]` computes, for the row `r = b I + i` of the batch and the `tn`
columns `j` from `min (gx tn) (J - tn)`, the fold of `op(A[b, i, k]) * op(B[b, k, j])` in the order of `k`
(`Cx.mulSum`, the fold of `cgemmK`), for row-major operands; `op` conjugates the entries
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

/-- The entry `(r, j)` of the row-major product, read from the strips, times `alpha`: the pair of the strip
`(r, j / tn)` at the position of `j` in that strip (the strips placed as in `cgemmStrip`; `T` is the flat
storage of their scalars over a grid with `GX` strips a row). -/
def cuntile (tn : Nat) : ElemKernel (.vec 2) :=
  kernel% (GX : int) (alpha : real[2]) [T] : real[2] @[r < _R, j < J] =>
    let gx := j / ↑(tn)
    let col0 := min(J - ↑(tn), gx * ↑(tn))
    let q := ((r * GX + gx) * ↑(tn) + (j - col0)) * 2
    let p := vec(T[q], T[q + 1])
    return cmul(alpha, p)

/-- `cgemvStrip false`: no conjugation. -/
def cgemvStrip.n (tm : Nat) : ElemKernel (.mat tm 2) :=
  kernel% (I K : int) [A : real[2], x : real[2]] : real[tm, 2] @[gy < _GY] =>
    let row0 := min(I - ↑(tm), gy * ↑(tm))
    let mut acc : real[tm, 2] := mat% _m in [0:tm], _c in [0:2] => 0
    for k in [0:K] do
      let b := x[k]
      acc := mat% m in [0:tm], c in [0:2] => acc[m, c] + select(c == 0,
        A[(row0 + m) * K + k][0] * b[0] - A[(row0 + m) * K + k][1] * b[1],
        A[(row0 + m) * K + k][0] * b[1] + A[(row0 + m) * K + k][1] * b[0])
    return acc

/-- `cgemvStrip true`: the entries of `A` conjugated (the imaginary part of an entry of `A` negated). -/
def cgemvStrip.c (tm : Nat) : ElemKernel (.mat tm 2) :=
  kernel% (I K : int) [A : real[2], x : real[2]] : real[tm, 2] @[gy < _GY] =>
    let row0 := min(I - ↑(tm), gy * ↑(tm))
    let mut acc : real[tm, 2] := mat% _m in [0:tm], _c in [0:2] => 0
    for k in [0:K] do
      let b := x[k]
      acc := mat% m in [0:tm], c in [0:2] => acc[m, c] + select(c == 0,
        A[(row0 + m) * K + k][0] * b[0] - (-A[(row0 + m) * K + k][1]) * b[1],
        A[(row0 + m) * K + k][0] * b[1] + (-A[(row0 + m) * K + k][1]) * b[0])
    return acc

/-- A strip of `tm` consecutive entries of the complex matrix-vector product: the work item `gy` of a launch
over `[⌈I / tm⌉]` computes, for the `tm` rows `i` from `min (gy tm) (I - tm)`, the fold of `op(A[i, k]) * x[k]`
in the order of `k` (`Cx.mulSum`, the fold of `cgemvK`), for a row-major `I x K` matrix;
`op` conjugates the entries of `A` when `conjA` is set. The `tm` sums are independent chains, which a CPU runs
side by side. Its element is the `tm` pairs. Parameters: `I`, `K`. Buffers: `A`, `x`. For `tm ≤ I`. -/
def cgemvStrip (conjA : Bool) (tm : Nat) : ElemKernel (.mat tm 2) where
  sig := { params := [.int, .int], bufs := [.vec 2, .vec 2] }
  body :=
    match conjA with
    | false => (cgemvStrip.n tm).body
    | true => (cgemvStrip.c tm).body

/-- The entry `i` of the matrix-vector product, read from the strips, times `alpha`: the pair of the strip
`i / tm` at the position of `i` in that strip (the strips placed as in `cgemvStrip`; `T` is the flat storage of
their scalars). -/
def cuntileV (tm : Nat) : ElemKernel (.vec 2) :=
  kernel% (alpha : real[2]) [T] : real[2] @[i < I] =>
    let gy := i / ↑(tm)
    let row0 := min(I - ↑(tm), gy * ↑(tm))
    let q := (gy * ↑(tm) + (i - row0)) * 2
    let p := vec(T[q], T[q + 1])
    return cmul(alpha, p)

/-! ### The strips with their kernels -/

/-- The kernel of `cgemmStrip false false 16`, built once. -/
def cgemmStrip16.builtNN : Kernel := (cgemmStrip false false 16).toKernel

/-- The kernel of `cgemmStrip true false 16`, built once. -/
def cgemmStrip16.builtCN : Kernel := (cgemmStrip true false 16).toKernel

/-- The kernel of `cgemmStrip false true 16`, built once. -/
def cgemmStrip16.builtNC : Kernel := (cgemmStrip false true 16).toKernel

/-- The kernel of `cgemmStrip true true 16`, built once. -/
def cgemmStrip16.builtCC : Kernel := (cgemmStrip true true 16).toKernel

/-- The kernel of `cuntile 16`, built once. -/
def cuntile16.built : Kernel := (cuntile 16).toKernel

/-- The kernel of `cgemmStrip false false 32`, built once. -/
def cgemmStrip32.builtNN : Kernel := (cgemmStrip false false 32).toKernel

/-- The kernel of `cgemmStrip true false 32`, built once. -/
def cgemmStrip32.builtCN : Kernel := (cgemmStrip true false 32).toKernel

/-- The kernel of `cgemmStrip false true 32`, built once. -/
def cgemmStrip32.builtNC : Kernel := (cgemmStrip false true 32).toKernel

/-- The kernel of `cgemmStrip true true 32`, built once. -/
def cgemmStrip32.builtCC : Kernel := (cgemmStrip true true 32).toKernel

/-- The kernel of `cuntile 32`, built once. -/
def cuntile32.built : Kernel := (cuntile 32).toKernel

/-- The kernel of `cgemvStrip false 8`, built once. -/
def cgemvStrip8.builtPlain : Kernel := (cgemvStrip false 8).toKernel

/-- The kernel of `cgemvStrip true 8`, built once. -/
def cgemvStrip8.builtConj : Kernel := (cgemvStrip true 8).toKernel

/-- The kernel of `cuntileV 8`, built once. -/
def cuntileV8.built : Kernel := (cuntileV 8).toKernel

/-- **One width of strip with its kernels**: `cgemmStrip conjA conjB tn` for the four values of the flags and `cuntile tn`, each
as the constant that a launch finds the code of. -/
structure Cx.Strip where
  /-- The columns of a strip. -/
  tn : Nat
  /-- A strip has a column. -/
  tn_pos : 0 < tn
  /-- The kernels of the strips. -/
  strip : (conjA conjB : Bool) → Kernel
  /-- They are `cgemmStrip`. -/
  strip_eq : ∀ conjA conjB, strip conjA conjB = (cgemmStrip conjA conjB tn).toKernel
  /-- The kernel that reads the product from the strips. -/
  untile : Kernel
  /-- It is `cuntile`. -/
  untile_eq : untile = (cuntile tn).toKernel

/-- **One height of strip of the matrix-vector product with its kernels**: `cgemvStrip conjA tm` for the two values of the flag
and `cuntileV tm`. -/
structure Cx.VStrip where
  /-- The rows of a strip. -/
  tm : Nat
  /-- A strip has a row. -/
  tm_pos : 0 < tm
  /-- The kernels of the strips. -/
  strip : (conjA : Bool) → Kernel
  /-- They are `cgemvStrip`. -/
  strip_eq : ∀ conjA, strip conjA = (cgemvStrip conjA tm).toKernel
  /-- The kernel that reads the product from the strips. -/
  untile : Kernel
  /-- It is `cuntileV`. -/
  untile_eq : untile = (cuntileV tm).toKernel

/-- The constant of the two flags. -/
@[inline] def Cx.pickConj (nn cn nc cc : Kernel) (conjA conjB : Bool) : Kernel :=
  match conjA, conjB with
  | false, false => nn
  | true, false => cn
  | false, true => nc
  | true, true => cc

/-- The strips of `16` columns. -/
def Cx.Strip.s16 : Cx.Strip where
  tn := 16
  tn_pos := by decide
  strip := Cx.pickConj cgemmStrip16.builtNN cgemmStrip16.builtCN cgemmStrip16.builtNC cgemmStrip16.builtCC
  strip_eq := by intro conjA conjB; cases conjA <;> cases conjB <;> rfl
  untile := cuntile16.built
  untile_eq := rfl

/-- The strips of `32` columns. -/
def Cx.Strip.s32 : Cx.Strip where
  tn := 32
  tn_pos := by decide
  strip := Cx.pickConj cgemmStrip32.builtNN cgemmStrip32.builtCN cgemmStrip32.builtNC cgemmStrip32.builtCC
  strip_eq := by intro conjA conjB; cases conjA <;> cases conjB <;> rfl
  untile := cuntile32.built
  untile_eq := rfl

/-- The strips of `8` rows. -/
def Cx.VStrip.s8 : Cx.VStrip where
  tm := 8
  tm_pos := by decide
  strip := fun conjA => match conjA with
    | false => cgemvStrip8.builtPlain
    | true => cgemvStrip8.builtConj
  strip_eq := by intro conjA; cases conjA <;> rfl
  untile := cuntileV8.built
  untile_eq := rfl

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The scalars of the strips of the batched product of two row-major operands: one launch of `cgemmStrip` over
the grid of `Rn x ⌈J / tn⌉` strips (`Rn = nb * I` rows); the strip `(r, gx)` is the `tn * 2` scalars from the
position `(r ⌈J / tn⌉ + gx) (tn * 2)`. -/
@[jit_unfold]
def Cx.strips (conjA conjB : Bool) (tn Rn I J K : Nat) (A B : AnyBuf R (.vec 2))
    (S : Kernel := (cgemmStrip conjA conjB tn).toKernel) (hS : S = (cgemmStrip conjA conjB tn).toKernel := by rfl) :
    Tensor R (Fin (axesSize [Rn, (J + tn - 1) / tn] * (tn * 2))) :=
  (cgemmStrip conjA conjB tn).runFlat ((I : Int), ((J : Int), ((K : Int), ()))) (A, (B, ()))
    [Rn, (J + tn - 1) / tn] S hS

/-- `alpha` times the batched complex matrix product of two row-major operands, by strips of `tn` entries:
`A` is `nb x I x K`, `B` is `nb x K x J` (buffers of `real[2]`), and the result is over the `Rn = nb * I` rows
and the `J` columns. Two launches: the strips (`cgemmStrip`), then the matrix read from them (`cuntile`). For
`0 < tn ≤ J`; its entries are `Cx.Lemmas.getElem_stripped`, and it is the launch of `cgemmK`
(`Cx.Lemmas.stripped_eq`). -/
@[jit_unfold]
def Cx.stripped (conjA conjB : Bool) (tn Rn I J K : Nat) (alpha : SmallTensor R h(2)) (A B : AnyBuf R (.vec 2))
    (S : Kernel := (cgemmStrip conjA conjB tn).toKernel) (hS : S = (cgemmStrip conjA conjB tn).toKernel := by rfl)
    (U : Kernel := (cuntile tn).toKernel) (hU : U = (cuntile tn).toKernel := by rfl) :
    Tensor (SmallTensor R h(2)) (Fin Rn × Fin J) :=
  (cuntile tn).runArr ((((J + tn - 1) / tn : Nat) : Int), (alpha, ()))
    (AnyBuf.ofTensor (Cx.strips conjA conjB tn Rn I J K A B S hS), ()) (Fin Rn × Fin J) U hU

/-- The scalars of the strips of the matrix-vector product: one launch of `cgemvStrip` over `⌈I / tm⌉` strips;
the strip `gy` is the `tm * 2` scalars from the position `gy (tm * 2)`. -/
@[jit_unfold]
def Cx.vstrips (conjA : Bool) (tm I K : Nat) (A x : AnyBuf R (.vec 2))
    (S : Kernel := (cgemvStrip conjA tm).toKernel) (hS : S = (cgemvStrip conjA tm).toKernel := by rfl) :
    Tensor R (Fin (axesSize [(I + tm - 1) / tm] * (tm * 2))) :=
  (cgemvStrip conjA tm).runFlat ((I : Int), ((K : Int), ())) (A, (x, ())) [(I + tm - 1) / tm] S hS

/-- `alpha` times the complex matrix-vector product of a row-major `I x K` matrix and a vector, by strips of
`tm` rows. Two launches: the strips (`cgemvStrip`), then the vector read from them (`cuntileV`). For
`0 < tm ≤ I`; it is the launch of `cgemvK` (`Cx.Lemmas.vstripped_eq`). -/
@[jit_unfold]
def Cx.vstripped (conjA : Bool) (tm I K : Nat) (alpha : SmallTensor R h(2)) (A x : AnyBuf R (.vec 2))
    (S : Kernel := (cgemvStrip conjA tm).toKernel) (hS : S = (cgemvStrip conjA tm).toKernel := by rfl)
    (U : Kernel := (cuntileV tm).toKernel) (hU : U = (cuntileV tm).toKernel := by rfl) :
    Tensor (SmallTensor R h(2)) (Fin I) :=
  (cuntileV tm).runArr (alpha, ()) (AnyBuf.ofTensor (Cx.vstrips conjA tm I K A x S hS), ()) (Fin I) U hU

end

end NumLean.KernelLang
