/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Fn
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.Layout

/-!
# Complex kernels on buffers of `real[2]`: per-element kernels

Per-element kernels with an output of `real[2]`: the work item `gid` of a launch computes the complex entry
`gid` of a fresh row-major tensor. They are written in the kernel notation with the complex kernel functions of
`Complex/Fn.lean`; a launch is `ElemKernel.runArr` (no proof is asked). These are the kernels the host compiles
(`Host/Lib/Complex.lean`).

* `cgatherN r`: the entry of a buffer of `real[2]` at the position of the row-major position `gid` in a layout
  over `r` axes (the complex `gatherN`);
* `couterK`: `(alpha * u[gid / J]) * v[gid % J]`, an entry of the outer product of two row-major vectors;
* `cgemvK conjA`: `alpha * ∑ₖ op(A[gid, k]) * x[k]` for a row-major `I x K` matrix, where `op` conjugates when
  `conjA` is set;
* `cgemmK conjA conjB`: `alpha * ∑ₖ op(A[b, i, k]) * op(B[b, k, j])` for row-major operands of `nb x I x K` and
  `nb x K x J`, at `gid = (b I + i) J + j` (the complex `gemmBatch`);
* `cdotK`: `∑ₑ conj(x[e]) * y[e]` over `N` entries, by one work item;
* `csumK`: `∑ₑ x[e]` over `N` entries, by one work item;
* `Cx.mulSum`, `Cx.sumN`: the sums of these kernels on pairs, the specification side.

**The sums are left folds from `0` in the order of the index**, with the accumulation `acc + a * b` of `cmuladd`:
the order and the operations of NumLean's specifications (`Vector.tensorGemv`, `tensorGemm`, `tensorDot`,
`tensorSum`), so the kernels return their bits. The conjugation flags choose one of the kernels `cgemvK.plain`,
`cgemvK.conj` and `cgemmK.nn`, `cn`, `nc`, `cc` (`Complex/Pair.lean`).

The theorems (what a work item computes, in every model) are listed in `Complex/Lib/DenseLemmas.lean` and proved
in `Complex/Internal/Dense.lean`.

`cgatherN.built r`, `couterK.built`, `cgemvK.built conjA`, `cgemmK.built conjA conjB`, `cdotK.built`,
`csumK.built` are the kernels of these per-element kernels (`ElemKernel.toKernel`) as objects built once (a table
for `cgatherN`, constants for the others): the launches of `Complex/Ops/Products.lean` hand them to the backend
(`ElemKernel.runArr … (K := X.built)`). Proof obligations kept here, the `@[csimp]` equations:
`cgatherN.Lemmas.built_eq_cached`, `cgemvK.Lemmas.built_eq_cached`, `cgemmK.Lemmas.built_eq_cached`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The sum of the first `n` complex products `f k * g k`, in the order of `k`, from `0`, on pairs: the
accumulation is `acc + f k * g k` (`Cx.muladd`). -/
def mulSum (f g : Nat → SmallTensor R h(2)) : Nat → SmallTensor R h(2)
  | 0 => 0
  | n + 1 => muladd (mulSum f g n) (f n) (g n)

/-- The sum of the first `n` pairs `f k`, in the order of `k`, from `0`. -/
def sumN (f : Nat → SmallTensor R h(2)) : Nat → SmallTensor R h(2)
  | 0 => 0
  | n + 1 => add (sumN f n) (f n)

end Cx

/-- The complex entry of a layout over `r` axes at the row-major position of the work item. Parameters: the
`3 r + 1` integers of the layout (`Axes.layoutInts`). -/
def cgatherN (r : Nat) : ElemKernel (.vec 2) where
  sig := { params := List.replicate (3 * r + 1) Ty.int, bufs := [.vec 2] }
  body := .ret (.load .here (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) id .gid))

/-- An entry of the complex outer product of two row-major vectors: the work item `gid = i J + j` computes
`(alpha * u[i]) * v[j]`. -/
def couterK : ElemKernel (.vec 2) := kernel% (J : int) (alpha : real[2]) [u : real[2], v : real[2]] : real[2] =>
  let au := cmul(alpha, u[gid / J])
  return cmul(au, v[gid % J])

/-- `cgemvK false`: the matrix-vector product without conjugation. -/
def cgemvK.plain : ElemKernel (.vec 2) :=
  kernel% (K : int) (alpha : real[2]) [A : real[2], x : real[2]] : real[2] =>
    let mut acc : real[2] := 0
    for k in [0:K] do
      acc := cmuladd(acc, A[gid * K + k], x[k])
    return cmul(alpha, acc)

/-- `cgemvK true`: the matrix-vector product with the entries of the matrix conjugated. -/
def cgemvK.conj : ElemKernel (.vec 2) :=
  kernel% (K : int) (alpha : real[2]) [A : real[2], x : real[2]] : real[2] =>
    let mut acc : real[2] := 0
    for k in [0:K] do
      let a := cconj(A[gid * K + k])
      acc := cmuladd(acc, a, x[k])
    return cmul(alpha, acc)

/-- The complex matrix-vector product, row by row: the work item `gid` is the row; `K` is the length of a
row; the entries of `A` are conjugated when `conjA` is set. Parameters: `K`, `alpha`. Buffers: `A`, `x`. -/
def cgemvK (conjA : Bool) : ElemKernel (.vec 2) where
  sig := { params := [.int, .vec 2], bufs := [.vec 2, .vec 2] }
  body :=
    match conjA with
    | false => cgemvK.plain.body
    | true => cgemvK.conj.body

/-- `cgemmK false false`. -/
def cgemmK.nn : ElemKernel (.vec 2) :=
  kernel% (I J K : int) (alpha : real[2]) [A : real[2], B : real[2]] : real[2] =>
    let b := gid / (I * J)
    let i := (gid / J) % I
    let j := gid % J
    let mut acc : real[2] := 0
    for k in [0:K] do
      acc := cmuladd(acc, A[b * (I * K) + i * K + k], B[b * (K * J) + k * J + j])
    return cmul(alpha, acc)

/-- `cgemmK true false`: the entries of `A` conjugated. -/
def cgemmK.cn : ElemKernel (.vec 2) :=
  kernel% (I J K : int) (alpha : real[2]) [A : real[2], B : real[2]] : real[2] =>
    let b := gid / (I * J)
    let i := (gid / J) % I
    let j := gid % J
    let mut acc : real[2] := 0
    for k in [0:K] do
      let a := cconj(A[b * (I * K) + i * K + k])
      acc := cmuladd(acc, a, B[b * (K * J) + k * J + j])
    return cmul(alpha, acc)

/-- `cgemmK false true`: the entries of `B` conjugated. -/
def cgemmK.nc : ElemKernel (.vec 2) :=
  kernel% (I J K : int) (alpha : real[2]) [A : real[2], B : real[2]] : real[2] =>
    let b := gid / (I * J)
    let i := (gid / J) % I
    let j := gid % J
    let mut acc : real[2] := 0
    for k in [0:K] do
      let bb := cconj(B[b * (K * J) + k * J + j])
      acc := cmuladd(acc, A[b * (I * K) + i * K + k], bb)
    return cmul(alpha, acc)

/-- `cgemmK true true`: the entries of both operands conjugated. -/
def cgemmK.cc : ElemKernel (.vec 2) :=
  kernel% (I J K : int) (alpha : real[2]) [A : real[2], B : real[2]] : real[2] =>
    let b := gid / (I * J)
    let i := (gid / J) % I
    let j := gid % J
    let mut acc : real[2] := 0
    for k in [0:K] do
      let a := cconj(A[b * (I * K) + i * K + k])
      let bb := cconj(B[b * (K * J) + k * J + j])
      acc := cmuladd(acc, a, bb)
    return cmul(alpha, acc)

/-- The batched complex matrix product, entry by entry: the work item `gid = (b I + i) J + j` computes
`alpha` times the fold of `op(A[b, i, k]) * op(B[b, k, j])` in the order of `k`, for row-major operands; `op`
conjugates the entries of the operand whose flag is set. Parameters: `I`, `J`, `K`, `alpha`. Buffers: `A`, `B`. -/
def cgemmK (conjA conjB : Bool) : ElemKernel (.vec 2) where
  sig := { params := [.int, .int, .int, .vec 2], bufs := [.vec 2, .vec 2] }
  body :=
    match conjA, conjB with
    | false, false => cgemmK.nn.body
    | true, false => cgemmK.cn.body
    | false, true => cgemmK.nc.body
    | true, true => cgemmK.cc.body

/-- The sesquilinear dot product of two row-major complex vectors of `N` entries, by one work item:
`∑ₑ conj(x[e]) * y[e]`, a left fold from `0` in the order of `e` (the order of NumLean's `tensorDot`). -/
def cdotK : ElemKernel (.vec 2) :=
  kernel% (N : int) [x : real[2], y : real[2]] : real[2] =>
    let mut acc : real[2] := 0
    for e in [0:N] do
      let a := cconj(x[e])
      acc := cmuladd(acc, a, y[e])
    return acc

/-- The sum of a row-major complex vector of `N` entries, by one work item: a left fold from `0` in the order
of the entries (the order of NumLean's `tensorSum`). -/
def csumK : ElemKernel (.vec 2) :=
  kernel% (N : int) [x : real[2]] : real[2] =>
    let mut acc : real[2] := 0
    for e in [0:N] do
      acc := cadd(acc, x[e])
    return acc

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `ElemKernel.toKernel` builds a new one at
every call. `X.built` is the kernel of `X` as one object: a launch is `X.runArr … (K := X.built)`, logically
`X.runArr …`. The kernels of `cgatherN` for the first ranks are in a table, and the kernels of the
two conjugation flags are constants; the compiled `cgatherN.built`, `cgemvK.built`, `cgemmK.built` take them from
there (`@[csimp]`). -/

/-- The kernel of `cgatherN r`, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(cgatherN r).runArr … (K := cgatherN.built r)`). -/
def cgatherN.built (r : Nat) : Kernel := (cgatherN r).toKernel

/-- The kernels `cgatherN.built 0, …, cgatherN.built 8`, built once. -/
def cgatherN.table : Array Kernel := Cached.table 9 cgatherN.built

/-- `cgatherN.built r` from the table. -/
def cgatherN.built.cached (r : Nat) : Kernel := Cached.get cgatherN.table cgatherN.built r

/-- The compiled `cgatherN.built` takes the kernel from the table. -/
@[csimp] theorem cgatherN.Lemmas.built_eq_cached : @cgatherN.built = @cgatherN.built.cached :=
  Cached.Lemmas.eq_get 9 _

/-- The kernel of `couterK` (`ElemKernel.toKernel`), built once: the same object at every launch. -/
def couterK.built : Kernel := couterK.toKernel

/-- The kernel of `cdotK` (`ElemKernel.toKernel`), built once: the same object at every launch. -/
def cdotK.built : Kernel := cdotK.toKernel

/-- The kernel of `csumK` (`ElemKernel.toKernel`), built once: the same object at every launch. -/
def csumK.built : Kernel := csumK.toKernel

/-- The kernel of `cgemvK false`, built once. -/
def cgemvK.builtPlain : Kernel := (cgemvK false).toKernel

/-- The kernel of `cgemvK true`, built once. -/
def cgemvK.builtConj : Kernel := (cgemvK true).toKernel

/-- The kernel of `cgemvK conjA`, the same object at every call: what a launch hands the backend
(`(cgemvK conjA).runArr … (K := cgemvK.built conjA)`). -/
def cgemvK.built (conjA : Bool) : Kernel := (cgemvK conjA).toKernel

/-- `cgemvK.built conjA` from the two constants. -/
def cgemvK.built.cached (conjA : Bool) : Kernel :=
  match conjA with
  | false => cgemvK.builtPlain
  | true => cgemvK.builtConj

/-- The compiled `cgemvK.built` takes the kernel from the two constants. -/
@[csimp] theorem cgemvK.Lemmas.built_eq_cached : @cgemvK.built = @cgemvK.built.cached := by
  funext conjA
  cases conjA <;> rfl

/-- The kernel of `cgemmK false false`, built once. -/
def cgemmK.builtNN : Kernel := (cgemmK false false).toKernel

/-- The kernel of `cgemmK true false`, built once. -/
def cgemmK.builtCN : Kernel := (cgemmK true false).toKernel

/-- The kernel of `cgemmK false true`, built once. -/
def cgemmK.builtNC : Kernel := (cgemmK false true).toKernel

/-- The kernel of `cgemmK true true`, built once. -/
def cgemmK.builtCC : Kernel := (cgemmK true true).toKernel

/-- The kernel of `cgemmK conjA conjB`, the same object at every call: what a launch hands the backend
(`(cgemmK conjA conjB).runArr … (K := cgemmK.built conjA conjB)`). -/
def cgemmK.built (conjA conjB : Bool) : Kernel := (cgemmK conjA conjB).toKernel

/-- `cgemmK.built conjA conjB` from the four constants. -/
def cgemmK.built.cached (conjA conjB : Bool) : Kernel :=
  match conjA, conjB with
  | false, false => cgemmK.builtNN
  | true, false => cgemmK.builtCN
  | false, true => cgemmK.builtNC
  | true, true => cgemmK.builtCC

/-- The compiled `cgemmK.built` takes the kernel from the four constants. -/
@[csimp] theorem cgemmK.Lemmas.built_eq_cached : @cgemmK.built = @cgemmK.built.cached := by
  funext conjA conjB
  cases conjA <;> cases conjB <;> rfl

end NumLean.KernelLang
