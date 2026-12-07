/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval

/-!
# The axes of a launch as lists

A launch over axes of the extents `dims` numbers its work items in row-major order (the last axis runs fastest):
the work item with the indices `ds` along the axes is at the position `Axes.flat dims ds`, and `axisIndex` recovers
the indices from the position (`IR/AxesLemmas.lean`).

* `Axes.flat dims ds`: the row-major position of the indices `ds`;
* `Axes.dot ds ss`: `∑ₖ ds[k] * ss[k]`, the position in a strided layout without its offset;
* `Axes.digits dims gid`: the indices of the work item at the position `gid`; `Axes.dig`: the same by division;
* `Axes.norm`: **the normalisation of the axes** for several layouts (axes of extent 1 dropped, chained axes
  merged), and `Axes.pos`: the position of a work item in a layout, which it keeps; `Axes.rowStrides`: the
  row-major strides of axes;
* `Expr.axisSum r strs k acc`: the expression `acc + ∑ⱼ gaxis r (k + j) * strs[j]`, the position of the work item
  in a layout with the strides `strs`; a kernel over `r` axes is built with it for any `r`, a Lean number;
* `ivar N k`, `Env.ints f N`: the parameter `k` of `N` integer parameters, and their values `f 0, …, f (N - 1)`:
  the signature of a kernel over `r` axes has a number of integer parameters that depends on `r`;
* `Expr.layoutPos r N B`: the position of the work item in the layout whose offset is the integer parameter `B`
  and whose strides are the parameters `B + 1, …, B + r`;
* `Expr.digitAt`, `Expr.posAt`: the index along an axis, and the position in a layout, of the entry at a
  row-major position that is an expression (`Expr.linSum`: the sum they are built with); `Axes.digitZ`,
  `Axes.posZ`: their values; `Axes.axesInts`, `Axes.layoutInts`: the integers a launch passes for them.

The theorems are in `IR/AxesLemmas.lean`, in the namespaces `Axes.Lemmas` and `Expr.Lemmas`.

## Positions on axes

"The index along the axis `k` of the row-major position `i`" is defined once per level, and the lemmas say that
the levels agree.

| level | definitions | where |
|---|---|---|
| `Nat`, one axis | `axisStride`, `axisIndex`: the meaning of `Expr.gaxis` | `IR/Eval.lean` |
| `Nat`, the local indices of a work item in its group | `axisEnv`, `axisEnvFrom`, with `axesSize` for the strides | `IR/Prog.lean` |
| `Nat`, all axes | `Axes.digits` (`axisIndex` for every axis), `Axes.dig` (by division, recursive in the axes) | here |
| `Int`, from the integers of a launch | `Axes.digitZ`, `Axes.posZ` | here |
| IR expressions of the work item | `Expr.gaxis`, `Expr.axisSum`, `Expr.layoutPos` | `IR/Basic.lean`, here |
| IR expressions of any position | `Expr.digitAt`, `Expr.posAt` | here |
| IR expressions, the position substituted | `Expr.axisStrideOf`, `Expr.gaxisOf` | `IR/Subst.lean` |
| C | `Cfg.gaxis` | `Codegen/Lower.lean` |

`Axes.dig` is next to `Axes.digits` because the two are used differently. `Axes.digits` is what a kernel
computes (`Expr.gaxis` evaluates to `axisIndex`). `Axes.dig` is a recursion on the list of extents, which the
normalisation and `Axes.pos` are stated and proved with. They are equal for a position on the axes
(`Axes.Lemmas.digits_eq_dig`, for `i < dims.prod`). `Axes.Lemmas.digitZ_eq` and `Axes.Lemmas.posZ_eq` say that
the `Int` forms are `axisIndex` and `Axes.dot` of `Axes.digits`, and `Expr.Lemmas.eval_digitAt`,
`Expr.Lemmas.eval_posAt` that the expressions evaluate to the `Int` forms.

**The integer arguments `r N D B`** of `Expr.layoutPos`, `Expr.digitAt` and `Expr.posAt` are positions in a
block of integer parameters; `Axes.digitZ` and `Axes.posZ` take the same `r D B`, with a function `f` for the
values of the block.

* `r`: the number of axes.
* `N`: the number of integer parameters of the block, the context `List.replicate N Ty.int`. The argument `lift`
  places the block among the parameters of the kernel; `ivar N k` is the parameter `k` and `Env.ints f N` are the
  values `f 0, …, f (N - 1)`.
* `D`: where the integers of the axes start. The parameters `D, …, D + r - 1` are the row-major strides of the
  axes and `D + r, …, D + 2 r - 1` their extents (`D + 2 r ≤ N`). The stride of the last axis and the extent of
  the first are not read.
* `B`: where a layout starts. The parameter `B` is its offset and `B + 1, …, B + r` are its strides (`B + r < N`).
  Several layouts are several values of `B` in one block.

`Axes.axesInts dims tail` is the block with `D = 0` (the strides, the extents, then `tail`), and
`Axes.layoutInts dims off strs` the block of one layout, with `D = 0` and `B = 2 r`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Axes

/-- The row-major position of the indices `ds` on axes of the extents `dims`. -/
def flat : List Nat → List Nat → Nat
  | _ :: es, d :: ds => d * es.prod + flat es ds
  | _, _ => 0

/-- `∑ₖ ds[k] * ss[k]`. -/
def dot : List Nat → List Int → Int
  | d :: ds, s :: ss => (d : Int) * s + dot ds ss
  | _, _ => 0

/-- The indices along the axes of the work item at the row-major position `gid`. -/
def digits (dims : List Nat) (gid : Nat) : List Nat :=
  (List.range dims.length).map fun k => axisIndex dims gid dims.length k

/-- The indices of the work item at the row-major position `gid`, by division: `Axes.digits` for a position on
the axes (`Axes.Lemmas.digits_eq_dig`). -/
def dig : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: es, i => i / es.prod :: dig es (i % es.prod)

/-- **The normalisation of the axes of a launch**, for several layouts at once. An axis is its extent and its
stride in every layout. Axes of extent 1 are dropped, and an axis is merged with the next when its stride is, in
every layout, the stride of the next times the extent of the next (the two axes are then one axis of the product
of the extents, with the stride of the inner one). The positions of the work items in every layout stay the same
(`Axes.Lemmas.pos_norm`): a contiguous layout of any rank becomes one axis. -/
def norm : List (Nat × List Int) → List (Nat × List Int)
  | [] => []
  | (e, s) :: rest =>
    let rest' := norm rest
    if e = 1 then rest'
    else
      match rest' with
      | (e', s') :: rest'' => if s = s'.map (· * (e' : Int)) then (e * e', s') :: rest'' else (e, s) :: rest'
      | [] => [(e, s)]

/-- The position of the work item `i` in the layout number `l`, without the offset: `∑ₖ index k * stride k`. -/
def pos (axes : List (Nat × List Int)) (l : Nat) (i : Nat) : Int :=
  dot (dig (axes.map (·.1)) i) (axes.map fun a => a.2.getD l 0)

/-- The axes of a launch with their strides in several layouts, from the extents and the strides of every
layout. -/
def ofLayouts (dims : List Nat) (strs : List (List Int)) : List (Nat × List Int) :=
  dims.zipIdx.map fun (e, k) => (e, strs.map (·.getD k 0))

/-- **The normalised axes of a launch for several layouts**: `Axes.norm` of the axes with their strides. -/
def normOf (dims : List Nat) (strs : List (List Int)) : List (Nat × List Int) := norm (ofLayouts dims strs)

/-- The strides of the layout number `l` on axes with their strides. -/
def strides (axes : List (Nat × List Int)) (l : Nat) : List Int := axes.map fun a => a.2.getD l 0

/-- **The row-major strides of axes of the extents `dims`**: the stride of an axis is the product of the extents
after it. -/
def rowStrides : List Nat → List Int
  | [] => []
  | _ :: es => (es.prod : Int) :: rowStrides es

/-- The index along the axis `k` of `r` of the entry at the row-major position `E`, from integers `f`: the
position divided by the stride of the axis, `f (D + k)` (not for the last axis, whose stride is `1`), modulo its
extent, `f (D + r + k)` (not for the first axis). -/
def digitZ (f : Nat → Int) (r D : Nat) (E : Int) (k : Nat) : Int :=
  let q := if k + 1 = r then E else E.tdiv (f (D + k))
  if k = 0 then q else q.tmod (f (D + r + k))

/-- The position of the entry at the row-major position `E` in a layout, from integers `f`: the offset `f B` plus
the indices along the axes times the strides `f (B + 1 + k)`. -/
def posZ (f : Nat → Int) (r D B : Nat) (E : Int) : Int :=
  f B + ((List.finRange r).map fun k => digitZ f r D E k.val * f (B + 1 + k.val)).sum

/-- **The integers of the axes `dims` followed by the integers `tail`**, for `Expr.posAt` with `D = 0`: the
row-major strides of the axes, their extents, then `tail` (the offsets and strides of one or several layouts,
each at its `B`). -/
def axesInts (dims : List Nat) (tail : List Int) : Nat → Int :=
  fun j => (((List.range dims.length).map fun k => ((axisStride dims dims.length k : Nat) : Int)) ++
    ((dims.map fun d => ((d : Nat) : Int)) ++ tail)).getD j 0

/-- **The integers of a layout on the axes `dims`**, for `Expr.posAt` with `D = 0` and `B = 2 r`: the row-major strides of the axes, their
extents, the offset and the strides of the layout: `axesInts dims (off :: strs)`. -/
def layoutInts (dims : List Nat) (off : Int) (strs : List Int) : Nat → Int :=
  axesInts dims (off :: strs)

end Axes

/-- `acc + ∑ⱼ gaxis r (k + j) * strs[j]`: with `k = 0` and `acc` an offset, the position of the work item of a
launch over `r` axes in a layout with the strides `strs`. -/
def Expr.axisSum {S : Sig} {Γ : List Ty} (r : Nat) : List (Expr S Γ .int) → Nat → Expr S Γ .int → Expr S Γ .int
  | [], _, acc => acc
  | s :: ss, k, acc => Expr.axisSum r ss (k + 1) (.ibin .add acc (.ibin .mul (.gaxis r k) s))

/-- The parameter `k` of `N` integer parameters. -/
def ivar : (N k : Nat) → k < N → Var (List.replicate N Ty.int) .int
  | _ + 1, 0, _ => .here
  | N + 1, k + 1, h => .there (ivar N k (Nat.lt_of_succ_lt_succ h))

/-- The values `f 0, …, f (N - 1)` of `N` integer parameters. -/
def Env.ints {R : Type} {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt]
    (f : Nat → Int) : (N : Nat) → Env R (List.replicate N Ty.int)
  | 0 => ()
  | N + 1 => (f 0, Env.ints (fun j => f (j + 1)) N)

/-- **The position of the work item in a layout given by integer parameters**: of `N` integer parameters (that
`lift` places among the parameters of the kernel), number `B` is the offset and `B + 1, …, B + r` are the strides
of the `r` axes of the launch. -/
def Expr.layoutPos {S : Sig} {Γ : List Ty} (r N B : Nat) (h : B + r < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) : Expr S Γ .int :=
  Expr.axisSum r (List.ofFn fun j : Fin r => .param (lift (ivar N (B + 1 + j.val) (by omega)))) 0
    (.param (lift (ivar N B (by omega))))

/-- `acc + ∑ⱼ aⱼ * bⱼ` for a list of pairs of integer expressions. -/
def Expr.linSum {S : Sig} {Γ : List Ty} : List (Expr S Γ .int × Expr S Γ .int) → Expr S Γ .int → Expr S Γ .int
  | [], acc => acc
  | (a, b) :: t, acc => Expr.linSum t (.ibin .add acc (.ibin .mul a b))

/-- The index along the axis `k` of `r` of the entry at the row-major position `e` (an expression): `e` divided by
the stride of the axis (the integer parameter `D + k`; not for the last axis) modulo its extent (the parameter
`D + r + k`; not for the first axis). -/
def Expr.digitAt {S : Sig} {Γ : List Ty} (r N D : Nat) (hD : D + 2 * r ≤ N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (e : Expr S Γ .int) (k : Fin r) :
    Expr S Γ .int :=
  let q : Expr S Γ .int :=
    if k.val + 1 = r then e else .ibin .div e (.param (lift (ivar N (D + k.val) (by omega))))
  if k.val = 0 then q else .ibin .mod q (.param (lift (ivar N (D + r + k.val) (by omega))))

/-- **The position in a layout of the entry at the row-major position `e`** (an expression, not the work item:
a work item of a reduction reads many entries). Of `N` integer parameters, `D, …, D + r - 1` are the strides of
the axes in the row-major numbering, `D + r, …, D + 2 r - 1` their extents, `B` is the offset of the layout and
`B + 1, …, B + r` are its strides. For one axis this is `offset + e * stride`. -/
def Expr.posAt {S : Sig} {Γ : List Ty} (r N D B : Nat) (hD : D + 2 * r ≤ N) (hB : B + r < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (e : Expr S Γ .int) : Expr S Γ .int :=
  Expr.linSum (List.ofFn fun k : Fin r =>
      (Expr.digitAt r N D hD lift e k, .param (lift (ivar N (B + 1 + k.val) (by omega)))))
    (.param (lift (ivar N B (by omega))))

end NumLean.KernelLang
