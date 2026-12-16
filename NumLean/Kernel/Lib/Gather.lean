/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# Gathering the entries of a layout

`gatherN r`: the per-element kernel whose work item `e` is the entry of `x` at the position of the row-major
position `e` in a layout over `r` axes (`Expr.posAt`): `out[e] = x[pos e]`. Parameters: the `3 r + 1` integers of
the layout (`Axes.layoutInts`).

`Layout.gather xs xmap`: **the entries a layout selects, as a fresh row-major tensor** of `shape.numel` entries
(one launch on the normalised axes; a contiguous layout is `x[offset + e * stride]`). An operation that wants its
operand contiguous (a matrix product) takes any layout through it.

The theorems are listed in `Lib/GatherLemmas.lean` and proved in `Lib/Internal/Gather.lean`.

`gatherN.built r` is the kernel of `gatherN r` (`ElemKernel.toKernel`), the same object at every launch for `r ≤ 8`
(a table, `Kernel/Run/Cached.lean`); `Layout.gather` launches it. In compiled code `Layout.gather` is `Layout.gatherImpl`, the
same launch with the axes normalised once. Proof obligations kept here: the two `@[csimp]` equations,
`gatherN.Lemmas.built_eq_cached` (the table) and `Layout.Lemmas.gather_eq_impl`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The entry of a layout over `r` axes at the row-major position of the work item.** -/
def gatherN (r : Nat) : ElemKernel .real where
  sig := { params := List.replicate (3 * r + 1) Ty.int, bufs := [.real] }
  body := .ret (.load .here (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) id .gid))

/-! ### The kernels, built once

A launch is `(gatherN r).run … (K := gatherN.built r)`, logically `(gatherN r).run …`. -/

/-- **The kernel of `gatherN r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(gatherN r).run … (K := gatherN.built r)`). -/
def gatherN.built (r : Nat) : Kernel := (gatherN r).toKernel

/-- The kernels `gatherN.built 0, …, gatherN.built 8`, built once. -/
def gatherN.table : Array Kernel := Cached.table 9 gatherN.built

/-- `gatherN.built r` from the table. -/
def gatherN.built.cached (r : Nat) : Kernel := Cached.get gatherN.table gatherN.built r

/-- The compiled `gatherN.built` takes the kernel from the table. -/
@[csimp] theorem gatherN.Lemmas.built_eq_cached : @gatherN.built = @gatherN.built.cached := Cached.Lemmas.eq_get 9 _

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries a layout selects, as a fresh row-major tensor**: the entry `e` is the entry of `xs` the layout
sends the index `fromFin e` to (`Layout.Lemmas.getElem_gather`). One launch, of the kernel object
`gatherN.built`, into a fresh output. -/
@[jit_unfold]
def Layout.gather {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    R^[shape.numel] :=
  (gatherN (Layout.dims1 xmap).length).run (K := gatherN.built (Layout.dims1 xmap).length)
    (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensor xs, ()) (Fin shape.numel)

/-! ### The run-time body: the axes normalised once -/

/-- The launch of `Layout.gather` on the axes `d` and the integers `l` of the layout. -/
@[jit_unfold]
def Layout.gatherWith {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (_hd : d = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : R^[shape.numel] :=
  (gatherN d.length).run (K := gatherN.built d.length) (Env.ofList l _) (AnyBuf.ofTensor xs, ()) (Fin shape.numel)

/-- The run-time body of `Layout.gather`: the axes are normalised once, and not at all for a shape of one axis. -/
@[jit_unfold]
def Layout.gatherImpl {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  match q, shape, xmap with
  | _, .leaf e, xmap =>
    if he : e = 1 then
      Layout.gatherWith xs xmap [] (by subst he; unfold Layout.dims1; rw [Layout.Lemmas.unit_axes1]; rfl) [Layout.offZ xmap]
        (by subst he; unfold Layout.ints1 Layout.dims1; rw [Layout.Lemmas.unit_axes1]; rfl)
    else
      Layout.gatherWith xs xmap [e] (by unfold Layout.dims1; rw [Layout.Lemmas.one_axes1 xmap he]; rfl)
        [1, (e : Int), Layout.offZ xmap, Layout.leafStride xmap]
        (by unfold Layout.ints1 Layout.dims1; rw [Layout.Lemmas.one_axes1 xmap he]; rfl)
  | _, _, xmap =>
    let ax := Layout.axes1 xmap
    let d := ax.map (·.1)
    Layout.gatherWith xs xmap d rfl (Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0))
      (Layout.Lemmas.ints1List_ints1 xmap)

/-- The launch on axes and a list of integers is `Layout.gather`. -/
theorem Layout.Lemmas.gatherWith_eq {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (d : List Nat) (hd : d = Layout.dims1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    Layout.gatherWith xs xmap d hd l hl = Layout.gather xs xmap := by
  subst hd
  unfold Layout.gatherWith Layout.gather
  rw [KernelLang.Lemmas.ofList_eq, hl]

end

/-- The compiled `Layout.gather` normalises the axes once. -/
@[csimp] theorem Layout.Lemmas.gather_eq_impl : @Layout.gather = @Layout.gatherImpl := by
  funext R Rs _ Rt _ _ _ _ q shape n xs xmap
  unfold Layout.gatherImpl
  split
  · split <;> exact (Layout.Lemmas.gatherWith_eq ..).symm
  · exact (Layout.Lemmas.gatherWith_eq ..).symm

end NumLean.KernelLang
