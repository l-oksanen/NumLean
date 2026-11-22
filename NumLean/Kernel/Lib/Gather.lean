module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.Layout

/-!
# Gathering the entries of a layout

`gatherN r`: the per-element kernel whose work item `e` is the entry of `x` at the position of the row-major
position `e` in a layout over `r` axes (`Expr.posAt`): `out[e] = x[pos e]`. Parameters: the `3 r + 1` integers of
the layout (`Axes.layoutInts`).

`Layout.gather xs xmap`: **the entries a layout selects, as a fresh row-major tensor** of `shape.numel` entries
(one launch on the normalised axes; a contiguous layout is `x[offset + e * stride]`). An operation that wants its
operand contiguous (a matrix product) takes any layout through it.

The theorems are listed in `Lib/GatherLemmas.lean` and proved in `Lib/Internal/Gather.lean`.

`gatherN.built r` is the kernel of `gatherN r` (`ElemKernel.toKernel`) as one object, from a table of the ranks
`0, …, 8` (`Run/Cached.lean`); `Layout.gather` launches it. Proof obligation kept here:
`gatherN.Lemmas.built_eq_cached` (the `@[csimp]` equation of the table).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The entry of a layout over `r` axes at the row-major position of the work item.** -/
def gatherN (r : Nat) : ElemKernel .real where
  sig := { params := List.replicate (3 * r + 1) Ty.int, bufs := [.real] }
  body := .ret (.load .here (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) id .gid))

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `ElemKernel.toKernel` builds a new one at
every call. `gatherN.built r` is the kernel of `gatherN r` as one object, from a table for `r ≤ 8`
(`Run/Cached.lean`): a launch is `(gatherN r).runWith (gatherN.built r) rfl …`, which is `(gatherN r).run …` by
definition. -/

/-- **The kernel of `gatherN r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(gatherN r).runWith (gatherN.built r) rfl …`). -/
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
def Layout.gather {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    R^[shape.numel] :=
  (gatherN (Layout.dims1 xmap).length).runWith (gatherN.built (Layout.dims1 xmap).length) rfl
    (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensor xs, ()) (Fin shape.numel)

end

end NumLean.KernelLang
