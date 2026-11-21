module

public import NumLean.Kernel.IR.Axes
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

Proof obligations kept here: `gatherK.Lemmas.eq_cached` (a `@[csimp]` lemma: the compiled `gatherK` takes the
kernels of the first ranks from a table, where they are built once).

`gatherK.built r` is the kernel of `gatherK r` (`ElemKernel.toKernel`) as one object, from the table
`gatherK.builtTable` for `r ≤ 8` (`gatherK.Lemmas.built_eq_cached`, `@[csimp]`, a further proof obligation kept
here); `Layout.gather` launches it.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The entry of a layout over `r` axes at the row-major position of the work item.** -/
def gatherN (r : Nat) : ElemKernel .real where
  sig := { params := List.replicate (3 * r + 1) Ty.int, bufs := [.real] }
  body := .ret (.load .here (Expr.posAt r (3 * r + 1) 0 (2 * r) (by omega) (by omega) id .gid))

/-- The kernels `gatherN 0, …, gatherN 8`, built once. -/
def gatherN.table : Array (ElemKernel .real) := Array.ofFn (n := 9) fun k => gatherN k.val

/-- `gatherN r`, from the table when it is there. -/
def gatherK (r : Nat) : ElemKernel .real := gatherN r

/-- `gatherK r` from the table. -/
def gatherK.cached (r : Nat) : ElemKernel .real :=
  if h : r < gatherN.table.size then gatherN.table[r] else gatherN r

/-! ### Proof obligations: the compiled `gatherK` -/

/-- The compiled `gatherK` takes the kernel from the table (`@[csimp]`, for `gatherK`). -/
@[csimp] theorem gatherK.Lemmas.eq_cached : @gatherK = @gatherK.cached := by
  funext r
  unfold gatherK gatherK.cached gatherN.table
  split
  · simp
  · rfl

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `ElemKernel.toKernel` builds a new one at
every call. `gatherK.built r` is the kernel of `gatherK r` as one object, from a table for `r ≤ 8`: a launch is
`(gatherK r).runWith (gatherK.built r) rfl …`, which is `(gatherK r).run …` by `rfl`. -/

/-- The kernels of `gatherK 0, …, gatherK 8` (`ElemKernel.toKernel`), built once. -/
def gatherK.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (gatherN k.val).toKernel

/-- **The kernel of `gatherK r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(gatherK r).runWith (gatherK.built r) rfl …`). -/
def gatherK.built (r : Nat) : Kernel := (gatherK r).toKernel

/-- `gatherK.built r` from the table. -/
def gatherK.built.cached (r : Nat) : Kernel :=
  if h : r < gatherK.builtTable.size then gatherK.builtTable[r] else (gatherN r).toKernel

/-- The compiled `gatherK.built` takes the kernel from the table. -/
@[csimp] theorem gatherK.Lemmas.built_eq_cached : @gatherK.built = @gatherK.built.cached := by
  funext r
  unfold gatherK.built gatherK.built.cached gatherK.builtTable gatherK
  split
  · simp
  · rfl

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entries a layout selects, as a fresh row-major tensor**: the entry `e` is the entry of `xs` the layout
sends the index `fromFin e` to (`Layout.Lemmas.getElem_gather`). One launch, of the kernel object
`gatherK.built`, into a fresh output. -/
def Layout.gather {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    R^[shape.numel] :=
  (gatherK (Layout.dims1 xmap).length).runWith (gatherK.built (Layout.dims1 xmap).length) rfl
    (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensor xs, ()) (Fin shape.numel)

end

end NumLean.KernelLang
