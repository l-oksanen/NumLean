module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The update of a buffer from itself through two layouts of any rank

A store kernel over the `r` axes of a shape, for every `r` (a Lean number: the kernel is built for it), with
**one buffer**: source and destination are entries of the same buffer `d`, each read through a layout of `r + 1`
integer parameters (its offset and one stride per axis). The work item reads its index along every axis
(`Expr.gaxis`, through `Expr.layoutPos`): no division, and nothing is gathered.

* `axpySelfN r`: `d[dpos] := a * d[spos] + d[dpos]`, fused, where `spos` and `dpos` are the positions of the work
  item in the layout of the source and in the layout of the destination. Integer parameters: the layout of the
  source, then the layout of the destination (the order of `axpyN`, with the source in the place of `x`).

The theorems (what a work item stores, independence, `StoreKernel.InPlace` when no source position of a work item
is a destination position of a work item) are in `Lib/AxpySelfNLemmas.lean`, proved in
`Lib/Internal/AxpySelfN.lean`. The positions they state are `Update.posN` (`Lib/UpdateN.lean`).

Proof obligations kept here: `axpySelfN.Lemmas.eq_cached` (the `@[csimp]` equation of the compiled code: the
kernels of the first ranks are built once, in a table).

`axpySelfN.built r` is the kernel of `axpySelfN r` (`StoreKernel.toKernel`) as one object, from the table
`axpySelfN.builtTable` for `r ≤ 8` (`axpySelfN.Lemmas.built_eq_cached`, `@[csimp]`, a further proof obligation
kept here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The construction of `axpySelfN r`. -/
def axpySelfN.build (r : Nat) : StoreKernel where
  sig := { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Update.lift1)
  val := .ret (Lib.fma.call
    (Expr.param (S := ssig { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real] })
        (.there (.there .here)),
      Expr.load .here (Expr.layoutPos r (2 * r + 2) 0 (by omega) Update.lift1),
      Expr.load .here (.param (.there .here)), PUnit.unit))

/-- **`d[dst] := a d[src] + d[dst]` through two layouts of `r` axes of the one buffer `d`**, fused, in place.
Parameters: `a`, then the offset and the `r` strides of the source, then the offset and the `r` strides of the
destination. Buffer: `d`. -/
def axpySelfN (r : Nat) : StoreKernel := axpySelfN.build r

/-- The kernels `axpySelfN 0, …, axpySelfN 8`, built once: a launch finds the kernel object, with its printed
source and its bound (the tables of the backend are keyed by the object). -/
def axpySelfN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => axpySelfN.build k.val

/-- `axpySelfN r` from the table. -/
def axpySelfN.cached (r : Nat) : StoreKernel :=
  if h : r < axpySelfN.table.size then axpySelfN.table[r] else axpySelfN.build r

/-- The compiled `axpySelfN` takes the kernel from the table. -/
@[csimp] theorem axpySelfN.Lemmas.eq_cached : @axpySelfN = @axpySelfN.cached := by
  funext r
  unfold axpySelfN axpySelfN.cached axpySelfN.table
  split
  · simp
  · rfl

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one at
every call. `axpySelfN.built r` is the kernel of `axpySelfN r` as one object: a launch is
`(axpySelfN r).runInPlaceWith (axpySelfN.built r) rfl …`, which is `(axpySelfN r).runInPlace …` by `rfl`. The
kernels of the first ranks are in a table, and the compiled `axpySelfN.built` takes them from it (`@[csimp]`). -/

/-- The kernels of `axpySelfN 0, …, axpySelfN 8` (`StoreKernel.toKernel`), built once. -/
def axpySelfN.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (axpySelfN.build k.val).toKernel

/-- **The kernel of `axpySelfN r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(axpySelfN r).runInPlaceWith (axpySelfN.built r) rfl …`). -/
def axpySelfN.built (r : Nat) : Kernel := (axpySelfN r).toKernel

/-- `axpySelfN.built r` from the table. -/
def axpySelfN.built.cached (r : Nat) : Kernel :=
  if h : r < axpySelfN.builtTable.size then axpySelfN.builtTable[r] else (axpySelfN.build r).toKernel

/-- The compiled `axpySelfN.built` takes the kernel from the table. -/
@[csimp] theorem axpySelfN.Lemmas.built_eq_cached : @axpySelfN.built = @axpySelfN.built.cached := by
  funext r
  unfold axpySelfN.built axpySelfN.built.cached axpySelfN.builtTable axpySelfN
  split
  · simp
  · rfl

end NumLean.KernelLang
