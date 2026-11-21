module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Updates in place through layouts of any rank

Store kernels over the `r` axes of a shape, for every `r` (a Lean number: the kernel is built for it). A layout
is `r + 1` integer parameters, its offset and one stride per axis, and the work item reads its index along every
axis (`Expr.gaxis`, through `Expr.layoutPos`): a device launched over the axes hands the indices over.

* `axpyN r`: `y[ypos] := a * x[xpos] + y[ypos]`, fused, where `xpos` and `ypos` are the positions of the work item
  in the layouts of `x` and `y`. Integer parameters: the layout of `x`, then the layout of `y`.

This file has the kernel and `Update.posN`, the position that the theorems state. The theorems (what a work item
stores, independence, `StoreKernel.InPlace`) are in `Lib/UpdateNLemmas.lean`, proved in `Lib/Internal/UpdateN.lean`.

Proof obligations kept here: `axpyN.Lemmas.eq_cached` (the `@[csimp]` equation of the compiled code: the kernels of
the first ranks are built once, in a table).

`axpyN.built r` is the kernel of `axpyN r` (`StoreKernel.toKernel`) as one object, from the table
`axpyN.builtTable` for `r ≤ 8` (`axpyN.Lemmas.built_eq_cached`, `@[csimp]`, a further proof obligation kept here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- An integer parameter of a store kernel with one real parameter in front of `N` integer parameters, as the
bodies see it (behind the slot and the destination). -/
def Update.lift1 {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (.int :: .int :: .real :: List.replicate N Ty.int) .int :=
  .there (.there (.there v))

/-- The position of the work item `i` of the launch `n` over `r` axes in the layout whose offset is the integer
parameter `B` and whose strides are the parameters `B + 1, …, B + r`. -/
def Update.posN (f : Nat → Int) (r B : Nat) (n : Grid) (i : Nat) : Int :=
  f B + Axes.dot ((List.range r).map fun j => axisIndex n.dims i r j) ((List.range r).map fun j => f (B + 1 + j))

/-- The construction of `axpyN r`. -/
def axpyN.build (r : Nat) : StoreKernel where
  sig := { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real, .real] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Update.lift1)
  val := .ret (Lib.fma.call
    (Expr.param (S := ssig { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real, .real] })
        (.there (.there .here)),
      Expr.load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Update.lift1),
      Expr.load .here (.param (.there .here)), PUnit.unit))

/-- **`y := a x + y` through two layouts of `r` axes**, fused, in place. Parameters: `a`, then the offset and the
`r` strides of `x`, then the offset and the `r` strides of `y`. Buffers: `y`, then `x`. -/
def axpyN (r : Nat) : StoreKernel := axpyN.build r

/-- The kernels `axpyN 0, …, axpyN 8`, built once: a launch finds the kernel object, with its printed source and
its bound (the tables of the backend are keyed by the object). -/
def axpyN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => axpyN.build k.val

/-- `axpyN r` from the table. -/
def axpyN.cached (r : Nat) : StoreKernel :=
  if h : r < axpyN.table.size then axpyN.table[r] else axpyN.build r

/-- The compiled `axpyN` takes the kernel from the table. -/
@[csimp] theorem axpyN.Lemmas.eq_cached : @axpyN = @axpyN.cached := by
  funext r
  unfold axpyN axpyN.cached axpyN.table
  split
  · simp
  · rfl

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one at every
call. `axpyN.built r` is the kernel of `axpyN r` as one object: a launch is
`(axpyN r).runInPlaceWith (axpyN.built r) rfl …`, which is `(axpyN r).runInPlace …` by `rfl`. The kernels of the first ranks are in a table, and the compiled `axpyN.built` takes them from it (`@[csimp]`). -/

/-- The kernels of `axpyN 0, …, axpyN 8` (`StoreKernel.toKernel`), built once. -/
def axpyN.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (axpyN.build k.val).toKernel

/-- **The kernel of `axpyN r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(axpyN r).runInPlaceWith (axpyN.built r) rfl …`). -/
def axpyN.built (r : Nat) : Kernel := (axpyN r).toKernel

/-- `axpyN.built r` from the table. -/
def axpyN.built.cached (r : Nat) : Kernel :=
  if h : r < axpyN.builtTable.size then axpyN.builtTable[r] else (axpyN.build r).toKernel

/-- The compiled `axpyN.built` takes the kernel from the table. -/
@[csimp] theorem axpyN.Lemmas.built_eq_cached : @axpyN.built = @axpyN.built.cached := by
  funext r
  unfold axpyN.built axpyN.built.cached axpyN.builtTable axpyN
  split
  · simp
  · rfl

end NumLean.KernelLang
