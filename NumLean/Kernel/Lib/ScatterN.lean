module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Scattering a row-major tensor through a layout of any rank

Store kernels over the `r` axes of a shape: the work item `e` takes the entry `x[e]` of a row-major tensor and
stores at its position in the layout of the output (`Expr.layoutPos`).

* `scatterN r`: `y[ypos] := x[e]`. The output is not read.
* `scatterAddN r`: `y[ypos] := beta * y[ypos] + x[e]`, fused, in place.

They put a product computed contiguous into a destination given by a layout (`tensorGemm`). Integer parameters:
the offset and the `r` strides of the layout of `y`.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`, the positions of a layout of
`Run/Layout.lean`) are in `Lib/ScatterNLemmas.lean`, proved in `Lib/Internal/ScatterN.lean`.

Proof obligations kept here: `scatterK.Lemmas.eq_cached`, `scatterAddK.Lemmas.eq_cached` (the `@[csimp]` equations
of the compiled code: the kernels of the first ranks are built once, in tables).

`scatterK.built r` and `scatterAddK.built r` are the kernels of `scatterK r` and `scatterAddK r`
(`StoreKernel.toKernel`) as one object each, from the tables `scatterK.builtTable`, `scatterAddK.builtTable` for
`r ≤ 8` (`scatterK.Lemmas.built_eq_cached`, `scatterAddK.Lemmas.built_eq_cached`, `@[csimp]`, further proof
obligations kept here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- An integer parameter of a store kernel with `N` integer parameters and no other, as the bodies see it (behind
the slot and the destination). -/
def Update.lift0 {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (.int :: .int :: List.replicate N Ty.int) .int :=
  .there (.there v)

/-- **`y[ypos] := x[e]` through a layout of `r` axes.** Buffer: `x`. -/
def scatterN (r : Nat) : StoreKernel where
  sig := { params := List.replicate (r + 1) Ty.int, bufs := [.real] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 1) 0 (by omega) Update.lift0)
  val := .ret (.load .here .gid)

/-- **`y[ypos] := beta * y[ypos] + x[e]` through a layout of `r` axes**, fused, in place. Parameters: `beta`, then
the layout of `y`. Buffers: `y`, then `x`. -/
def scatterAddN (r : Nat) : StoreKernel where
  sig := { params := .real :: List.replicate (r + 1) Ty.int, bufs := [.real, .real] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 1) 0 (by omega) Update.lift1)
  val := .ret (Lib.fma.call
    (Expr.param (S := ssig { params := .real :: List.replicate (r + 1) Ty.int, bufs := [.real, .real] })
        (.there (.there .here)),
      Expr.load .here (.param (.there .here)),
      Expr.load (.there .here) .gid, PUnit.unit))

/-- The kernels `scatterN 0, …, scatterN 8`, built once. -/
def scatterN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterN k.val

/-- `scatterN r`, from the table when it is there. -/
def scatterK (r : Nat) : StoreKernel := scatterN r

/-- `scatterK r` from the table. -/
def scatterK.cached (r : Nat) : StoreKernel :=
  if h : r < scatterN.table.size then scatterN.table[r] else scatterN r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem scatterK.Lemmas.eq_cached : @scatterK = @scatterK.cached := by
  funext r
  unfold scatterK scatterK.cached scatterN.table
  split
  · simp
  · rfl

/-- The kernels `scatterAddN 0, …, scatterAddN 8`, built once. -/
def scatterAddN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterAddN k.val

/-- `scatterAddN r`, from the table when it is there. -/
def scatterAddK (r : Nat) : StoreKernel := scatterAddN r

/-- `scatterAddK r` from the table. -/
def scatterAddK.cached (r : Nat) : StoreKernel :=
  if h : r < scatterAddN.table.size then scatterAddN.table[r] else scatterAddN r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem scatterAddK.Lemmas.eq_cached : @scatterAddK = @scatterAddK.cached := by
  funext r
  unfold scatterAddK scatterAddK.cached scatterAddN.table
  split
  · simp
  · rfl

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one at every
call. `X.built` is the kernel of `X` as one object: a launch is `X.runWith X.built rfl …`, which is
`X.run …` by `rfl`. For a family the
kernels of the first ranks are in a table, and the compiled `X.built` takes them from it (`@[csimp]`). -/

/-- The kernels of `scatterK 0, …, scatterK 8` (`StoreKernel.toKernel`), built once. -/
def scatterK.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (scatterN k.val).toKernel

/-- **The kernel of `scatterK r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(scatterK r).runWith (scatterK.built r) rfl …`). -/
def scatterK.built (r : Nat) : Kernel := (scatterK r).toKernel

/-- `scatterK.built r` from the table. -/
def scatterK.built.cached (r : Nat) : Kernel :=
  if h : r < scatterK.builtTable.size then scatterK.builtTable[r] else (scatterN r).toKernel

/-- The compiled `scatterK.built` takes the kernel from the table. -/
@[csimp] theorem scatterK.Lemmas.built_eq_cached : @scatterK.built = @scatterK.built.cached := by
  funext r
  unfold scatterK.built scatterK.built.cached scatterK.builtTable scatterK
  split
  · simp
  · rfl

/-- The kernels of `scatterAddK 0, …, scatterAddK 8` (`StoreKernel.toKernel`), built once. -/
def scatterAddK.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (scatterAddN k.val).toKernel

/-- **The kernel of `scatterAddK r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(scatterAddK r).runInPlaceWith (scatterAddK.built r) rfl …`). -/
def scatterAddK.built (r : Nat) : Kernel := (scatterAddK r).toKernel

/-- `scatterAddK.built r` from the table. -/
def scatterAddK.built.cached (r : Nat) : Kernel :=
  if h : r < scatterAddK.builtTable.size then scatterAddK.builtTable[r] else (scatterAddN r).toKernel

/-- The compiled `scatterAddK.built` takes the kernel from the table. -/
@[csimp] theorem scatterAddK.Lemmas.built_eq_cached : @scatterAddK.built = @scatterAddK.built.cached := by
  funext r
  unfold scatterAddK.built scatterAddK.built.cached scatterAddK.builtTable scatterAddK
  split
  · simp
  · rfl

end NumLean.KernelLang
