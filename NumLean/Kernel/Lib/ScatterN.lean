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

end NumLean.KernelLang
