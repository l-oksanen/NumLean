module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Copies through layouts of any rank

A store kernel over the `r` axes of a shape, for every `r` (a Lean number: the kernel is built for it):

* `copyN r`: `y[ypos] := x[xpos]`, where `xpos` and `ypos` are the positions of the work item in the layouts of
  `x` and `y`. Integer parameters: the layout of `x`, then the layout of `y` (the order of `axpyN`, so the
  integers of a launch are `Ops.axpyInts`). Buffers: `y` (updated in place: the launch reads it nowhere), `x`.

It is `TensorType.copySlice` (`NumLean/Interface/TensorType.lean`) as one launch (`Ops/Copy.lean`). There is no
arithmetic: the result is the reference bit for bit in every model.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Lib/CopyLemmas.lean`, proved
in `Lib/Internal/Copy.lean`.

Proof obligations kept here: `copyN.Lemmas.eq_cached`, `copyN.Lemmas.built_eq_cached` (the `@[csimp]` equations
of the compiled code: the kernels of the first ranks are built once, in tables).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The construction of `copyN r`. -/
def copyN.build (r : Nat) : StoreKernel where
  sig := { params := List.replicate (2 * r + 2) Ty.int, bufs := [.real, .real] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Update.lift0)
  val := .ret (.load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Update.lift0))

/-- **`y[ypos] := x[xpos]` through two layouts of `r` axes**, in place. Parameters: the offset and the `r`
strides of `x`, then the offset and the `r` strides of `y`. Buffers: `y`, then `x`. -/
def copyN (r : Nat) : StoreKernel := copyN.build r

/-- The kernels `copyN 0, …, copyN 8`, built once. -/
def copyN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => copyN.build k.val

/-- `copyN r` from the table. -/
def copyN.cached (r : Nat) : StoreKernel :=
  if h : r < copyN.table.size then copyN.table[r] else copyN.build r

/-- The compiled `copyN` takes the kernel from the table. -/
@[csimp] theorem copyN.Lemmas.eq_cached : @copyN = @copyN.cached := by
  funext r
  unfold copyN copyN.cached copyN.table
  split
  · simp
  · rfl

/-- The kernels of `copyN 0, …, copyN 8` (`StoreKernel.toKernel`), built once. -/
def copyN.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (copyN.build k.val).toKernel

/-- **The kernel of `copyN r`**, the same object at every call for `r ≤ 8`. -/
def copyN.built (r : Nat) : Kernel := (copyN r).toKernel

/-- `copyN.built r` from the table. -/
def copyN.built.cached (r : Nat) : Kernel :=
  if h : r < copyN.builtTable.size then copyN.builtTable[r] else (copyN.build r).toKernel

/-- The compiled `copyN.built` takes the kernel from the table. -/
@[csimp] theorem copyN.Lemmas.built_eq_cached : @copyN.built = @copyN.built.cached := by
  funext r
  unfold copyN.built copyN.built.cached copyN.builtTable copyN
  split
  · simp
  · rfl

end NumLean.KernelLang
