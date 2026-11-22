module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The ordered scatter-add of one destination per work item

A store kernel over `p` axes of a launch, for every `p` (a Lean number: the kernel is built for it). The work item
is one entry of the destination, at its position in a layout of `p` axes (`Expr.layoutPos`), and it adds into that
entry, **in order**, the entries `src[base + t * sred]` for `t = 0, 1, …, T - 1`, where `base` is its position in a
layout of the source over the same `p` axes:

```
   acc := dst[dpos];  for t in [0 : T] do acc := acc + src[spos + t * sred];  dst[dpos] := acc
```

* `scatterRedN p`: that kernel. Integer parameters: the offset and the `p` strides of the destination, the offset
  and the `p` strides of the source, `T`, `sred`. Buffers: the destination (updated in place), the source.

It is the scatter-add `TensorScatterAddOps` through layouts whose destination repeats along one axis (the axes
along which the destination layout has the stride `0`, merged into one): the `p` axes along which the destination
moves are the launch, the axis along which it does not is the loop, and every destination receives its
contributions in the order of the indices (`Ops/ScatterAdd.lean`). With `T = 1` and `sred = 0` it is the
scatter-add through an injective destination layout.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Lib/ScatterRedLemmas.lean`,
proved in `Lib/Internal/ScatterRed.lean`.

Proof obligations kept here: `scatterRedN.Lemmas.eq_cached`, `scatterRedN.Lemmas.built_eq_cached` (the `@[csimp]`
equations of the compiled code: the kernels of the first ranks are built once, in tables).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The signature of `scatterRedN p`: `2 p + 4` integer parameters, the buffers of the destination and of the
source. -/
@[reducible] def scatterRedN.sig (p : Nat) : Sig := { params := List.replicate (2 * p + 4) Ty.int, bufs := [.real, .real] }

/-- The loop of `scatterRedN p`: `acc := acc + src[base + t * sred]`, with the locals `t`, `acc`, `base`. -/
def scatterRedN.step (p : Nat) : Stmt (ssig (scatterRedN.sig p)) [.int, .real, .int] :=
  .assign (.there .here)
    (.rbin .add (.var (.there .here))
      (.load (.there .here)
        (.ibin .add (.var (.there (.there .here)))
          (.ibin .mul (.var .here) (.param (Update.lift0 (ivar (2 * p + 4) (2 * p + 3) (by omega))))))))

/-- The construction of `scatterRedN p`. -/
def scatterRedN.build (p : Nat) : StoreKernel where
  sig := scatterRedN.sig p
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos p (2 * p + 4) 0 (by omega) Update.lift0)
  val := .letMut (Expr.layoutPos p (2 * p + 4) (p + 1) (by omega) Update.lift0) <|
    .letMut (.load .here (.param (.there .here))) <|
    .seq (.forRange (.litInt 0) (.param (Update.lift0 (ivar (2 * p + 4) (2 * p + 2) (by omega))))
      (scatterRedN.step p)) <|
    .ret (.var .here)

/-- **`dst[dpos] := dst[dpos] + src[spos] + src[spos + sred] + … + src[spos + (T - 1) sred]`, in this order, through
layouts of `p` axes**, in place. Parameters: the offset and the `p` strides of the destination, the offset and the
`p` strides of the source, `T`, `sred`. Buffers: the destination, then the source. -/
def scatterRedN (p : Nat) : StoreKernel := scatterRedN.build p

/-- The kernels `scatterRedN 0, …, scatterRedN 8`, built once. -/
def scatterRedN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterRedN.build k.val

/-- `scatterRedN p` from the table. -/
def scatterRedN.cached (p : Nat) : StoreKernel :=
  if h : p < scatterRedN.table.size then scatterRedN.table[p] else scatterRedN.build p

/-- The compiled `scatterRedN` takes the kernel from the table. -/
@[csimp] theorem scatterRedN.Lemmas.eq_cached : @scatterRedN = @scatterRedN.cached := by
  funext p
  unfold scatterRedN scatterRedN.cached scatterRedN.table
  split
  · simp
  · rfl

/-! ### The kernels, built once

As for `scatterAddK` (`Lib/ScatterN.lean`): a launch is `(scatterRedN p).runInPlaceWith (scatterRedN.built p) rfl …`,
which is `(scatterRedN p).runInPlace …` by `rfl`, and the compiled `scatterRedN.built` takes the kernel object from
a table. -/

/-- The kernels of `scatterRedN 0, …, scatterRedN 8` (`StoreKernel.toKernel`), built once. -/
def scatterRedN.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (scatterRedN.build k.val).toKernel

/-- **The kernel of `scatterRedN p`**, the same object at every call for `p ≤ 8`. -/
def scatterRedN.built (p : Nat) : Kernel := (scatterRedN p).toKernel

/-- `scatterRedN.built p` from the table. -/
def scatterRedN.built.cached (p : Nat) : Kernel :=
  if h : p < scatterRedN.builtTable.size then scatterRedN.builtTable[p] else (scatterRedN.build p).toKernel

/-- The compiled `scatterRedN.built` takes the kernel from the table. -/
@[csimp] theorem scatterRedN.Lemmas.built_eq_cached : @scatterRedN.built = @scatterRedN.built.cached := by
  funext p
  unfold scatterRedN.built scatterRedN.built.cached scatterRedN.builtTable scatterRedN
  split
  · simp
  · rfl

end NumLean.KernelLang
