module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The scaling of the entries of a layout, with one buffer

`scalN r`: the work item of a launch over the `r` axes of a shape scales the entry of `y` at its position in the
layout (`Expr.layoutPos`), in place: `y[ypos] := c * y[ypos]`. Parameters: `c`, then the offset and the `r`
strides of the layout of `y`. One buffer: `y`.

It stores what `scatterOpN .scal r` (`Lib/ScatterOpN.lean`) stores, without the second buffer that kernel
declares and does not read: a launch binds no operand that would have to exist.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Lib/ScalNLemmas.lean`, proved
in `Lib/Internal/ScalN.lean`.

Proof obligations kept here: `scalN.Lemmas.eq_cached`, `scalN.Lemmas.built_eq_cached` (the `@[csimp]` equations
of the compiled code: the kernels of the first ranks are built once, in tables; `scalN.built r` is the kernel of
`scalN r` as one object).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The signature of `scalN`: `c`, then the offset and the strides of the layout; the buffer `y`. -/
@[reducible] def Update.scalSig (r : Nat) : Sig :=
  { params := .real :: List.replicate (r + 1) Ty.int, bufs := [.real] }

/-- The construction of `scalN r`. -/
def scalN.build (r : Nat) : StoreKernel where
  sig := Update.scalSig r
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 1) 0 (by omega) Update.lift1)
  val := .ret (.rbin .mul (Expr.param (S := ssig (Update.scalSig r)) (.there (.there .here)))
    (Expr.load .here (.param (.there .here))))

/-- **`y[ypos] := c * y[ypos]` through a layout of `r` axes**, in place. Parameters: `c`, then the offset and the
`r` strides of the layout of `y`. Buffer: `y`. -/
def scalN (r : Nat) : StoreKernel := scalN.build r

/-- The kernels `scalN 0, …, scalN 8`, built once. -/
def scalN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => scalN.build k.val

/-- `scalN r` from the table. -/
def scalN.cached (r : Nat) : StoreKernel :=
  if h : r < scalN.table.size then scalN.table[r] else scalN.build r

/-- The compiled `scalN` takes the kernel from the table. -/
@[csimp] theorem scalN.Lemmas.eq_cached : @scalN = @scalN.cached := by
  funext r
  unfold scalN scalN.cached scalN.table
  split
  · simp
  · rfl

/-- The kernels of `scalN 0, …, scalN 8` (`StoreKernel.toKernel`), built once. -/
def scalN.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (scalN.build k.val).toKernel

/-- **The kernel of `scalN r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(scalN r).runInPlaceWith (scalN.built r) rfl …`). -/
def scalN.built (r : Nat) : Kernel := (scalN r).toKernel

/-- `scalN.built r` from the table. -/
def scalN.built.cached (r : Nat) : Kernel :=
  if h : r < scalN.builtTable.size then scalN.builtTable[r] else (scalN.build r).toKernel

/-- The compiled `scalN.built` takes the kernel from the table. -/
@[csimp] theorem scalN.Lemmas.built_eq_cached : @scalN.built = @scalN.built.cached := by
  funext r
  unfold scalN.built scalN.built.cached scalN.builtTable scalN
  split
  · simp
  · rfl

end NumLean.KernelLang
