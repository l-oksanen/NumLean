module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# The rank-one update through a layout of any rank

`gerN r`: `A[apos] := (alpha * u[e / J]) * v[e % J] + A[apos]`, fused, in place, for the work item `e` of a launch
over the `r` axes of `rows x cols`: `u` and `v` are the two vectors row-major (gathered through their layouts
first), `J` is the number of column indices, so `e / J` and `e % J` are the row-major positions of the
row and of the column of `e`; `apos` is the position of `e` in the layout of `A` (`Expr.layoutPos`).

Parameters: `alpha`, then `J`, the offset and the `r` strides of the layout of `A`. Buffers: `A`, `u`, `v`.
The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Lib/GerNLemmas.lean`, proved in
`Lib/Internal/GerN.lean`.

Proof obligations kept here: `gerK.Lemmas.eq_cached` (the `@[csimp]` equation of the compiled code: the kernels of
the first ranks are built once, in a table).

`gerK.built r` is the kernel of `gerK r` (`StoreKernel.toKernel`) as one object, from the table
`gerK.builtTable` for `r ≤ 8` (`gerK.Lemmas.built_eq_cached`, `@[csimp]`, a further proof obligation kept here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **`A := alpha u vᵀ + A` through a layout of `r` axes**, fused, in place. -/
def gerN (r : Nat) : StoreKernel where
  sig := { params := .real :: List.replicate (r + 2) Ty.int, bufs := [.real, .real, .real] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 2) 1 (by omega) Update.lift1)
  val := .ret (Lib.fma.call
    (Expr.rbin .mul
        (Expr.param (S := ssig { params := .real :: List.replicate (r + 2) Ty.int, bufs := [.real, .real, .real] })
          (.there (.there .here)))
        (Expr.load (.there .here) (.ibin .div .gid (.param (Update.lift1 (ivar (r + 2) 0 (by omega)))))),
      Expr.load (.there (.there .here)) (.ibin .mod .gid (.param (Update.lift1 (ivar (r + 2) 0 (by omega))))),
      Expr.load .here (.param (.there .here)), PUnit.unit))

/-- The kernels `gerN 0, …, gerN 8`, built once. -/
def gerN.table : Array StoreKernel := Array.ofFn (n := 9) fun k => gerN k.val

/-- `gerN r`, from the table when it is there. -/
def gerK (r : Nat) : StoreKernel := gerN r

/-- `gerK r` from the table. -/
def gerK.cached (r : Nat) : StoreKernel := if h : r < gerN.table.size then gerN.table[r] else gerN r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem gerK.Lemmas.eq_cached : @gerK = @gerK.cached := by
  funext r
  unfold gerK gerK.cached gerN.table
  split
  · simp
  · rfl

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one at every
call. `X.built` is the kernel of `X` as one object: a launch is `X.runInPlaceWith X.built rfl …`, which is
`X.runInPlace …` by `rfl`. For a family the
kernels of the first ranks are in a table, and the compiled `X.built` takes them from it (`@[csimp]`). -/

/-- The kernels of `gerK 0, …, gerK 8` (`StoreKernel.toKernel`), built once. -/
def gerK.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (gerN k.val).toKernel

/-- **The kernel of `gerK r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(gerK r).runInPlaceWith (gerK.built r) rfl …`). -/
def gerK.built (r : Nat) : Kernel := (gerK r).toKernel

/-- `gerK.built r` from the table. -/
def gerK.built.cached (r : Nat) : Kernel :=
  if h : r < gerK.builtTable.size then gerK.builtTable[r] else (gerN r).toKernel

/-- The compiled `gerK.built` takes the kernel from the table. -/
@[csimp] theorem gerK.Lemmas.built_eq_cached : @gerK.built = @gerK.built.cached := by
  funext r
  unfold gerK.built gerK.built.cached gerK.builtTable gerK
  split
  · simp
  · rfl

end NumLean.KernelLang
