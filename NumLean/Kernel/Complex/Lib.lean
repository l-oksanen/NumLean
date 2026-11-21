module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.Complex.VUpdate
public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.UpdateN

/-!
# Complex kernels on buffers of `real[2]`: updates in place through layouts

`cupdN op r`: the update `y[ypos] := op(a, y[ypos], x[xpos])` of a complex tensor through two layouts of `r` axes,
in place, for every `r` (a Lean number: the kernel is built for it). The work item of a launch over the axes reads
its index along every axis (`Expr.layoutPos`); `xpos` and `ypos` are its positions in the layouts of `x` and `y`.
The buffer `y` is the flat storage of the complex tensor (reals; the old element is one vector load of two
scalars), the buffer `x` is a buffer of `real[2]`, and the output is a buffer of `real[2]`.

The operations (`Cx.Op`), with `a` the complex parameter:

| `op` | `y[ypos] :=` | for |
|---|---|---|
| `axpy` | `y + a * x` | `tensorAxpy`, `tensorAxpySelf` |
| `mul` | `y * x` | `tensorMul` |
| `scal` | `a * y` | `tensorScal` (`x` is not read) |
| `set` | `x` | a product into a destination that is not read (`beta = none`) |
| `add` | `y + x` | `tensorGer` (`x` is the outer product) |
| `xpby` | `x + a * y` | a product into a destination (`beta = some a`) |

Each is the arithmetic of `Complex/Pair.lean` on the pairs, with nothing fused: the operations of NumLean's
complex scalars in the same order.

Parameters: `a : real[2]`, then the offset and the `r` strides of `x`, then the offset and the `r` strides of `y`
(the integer parameters of the real `axpyN`, so `Ops.axpyInts` gives them). Buffers: `y` (flat), then `x`.

The theorems (what a work item stores, independence, `Kernel.InPlace`) are in `Complex/LibLemmas.lean`, proved in
`Complex/Internal/Lib.lean`.

`cupdN.built op r` is the kernel of `cupdN op r` (`VUpdate.toKernel`) as one object, from a table per operation
for `r ≤ 8` (`cupdN.Lemmas.built_eq_cached`, `@[csimp]`, and `cupdN.Lemmas.builtTable_eq` that it needs: proof
obligations kept here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- An update of a complex entry `y` of the destination from a complex entry `x` of the operand and a complex
scalar `a`. -/
inductive Cx.Op where
  | axpy | mul | scal | set | add | xpby
  deriving DecidableEq, Repr

namespace Cx.Op

/-- The new entry, on pairs. -/
def eval {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (op : Cx.Op)
    (a y x : SmallTensor R h(2)) : SmallTensor R h(2) :=
  match op with
  | .axpy => Cx.muladd y a x
  | .mul => Cx.mul y x
  | .scal => Cx.mul a y
  | .set => x
  | .add => Cx.add y x
  | .xpby => Cx.muladd x a y

/-- The new entry, as an expression of the three operands. -/
def expr {S : Sig} {Γ : List Ty} (op : Cx.Op) (a y x : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  match op with
  | .axpy => Expr.cmuladd y a x
  | .mul => Expr.cmul y x
  | .scal => Expr.cmul a y
  | .set => x
  | .add => Expr.cadd y x
  | .xpby => Expr.cmuladd x a y

/-- The update reads the operand `x` (`scal` does not). -/
def usesX : Cx.Op → Bool
  | .scal => false
  | _ => true

end Cx.Op

/-- **The complex entry at the element position `p` of a flat buffer of reals**: the pair of the scalars at `2 p`
and `2 p + 1` (zero outside the buffer). What a vector load of two scalars reads. -/
def Cx.readPair {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (y : BufView R .real)
    (p : Int) : SmallTensor R h(2) :=
  Cx.mk (y.read (2 * p)) (y.read (2 * p + 1))

/-- An integer parameter of a complex update kernel with one complex parameter in front of `N` integer
parameters, as the step sees it (behind the local index). -/
def Cx.lift {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (.int :: Ty.vec 2 :: List.replicate N Ty.int) .int :=
  .there (.there v)

/-- The construction of `cupdN op r`. -/
def cupdN.build (op : Cx.Op) (r : Nat) : VUpdate h(2) where
  params := .vec 2 :: List.replicate (2 * r + 2) .int
  bufs := [.real, .vec 2]
  σ := .vec 2
  τ := .vec 2
  dest := Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Cx.lift
  x := if op.usesX then .load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Cx.lift)
    else .vconst (.litNat 0)
  y := .loadv .here 2 (.var (.there .here))
  val := op.expr (.param (.there .here)) (.var .here) (.var (.there .here))

/-- **`y[ypos] := op(a, y[ypos], x[xpos])` on complex entries through two layouts of `r` axes**, in place.
Parameters: `a`, then the offset and the `r` strides of `x`, then the offset and the `r` strides of `y`. Buffers:
the flat storage of `y`, then `x` (a buffer of `real[2]`). -/
def cupdN (op : Cx.Op) (r : Nat) : VUpdate h(2) := cupdN.build op r

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `VUpdate.toKernel` builds a new one at
every call. `cupdN.built op r` is the kernel of `cupdN op r` as one object, from one table per operation for
`r ≤ 8`: the launch of `Ops.cupdFlat` hands it to the backend (`Kernel.built`).

Proof obligation kept here: `cupdN.Lemmas.built_eq_cached`, the `@[csimp]` equation. -/

/-- The kernels of `cupdN op 0, …, cupdN op 8` (`VUpdate.toKernel`). -/
def cupdN.tableOf (op : Cx.Op) : Array Kernel := Array.ofFn (n := 9) fun k => (cupdN.build op k.val).toKernel

/-- The kernels of `cupdN .axpy` for `0, …, 8` axes, built once. -/
def cupdN.builtAxpy : Array Kernel := cupdN.tableOf .axpy

/-- The kernels of `cupdN .mul` for `0, …, 8` axes, built once. -/
def cupdN.builtMul : Array Kernel := cupdN.tableOf .mul

/-- The kernels of `cupdN .scal` for `0, …, 8` axes, built once. -/
def cupdN.builtScal : Array Kernel := cupdN.tableOf .scal

/-- The kernels of `cupdN .set` for `0, …, 8` axes, built once. -/
def cupdN.builtSet : Array Kernel := cupdN.tableOf .set

/-- The kernels of `cupdN .add` for `0, …, 8` axes, built once. -/
def cupdN.builtAdd : Array Kernel := cupdN.tableOf .add

/-- The kernels of `cupdN .xpby` for `0, …, 8` axes, built once. -/
def cupdN.builtXpby : Array Kernel := cupdN.tableOf .xpby

/-- **The kernel of `cupdN op r`**, the same object at every call for `r ≤ 8`: what the launch hands the
backend. -/
def cupdN.built (op : Cx.Op) (r : Nat) : Kernel := (cupdN op r).toKernel

/-- The table of an operation. -/
def cupdN.builtTable : Cx.Op → Array Kernel
  | .axpy => cupdN.builtAxpy
  | .mul => cupdN.builtMul
  | .scal => cupdN.builtScal
  | .set => cupdN.builtSet
  | .add => cupdN.builtAdd
  | .xpby => cupdN.builtXpby

/-- `cupdN.built op r` from the tables. -/
def cupdN.built.cached (op : Cx.Op) (r : Nat) : Kernel :=
  if h : r < (cupdN.builtTable op).size then (cupdN.builtTable op)[r] else (cupdN.build op r).toKernel

/-- The table of an operation holds its kernels. -/
theorem cupdN.Lemmas.builtTable_eq (op : Cx.Op) : cupdN.builtTable op = cupdN.tableOf op := by
  cases op <;> rfl

/-- The compiled `cupdN.built` takes the kernel from the tables. -/
@[csimp] theorem cupdN.Lemmas.built_eq_cached : @cupdN.built = @cupdN.built.cached := by
  funext op r
  unfold cupdN.built cupdN.built.cached cupdN
  rw [cupdN.Lemmas.builtTable_eq]
  unfold cupdN.tableOf
  split
  · simp
  · rfl

end NumLean.KernelLang
