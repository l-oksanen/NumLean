/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Update.Layout
public import NumLean.Kernel.Run.StoreKernel

/-!
# Complex kernels on buffers of `real[2]`: updates in place through layouts

* `Cx.Op`: the six updates of a complex entry `y` of a destination from an entry `x` of an operand and a complex
  parameter `a` (the table below); `Cx.Op.eval` is the new entry on pairs, `Cx.Op.expr` the same as an expression;
* `cupdN op r`: the update `y[ypos] := op(a, y[ypos], x[xpos])` of a complex tensor through two layouts of `r`
  axes, **in place**, for every `r` (a Lean number: the kernel is built for it). The work item of a launch over the
  axes reads its index along every axis (`Expr.layoutPos`); the positions `xpos` and `ypos` are its positions in
  the layouts of `x` and `y`. The buffer `y` is the flat storage of the complex tensor (reals; the old element is
  one vector load of two scalars, `Cx.readPair`), the buffer `x` is a buffer of `real[2]`, and the output is a
  buffer of `real[2]`. Parameters: `a : real[2]`, then the offset and the `r` strides of `x`, then the offset and
  the `r` strides of `y` (the integer parameters of the real `updN`, so `Layout.ints2` gives them). Buffers: `y`
  (flat), then `x`;
* `cgerS`: the rank-one update of a complex matrix,
  `A[ao + i ar + j ac] += (alpha * x[xo + i xs]) * y[yo + j ys]`, a work item per entry on a launch over the two
  axes of the matrix. For a device backend (`Ops.cgerByEntry`); the host runs `Ops.cger`, whose update is `cupdN .add`;
* `cupdN.built op r`, `cgerS.built`: the kernels of the two (`StoreKernel.toKernel`), each one object: `cupdN.built`
  from a table of the operations and the ranks `r ≤ 8` (`Run/Cached.lean`).

| `op` | `y[ypos] :=` | for |
|---|---|---|
| `axpy` | `y + a * x` | `tensorAxpy`, `tensorAxpySelf` |
| `mul` | `y * x` | `tensorMul` |
| `scal` | `a * y` | `tensorScal` (`x` is not read) |
| `set` | `x` | a product into a destination that is not read (`beta = none`) |
| `add` | `y + x` | `tensorGer` (`x` is the outer product) |
| `xpby` | `x + a * y` | a product into a destination (`beta = some a`) |

Each is the arithmetic of `Complex/Pair.lean` on the pairs.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Complex/LibLemmas.lean`,
proved in `Complex/Internal/Lib.lean`. Proof obligation kept here: `cupdN.Lemmas.built_eq_cached` (the `@[csimp]`
equation of the table).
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

/-- The complex entry at the element position `p` of a flat buffer of reals: the pair of the scalars at `2 p`
and `2 p + 1` (zero outside the buffer). What a vector load of two scalars reads. -/
def Cx.readPair {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (y : BufView R .real)
    (p : Int) : SmallTensor R h(2) :=
  Cx.mk (y.read (2 * p)) (y.read (2 * p + 1))

/-- An integer parameter of a complex update kernel with one complex parameter in front of `N` integer
parameters, as a body of a store kernel sees it (behind the slot and the destination). -/
def Cx.lift {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (.int :: .int :: Ty.vec 2 :: List.replicate N Ty.int) .int :=
  .there (.there (.there v))

/-- `y[ypos] := op(a, y[ypos], x[xpos])` on complex entries through two layouts of `r` axes, in place: a
store kernel of one slot per work item, whose destination is the position `ypos` of the work item, an element of
`real[2]` of the output. The value reads the operand `x[xpos]` and the old entry, one vector load of the two
scalars at the destination of the flat storage of `y`. Parameters: `a`, then the offset and the `r` strides of
`x`, then the offset and the `r` strides of `y`. Buffers: the flat storage of `y`, then `x` (a buffer of
`real[2]`). -/
def cupdN (op : Cx.Op) (r : Nat) : StoreKernel (.vec 2) where
  sig := { params := .vec 2 :: List.replicate (2 * r + 2) .int, bufs := [.real, .vec 2] }
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Cx.lift)
  val :=
    .letMut (if op.usesX then .load (.there .here) (Expr.layoutPos r (2 * r + 2) 0 (by omega) Cx.lift)
      else .vconst (.litNat 0)) <|
    .letMut (.loadv .here 2 (.param (.there .here))) <|
    .ret (op.expr (.param (.there (.there .here))) (.var .here) (.var (.there .here)))

/-! ### The rank-one update of a matrix, a work item per entry -/

/-- `A := A + (alpha x) yᵀ` on a complex matrix, a work item per entry, in place: the work item `(i, j)` of a
launch over the two axes `I x J` (`Expr.gaxis 2 0`, `Expr.gaxis 2 1`: on a device the indices of the work item,
nothing is divided) stores at `ao + i ar + j ac` the old entry plus `(alpha * x[xo + i xs]) * y[yo + j ys]`, the
arithmetic of `Complex/Pair.lean`: the update of `tensorGer` in the order of NumLean's specification. Parameters: `alpha : real[2]`, `xo`, `xs`, `yo`, `ys`, `ao`, `ar`, `ac`. Buffers: the flat storage
of `A` (reals; the old entry is one vector load of two scalars), `x` and `y` (buffers of `real[2]`). -/
def cgerS : StoreKernel (.vec 2) where
  sig := { params := [.vec 2, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .vec 2, .vec 2] }
  count := .ret (.litInt 1)
  -- the destination `ao + i ar + j ac`
  dest := .ret (.ibin .add (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there .here))))))))
      (.ibin .mul (.gaxis 2 0) (.param (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))
    (.ibin .mul (.gaxis 2 1)
      (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))
  val :=
    -- the old entry, `x[xo + i xs]`, `y[yo + j ys]`, then `alpha * x`
    .letMut (.loadv .here 2 (.param (.there .here))) <|
    .letMut (.load (.there .here) (.ibin .add (.param (.there (.there (.there .here))))
      (.ibin .mul (.gaxis 2 0) (.param (.there (.there (.there (.there .here)))))))) <|
    .letMut (.load (.there (.there .here)) (.ibin .add (.param (.there (.there (.there (.there (.there .here))))))
      (.ibin .mul (.gaxis 2 1) (.param (.there (.there (.there (.there (.there (.there .here)))))))))) <|
    .letMut (Expr.cmul (.param (.there (.there .here))) (.var (.there .here))) <|
    .ret (Expr.cadd (.var (.there (.there (.there .here)))) (Expr.cmul (.var .here) (.var (.there .here))))

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one
at every call. `cupdN.built op r` is the kernel of `cupdN op r` as one object, from a table of the operations and
the ranks `r ≤ 8`: the launch of `Ops.cupdFlat` hands it to the backend.

Proof obligation kept here: `cupdN.Lemmas.built_eq_cached`, the `@[csimp]` equation. -/

/-- The kernel of `cupdN op r`, the same object at every call for `r ≤ 8`: what the launch hands the
backend. -/
def cupdN.built (op : Cx.Op) (r : Nat) : Kernel := (cupdN op r).toKernel

/-- The kernels of `cupdN op r` for the six operations (by `Cx.Op.ctorIdx`) and `r ≤ 8`, built once. -/
def cupdN.table : Array (Array Kernel) := Cached.table2 6 9 fun o r => cupdN.built (.ofNat o) r

/-- `cupdN.built op r` from the table. -/
def cupdN.built.cached (op : Cx.Op) (r : Nat) : Kernel :=
  Cached.get2 cupdN.table (fun o r => cupdN.built (.ofNat o) r) op.ctorIdx r

/-- The kernel of `cgerS`, built once: the same object at every launch. -/
def cgerS.built : Kernel := cgerS.toKernel

/-- The compiled `cupdN.built` takes the kernel from the table. -/
@[csimp] theorem cupdN.Lemmas.built_eq_cached : @cupdN.built = @cupdN.built.cached := by
  funext op r
  rw [cupdN.built.cached, cupdN.table, Cached.Lemmas.get2_table2, Cx.Op.ofNat_ctorIdx]

end NumLean.KernelLang
