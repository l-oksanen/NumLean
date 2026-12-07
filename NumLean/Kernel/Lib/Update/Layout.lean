/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Prim
public import NumLean.Kernel.Run.Cached
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Updates in place through layouts of any rank

Store kernels over the `r` axes of a shape, for every `r` (a Lean number: the kernel is built for it). A layout
is `r + 1` integer parameters, its offset and one stride per axis, and the work item reads its index along every
axis (`Expr.gaxis`, through `Expr.layoutPos`): a launch over the axes hands the indices over, nothing is divided.
Every kernel has one slot per work item, at its position in the layout of the destination, which it updates in
place.

* `updN op r`: **`y[ypos] := op.eval c y[ypos] x[xpos]`**, where `xpos` and `ypos` are the positions of the work
  item in the layouts of the operand `x` and of the destination `y`. The update `op : Update.Op`:
  `axpy` (`c * x + y`, fused), `mul` (`y * x`), `set` (`x`), `xpby` (`c * y + x`, fused). Parameters: `c`, then the
  offset and the `r` strides of `x`, then the offset and the `r` strides of `y`. Buffers: `y`, then `x`.
  With `rowMajor := true` the operand is row-major over the launch, read at the work item (`x[gid]`), and its layout
  is not a parameter (parameters: `c`, then the layout of `y`). `tensorAxpy`, `tensorMul` and `copySlice`
  (`Ops.update`, `Kernel/Ops/Update.lean`) and the scatters of a product into its destination (`Ops.scatterOp`, the
  row-major operand) are this one kernel;
* `scalN r`: `y[ypos] := c * y[ypos]`, **with the one buffer `y`**: an update without an operand binds no buffer
  that would have to exist. Parameters: `c`, then the offset and the `r` strides of `y`;
* `axpySelfN r`: `d[dpos] := a * d[spos] + d[dpos]`, fused, source and destination two layouts of **the one
  buffer** `d` (`tensorAxpySelf`, nothing gathered). Parameters: `a`, the layout of the source, the layout of the
  destination;
* `gerN r`: `A[apos] := (alpha * u[e / J]) * v[e % J] + A[apos]`, fused, for the work item `e` of a launch over the
  `r` axes of `rows x cols`, `u` and `v` row-major (gathered through their layouts first), `J` the number of
  column indices. Parameters: `alpha`, then `J`, the offset and the `r` strides of the layout of `A`. Buffers:
  `A`, `u`, `v`.

`Update.posN f r B n i` is the position of the work item `i` in the layout whose integers start at `B`: what the
theorems state.

**The kernels, built once.** `X.built r` is the kernel of `X r` (`StoreKernel.toKernel`), the same object at every
launch for `r ≤ 8` (a table, `Kernel/Run/Cached.lean`): `updN.built op r`, `scalN.built r`, `axpySelfN.built r`,
`gerN.built r`. A launch is `(X r).runInPlace … (K := X.built r)`, logically `(X r).runInPlace …`.

The operations that launch them are in `Kernel/Ops/Update.lean` (`Ops.update`, `Ops.scal`, `Ops.axpySelf`,
`Ops.scatterOp`) and `Kernel/Ops/Ger.lean` (`Ops.gerGathered`); the compiled ones in `Kernel/Host/Ops.lean`.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Lib/Update/LayoutLemmas.lean`,
proved in `Lib/Internal/Update/Layout.lean`.

Proof obligations kept here (the `@[csimp]` equations of the tables): `updN.Lemmas.built_eq_cached`,
`scalN.Lemmas.built_eq_cached`, `axpySelfN.Lemmas.built_eq_cached`, `gerN.Lemmas.built_eq_cached`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- An integer parameter of a store kernel with `N` integer parameters and no other, as the bodies see it (behind
the slot and the destination). -/
def Update.lift0 {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (.int :: .int :: List.replicate N Ty.int) .int :=
  .there (.there v)

/-- An integer parameter of a store kernel with one real parameter in front of `N` integer parameters, as the
bodies see it (behind the slot and the destination). -/
def Update.lift1 {N : Nat} (v : Var (List.replicate N Ty.int) .int) :
    Var (.int :: .int :: .real :: List.replicate N Ty.int) .int :=
  .there (.there (.there v))

/-- The position of the work item `i` of the launch `n` over `r` axes in the layout whose offset is the integer
parameter `B` and whose strides are the parameters `B + 1, …, B + r`. -/
def Update.posN (f : Nat → Int) (r B : Nat) (n : Grid) (i : Nat) : Int :=
  f B + Axes.dot ((List.range r).map fun j => axisIndex n.dims i r j) ((List.range r).map fun j => f (B + 1 + j))

/-! ### `updN`: one update, the operand through a layout -/

/-- **An update of an entry `y` of the destination from an entry `x` of the operand and a scalar `c`.** -/
inductive Update.Op where
  /-- `c * x + y`, fused. -/
  | axpy
  /-- `y * x`. -/
  | mul
  /-- `x`: the destination is overwritten (a copy, a scatter). -/
  | set
  /-- `c * y + x`, fused (a scatter-add). -/
  | xpby
  deriving DecidableEq, Repr

/-- The new entry. -/
def Update.Op.eval {R : Type} [ROps R] (op : Update.Op) (c y x : R) : R :=
  match op with
  | .axpy => ROps.fma c x y
  | .mul => y * x
  | .set => x
  | .xpby => ROps.fma c y x

/-- The number of integer parameters of `updN op r rowMajor`: the two layouts (`2 r + 2`), or the layout of the
destination alone for a row-major operand (`r + 1`). -/
@[inline] def updN.nInts : (rowMajor : Bool) → (r : Nat) → Nat
  | true, r => r + 1
  | false, r => 2 * r + 2

/-- The first integer parameter of the layout of the destination: after the layout of the operand (`r + 1`), or
`0` for a row-major operand. -/
@[inline] def updN.yB : (rowMajor : Bool) → (r : Nat) → Nat
  | true, _ => 0
  | false, r => r + 1

/-- The signature of `updN op r rowMajor`: `c`, then the integers (`updN.nInts`); the buffers `y`, `x`. -/
@[reducible] def updN.sig (r : Nat) (rowMajor : Bool := false) : Sig :=
  { params := .real :: List.replicate (updN.nInts rowMajor r) Ty.int, bufs := [.real, .real] }

/-- The position of the work item in the layout of the destination. -/
def updN.yPos : (rowMajor : Bool) → (r : Nat) → Expr (ssig (updN.sig r rowMajor)) [] .int
  | true, r => Expr.layoutPos r (r + 1) 0 (by omega) Update.lift1
  | false, r => Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Update.lift1

/-- The position of the entry of the operand: the work item itself for a row-major operand (`x[gid]`), its position
in the layout of the operand otherwise. -/
def updN.xPos : (rowMajor : Bool) → (r : Nat) → Expr (ssig (updN.sig r rowMajor)) [] .int
  | true, _ => .gid
  | false, r => Expr.layoutPos r (2 * r + 2) 0 (by omega) Update.lift1

/-- The value of a slot of `updN`: `c` is the first parameter, `y[loc]` the entry at the destination, `x[xi]` the
entry of the operand at the position `xi`. -/
def Update.Op.expr (op : Update.Op) (r : Nat) (rowMajor : Bool) (xi : Expr (ssig (updN.sig r rowMajor)) [] .int) :
    Expr (ssig (updN.sig r rowMajor)) [] .real :=
  match op with
  | .axpy => Lib.fma.call (Expr.param (.there (.there .here)), Expr.load (.there .here) xi,
      Expr.load .here (.param (.there .here)), PUnit.unit)
  | .mul => .rbin .mul (Expr.load .here (.param (.there .here))) (Expr.load (.there .here) xi)
  | .set => Expr.load (.there .here) xi
  | .xpby => Lib.fma.call (Expr.param (.there (.there .here)), Expr.load .here (.param (.there .here)),
      Expr.load (.there .here) xi, PUnit.unit)

/-- **`y[ypos] := op.eval c y[ypos] x[xpos]` through layouts of `r` axes**, in place. Parameters: `c`, then the
offset and the `r` strides of `x`, then the offset and the `r` strides of `y`. Buffers: `y`, then `x`.

With `rowMajor := true` the operand is row-major over the launch: `xpos` is the work item itself (`x[gid]`), and the
parameters are `c`, then the offset and the `r` strides of `y` (the scatters of a product into its destination). -/
def updN (op : Update.Op) (r : Nat) (rowMajor : Bool := false) : StoreKernel where
  sig := updN.sig r rowMajor
  count := .ret (.litInt 1)
  dest := .ret (updN.yPos rowMajor r)
  val := .ret (op.expr r rowMajor (updN.xPos rowMajor r))

/-- **The kernel of `updN op r rowMajor`**, the same object at every call for `r ≤ 8`: what a launch hands the
backend (`(updN op r).runInPlace … (K := updN.built op r)`). -/
def updN.built (op : Update.Op) (r : Nat) (rowMajor : Bool := false) : Kernel := (updN op r rowMajor).toKernel

/-- The key of an update and a choice of the operand in the table: `2 * op.ctorIdx + rowMajor`. -/
def updN.key (op : Update.Op) (rowMajor : Bool) : Nat := 2 * op.ctorIdx + (if rowMajor then 1 else 0)

/-- The kernel of the key `k` (`updN.key`) and the rank `r`. -/
def updN.builtAt (k r : Nat) : Kernel := updN.built (.ofNat (k / 2)) r (k % 2 == 1)

/-- The kernels of `updN op r rowMajor` for the four updates, the two operands and `r ≤ 8`, built once. -/
def updN.table : Array (Array Kernel) := Cached.table2 8 9 updN.builtAt

/-- `updN.built op r rowMajor` from the table. -/
def updN.built.cached (op : Update.Op) (r : Nat) (rowMajor : Bool := false) : Kernel :=
  Cached.get2 updN.table updN.builtAt (updN.key op rowMajor) r

/-- The compiled `updN.built` takes the kernel from the table. -/
@[csimp] theorem updN.Lemmas.built_eq_cached : @updN.built = @updN.built.cached := by
  funext op r rm
  rw [updN.built.cached, updN.table, Cached.Lemmas.get2_table2]
  cases rm <;> simp [updN.builtAt, updN.key, Nat.mul_add_div, Update.Op.ofNat_ctorIdx]

/-! ### `scalN`: the update without an operand -/

/-- The signature of `scalN r`: `c`, then the layout; the buffer `y`. -/
@[reducible] def scalN.sig (r : Nat) : Sig :=
  { params := .real :: List.replicate (r + 1) Ty.int, bufs := [.real] }

/-- **`y[ypos] := c * y[ypos]` through a layout of `r` axes**, in place. Parameters: `c`, then the offset and the
`r` strides of the layout of `y`. Buffer: `y`. -/
def scalN (r : Nat) : StoreKernel where
  sig := scalN.sig r
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 1) 0 (by omega) Update.lift1)
  val := .ret (.rbin .mul (Expr.param (S := ssig (scalN.sig r)) (.there (.there .here)))
    (Expr.load .here (.param (.there .here))))

/-- **The kernel of `scalN r`**, the same object at every call for `r ≤ 8`. -/
def scalN.built (r : Nat) : Kernel := (scalN r).toKernel

/-- The kernels `scalN.built 0, …, scalN.built 8`, built once. -/
def scalN.table : Array Kernel := Cached.table 9 scalN.built

/-- `scalN.built r` from the table. -/
def scalN.built.cached (r : Nat) : Kernel := Cached.get scalN.table scalN.built r

/-- The compiled `scalN.built` takes the kernel from the table. -/
@[csimp] theorem scalN.Lemmas.built_eq_cached : @scalN.built = @scalN.built.cached := Cached.Lemmas.eq_get 9 _

/-! ### `axpySelfN`: source and destination in one buffer -/

/-- The signature of `axpySelfN r`: `a`, then the two layouts; the one buffer `d`. -/
@[reducible] def axpySelfN.sig (r : Nat) : Sig :=
  { params := .real :: List.replicate (2 * r + 2) .int, bufs := [.real] }

/-- **`d[dst] := a d[src] + d[dst]` through two layouts of `r` axes of the one buffer `d`**, fused, in place.
Parameters: `a`, then the offset and the `r` strides of the source, then the offset and the `r` strides of the
destination. Buffer: `d`. -/
def axpySelfN (r : Nat) : StoreKernel where
  sig := axpySelfN.sig r
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Update.lift1)
  val := .ret (Lib.fma.call
    (Expr.param (S := ssig (axpySelfN.sig r)) (.there (.there .here)),
      Expr.load .here (Expr.layoutPos r (2 * r + 2) 0 (by omega) Update.lift1),
      Expr.load .here (.param (.there .here)), PUnit.unit))

/-- **The kernel of `axpySelfN r`**, the same object at every call for `r ≤ 8`. -/
def axpySelfN.built (r : Nat) : Kernel := (axpySelfN r).toKernel

/-- The kernels `axpySelfN.built 0, …, axpySelfN.built 8`, built once. -/
def axpySelfN.table : Array Kernel := Cached.table 9 axpySelfN.built

/-- `axpySelfN.built r` from the table. -/
def axpySelfN.built.cached (r : Nat) : Kernel := Cached.get axpySelfN.table axpySelfN.built r

/-- The compiled `axpySelfN.built` takes the kernel from the table. -/
@[csimp] theorem axpySelfN.Lemmas.built_eq_cached : @axpySelfN.built = @axpySelfN.built.cached :=
  Cached.Lemmas.eq_get 9 _

/-! ### `gerN`: the rank-one update -/

/-- The signature of `gerN r`: `alpha`, then `J` and the layout of `A`; the buffers `A`, `u`, `v`. -/
@[reducible] def gerN.sig (r : Nat) : Sig :=
  { params := .real :: List.replicate (r + 2) Ty.int, bufs := [.real, .real, .real] }

/-- **`A := alpha u vᵀ + A` through a layout of `r` axes**, fused, in place. -/
def gerN (r : Nat) : StoreKernel where
  sig := gerN.sig r
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 2) 1 (by omega) Update.lift1)
  val := .ret (Lib.fma.call
    (Expr.rbin .mul
        (Expr.param (S := ssig (gerN.sig r)) (.there (.there .here)))
        (Expr.load (.there .here) (.ibin .div .gid (.param (Update.lift1 (ivar (r + 2) 0 (by omega)))))),
      Expr.load (.there (.there .here)) (.ibin .mod .gid (.param (Update.lift1 (ivar (r + 2) 0 (by omega))))),
      Expr.load .here (.param (.there .here)), PUnit.unit))

/-- **The kernel of `gerN r`**, the same object at every call for `r ≤ 8`. -/
def gerN.built (r : Nat) : Kernel := (gerN r).toKernel

/-- The kernels `gerN.built 0, …, gerN.built 8`, built once. -/
def gerN.table : Array Kernel := Cached.table 9 gerN.built

/-- `gerN.built r` from the table. -/
def gerN.built.cached (r : Nat) : Kernel := Cached.get gerN.table gerN.built r

/-- The compiled `gerN.built` takes the kernel from the table. -/
@[csimp] theorem gerN.Lemmas.built_eq_cached : @gerN.built = @gerN.built.cached := Cached.Lemmas.eq_get 9 _

end NumLean.KernelLang
