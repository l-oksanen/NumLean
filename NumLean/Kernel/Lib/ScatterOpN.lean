module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.UpdateN
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Updates of a destination layout from a row-major operand

`scatterOpN op r`: the work item `e` of a launch over the `r` axes of a shape updates the entry of `y` at its
position in the layout (`Expr.layoutPos`), in place, from that entry, the entry `x[e]` of a row-major operand and a
scalar `c`:

* `Update.Op.axpy`: `y[ypos] := c * x[e] + y[ypos]`, fused;
* `Update.Op.mul`: `y[ypos] := y[ypos] * x[e]`;
* `Update.Op.scal`: `y[ypos] := c * y[ypos]`.

An operand given by a layout is gathered into a row-major buffer first, so the update reads the old contents of
the operand whatever the destination: `tensorAxpySelf`, `tensorMul` and `tensorScal` are these kernels.
Parameters: `c`, then the offset and the `r` strides of the layout of `y`. Buffers: `y`, then `x`.

`scatterOp2N op r` reads the operand through its own layout (`x[xpos]`, no gather): `mulK r` is its `mul`.

The theorems (what a work item stores, independence, `StoreKernel.InPlace`) are in `Lib/ScatterOpNLemmas.lean`,
proved in `Lib/Internal/ScatterOpN.lean`.

Proof obligations kept here: `scatterOpK.Lemmas.eq_cached`, `mulK.Lemmas.eq_cached` (the `@[csimp]` equations of the
compiled code: the kernels of the first ranks are built once, in tables).

`scatterOpK.built op r` and `mulK.built r` are the kernels of `scatterOpK op r` and `mulK r`
(`StoreKernel.toKernel`) as one object each, from tables for `r ≤ 8` (`scatterOpK.Lemmas.built_eq_cached`,
`mulK.Lemmas.built_eq_cached`, `@[csimp]`, further proof obligations kept here).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- An update of an entry `y` of the destination from an entry `x` of the operand and a scalar `c`. -/
inductive Update.Op where
  | axpy | mul | scal
  deriving DecidableEq, Repr

/-- The new entry. -/
def Update.Op.eval {R : Type} [ROps R] (op : Update.Op) (c y x : R) : R :=
  match op with
  | .axpy => ROps.fma c x y
  | .mul => y * x
  | .scal => c * y

/-- The signature of `scatterOpN`. -/
@[reducible] def Update.opSig (r : Nat) : Sig :=
  { params := .real :: List.replicate (r + 1) Ty.int, bufs := [.real, .real] }

/-- The value of a slot of `scatterOpN`: `c` is the first parameter, `y[loc]` the entry at the destination,
`x[gid]` the entry of the operand. -/
def Update.Op.expr (op : Update.Op) (r : Nat) : Expr (ssig (Update.opSig r)) [] .real :=
  match op with
  | .axpy => Lib.fma.call (Expr.param (.there (.there .here)), Expr.load (.there .here) .gid,
      Expr.load .here (.param (.there .here)), PUnit.unit)
  | .mul => .rbin .mul (Expr.load .here (.param (.there .here))) (Expr.load (.there .here) .gid)
  | .scal => .rbin .mul (Expr.param (.there (.there .here))) (Expr.load .here (.param (.there .here)))

/-- **An update of a destination layout of `r` axes from a row-major operand**, in place. -/
def scatterOpN (op : Update.Op) (r : Nat) : StoreKernel where
  sig := Update.opSig r
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (r + 1) 0 (by omega) Update.lift1)
  val := .ret (op.expr r)

/-- The kernels of `axpy` for `0, …, 8` axes, built once. -/
def scatterOpN.tableAxpy : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterOpN .axpy k.val

/-- The kernels of `mul` for `0, …, 8` axes, built once. -/
def scatterOpN.tableMul : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterOpN .mul k.val

/-- The kernels of `scal` for `0, …, 8` axes, built once. -/
def scatterOpN.tableScal : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterOpN .scal k.val

/-- `scatterOpN op r`, from a table when it is there. -/
def scatterOpK (op : Update.Op) (r : Nat) : StoreKernel := scatterOpN op r

/-- `scatterOpK op r` from the tables. -/
def scatterOpK.cached (op : Update.Op) (r : Nat) : StoreKernel :=
  match op with
  | .axpy => if h : r < scatterOpN.tableAxpy.size then scatterOpN.tableAxpy[r] else scatterOpN .axpy r
  | .mul => if h : r < scatterOpN.tableMul.size then scatterOpN.tableMul[r] else scatterOpN .mul r
  | .scal => if h : r < scatterOpN.tableScal.size then scatterOpN.tableScal[r] else scatterOpN .scal r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem scatterOpK.Lemmas.eq_cached : @scatterOpK = @scatterOpK.cached := by
  funext op r
  cases op <;> simp only [scatterOpK, scatterOpK.cached] <;> split <;>
    simp [scatterOpN.tableAxpy, scatterOpN.tableMul, scatterOpN.tableScal]

/-! ### The operand through its own layout -/

/-- The signature of `scatterOp2N`: `c`, then the two layouts. -/
@[reducible] def Update.opSig2 (r : Nat) : Sig :=
  { params := .real :: List.replicate (2 * r + 2) Ty.int, bufs := [.real, .real] }

/-- The value of a slot of `scatterOp2N`: as `Update.Op.expr`, with the entry of the operand at the position `xi`. -/
def Update.Op.expr2 (op : Update.Op) (r : Nat) (xi : Expr (ssig (Update.opSig2 r)) [] .int) :
    Expr (ssig (Update.opSig2 r)) [] .real :=
  match op with
  | .axpy => Lib.fma.call (Expr.param (.there (.there .here)), Expr.load (.there .here) xi,
      Expr.load .here (.param (.there .here)), PUnit.unit)
  | .mul => .rbin .mul (Expr.load .here (.param (.there .here))) (Expr.load (.there .here) xi)
  | .scal => .rbin .mul (Expr.param (.there (.there .here))) (Expr.load .here (.param (.there .here)))

/-- **An update of a destination layout of `r` axes from an operand read through its own layout**, in place:
`y[ypos] := op.eval c y[ypos] x[xpos]`. Parameters: `c`, then the layout of `x`, then the layout of `y` (as
`axpyN`, which is the case `axpy`). Buffers: `y`, then `x`. -/
def scatterOp2N (op : Update.Op) (r : Nat) : StoreKernel where
  sig := Update.opSig2 r
  count := .ret (.litInt 1)
  dest := .ret (Expr.layoutPos r (2 * r + 2) (r + 1) (by omega) Update.lift1)
  val := .ret (op.expr2 r (Expr.layoutPos r (2 * r + 2) 0 (by omega) Update.lift1))

/-- The kernels of `mul` through two layouts for `0, …, 8` axes, built once. -/
def scatterOp2N.tableMul : Array StoreKernel := Array.ofFn (n := 9) fun k => scatterOp2N .mul k.val

/-- `scatterOp2N .mul r`, from the table when it is there. -/
def mulK (r : Nat) : StoreKernel := scatterOp2N .mul r

/-- `mulK r` from the table. -/
def mulK.cached (r : Nat) : StoreKernel :=
  if h : r < scatterOp2N.tableMul.size then scatterOp2N.tableMul[r] else scatterOp2N .mul r

/-- The compiled function takes the kernel from the table. -/
@[csimp] theorem mulK.Lemmas.eq_cached : @mulK = @mulK.cached := by
  funext r
  unfold mulK mulK.cached scatterOp2N.tableMul
  split
  · simp
  · rfl

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one at every
call. `X.built` is the kernel of `X` as one object: a launch is `X.runInPlaceWith X.built rfl …`, which is
`X.runInPlace …` by `rfl`. For a family the
kernels of the first ranks are in a table, and the compiled `X.built` takes them from it (`@[csimp]`). -/

/-- The kernels of `scatterOpK .axpy r` for `0, …, 8` axes (`StoreKernel.toKernel`), built once. -/
def scatterOpK.builtTableAxpy : Array Kernel := Array.ofFn (n := 9) fun k => (scatterOpN .axpy k.val).toKernel

/-- The kernels of `scatterOpK .mul r` for `0, …, 8` axes (`StoreKernel.toKernel`), built once. -/
def scatterOpK.builtTableMul : Array Kernel := Array.ofFn (n := 9) fun k => (scatterOpN .mul k.val).toKernel

/-- The kernels of `scatterOpK .scal r` for `0, …, 8` axes (`StoreKernel.toKernel`), built once. -/
def scatterOpK.builtTableScal : Array Kernel := Array.ofFn (n := 9) fun k => (scatterOpN .scal k.val).toKernel

/-- **The kernel of `scatterOpK op r`**, the same object at every call for `r ≤ 8`: what a launch hands the
backend (`(scatterOpK op r).runInPlaceWith (scatterOpK.built op r) rfl …`). -/
def scatterOpK.built (op : Update.Op) (r : Nat) : Kernel := (scatterOpK op r).toKernel

/-- `scatterOpK.built op r` from the tables. -/
def scatterOpK.built.cached (op : Update.Op) (r : Nat) : Kernel :=
  match op with
  | .axpy =>
    if h : r < scatterOpK.builtTableAxpy.size then scatterOpK.builtTableAxpy[r] else (scatterOpN .axpy r).toKernel
  | .mul =>
    if h : r < scatterOpK.builtTableMul.size then scatterOpK.builtTableMul[r] else (scatterOpN .mul r).toKernel
  | .scal =>
    if h : r < scatterOpK.builtTableScal.size then scatterOpK.builtTableScal[r] else (scatterOpN .scal r).toKernel

/-- The compiled `scatterOpK.built` takes the kernel from the tables. -/
@[csimp] theorem scatterOpK.Lemmas.built_eq_cached : @scatterOpK.built = @scatterOpK.built.cached := by
  funext op r
  cases op <;> simp only [scatterOpK.built, scatterOpK.built.cached, scatterOpK] <;> split <;>
    simp [scatterOpK.builtTableAxpy, scatterOpK.builtTableMul, scatterOpK.builtTableScal]

/-- The kernels of `mulK 0, …, mulK 8` (`StoreKernel.toKernel`), built once. -/
def mulK.builtTable : Array Kernel := Array.ofFn (n := 9) fun k => (scatterOp2N .mul k.val).toKernel

/-- **The kernel of `mulK r`**, the same object at every call for `r ≤ 8`: what a launch hands the backend
(`(mulK r).runInPlaceWith (mulK.built r) rfl …`). -/
def mulK.built (r : Nat) : Kernel := (mulK r).toKernel

/-- `mulK.built r` from the table. -/
def mulK.built.cached (r : Nat) : Kernel :=
  if h : r < mulK.builtTable.size then mulK.builtTable[r] else (scatterOp2N .mul r).toKernel

/-- The compiled `mulK.built` takes the kernel from the table. -/
@[csimp] theorem mulK.Lemmas.built_eq_cached : @mulK.built = @mulK.built.cached := by
  funext r
  unfold mulK.built mulK.built.cached mulK.builtTable mulK
  split
  · simp
  · rfl

end NumLean.KernelLang
