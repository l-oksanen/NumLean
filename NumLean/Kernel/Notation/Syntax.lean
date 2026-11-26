module

public import Lean
public import NumLean.Kernel.IR.Basic
public import NumLean.Kernel.IR.Matrix
public import NumLean.Kernel.IR.Index
public import NumLean.Kernel.IR.Builtin
public import NumLean.Kernel.IR.KFun
public import NumLean.Kernel.Lib.UInt
public import NumLean.Kernel.Lib.IVec

/-!
# The `kernel%` syntax

```lean
def horner : ElemKernel := kernel% (a : real) (m : int) [x, y] =>
  let mut acc := 0.0
  for k in [0:m] do
    acc := acc * a + x[gid + k]
  if acc < 0.0 then
    acc := -acc
  return acc + y[gid]
```

* `(a : real) (m : int)` are the parameters (types `real`, `int`, `bool`, `real[n]`), `[x, y]` the input buffers
  (elements `real`, or `[p : real[3], q]` for a buffer of vectors), and `: real[n]` before `=>` the element type
  of the output (`real` when omitted).
* Statements: `let x := e`, `let mut x := e` (optionally with a type, `let mut x : ty := e`), `x := e`,
  `v[k] := e` for a component of a vector, `for i in [lo:hi] do …`, `if c then … else …`, and a final `return e`:
  the output element of the work item.
* Expressions: variables, `gid`, `len(x)`, `x[i]`, literals, `+ - * /`, `%` on ints, unary `-`, comparisons,
  `&& || !`, `sqrt exp log sin cos abs`, `min max`, `real(i)` (an integer as a real), `select(c, a, b)`, and
  `↑(t)` for a Lean term `t : Int` computed when the kernel is built (a staging constant), and
  `floorIn[lo, hi](x)`: the floor `⌊x⌋` of a real whose floor is in `[lo, hi)` (Lean terms `lo hi : Int`; the
  primitive `Lib.floorIn lo hi`, one conversion in the compiled code, its range `[lo, hi - 1]` for the bound
  analyses; a launch needs a proof that every call satisfies the precondition, `Kernel.CallsPre`).
* Vectors: `vec(a, b, c)`, `v[k]`, `dot(u, v)`; arithmetic and the real functions act on every component, and a
  real next to a vector is broadcast (`2.0 * v`, `let mut s : real[d] := 0`). The dimension in `real[d]` is any
  Lean term of type `Nat`, also a variable of the definition around the kernel: `def k (d : Nat) := kernel% …`.
* Staged loops: `for% a in [0:d] do …` is unrolled when the kernel is built: `d` is any Lean term of type `Nat`
  (also a variable of the definition around the kernel), and `a` is an integer known at build time in the body.
  The body is repeated `d` times, so a variable updated in it (`stride := stride * w`) is a sequence of
  assignments, not a loop, for the range analysis.
* Matrices: the type `real[m, n]` (stored row-major as `m * n` reals), `[[a, b], [c, d]]`, `A[i, j]`, a row `A[i]`,
  `A[i, j] := e`, `matmul(A, B)`, `matvec(A, v)`, `transpose(A)`, `outer(u, v)`, `eye()`, and `det(A)`, `inv(A)` for
  `real[2, 2]` and `real[3, 3]`. Arithmetic on matrices is componentwise. Pass variables to the matrix functions:
  an operand is repeated once per use of an entry.
* A numeral is an `int`, or a `real` where a real is expected (`acc + 1`, `let mut s : real := 0`).

The front end resolves names and checks types itself, and produces a term of the typed IR (`ElemKernel out`); a type
error is reported at the offending subterm. The dimensions of vectors are checked by Lean (they are Lean terms).

**In the editor** (the Lean language server): a kernel variable shows its kernel type on hover (`a : real`,
`v : vec 3`, `x : buffer real`), go-to-definition jumps to its `let`, loop or parameter, find references and
rename work, and a built-in name (`sqrt`, `dot`, `gid`, …) shows its documentation.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

open Lean

declare_syntax_cat kexpr
declare_syntax_cat kstmt
declare_syntax_cat kty

syntax ident : kty
syntax ident noWs "[" term "]" : kty
syntax ident noWs "[" term ", " term "]" : kty

syntax:max ident : kexpr
syntax:max num : kexpr
syntax:max scientific : kexpr
syntax:max "(" kexpr ")" : kexpr
syntax:max ident noWs "(" kexpr,* ")" : kexpr
syntax:max kexpr:max noWs "[" kexpr,+ "]" : kexpr
syntax krow := "[" kexpr,* "]"
syntax:max "[" krow,* "]" : kexpr
syntax:max "↑" "(" term ")" : kexpr
/-- A call of a primitive with two Lean arguments known when the kernel is built: `floorIn[lo, hi](x)`, the floor
of the real `x`, whose floor the caller proves to be in `[lo, hi)` (`Lib.floorIn lo hi`; `lo`, `hi` Lean terms of
type `Int`). `floorIn` is the only such name. -/
syntax:max (name := kexprFloorIn) atomic(ident noWs "[" term ", " term "]" noWs "(") kexpr ")" : kexpr
syntax:max "sum% " ident " in " "[" num ":" term "]" ", " kexpr:66 : kexpr
syntax:max "vec% " ident " in " "[" num ":" term "]" " => " kexpr : kexpr
syntax:max "mat% " ident " in " "[" num ":" term "]" ", " ident " in " "[" num ":" term "]" " => " kexpr : kexpr
syntax:max "!" kexpr:max : kexpr
syntax:75 "-" kexpr:75 : kexpr
syntax:70 kexpr:70 " * " kexpr:71 : kexpr
syntax:70 kexpr:70 " / " kexpr:71 : kexpr
syntax:70 kexpr:70 " % " kexpr:71 : kexpr
syntax:65 kexpr:65 " + " kexpr:66 : kexpr
syntax:65 kexpr:65 " - " kexpr:66 : kexpr
syntax:50 kexpr:51 " < " kexpr:51 : kexpr
syntax:50 kexpr:51 " <= " kexpr:51 : kexpr
syntax:50 kexpr:51 " ≤ " kexpr:51 : kexpr
syntax:50 kexpr:51 " > " kexpr:51 : kexpr
syntax:50 kexpr:51 " >= " kexpr:51 : kexpr
syntax:50 kexpr:51 " ≥ " kexpr:51 : kexpr
syntax:50 kexpr:51 " == " kexpr:51 : kexpr
syntax:50 kexpr:51 " != " kexpr:51 : kexpr
syntax:50 kexpr:51 " ≠ " kexpr:51 : kexpr
syntax:75 kexpr:75 " <<< " kexpr:76 : kexpr
syntax:75 kexpr:75 " >>> " kexpr:76 : kexpr
syntax:60 kexpr:60 " &&& " kexpr:61 : kexpr
syntax:58 kexpr:58 " ^^^ " kexpr:59 : kexpr
syntax:56 kexpr:56 " ||| " kexpr:57 : kexpr
syntax:35 kexpr:36 " && " kexpr:35 : kexpr
syntax:30 kexpr:31 " || " kexpr:30 : kexpr

syntax kseq := sepByIndentSemicolon(kstmt)

syntax "let " "mut " ident (" : " kty)? " := " kexpr : kstmt
syntax "let " ident (" : " kty)? " := " kexpr : kstmt
syntax ident " := " kexpr : kstmt
syntax ident noWs "[" kexpr "]" " := " kexpr : kstmt
syntax ident noWs "[" kexpr ", " kexpr "]" " := " kexpr : kstmt
syntax "for " ident " in " "[" kexpr ":" kexpr "]" " do " kseq : kstmt
syntax "for% " ident " in " "[" num ":" term "]" " do " kseq : kstmt
/-- `for% p in group [0:n] do …` (in `kernel%`): the iterations `p < n` shared by the work items of the group;
each is run by exactly one work item (`Stmt.groupFor`). `n` is a Lean number. -/
syntax "for% " ident " in " &"group" "[" num ":" term "]" " do " kseq : kstmt
/-- A loop over the slots of the row `i` of a relation `r` that is an input of the kernel (`r : rel[s]`): for
every pair `(e, a)` of that row, in the order of the table. -/
syntax "for " "(" ident ", " ident ")" " in " ident noWs "[" kexpr "]" " do " kseq : kstmt
/-- The same loop with a name for the item itself: `for p@(e, a) in r[i] do body` also binds `p = e * s + a`, the
position of the pair in a table with rows of `s` slots (so `t[p]` is the entry of slot `a` of the row `e`). -/
syntax "for " ident noWs "@" noWs "(" ident ", " ident ")" " in " ident noWs "[" kexpr "]" " do " kseq : kstmt
/-- A loop over a point of a grid, if it exists: `for (jy, jx) in grid[my, mx](ey, ex) do body` runs `body` once with
`(jy, jx) = (ey, ex)` when `0 ≤ ey < my` and `0 ≤ ex < mx`, and not at all otherwise. Any number of axes. -/
syntax "for " "(" ident,+ ")" " in " &"grid" noWs "[" kexpr,+ "]" noWs "(" kexpr,+ ")" " do " kseq : kstmt
syntax "if " kexpr " then " kseq (" else " kseq)? : kstmt
syntax "return " kexpr : kstmt
/-- The end of a step of a work-group program (`kernel%`): the stores to shared arrays issued since the last
`syncgroup` take effect, for all work items together. -/
syntax (name := ksync) "syncgroup" : kstmt
/-- Internal: the call of a kernel function with locals as arguments, declaring the local that gets the result.
The front end rewrites every call of a kernel function into this form. -/
syntax "kcall% " ident " := " ident "(" ident,* ")" : kstmt

syntax kparam := "(" ident+ " : " kty ")"
syntax kbuf := ident (noWs "[" ident,+ "]")? (" : " kty)?
syntax kaxis := ident " < " ident

/-- A per-element kernel; see the module documentation of `NumLean.Kernel.Notation.Syntax`. -/
syntax (name := kernelTerm) "kernel% " kparam* ("[" kbuf,* "]")? (" : " kty)? (" @[" kaxis,+ "]")? " => " kseq : term

syntax kshared := ident noWs "[" term "]" (" : " kty)?

/-- An axis of a work-group: the name of the local index along it and its extent (a Lean number). -/
syntax kwaxis := ident " < " term:51

/-- A work-group program; see "Work-group programs" in the module documentation of
`NumLean.Kernel.Notation.Syntax`. -/
syntax (name := workgroupTerm) "kernel% " kparam* "[" kbuf,* "]" " -> " "[" ident,* "]"
  (&" shared " "[" kshared,* "]")? &" items " (("[" kwaxis,+ "]") <|> term:max) (&" groups " "[" ident,+ "]")?
  " => " kseq : term

/-! ### What the editor shows

The types below are only for display: a kernel variable is shown on hover with one of them (`a : real`,
`v : vec 3`, `x : buffer real`). A core name is shown with its definition: NumLean's where it is an operation of
NumLean (`sqrt` is `ROps.sqrt`, `dot` is `SmallTensor.dot`), else the one in `NumLean.KernelLang.Builtin`. A function of
the library or of the user is shown with its `kernel_fn` declaration. -/

namespace Hover

/-- The model's scalar. -/
def real : Type := Unit
/-- An integer without a bound (the backend picks a machine width per launch). -/
def int : Type := Unit
/-- A boolean. -/
def bool : Type := Unit
/-- An unsigned 32-bit integer; its arithmetic is modulo `2^32`. -/
def u32 : Type := Unit
/-- An unsigned 64-bit integer; its arithmetic is modulo `2^64`. -/
def u64 : Type := Unit
/-- A small vector of `n` integers. -/
def ivec (_n : Nat) : Type := Unit
/-- A small vector of `n` reals. -/
def vec (_n : Nat) : Type := Unit
/-- A small matrix of `m x n` reals, stored row-major. -/
def mat (_m _n : Nat) : Type := Unit
/-- A read-only input buffer with elements of the given type. -/
def buffer (_elem : Type) : Type := Unit

end Hover

/-! ### Kernel functions

```lean
kernel_fn rayleigh {n : Nat} (A : real[n, n]) (v : real[n]) : real where
  spec := SmallTensor.dot v (SmallTensor.matVecMul A v) / SmallTensor.dot v v
  impl :=
    let w := matvec(A, v)
    return dot(v, w) / dot(v, v)
  correct := by …
```

declares `rayleigh : KFun [.mat n n, .vec n] .real`: the binders in braces or square brackets are static
parameters (Lean values and instances), the others are the arguments. `spec` is a Lean term in which the arguments
are the values of the model (`A : SmallTensor R h(n, n)`). `impl` is written in the kernel notation, with
everything a kernel body may have (`let`, `let mut`, loops, branches, calls of other functions) and a final
`return`. `correct` proves, for the statement `impl xs d` that the notation produces,
`∀ c ρ xs d, (impl xs d).eval c ρ = ρ.set d (spec (xs.vals ρ))`. -/

syntax kfnField := ident " := "
syntax kfnStatic := ("{" ident+ " : " term "}") <|> ("[" term "]")
/-- A kernel function: its specification, its implementation in the kernel notation, and the proof that they
agree. -/
syntax (name := kernelFn) (docComment)? "kernel_fn " ident kfnStatic* kparam* " : " kty " where"
  ppLine withPosition(kfnField term) ppLine withPosition(kfnField kseq) ppLine withPosition(kfnField term) : command

/-! ### Relations as inputs

An input `r : rel[s]` is a relation in CSR form between the rows of the launch and pairs `(e, a)` with `a < s`:
two buffers of integers, the pointer `r.ptr` (the items of the row `i` are at `r.ptr[i] ≤ q < r.ptr[i + 1]`) and
the items `r.items` (an item `p = e * s + a`). It takes two places in the tuple of inputs, the pointer first.
Both forms of `kernel%` take it (the per-element form and the program form with `-> [outputs]`).

    for (e, a) in r[i] do body

runs `body` for every pair of the row `i`, in the order of the table. It is notation for the loop over the items
with `e = r.items[q] / s` and `a = r.items[q] % s`: the kernel is an ordinary kernel.

    for p@(e, a) in r[i] do body

also names the item, `p = r.items[q]`. A table with rows of `s` slots, flat, has the entry of the pair at `p`:
write `t[p]`, not `t[e * s + a]`.

**The grid shift** is a relation without data: slot `k` of the node `i` reads the node `i + off k` of another
grid, when that node exists, and the transpose reads `j - off k`. Its loop has zero or one iteration:

    for (jy, jx) in grid[my, mx](iy + dy, ix + dx) do body

runs `body` with the point `(jy, jx) = (iy + dy, ix + dx)` when it is a point of the grid `my x mx`, and not at
all otherwise (`Rel.shift2`, and `Rel.shiftAxes` for any number of axes). The adjoint of a kernel that gathers
through it is the same loop with the offsets negated and the two grids exchanged (`Rel.Lemmas.shift2_transposed`).
It is notation for `let`s and one `if` on the bounds. `Scatter/Relation.lean` has the
specification side (`Rel.table`), the check that a table is the transpose of a connectivity (`Table.check`) and
the law that makes a gather over the rows the adjoint of a gather over the connectivity. -/

/-! ### Work-group programs

```lean
def tiledSum (ts : Nat) : Kernel := kernel% (n : int) [x] -> [y] shared [s[ts]] items ts =>
  let mut acc : real := 0
  for t in [0 : n] do
    s[lid] := x[gid * ↑ts + lid] * real(t)
    syncgroup
    acc := acc + s[(lid + 1) % ↑ts]
  y[gid * ↑ts + lid] := acc
```

The same keyword with `-> [outputs]` is a program with stores, the general form (the form above, with a body
that ends in `return`, is an `ElemKernel`, and `ElemKernel.toKernel` is its kernel).
`kernel% (params) [inputs] -> [outputs] shared [arrays] items l => body` is a `Kernel`
(`IR/Prog.lean`): the program of one work item of a group of `l` (a Lean number). The shared arrays have
their sizes in brackets (Lean numbers) and elements of type `real` unless a type is given.

* `lid` is the local index of the work item. **The position in the launch is the position of the group**: `gid`
  (also written `group`) is the row-major position of the group in the grid of groups, as `gid` is the position
  of the work item in a per-element kernel; the position of a work item among all is `gid * l + lid`.
* **Axes.** `items [ty < wy, tx < wx]` is a work-group of `wy x wx` work items (one to three axes) with the local
  indices `ty` and `tx`, and `groups [gy, gx]` names the indices of the group along the axes of the grid of groups
  (`Expr.gaxis`, the indices `@[iy < ny, ix < nx]` names in a per-element kernel). `lid` and `gid` are the
  row-major positions (the last axis runs fastest). On a device these are its own indices: nothing is divided.
* `b[i] := e` with `b` a shared array or an output is a **store**. A store to a shared array takes effect at the
  next `syncgroup`, for all work items together; until then every work item reads the array as it was.
* `syncgroup` ends a step. The printer decides whether a barrier is needed there; the author never writes one.
* A `let` or `let mut` at the level of the steps is a **private variable** of the work item: it lives until the end
  of the block it is declared in, across `syncgroup`s.
* A `for` loop with a `syncgroup` inside is run by the whole group together: its bounds may only mention `group`, the
  counters of the enclosing loops of this kind, the parameters and the inputs. Its counter cannot be assigned. The
  end of its body ends a step.
* **A loop shared by the group.** `for% p in group [0:n] do …` runs its body for every `p < n`, each `p` by exactly
  one work item (the one with `lid = p mod l`), whatever `n` and the size of the group are: the way to fill a
  shared array of `n` slots. `n` is a Lean number; the loop is unrolled (`⌈n / l⌉` guarded iterations per item).
* **Vector loads.** `vload(b, n, i)` is the vector `real[n]` of the `n` elements `b[n i], …, b[n i + n - 1]` of a
  buffer or shared array of reals (`n` a numeral or a Lean number `↑(n)`); an element outside the buffer is zero.
  The index counts vectors, so the vector is aligned. For `n` 2, 4, 8 or 16, in a launch where the range analysis
  shows the vector inside the buffer, the device reads it with one vector load. It is also available in
  `kernel%`.
* **The inputs** are declared as in the per-element form: `x` (reals), `x : ty` (`int`, `u32`, `u64`,
  `real[n]`, `real[m, n]`), `x[my, mx]` (an input with axes: `x[i, j]` is a load at two indices, and `my`, `mx`
  name its extents, `Expr.dim`, also in the bounds of a loop of the group; a name that starts with `_` only
  counts the axis), and `r : rel[s]` (a relation: the two buffers of integers `r.ptr` and `r.items`, in this
  order, see "Relations as inputs").
* **Loops over a relation and over a point of a grid** (`for (e, a) in r[i] do …`, `for p@(e, a) in r[i] do …`,
  `for (jy, jx) in grid[my, mx](ey, ex) do …`) are available inside a step: they are notation for an ordinary
  loop and an ordinary `if`, so they cannot contain a `syncgroup`.
* **Calls of kernel functions** (`kernel_fn`, the library, primitives) are available in the statements of a
  step, as in the per-element form: in the value of a declaration, of an assignment and of a store, in a
  condition, in the bounds and the body of a loop of a step. The arguments and the result of a call are locals of
  a block inside the step, which ends with the statement the call occurs in: they are no private variables. The
  bounds of a loop of the whole group (a `for` with a `syncgroup` inside) are expressions without calls of
  kernel functions.
* Everything else (expressions, `if`, loops without `syncgroup`, staged loops) is as in `kernel%`. -/

end NumLean.KernelLang
