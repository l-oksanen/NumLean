/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Int

/-!
# A small C tree

The target of the code generator (`Codegen/Lower.lean`) and the source of the printers (`Codegen/Print.lean`): a
tree of C types, expressions and statements that is **pure data**. It has no semantics of its own; what a tree
means is what its text means in the dialect it is printed for (`Codegen/Dialect.lean`).

* `Prec` (`f32`, `f64`): the precision a kernel is printed for;
* `C.Ty`: the real scalar (a symbol: `float` or `double` by the precision), the integer of the launch and its
  unsigned type (symbols: 32 or 64 bits by the width `IntW`), the integer of the index arithmetic of the code
  without bounds tests (`P`), signed and unsigned machine integers of a fixed width, `bool`, the C `int`, a device vector of reals, and a pointer to a buffer;
* `C.Atom`: variables and literals. A real literal is kept as the kernel wrote it (a natural number or a decimal)
  and printed as the exact hexadecimal constant of its value at the precision;
* `C.Expr`: unary and binary operators, calls of helpers (`C.Helper`: the dialect spells them), the conditional,
  indexing, casts, and `tmpl`: **a verbatim text with arguments**, which is how a primitive of the kernel
  language is printed (`Prim.tag`);
* `C.Stmt`: declaration, assignment, store, `if`, `for`, block, barrier, `return`;
* `C.Fn`: a name, parameters and a body.

Two kinds of memory access are kept apart, because sharing of subexpressions needs to know which expressions may
be evaluated ahead of their use: `Expr.index` reads a local array at an index that is inside it by construction,
and `Expr.load` reads a buffer **without a bounds test** (`Expr.vload`: `n` scalars with one load). A tested load
is a call of the helper `Helper.load`.

`Expr.ty` is the C type of an expression, `Expr.partial` says whether evaluating it may read a buffer without a
test. There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- The precision a kernel is printed for. -/
inductive Prec where
  | f32
  | f64
  deriving DecidableEq, Repr, Hashable

namespace C

/-- Where an array or the target of a pointer lives. A dialect without address spaces prints nothing for it. -/
inductive Space where
  /-- A buffer of the launch (OpenCL: `__global`). -/
  | global
  /-- Memory of the work-group (OpenCL: `__local`). -/
  | wgroup
  /-- Memory of the work item: an ordinary local. -/
  | priv
  deriving DecidableEq, Repr, Hashable

/-- The C types of the tree. `real`, `int` and `uns` are symbols that the printer resolves by the precision and
the integer width. -/
inductive Ty where
  /-- The real scalar: `float` or `double`. -/
  | real
  /-- The integer of the launch (`I`): signed, 32 or 64 bits. -/
  | int
  /-- The unsigned integer of the width of `int` (`U`): integer arithmetic goes through it, so that it wraps. -/
  | uns
  /-- The signed integer of the index arithmetic of the host's code without bounds tests (`P`): `ptrdiff_t`.
  There every integer of the semantics fits the width of the launch, so its arithmetic is plain
  signed arithmetic, which a C compiler may vectorise. -/
  | pdiff
  /-- A signed machine integer of 32 or 64 bits: the storage of a buffer of integers. -/
  | sint (bits64 : Bool)
  /-- An unsigned machine integer of 32 or 64 bits: the type `uint` of the kernel language, and storage. -/
  | uint (bits64 : Bool)
  | bool
  /-- C's `int`: how a `bool` parameter and the flag of a launch are passed. -/
  | cint
  /-- A device vector of `n` reals (OpenCL `float4`): the value of one vector load. -/
  | rvec (n : Nat)
  /-- A pointer into a buffer. -/
  | ptr (space : Space) (const : Bool) (elem : Ty)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Unary operators: arithmetic negation and logical negation. -/
inductive UnOp where
  | neg | not
  deriving DecidableEq, Repr, Hashable

/-- Binary operators, with their C meaning on the type of the operands. -/
inductive BinOp where
  | add | sub | mul | div | mod | lt | le | eq | ne | and | or
  deriving DecidableEq, Repr, Hashable

/-- The C spelling of a binary operator. -/
def BinOp.sym : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .lt => "<" | .le => "<=" | .eq => "==" | .ne => "!=" | .and => "&&" | .or => "||"

/-- The result of the operator is a `bool`. -/
def BinOp.isBool : BinOp → Bool
  | .lt | .le | .eq | .ne | .and | .or => true
  | _ => false

/-- **The helpers**: what is not an operator of C. A dialect spells each one (`Dialect.helper`): as a function of
its prelude, as a built-in of the compiler, or as an expression in place. -/
inductive Helper where
  /-- `ROps.min` and `ROps.max` on reals: NaN-propagating in the second operand first, not C's `fmin`/`fmax`. -/
  | rmin | rmax
  /-- `min` and `max` on the integers of the launch. -/
  | imin | imax
  /-- The quotient and the remainder of the kernel language: toward zero, `a / 0 = 0`, `a % 0 = a`, and no
  trap for the divisor `-1`. -/
  | idiv | imod
  /-- **A tested load**, `load(b, n, i)`: the element `i` of the buffer `b` of `n` elements with scalars of the
  type `elem` in the address space `space`, zero when `i` is outside. -/
  | load (space : Space) (elem : Ty)
  /-- A tested load of one component, `loadv(b, n, i, dim, c)`: the scalar `i * dim + c` of the buffer `b` of `n`
  elements of `dim` scalars, zero when `i` is outside. -/
  | loadv (space : Space) (elem : Ty)
  /-- A function of the C library on reals by its C name for `double` (`fabs`, `sqrt`, `exp`, `log`, `sin`,
  `cos`, `fma`), or any other function by its name: the tag of a primitive that is a function name. -/
  | lib (name : String)
  /-- The position of the work item along a device dimension: `globalId(d)`. -/
  | globalId
  /-- The position of the work item in its group along a device dimension, clamped to the extent of the group:
  `localId(d, extent - 1)`. -/
  | localId
  /-- The position of the group along a device dimension: `groupId(d)`. -/
  | groupId
  /-- The number of groups along a device dimension: `numGroups(d)`. -/
  | numGroups
  /-- **A real that the compiler cannot fold**, `opaque(x) = x`: the argument of an elementary function that does
  not read memory. A device compiler that folds such a call at build time may compute it with other bits than
  the device does at run time; the host prints `(x)`. -/
  | opaque
  deriving DecidableEq, Repr, Hashable

/-- Variables and literals. -/
inductive Atom where
  /-- A variable with its type (for an array or a pointer: the type of its scalars). -/
  | var (name : String) (ty : Ty)
  /-- The natural literal `n` as a real: the model's `litNatVal n`. -/
  | litNat (n : Nat)
  /-- The decimal literal as a real: the model's `litSciVal m s e`. -/
  | litSci (m : Nat) (s : Bool) (e : Nat)
  /-- The integer `n` at the type `ty`: `(ty)n`. -/
  | litInt (n : Int) (ty : Ty)
  | litBool (b : Bool)
  deriving DecidableEq, Repr, Hashable

/-- C expressions. Every expression has a type (`Expr.ty`) and no effect. -/
inductive Expr where
  | atom (a : Atom)
  | un (op : UnOp) (a : Expr)
  | bin (op : BinOp) (a b : Expr)
  /-- A call of a helper, with the type of its value. -/
  | call (f : Helper) (ty : Ty) (args : List Expr)
  /-- `c ? a : b`: only the selected side is evaluated. -/
  | cond (c a b : Expr)
  /-- `a[i]` for a local array `a`, at an index inside it; `ty` is the type of the element. -/
  | index (a i : Expr) (ty : Ty)
  /-- `a[i]` for a buffer `a`, **without a bounds test**; `ty` is the type of the scalar. -/
  | load (a i : Expr) (ty : Ty)
  /-- `(ty)a`. -/
  | cast (ty : Ty) (a : Expr)
  /-- **A verbatim text with arguments**, of the type `ty`: the texts `texts[0], texts[1], …` with the argument
  `args[i]` printed between `texts[i]` and `texts[i + 1]`. An argument that the text uses twice is twice in
  `args`. All arguments are evaluated when the text is. -/
  | tmpl (ty : Ty) (texts : List String) (args : List Expr)
  /-- The `n` scalars from the position `pos` of the buffer `buf` (in the address space `space`), read with one
  load of a device vector, without a bounds test. -/
  | vload (space : Space) (buf : Expr) (n : Nat) (pos : Expr)
  /-- Component `j` of a device vector. -/
  | comp (a : Expr) (j : Nat)
  deriving Inhabited

namespace Expr

/-- A variable. -/
def var (name : String) (ty : Ty) : Expr := .atom (.var name ty)

/-- The integer `n` of the launch, `(I)n`. -/
def int (n : Int) : Expr := .atom (.litInt n .int)

/-- The zero of the reals, `(T)0`. -/
def rzero : Expr := .atom (.litInt 0 .real)

/-- The C type of an expression. -/
def ty : Expr → Ty
  | .atom (.var _ t) => t
  | .atom (.litNat _) | .atom (.litSci _ _ _) => .real
  | .atom (.litInt _ t) => t
  | .atom (.litBool _) => .bool
  | .un .neg a => a.ty
  | .un .not _ => .bool
  | .bin op a _ => if op.isBool then .bool else a.ty
  | .call _ t _ => t
  | .cond _ a _ => a.ty
  | .index _ _ t => t
  | .load _ _ t => t
  | .cast t _ => t
  | .tmpl t _ _ => t
  | .vload _ _ n _ => .rvec n
  | .comp _ _ => .real

mutual

/-- Evaluating the expression may read a buffer without a bounds test (`load`, `vload`). Such an expression is
evaluated only where the kernel evaluates it; any other expression may be evaluated at any time. -/
def «partial» : Expr → Bool
  | .atom _ => false
  | .un _ a => a.partial
  | .bin _ a b => a.partial || b.partial
  | .call _ _ args => partialList args
  | .cond c a b => c.partial || a.partial || b.partial
  | .index a i _ => a.partial || i.partial
  | .load _ _ _ => true
  | .cast _ a => a.partial
  | .tmpl _ _ args => partialList args
  | .vload _ _ _ _ => true
  | .comp a _ => a.partial

/-- Some expression of the list is `partial`. -/
def partialList : List Expr → Bool
  | [] => false
  | e :: es => e.partial || partialList es

end

mutual

/-- Evaluating the expression reads memory: a load of a buffer (tested or not) or of a device vector. An
expression that does not may be a constant for the compiler. -/
def reads : Expr → Bool
  | .atom _ => false
  | .un _ a => a.reads
  | .bin _ a b => a.reads || b.reads
  | .call (.load _ _) _ _ | .call (.loadv _ _) _ _ => true
  | .call _ _ args => readsList args
  | .cond c a b => c.reads || a.reads || b.reads
  | .index a i _ => a.reads || i.reads
  | .load _ _ _ => true
  | .cast _ a => a.reads
  | .tmpl _ _ args => readsList args
  | .vload _ _ _ _ => true
  | .comp a _ => a.reads

/-- Some expression of the list `reads`. -/
def readsList : List Expr → Bool
  | [] => false
  | e :: es => e.reads || readsList es

end

end Expr

/-- The initial value of a declaration. -/
inductive Init where
  | none
  | expr (e : Expr)
  /-- The elements of an array, in order: `{ e₀, e₁, … }`. -/
  | list (es : List Expr)
  /-- Every scalar zero: `{ 0 }`. -/
  | zero

/-- C statements. -/
inductive Stmt where
  | skip
  | seq (a b : Stmt)
  /-- `[const] ty name[dims…] [= init];` in the address space `space`. `aligned`: the array is aligned for the
  widest device vector. -/
  | decl (const : Bool) (space : Space) (ty : Ty) (name : String) (dims : List Nat) (init : Init)
    (aligned : Bool := false)
  /-- `lhs = rhs;` for a local. -/
  | assign (lhs rhs : Expr)
  /-- `buf[i] = v;` for a buffer or a shared array. -/
  | store (buf i v : Expr)
  /-- `if (c) { t } else { e }`. -/
  | ite (c : Expr) (t e : Stmt)
  /-- `for (ty v = lo; v < hi; v += step) { body }`. -/
  | loop (ty : Ty) (v : String) (lo hi : Expr) (step : Nat) (body : Stmt)
  /-- `{ body }`. -/
  | block (body : Stmt)
  /-- All work items of the group arrive here before any goes on (nothing in a sequential dialect). -/
  | barrier
  /-- `return;`: the work item does nothing more. -/
  | ret
  deriving Inhabited

/-- The statements of a list in order. -/
def Stmt.seqOf : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Stmt.seqOf ss)

/-- A parameter of a function. `restrict`: nothing else points into the buffer. -/
structure Param where
  ty : Ty
  name : String
  restrict : Bool := false
  deriving Repr, Inhabited

/-- A function without a result. `wgSize`: for a kernel of a device, the extents of the work-group it must be
launched with, by device dimension. -/
structure Fn where
  name : String
  params : List Param
  body : Stmt
  wgSize : Option (List Nat) := none

end C

end NumLean.KernelLang
