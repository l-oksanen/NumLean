module

public import NumLean.Scalar.RCOps
public import NumLean.Scalar.ROps
public import Mathlib.Data.Fin.VecNotation

/-!
# Complex kernel expressions

`ComplexKernelExpr R K nvar nrparam ncparam` is the complex counterpart of `KernelExpr`
(`Kernel/Expr.lean`): an expression tree over a real scalar type `R` and a complex scalar type `K`
(`[RCOps R K]`) with `nvar` complex input elements, `nrparam` captured real scalars and `ncparam`
captured complex scalars. A complex map like `fun z => RCOps.cabs z` goes from `K` to `R`, which
`KernelExpr` (one type) cannot express, so the tree has two sorts, defined in one `mutual` block:

* `ComplexKernelExpr`, the complex sort: `var`, `param`, `lit`, `add`, `sub`, `mul`, `div`, `neg`,
  `conj`, and the crossing `make` (two real subtrees);
* `RealKernelExpr`, the real sort: `param`, `lit` and the real constructors of `KernelExpr`, and the
  crossings `re`, `im`, `cabs` (one complex subtree each).

There is no real `var`: every input is complex and its real part is `re (var i)`.

`ComplexKernelExpr.eval` and `RealKernelExpr.eval` (a `mutual` pair) give the meaning in terms of
`ROps R` and `RCOps R K`; `IsComplexKernel`, `IsRealKernel` and their unary/binary variants state
that a tree computes a given function. Like `KernelExpr`, the trees are total by construction
(`Fin`-indexed `var` and `param`), only real and complex scalars occur, and there are no element
indices, array reads or `cexp`/`clog`/trigonometry.

`RCOps.cexp` and the other complex elementary functions are not supported, and the projection
`Complex64.re` is not accepted for `RCOps.re`: write `RCOps.re z`. Captured scalars of either sort become
parameters, a real one in `rparams` and a complex one in `cparams`, whatever their values; a closed
compound is one parameter of its own type (`RCOps.cabs c` is one real parameter, and `c` is not
collected; `RCOps.make s t` is one complex parameter). The matching is structural, as for
`KernelExpr`, and kernels compile under `fun c =>` and `do` (see `Kernel/Compile.lean`). The errors are
pinned by `Tests/Kernel/ComplexKernelExpr.lean`.

The equations of the two `eval`s at each constructor and `isComplexKernel₁_iff`,
`isRealKernel₁_iff` are in `Kernel/ComplexExprLemmas.lean`; the tactic `compile_kernel` is in
`Kernel/Compile.lean`.
-/

@[expose] public section

namespace NumLean

mutual

/-- A complex-valued expression over `nvar` complex input elements, `nrparam` real parameters and
`ncparam` complex parameters, with real scalar type `R` and complex scalar type `K`.

No `BEq` or `Hashable` instance is derived on purpose, for the same reason as `KernelExpr`:
`Float` `==` identifies `-0` and `0` and makes NaN unequal to itself, so a cache of compiled kernels
must key on the printed C string, not on the tree. -/
inductive ComplexKernelExpr (R K : Type) (nvar nrparam ncparam : Nat) : Type where
  /-- The `i`-th (complex) input element. -/
  | var (i : Fin nvar) : ComplexKernelExpr R K nvar nrparam ncparam
  /-- The `i`-th captured complex scalar parameter. -/
  | param (i : Fin ncparam) : ComplexKernelExpr R K nvar nrparam ncparam
  /-- A literal complex constant `c`. -/
  | lit (c : K) : ComplexKernelExpr R K nvar nrparam ncparam
  /-- Addition, `+` of `K`. -/
  | add (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  /-- Subtraction, `-` of `K`. -/
  | sub (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  /-- Multiplication, `*` of `K`. -/
  | mul (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  /-- Division, `/` of `K`. -/
  | div (a b : ComplexKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  /-- Negation, unary `-` of `K`. -/
  | neg (a : ComplexKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  /-- Complex conjugation, `star` of `K`. -/
  | conj (a : ComplexKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  /-- The complex number with real part `a` and imaginary part `b`, `RCOps.make`. -/
  | make (a b : RealKernelExpr R K nvar nrparam ncparam) :
      ComplexKernelExpr R K nvar nrparam ncparam
  deriving Repr

/-- The real sort of a complex kernel: a real-valued expression over the same inputs and
parameters as `ComplexKernelExpr R K nvar nrparam ncparam`. It has no `var`: an input element is
complex, and its real part is `re (var i)`. -/
inductive RealKernelExpr (R K : Type) (nvar nrparam ncparam : Nat) : Type where
  /-- The `i`-th captured real scalar parameter. -/
  | param (i : Fin nrparam) : RealKernelExpr R K nvar nrparam ncparam
  /-- A literal real constant `c`. -/
  | lit (c : R) : RealKernelExpr R K nvar nrparam ncparam

  /-- Addition, `+` of `R`. -/
  | add (a b : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Subtraction, `-` of `R`. -/
  | sub (a b : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Multiplication, `*` of `R`. -/
  | mul (a b : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Division, `/` of `R`. -/
  | div (a b : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `-` of `R` (`Neg`). -/
  | neg (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `ROps.abs`. -/
  | abs (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `ROps.sqrt`. -/
  | sqrt (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `ROps.exp`. -/
  | exp (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `ROps.log`. -/
  | log (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `ROps.sin`. -/
  | sin (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- `ROps.cos`. -/
  | cos (a : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Minimum, `ROps.min`. -/
  | min (a b : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Maximum, `ROps.max`. -/
  | max (a b : RealKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Real part, `RCOps.re`. -/
  | re (a : ComplexKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Imaginary part, `RCOps.im`. -/
  | im (a : ComplexKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  /-- Modulus, `RCOps.cabs`. -/
  | cabs (a : ComplexKernelExpr R K nvar nrparam ncparam) :
      RealKernelExpr R K nvar nrparam ncparam
  deriving Repr

end

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}

mutual

/-- The value of the complex tree `k` at the input elements `vars` and the parameters `rparams`
(real) and `cparams` (complex). -/
def ComplexKernelExpr.eval (k : ComplexKernelExpr R K nvar nrparam ncparam)
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) : K :=
  match k with
  | .var i => vars i
  | .param i => cparams i
  | .lit c => c
  | .add a b => a.eval vars rparams cparams + b.eval vars rparams cparams
  | .sub a b => a.eval vars rparams cparams - b.eval vars rparams cparams
  | .mul a b => a.eval vars rparams cparams * b.eval vars rparams cparams
  | .div a b => a.eval vars rparams cparams / b.eval vars rparams cparams
  | .neg a => -a.eval vars rparams cparams
  | .conj a => star (a.eval vars rparams cparams)
  | .make a b => RCOps.make (a.eval vars rparams cparams) (b.eval vars rparams cparams)

/-- The value of the real tree `k` at the input elements `vars` and the parameters `rparams`
(real) and `cparams` (complex). -/
def RealKernelExpr.eval (k : RealKernelExpr R K nvar nrparam ncparam)
    (vars : Fin nvar → K) (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) : R :=
  match k with
  | .param i => rparams i
  | .lit c => c
  | .add a b => a.eval vars rparams cparams + b.eval vars rparams cparams
  | .sub a b => a.eval vars rparams cparams - b.eval vars rparams cparams
  | .mul a b => a.eval vars rparams cparams * b.eval vars rparams cparams
  | .div a b => a.eval vars rparams cparams / b.eval vars rparams cparams
  | .neg a => -a.eval vars rparams cparams
  | .abs a => ROps.abs (a.eval vars rparams cparams)
  | .sqrt a => ROps.sqrt (a.eval vars rparams cparams)
  | .exp a => ROps.exp (a.eval vars rparams cparams)
  | .log a => ROps.log (a.eval vars rparams cparams)
  | .sin a => ROps.sin (a.eval vars rparams cparams)
  | .cos a => ROps.cos (a.eval vars rparams cparams)
  | .min a b => ROps.min (a.eval vars rparams cparams) (b.eval vars rparams cparams)
  | .max a b => ROps.max (a.eval vars rparams cparams) (b.eval vars rparams cparams)
  | .re a => RCOps.re (a.eval vars rparams cparams)
  | .im a => RCOps.im (a.eval vars rparams cparams)
  | .cabs a => RCOps.cabs (a.eval vars rparams cparams)

end

/-- The complex tree `k`, with the parameters `rparams` and `cparams`, computes the function `f` of
the input elements: `k.eval vars rparams cparams = f vars` for every `vars`. Kept a plain `def`
(not an `abbrev`), like `IsKernel`. -/
def IsComplexKernel {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (k : ComplexKernelExpr R K nvar nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (f : (Fin nvar → K) → K) : Prop :=
  ∀ vars, k.eval vars rparams cparams = f vars

/-- `IsComplexKernel` for a unary function `f : K → K` of the single input element. -/
def IsComplexKernel₁ {R K : Type} [ROps R] [RCOps R K] {nrparam ncparam : Nat}
    (k : ComplexKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (f : K → K) : Prop :=
  IsComplexKernel k rparams cparams fun vars => f (vars 0)

/-- `IsComplexKernel` for a binary function `f : K → K → K` of the two input elements. -/
def IsComplexKernel₂ {R K : Type} [ROps R] [RCOps R K] {nrparam ncparam : Nat}
    (k : ComplexKernelExpr R K 2 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (f : K → K → K) : Prop :=
  IsComplexKernel k rparams cparams fun vars => f (vars 0) (vars 1)

/-- The real tree `k`, with the parameters `rparams` and `cparams`, computes the real-valued
function `f` of the (complex) input elements. -/
def IsRealKernel {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}
    (k : RealKernelExpr R K nvar nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (f : (Fin nvar → K) → R) : Prop :=
  ∀ vars, k.eval vars rparams cparams = f vars

/-- `IsRealKernel` for a function `f : K → R` of the single input element. -/
def IsRealKernel₁ {R K : Type} [ROps R] [RCOps R K] {nrparam ncparam : Nat}
    (k : RealKernelExpr R K 1 nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (f : K → R) : Prop :=
  IsRealKernel k rparams cparams fun vars => f (vars 0)

end NumLean
