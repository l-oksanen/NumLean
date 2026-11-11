module

public import NumLean.Interfaces.Algebra.RCLike.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Kernel expressions

`KernelExpr K nvar nparam` is a small expression tree over a real scalar type `K` with `nvar` input
elements and `nparam` captured scalars (parameters). A backend that runs an element-wise map as a
single kernel prints the tree; a host backend ignores it. `KernelExpr.eval` gives its meaning in
terms of `ROps K`, and `IsKernel k params f` states that the tree `k` computes `f`.

Design rules:

* **Only real scalars.** The constructors are the `ROps` operations the kernels need; there are no
  element indices, array reads, casts or complex scalars.
* **Indexed by arity, total.** `var : Fin nvar → _` and `param : Fin nparam → _` make every tree
  well formed by construction, so `eval` is total and there is no `WellFormed` predicate.
-/

@[expose] public section

namespace NumLean

/-- An expression over `nvar` input elements and `nparam` parameters of the real scalar type `K`.

No `BEq` or `Hashable` instance is derived on purpose: `Float` `==` identifies `-0` and `0` and
makes NaN unequal to itself, so a cache of compiled kernels must key on the printed C string, not
on the tree. -/
inductive KernelExpr (K : Type) (nvar nparam : Nat) : Type where
  /-- The `i`-th input element. -/
  | var (i : Fin nvar) : KernelExpr K nvar nparam
  /-- The `i`-th captured scalar parameter. -/
  | param (i : Fin nparam) : KernelExpr K nvar nparam
  /-- A literal constant `c`. -/
  | lit (c : K) : KernelExpr K nvar nparam
  /-- Addition, `+` of `K` (`Add`). -/
  | add (a b : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Subtraction, `-` of `K` (`Sub`). -/
  | sub (a b : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Multiplication, `*` of `K` (`Mul`). -/
  | mul (a b : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Division, `/` of `K` (`Div`). -/
  | div (a b : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Negation, unary `-` of `K` (`Neg`). -/
  | neg (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Absolute value, `ROps.abs`. -/
  | abs (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Square root, `ROps.sqrt`. -/
  | sqrt (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Exponential, `ROps.exp`. -/
  | exp (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Natural logarithm, `ROps.log`. -/
  | log (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Sine, `ROps.sin`. -/
  | sin (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Cosine, `ROps.cos`. -/
  | cos (a : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Minimum, `ROps.min`. -/
  | min (a b : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  /-- Maximum, `ROps.max`. -/
  | max (a b : KernelExpr K nvar nparam) : KernelExpr K nvar nparam
  deriving Repr

namespace KernelExpr

variable {K : Type} [ROps K] {nvar nparam : Nat}

/-- The value of the tree `k` at the input elements `vars` and the parameters `params`. -/
def eval (k : KernelExpr K nvar nparam) (vars : Fin nvar → K) (params : Fin nparam → K) : K :=
  match k with
  | .var i => vars i
  | .param i => params i
  | .lit c => c
  | .add a b => a.eval vars params + b.eval vars params
  | .sub a b => a.eval vars params - b.eval vars params
  | .mul a b => a.eval vars params * b.eval vars params
  | .div a b => a.eval vars params / b.eval vars params
  | .neg a => -a.eval vars params
  | .abs a => ROps.abs (a.eval vars params)
  | .sqrt a => ROps.sqrt (a.eval vars params)
  | .exp a => ROps.exp (a.eval vars params)
  | .log a => ROps.log (a.eval vars params)
  | .sin a => ROps.sin (a.eval vars params)
  | .cos a => ROps.cos (a.eval vars params)
  | .min a b => ROps.min (a.eval vars params) (b.eval vars params)
  | .max a b => ROps.max (a.eval vars params) (b.eval vars params)

variable (vars : Fin nvar → K) (params : Fin nparam → K)

@[simp] theorem eval_var (i : Fin nvar) :
    (var i : KernelExpr K nvar nparam).eval vars params = vars i := rfl

@[simp] theorem eval_param (i : Fin nparam) :
    (param i : KernelExpr K nvar nparam).eval vars params = params i := rfl

@[simp] theorem eval_lit (c : K) :
    (lit c : KernelExpr K nvar nparam).eval vars params = c := rfl

@[simp] theorem eval_add (a b : KernelExpr K nvar nparam) :
    (a.add b).eval vars params = a.eval vars params + b.eval vars params := rfl

@[simp] theorem eval_sub (a b : KernelExpr K nvar nparam) :
    (a.sub b).eval vars params = a.eval vars params - b.eval vars params := rfl

@[simp] theorem eval_mul (a b : KernelExpr K nvar nparam) :
    (a.mul b).eval vars params = a.eval vars params * b.eval vars params := rfl

@[simp] theorem eval_div (a b : KernelExpr K nvar nparam) :
    (a.div b).eval vars params = a.eval vars params / b.eval vars params := rfl

@[simp] theorem eval_neg (a : KernelExpr K nvar nparam) :
    a.neg.eval vars params = -a.eval vars params := rfl

@[simp] theorem eval_abs (a : KernelExpr K nvar nparam) :
    a.abs.eval vars params = ROps.abs (a.eval vars params) := rfl

@[simp] theorem eval_sqrt (a : KernelExpr K nvar nparam) :
    a.sqrt.eval vars params = ROps.sqrt (a.eval vars params) := rfl

@[simp] theorem eval_exp (a : KernelExpr K nvar nparam) :
    a.exp.eval vars params = ROps.exp (a.eval vars params) := rfl

@[simp] theorem eval_log (a : KernelExpr K nvar nparam) :
    a.log.eval vars params = ROps.log (a.eval vars params) := rfl

@[simp] theorem eval_sin (a : KernelExpr K nvar nparam) :
    a.sin.eval vars params = ROps.sin (a.eval vars params) := rfl

@[simp] theorem eval_cos (a : KernelExpr K nvar nparam) :
    a.cos.eval vars params = ROps.cos (a.eval vars params) := rfl

@[simp] theorem eval_min (a b : KernelExpr K nvar nparam) :
    (a.min b).eval vars params = ROps.min (a.eval vars params) (b.eval vars params) := rfl

@[simp] theorem eval_max (a b : KernelExpr K nvar nparam) :
    (a.max b).eval vars params = ROps.max (a.eval vars params) (b.eval vars params) := rfl

end KernelExpr

/-- The tree `k`, with the parameters `params`, computes the function `f` of the input elements:
`k.eval vars params = f vars` for every `vars`. Kept a plain `def` (not an `abbrev`): the
`compile_kernel` tactic unfolds it with `forallTelescopeReducing`. -/
def IsKernel {K : Type} [ROps K] {nvar nparam : Nat} (k : KernelExpr K nvar nparam)
    (params : Fin nparam → K) (f : (Fin nvar → K) → K) : Prop :=
  ∀ vars, k.eval vars params = f vars

/-- `IsKernel` for a unary function `f : K → K` of the single input element. -/
def IsKernel₁ {K : Type} [ROps K] {nparam : Nat} (k : KernelExpr K 1 nparam)
    (params : Fin nparam → K) (f : K → K) : Prop :=
  IsKernel k params fun vars => f (vars 0)

/-- `IsKernel` for a binary function `f : K → K → K` of the two input elements. -/
def IsKernel₂ {K : Type} [ROps K] {nparam : Nat} (k : KernelExpr K 2 nparam)
    (params : Fin nparam → K) (f : K → K → K) : Prop :=
  IsKernel k params fun vars => f (vars 0) (vars 1)

variable {K : Type} [ROps K] {nvar nparam : Nat} {k : KernelExpr K nvar nparam}
  {params : Fin nparam → K}

theorem IsKernel.eval_eq {f : (Fin nvar → K) → K} (h : IsKernel k params f)
    (vars : Fin nvar → K) : k.eval vars params = f vars := h vars

theorem isKernel₁_iff {k : KernelExpr K 1 nparam} {f : K → K} :
    IsKernel₁ k params f ↔ ∀ v, k.eval ![v] params = f v := by
  constructor
  · intro h v
    exact h ![v]
  · intro h vars
    have : vars = ![vars 0] := by ext i; fin_cases i; rfl
    rw [this]
    exact h _

theorem isKernel₂_iff {k : KernelExpr K 2 nparam} {f : K → K → K} :
    IsKernel₂ k params f ↔ ∀ a b, k.eval ![a, b] params = f a b := by
  constructor
  · intro h a b
    exact h ![a, b]
  · intro h vars
    have : vars = ![vars 0, vars 1] := by ext i; fin_cases i <;> rfl
    rw [this]
    exact h _ _

end NumLean
