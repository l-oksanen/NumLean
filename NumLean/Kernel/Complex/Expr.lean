/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.IR.Uses
public import NumLean.Kernel.IR.Matrix

/-!
# Complex arithmetic as expressions on `real[2]`

The complex operations of `Complex/Pair.lean` as expressions of the IR over operands of type `real[2]`: Lean
functions on expressions, for the kernels that are built by Lean functions (a kernel over the `r` axes of a
layout, for every `r`). They produce what the kernel notation
`vec(a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])` produces; the kernel functions of `Complex/Fn.lean` are
these expressions on their arguments.

* `Expr.cre a`, `Expr.cim a`, `Expr.cmk e₀ e₁`: the parts of a pair and the pair of two reals;
* `Expr.cadd`, `Expr.csub`, `Expr.cmul`, `Expr.cconj`, `Expr.cscale`, `Expr.cmuladd`, `Expr.cconjIf`: the
  arithmetic; each evaluates to the function of the same name of `Cx`.

An operand occurs several times in the result (four times in a product), so **pass variables, parameters or
loads**, as for the matrix functions of the notation. `Expr.cmuladd acc a b` is written out on the parts (it is
not `cadd acc (cmul a b)`, which would compute the product once per part).

The theorems are in `Complex/ExprLemmas.lean`, in the namespace `Expr.Lemmas` (`eval_cmul`, …). No theorem is kept
here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Expr

variable {S : Sig} {Γ : List Ty}

/-- The real part of a pair: its first component. -/
def cre (a : Expr S Γ (.vec 2)) : Expr S Γ .real := a.comp (.litInt 0)

/-- The imaginary part of a pair: its second component. -/
def cim (a : Expr S Γ (.vec 2)) : Expr S Γ .real := a.comp (.litInt 1)

/-- The pair of two reals. -/
def cmk (e₀ e₁ : Expr S Γ .real) : Expr S Γ (.vec 2) := .vofFn (s := h(2)) ![e₀, e₁]

/-- The complex sum (`Cx.add`). -/
def cadd (a b : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  cmk (.rbin .add (cre a) (cre b)) (.rbin .add (cim a) (cim b))

/-- The complex difference (`Cx.sub`). -/
def csub (a b : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  cmk (.rbin .sub (cre a) (cre b)) (.rbin .sub (cim a) (cim b))

/-- The complex product (`Cx.mul`): `(a₀ b₀ - a₁ b₁, a₀ b₁ + a₁ b₀)`. -/
def cmul (a b : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  cmk (.rbin .sub (.rbin .mul (cre a) (cre b)) (.rbin .mul (cim a) (cim b)))
    (.rbin .add (.rbin .mul (cre a) (cim b)) (.rbin .mul (cim a) (cre b)))

/-- The conjugate (`Cx.conj`). -/
def cconj (a : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) := cmk (cre a) (.runa .neg (cim a))

/-- The product of a real and a pair (`Cx.scale`). -/
def cscale (r : Expr S Γ .real) (a : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  cmk (.rbin .mul r (cre a)) (.rbin .mul r (cim a))

/-- `acc + a * b` (`Cx.muladd`): the complex product, then the sum, written on the parts. -/
def cmuladd (acc a b : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  cmk (.rbin .add (cre acc) (.rbin .sub (.rbin .mul (cre a) (cre b)) (.rbin .mul (cim a) (cim b))))
    (.rbin .add (cim acc) (.rbin .add (.rbin .mul (cre a) (cim b)) (.rbin .mul (cim a) (cre b))))

/-- The conjugate when the flag is set (`Cx.conjIf`): the flag is a Lean boolean, so the kernel that is built
has the conjugation or does not. -/
def cconjIf (c : Bool) (a : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) := if c then cconj a else a

end Expr

end NumLean.KernelLang
