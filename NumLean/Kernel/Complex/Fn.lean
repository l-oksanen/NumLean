/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.Notation.Kernel

/-!
# Complex arithmetic as kernel functions on `real[2]`

The complex operations of `Complex/Pair.lean` declared with `kernel_fn`, for the kernels that are written in the
notation `kernel%`: the specification is the function of `Cx`, the implementation is kernel notation on the two
components, and `correct` proves that they agree in every model. A kernel calls them by name:
`acc := cmuladd(acc, A[i * K + k], x[k])`.

* `cadd(a, b)`, `csub(a, b)`: the sum and the difference, part by part;
* `cmul(a, b)`: the product `(a₀ b₀ - a₁ b₁, a₀ b₁ + a₁ b₀)`;
* `cconj(a)`: the conjugate `(a₀, -a₁)`;
* `cscale(r, a)`: a real times a complex, `(r a₀, r a₁)`;
* `cmuladd(acc, a, b)`: the accumulation `acc + a * b`.

Nothing is fused (`Complex/Pair.lean`), so a kernel written with these returns the bits of the operations of
`Complex64` (and of `Complex32`). Through the correspondence `Cx.toPair`, `Cx.ofPair` they are the operations of
every complex scalar that computes on pairs (`ComplexPairArith`): `Cx.Lemmas.toPair_mul`, `ofPair_mul`, … in
`Complex/PairLemmas.lean`.

The expressions of the same operations, for kernels that are built by Lean functions, are in `Complex/Expr.lean`
(`Expr.cmul`, …): the implementation of each kernel function below is the expression of the same name on its
arguments.

Every proof here is the field `correct` of a `kernel_fn`, by the theorem of `Complex/ExprLemmas.lean` about the
expression.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace KFun

/-- `cadd(a, b)`: the complex sum of two `real[2]` (`Cx.add`). -/
kernel_fn cadd (a : real[2]) (b : real[2]) : real[2] where
  spec := Cx.add a b
  impl := return vec(a[0] + b[0], a[1] + b[1])
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_cadd c ρ (.var xs.1) (.var xs.2.1))

/-- `csub(a, b)`: the complex difference of two `real[2]` (`Cx.sub`). -/
kernel_fn csub (a : real[2]) (b : real[2]) : real[2] where
  spec := Cx.sub a b
  impl := return vec(a[0] - b[0], a[1] - b[1])
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_csub c ρ (.var xs.1) (.var xs.2.1))

/-- `cmul(a, b)`: the complex product of two `real[2]` (`Cx.mul`): four products, a difference and a sum, in
the order of NumLean's `Complex64` multiplication. -/
kernel_fn cmul (a : real[2]) (b : real[2]) : real[2] where
  spec := Cx.mul a b
  impl := return vec(a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_cmul c ρ (.var xs.1) (.var xs.2.1))

/-- `cconj(a)`: the complex conjugate of a `real[2]` (`Cx.conj`). -/
kernel_fn cconj (a : real[2]) : real[2] where
  spec := Cx.conj a
  impl := return vec(a[0], -a[1])
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_cconj c ρ (.var xs.1))

/-- `cscale(r, a)`: a real times a complex (`Cx.scale`). -/
kernel_fn cscale (r : real) (a : real[2]) : real[2] where
  spec := Cx.scale r a
  impl := return vec(r * a[0], r * a[1])
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_cscale c ρ (.var xs.1) (.var xs.2.1))

/-- `cmuladd(acc, a, b)`: the accumulation `acc + a * b` (`Cx.muladd`): the complex product, then the sum. -/
kernel_fn cmuladd (acc : real[2]) (a : real[2]) (b : real[2]) : real[2] where
  spec := Cx.muladd acc a b
  impl := return vec(acc[0] + (a[0] * b[0] - a[1] * b[1]), acc[1] + (a[0] * b[1] + a[1] * b[0]))
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_cmuladd c ρ (.var xs.1) (.var xs.2.1) (.var xs.2.2.1))

end KFun

end NumLean.KernelLang
