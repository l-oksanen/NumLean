module

public import NumLean.Kernel.Complex.ExprLemmas
public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.IR.MatrixLemmas
public import NumLean.Kernel.Notation.Kernel

/-!
# Complex arithmetic as kernel functions on `real[2]`

The kernel language has no complex type: a complex number is a `real[2]`, and these are the complex operations,
declared with `kernel_fn` (the specification is the function of `Cx`, `Complex/Pair.lean`; the implementation is
kernel notation on the two components; `correct` proves that they agree in every model). A kernel calls them by
name: `acc := cmuladd(acc, A[i * K + k], x[k])`.

* `cadd(a, b)`, `csub(a, b)`: the sum and the difference, part by part;
* `cmul(a, b)`: **the product** `(a₀ b₀ - a₁ b₁, a₀ b₁ + a₁ b₀)`;
* `cconj(a)`: the conjugate `(a₀, -a₁)`;
* `cscale(r, a)`: a real times a complex, `(r a₀, r a₁)`;
* `cmuladd(acc, a, b)`: **the accumulation `acc + a * b`**.

Through the correspondence `Cx.toPair`, `Cx.ofPair` these are the operations of a complex scalar that computes on
pairs (`ComplexPairArith`: `Complex64`, `Complex32`, `ℂ`): `Cx.Lemmas.toPair_mul`, `ofPair_mul`, … in
`Complex/PairLemmas.lean`.

**What "fused" means for a complex scalar: nothing is fused.** The real kernels compute `a * x + y` with one
rounding (`fma`); NumLean's update of a real tensor is fused too. For a complex scalar the choice is different,
and it is the simplest one that keeps the bits of NumLean:

* NumLean's `Complex64` (and `Complex32`) product is `⟨a c - b d, a d + b c⟩` with six rounded real operations,
  and its `Axpy` is the product followed by the sum. `cmul` and `cmuladd` do exactly these operations in this
  order, so **a kernel written with them returns the bits of NumLean's complex operations** (the equalities with
  `TensorRingOps` at `Complex64` hold in the float model, not only over `ℂ`);
* NumLean's rounding law of a complex product (`LawfulRoundingRCOps.re_mul_error_le`, `im_mul_error_le`,
  `NumLean/Rounding/Scalar.lean`) bounds each part by `γ₂ (|a c| + |b d|)` plus an underflow term, and it is
  stated so that it holds
  "with or without FMA": a product whose parts are computed as `fma(a, c, -(b d))` satisfies the same bound. So a
  later version may fuse inside the product without changing the rounding theorems of the complex kernels; what
  would change is the equality with the host operations bit for bit (a fused part differs from the unfused one
  in the last place), and `ComplexPairArith` would have to be stated for the fused formulas, with `Complex64`'s
  product changed to match. The accumulation `acc + a * b` over the terms of a dot product or a matrix product
  could be fused in the same way (each part as two `fma`s into the accumulator); it is not, for the same reason.

The expressions of the same operations, for kernels that are built by Lean functions, are in `Complex/Expr.lean`
(`Expr.cmul`, …): the implementation of each kernel function below is the expression of the same name on its
arguments.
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

/-- `cmul(a, b)`: **the complex product** of two `real[2]` (`Cx.mul`): four products, a difference and a sum, in
the order of NumLean's `Complex64` multiplication; nothing is fused. -/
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

/-- `cmuladd(acc, a, b)`: **the accumulation `acc + a * b`** (`Cx.muladd`): the complex product, then the sum.
Not fused (see the module documentation). -/
kernel_fn cmuladd (acc : real[2]) (a : real[2]) (b : real[2]) : real[2] where
  spec := Cx.muladd acc a b
  impl := return vec(acc[0] + (a[0] * b[0] - a[1] * b[1]), acc[1] + (a[0] * b[1] + a[1] * b[0]))
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    exact Stmt.Lemmas.eval_assign_eq (Expr.Lemmas.eval_cmuladd c ρ (.var xs.1) (.var xs.2.1) (.var xs.2.2.1))

end KFun

end NumLean.KernelLang
