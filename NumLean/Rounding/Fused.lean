/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.ROps

@[expose] public section

/-!
# Fused folds

The folds of a sum of products in which every term is added by one fused multiply-add
(`ROps.fma a b acc`: `a * b + acc` rounded once on floats, exact on exact models):

* `Rounding.fmaSum a b init n`: the fold over `k < n` in the order of `k`, by recursion on `n`,
  `fmaSum a b init (n + 1) = ROps.fma (a n) (b n) (fmaSum a b init n)`;
* `Rounding.fmaLoop l p q init`: the same fold over a list,
  `l.foldl (fun acc a => ROps.fma (p a) (q a) acc) init`. It is the fused form of
  `Rounding.dotLoop` (`NumLean/Mathlib/Rounding/Loop.lean`), with an initial value.

They are the specifications of the fused kernels: `fmaSum a b 0` is the recursion of
`KernelLang.Update.fmaSum a b` and of `KernelLang.Gemm.entry` (`NumLean/Kernel/Lib/`), defined here
so that the rounding theory does not import the kernels.

The theorems (finiteness of the operands, the error bounds `γₙ Σ |aₖ bₖ| + (1 + γₙ₋₁) n η`, the
entries of `axpy`, `ger`, `gemv` and `gemm` computed with `fma`) are in
`NumLean/Rounding/FusedLemmas.lean`, in the namespace `Rounding.Lemmas`.
-/

namespace NumLean.Rounding

universe v w

variable {R : Type v} [ROps R]

/-- The fused sum of the first `n` products `a k * b k`, in the order of `k`, from `init`: every
term is added by one fused multiply-add, `fmaSum a b init (n + 1) = fma (a n) (b n) (fmaSum a b init n)`. -/
def fmaSum (a b : ℕ → R) (init : R) : ℕ → R
  | 0 => init
  | n + 1 => ROps.fma (a n) (b n) (fmaSum a b init n)

/-- The fused dot product loop `acc := init; acc := fma (p a) (q a) acc` over a list: the fused
form of `Rounding.dotLoop`. -/
def fmaLoop {α : Type w} (l : List α) (p q : α → R) (init : R) : R :=
  l.foldl (fun acc a => ROps.fma (p a) (q a) acc) init

end NumLean.Rounding
