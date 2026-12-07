/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Evaluating `cast` layouts : the default proofs `hsrc`, `hdst` of `FinHTupleMap.cast`
elaborate to terms of exactly the stated equations, so `rw [FinHTupleMap.Lemmas.eval_cast]` applies, and
`eval_cast_rowMajorMap` lets `simp` evaluate a cast row-major layout before `numel` is rewritten.
The two layouts are Sympert's.
-/

namespace NumLean.Tests.LayoutCast

open NumLean

def bcastRows (m nJ : ℕ) : Tensor.Layout h(m, nJ) h(m * 1) :=
  (FinHTupleMap.fstMap h(m) h(nJ)).cast h(m, nJ) h(m * 1)

def denseRows (m nJ : ℕ) : Tensor.Layout h(m, nJ) h(m * nJ * 1) :=
  (Tensor.Layout.rowMajor h(m, nJ)).cast h(m, nJ) h(m * nJ * 1)

example (m nJ a b : ℕ) :
    denseRows m nJ h(a, b) = (Tensor.Layout.rowMajor h(m, nJ)) h(a, b) := by
  unfold denseRows
  rw [FinHTupleMap.Lemmas.eval_cast]

example (m nJ a b : ℕ) : denseRows m nJ h(a, b) = h(b + nJ * a) := by
  unfold denseRows
  rw [FinHTupleMap.Lemmas.eval_cast, FinHTupleMap.Lemmas.eval_rowMajorMap]
  simp

/-- The pre-simp lemma by name. -/
example (m nJ a b : ℕ) : denseRows m nJ h(a, b) = h(b + nJ * a) := by
  unfold denseRows
  simp only [FinHTupleMap.Lemmas.eval_cast_rowMajorMap]
  simp

example (m nJ a b : ℕ) : denseRows m nJ h(a, b) = h(b + nJ * a) := by
  unfold denseRows
  simp

example (m nJ a b : ℕ) : bcastRows m nJ h(a, b) = h(a) := by
  unfold bcastRows
  simp

end NumLean.Tests.LayoutCast
