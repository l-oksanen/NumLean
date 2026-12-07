/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Regression guard: statements at `ℝ` mixing `GetElem` on nested tensors with `+`, `*` and `•` must
not hit the deterministic whnf timeout. Each statement below is elaborated at the default
`maxHeartbeats` (no proof needed: `def … : Prop`). The `Float` copies cover the generic (non-`ℝ`)
path.

Cause: every `GetElem` leaf runs `get_elem_tactic`, whose most recent extension `tbounds` runs
before core's `trivial`. On the trivial domain `True` it would run a failing
`omega`/`ring_nf at *; nlinarith` chain, which the `True` fast path in `NumLean/Tactic/TBounds.lean`
avoids. Measured with `#count_heartbeats`: the componentwise statement costs ~900 heartbeats and the
`Interp1D.eval_linear` shape ~1 150. The bound below (10× the current cost) guards against
regressions.
-/

set_option maxHeartbeats 10000

namespace NumLean.Tests.NestedTensorElaboration

open NumLean

variable {J : Type} {nJ : ℕ} [IndexType J nJ] {n : ℕ}

section Real

variable (xs : ℝ^[n]) (ys : (ℝ^[J])^[n]) (i j : Fin n) (k : J) (x : ℝ) (v : ℝ^[J])

/-- The N14 statement (vector form of linear interpolation). -/
def stmtVec : Prop := v = ys[i] + ((x - xs[i]) / (xs[j] - xs[i])) • (ys[j] - ys[i])

/-- The N14 statement, componentwise. -/
def stmtComp : Prop :=
  v[k] = ys[i][k] + (x - xs[i]) / (xs[j] - xs[i]) * (ys[j][k] - ys[i][k])

def stmtAdd : Prop := v = ys[i] + ys[j]
def stmtSMul : Prop := v = x • ys[i]
def stmtSMulSub : Prop := v = (x - xs[i]) • (ys[j] - ys[i])
def stmtMul : Prop := v[k] = ys[i][k] * x

/-- With a theorem-style statement around it (hypotheses mentioning `GetElem` leaves). -/
example (_h : xs[i] < xs[j]) (_hx : xs[i] ≤ x) :
    (v = ys[i] + ((x - xs[i]) / (xs[j] - xs[i])) • (ys[j] - ys[i])) ∨ True := Or.inr trivial

/-- The shape of SciLeanReborn's `Interp1D.eval_linear` (componentwise, all hypotheses). -/
example (f : ℝ → ℝ^[J]) (_hx : StrictMono (fun i : Fin n => xs[i])) (_hij : i.val + 1 = j.val)
    (_hxi : xs[i] ≤ x) (_hxj : x ≤ xs[j]) :
    ((f x)[k] = ys[i][k] + (x - xs[i]) / (xs[j] - xs[i]) * (ys[j][k] - ys[i][k])) ∨ True :=
  Or.inr trivial

end Real

section Float

variable (xs : Float^[n]) (ys : (Float^[J])^[n]) (i j : Fin n) (k : J) (x : Float)
  (v : Float^[J])

def stmtVecFloat : Prop := v = ys[i] + ((x - xs[i]) / (xs[j] - xs[i])) • (ys[j] - ys[i])

def stmtCompFloat : Prop :=
  v[k] = ys[i][k] + (x - xs[i]) / (xs[j] - xs[i]) * (ys[j][k] - ys[i][k])

def stmtAddFloat : Prop := v = ys[i] + ys[j]
def stmtSMulFloat : Prop := v = x • ys[i]
def stmtSMulSubFloat : Prop := v = (x - xs[i]) • (ys[j] - ys[i])
def stmtMulFloat : Prop := v[k] = ys[i][k] * x

end Float

end NumLean.Tests.NestedTensorElaboration
