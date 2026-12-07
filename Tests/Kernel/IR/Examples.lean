/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Example kernels and theorems about them

Each kernel is one IR tree. The theorems are about `ElemKernel.evalAt`, the value of one output element:

* `axpy_evalAt` holds in **every** model (`[ROps R]`: `ℝ`, `Float32`, `Float64`), by `rfl`;
* `sumLoop_evalAt` reduces a loop to an iterate in every model; `sumLoop_real` is its value over `ℝ`
  (`m * x[i]`), which is false over the floats (rounding): the same kernel, two semantics;
* `laplace1D_real`: a stencil at an interior point over `ℝ` is the second difference of the elements.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang

open NumLean.KernelLang NumLean

/-- `out[i] = a * x[i] + y[i]`. -/
def axpy : ElemKernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid]

/-- A Horner-like loop over a window of `x` with a branch: mutable locals, a loop bound that is a parameter,
integer index arithmetic, and loads that run past the end of `x` (they give `0`). -/
def horner : ElemKernel .real := kernel% (a : real) (m : int) [x, y] =>
  let mut acc := 0.0
  for k in [0:m] do
    acc := acc * a + x[gid + k]
  if acc < 0.0 then
    acc := -acc
  else
    acc := acc + 1
  return acc + y[gid]

/-- The window size is a staging constant: `window 3` and `window 5` are different kernels. -/
def window (w : Nat) : ElemKernel .real := kernel% [x] =>
  let mut s : real := 0
  for k in [0:↑(w)] do
    s := s + x[gid + k - ↑(w / 2)]
  return s / real(↑(w))

/-- `min`, `max`, `abs`, `sqrt`, `select`, comparisons, booleans, an `int` local and a `bool` parameter. -/
def mix : ElemKernel .real := kernel% (lo hi : real) (flip : bool) [x] =>
  let mut v := min(max(x[gid], lo), hi)
  let mut j := gid * 3 - 7
  if (j > 10 && !flip) || v == lo then
    v := sqrt(abs(v)) + real(j)
  let mut far := gid >= len(x) - 5
  return select(flip || far, -v, v) * 0.5

/-- The device's `exp`, `sin`, `cos`, `log` are not the host's: compared within a tolerance. -/
def transc : ElemKernel .real := kernel% [x] =>
  return exp(sin(x[gid])) + log(1.5 + cos(x[gid]) * cos(x[gid]))

/-- `m` times `x[i]`, added in a loop. -/
def sumLoop : ElemKernel .real := kernel% (m : int) [x] =>
  let mut s : real := 0
  for _k in [0:m] do
    s := s + x[gid]
  return s

/-- The 1D second difference. -/
def laplace1D : ElemKernel .real := kernel% [u] =>
  return u[gid - 1] - 2.0 * u[gid] + u[gid + 1]

/-- Integer division and remainder by a parameter, also by `0`, `-1` and a negative divisor. -/
def divmod : ElemKernel .real := kernel% (a d : int) [x] =>
  let q := (gid - 500) / d
  let r := (gid - 500) % d
  return real(q) + real(r) * 0.001 + real(a / d) + real(a % d)

/-- Index arithmetic far outside the buffer that comes back into it: `off` may be larger than any machine
integer. -/
def farIndex : ElemKernel .real := kernel% (off : int) [x] =>
  let j := gid + off
  return x[j - off] + real((j - off) % 7) + real(j / off)

/-- An `int` counter assigned in a loop (the range analysis does not bound it). -/
def counter : ElemKernel .real := kernel% [x] =>
  let mut c := 0
  for k in [0:5] do
    c := c + k
  return x[gid] + real(c)

/-- The index of the largest of the next `m` elements: an `int` remembered from the loop variable. -/
def argmaxK : ElemKernel .real := kernel% (m : int) [x] =>
  let mut best := 0
  let mut bestVal := x[gid]
  for k in [1:m] do
    if x[gid + k] > bestVal then
      best := k
      bestVal := x[gid + k]
  return real(best)

/-- `axpy` in every model. -/
theorem axpy_evalAt {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] (a : R) (x y : BufView R .real) (i : Nat) :
    axpy.evalAt (a, ()) (x, y, ()) i = a * x.read (i : Int) + y.read (i : Int) :=
  rfl

/-- `axpy` on elements in bounds. -/
theorem axpy_evalAt_get {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] (a : R) (x y : BufView R .real) (i : Nat)
    (hx : i < x.size) (hy : i < y.size) :
    axpy.evalAt (a, ()) (x, y, ()) i = a * x.get i + y.get i := by
  rw [axpy_evalAt, BufView.Lemmas.read_natCast _ i hx, BufView.Lemmas.read_natCast _ i hy]

/-- The loop of `sumLoop` in every model: an iterate of one addition. -/
theorem sumLoop_evalAt {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] (m : Int) (x : BufView R .real) (i : Nat) :
    sumLoop.evalAt (m, ()) (x, ()) i = ((fun s => s + x.read (i : Int))^[m.toNat]) (litNatVal 0) := by
  rw [← Lemmas.forLoop_const 0]
  simp only [sumLoop, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, RBin.eval,
    Int.sub_zero]
  exact Lemmas.forLoop_map (α := R × Unit) Prod.fst _ _ _ _ (fun _ _ => rfl) _

/-- Over the reals the loop is a product. -/
theorem sumLoop_real (m : Nat) (x : BufView ℝ .real) (i : Nat) :
    sumLoop.evalAt (R := ℝ) ((m : Int), ()) (x, ()) i = m * x.read (i : Int) := by
  rw [sumLoop_evalAt, Int.toNat_natCast]
  simp [litNatVal]

/-- `laplace1D` in every model, at an interior point of the view: no bound on the size is needed. -/
theorem laplace1D_evalAt_get {R : Type} [ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] (u : BufView R .real) (i : Nat) (h1 : 1 ≤ i)
    (h2 : i + 1 < u.size) :
    laplace1D.evalAt () (u, ()) i = u.get (i - 1) - litSciVal 20 true 1 * u.get i + u.get (i + 1) := by
  have e : laplace1D.evalAt () (u, ()) i =
      u.read ((i : Int) - 1) - litSciVal 20 true 1 * u.read (i : Int) + u.read ((i : Int) + 1) := rfl
  have hl : ((i : Int) - 1) = ((i - 1 : Nat) : Int) := by omega
  have hr : ((i : Int) + 1) = ((i + 1 : Nat) : Int) := by omega
  rw [e, hl, hr, BufView.Lemmas.read_natCast _ _ (by omega), BufView.Lemmas.read_natCast _ _ (by omega),
    BufView.Lemmas.read_natCast _ _ h2]

/-- Over the reals, `laplace1D` at an interior point is the second difference of the elements. -/
theorem laplace1D_real (u : BufView ℝ .real) (i : Nat) (h1 : 1 ≤ i) (h2 : i + 1 < u.size) :
    laplace1D.evalAt (R := ℝ) () (u, ()) i = u.get (i - 1) - 2 * u.get i + u.get (i + 1) := by
  rw [laplace1D_evalAt_get u i h1 h2]
  norm_num [litSciVal]

end NumLean.Tests.KernelLang
