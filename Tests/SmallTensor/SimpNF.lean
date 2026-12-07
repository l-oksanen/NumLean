/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Checks of the `simp` normal form of `SmallTensor` components (`NumLean/SmallTensor/GetElemLemmas.lean`): `x[i]`
with a `Nat` index at ranks 1 and 2, and with the multi-index `FinHTuple s` at a variable shape, as
`Array.get_eq_getElem` and `Fin.getElem_fin` in core. `x.get i`, the multi-indices `ix1 i`, `ix2 i j`
and the `Fin` indices all rewrite to it, and the component laws are stated in it. Every example
closes by `simp`, with no lemma that unfolds `getElem`.

At rank 2 the bounds `hi`, `hj` of a `Nat` index are side conditions that simp does not take from the
term, so with local hypotheses they are given (`simp [hi, hj]`).
-/

namespace NumLean.Tests.SmallTensorSimpNF

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {m n k : Nat}

/-! ### Componentwise laws: `Nat` indices -/

example [Add R] [Mul R] (a : R) (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example [Add R] [Mul R] (a : R) (x y : R^⟦m, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (x + a • y)[i, j] = x[i, j] + a * y[i, j] := by simp [hi, hj]

example [Add R] [Mul R] (a : R) (x y : SmallTensor R s) (i : FinHTuple s) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example [Sub R] [Neg R] (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) :
    (-(x - y))[i] = -(x[i] - y[i]) := by simp

example [Zero R] (i : ℕ) (hi : i < n) : (0 : R^⟦n⟧)[i] = 0 := by simp

example [Zero R] (i j : ℕ) (hi : i < m) (hj : j < n) : (0 : R^⟦m, n⟧)[i, j] = 0 := by
  simp [hi, hj]

/-! ### `Fin` indices end in the `Nat` form -/

example [Add R] (x y : R^⟦n⟧) (i : Fin n) : (x + y)[i] = x[(i : ℕ)] + y[(i : ℕ)] := by
  simp

example [Add R] (x y : R^⟦m, n⟧) (i : Fin m) (j : Fin n) :
    (x + y)[i, j] = x[(i : ℕ), (j : ℕ)] + y[(i : ℕ), (j : ℕ)] := by
  simp

example (x : R^⟦n⟧) (i : Fin n) : x[i] = x[(i : ℕ)] := by simp

example (x : R^⟦m, n⟧) (i : Fin m) (j : Fin n) : x[i, j] = x[(i : ℕ), (j : ℕ)] := by
  simp

/-! ### `get` and the multi-indices rewrite to `x[i]` -/

example (x : R^⟦n⟧) (i : ℕ) (h : i < n) : x.get (ix1 ⟨i, h⟩) = x[i] := by simp

example (x : R^⟦m, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    x.get (ix2 ⟨i, hi⟩ ⟨j, hj⟩) = x[i, j] := by simp

example (x : SmallTensor R s) (i : FinHTuple s) : x.get i = x[i] := by simp

example (x : R^⟦n⟧) (i : Fin n) : x[ix1 i] = x[(i : ℕ)] := by simp

example (x : R^⟦m, n⟧) (i : Fin m) (j : Fin n) :
    x[ix2 i j] = x[(i : ℕ), (j : ℕ)] := by
  simp

/-! ### `ofFn` and `const` -/

example (f : FinHTuple s → R) (i : FinHTuple s) : (ofFn f : SmallTensor R s)[i] = f i := by simp

example (f : FinHTuple h(n) → R) (i : ℕ) (hi : i < n) :
    (ofFn f : R^⟦n⟧)[i] = f (ix1 ⟨i, hi⟩) := by simp

example (f : FinHTuple h(m, n) → R) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (ofFn f : R^⟦m, n⟧)[i, j] = f (ix2 ⟨i, hi⟩ ⟨j, hj⟩) := by simp [hi, hj]

example (f : Fin n → R) (i : ℕ) (hi : i < n) : (ofFn1 f : R^⟦n⟧)[i] = f ⟨i, hi⟩ := by
  simp

example (f : Fin m → Fin n → R) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (ofFn2 f : R^⟦m, n⟧)[i, j] = f ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [hi, hj]

example (f : Fin m → Fin n → R) (i : Fin m) (j : Fin n) :
    (ofFn2 f : R^⟦m, n⟧)[i, j] = f i j := by
  simp

example (c : R) (i : FinHTuple s) : (const c : SmallTensor R s)[i] = c := by simp

example (c : R) (i : ℕ) (hi : i < n) : (const c : R^⟦n⟧)[i] = c := by simp

example (c : R) (i j : ℕ) (hi : i < m) (hj : j < n) : (const c : R^⟦m, n⟧)[i, j] = c := by
  simp [hi, hj]

example (x : SmallTensor R s) : (SmallTensor.ofFn fun i => x[i]) = x := by simp

/-! ### `set` at a literal index -/

example (x : R^⟦3⟧) (v : R) : (x.set (ix1 ⟨1, by decide⟩) v)[1] = v := by simp

example (x : R^⟦3⟧) (v : R) : (x.set (ix1 ⟨1, by decide⟩) v)[2] = x[2] := by simp

example (x : R^⟦2, 2⟧) (v : R) :
    (x.set (ix2 ⟨1, by decide⟩ ⟨0, by decide⟩) v)[1, 0] = v := by
  simp

example (x : R^⟦2, 2⟧) (v : R) :
    (x.set (ix2 ⟨1, by decide⟩ ⟨0, by decide⟩) v)[0, 1] = x[0, 1] := by
  simp

/-! ### Contractions -/

example [Mul R] (u : R^⟦m⟧) (v : R^⟦n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (outer u v)[i, j] = u[i] * v[j] := by
  simp [hi, hj]

example (A : R^⟦m, n⟧) (j i : ℕ) (hj : j < n) (hi : i < m) :
    (transpose A)[j, i] = A[i, j] := by
  simp [hi, hj]

example [Add R] [Mul R] [Zero R] (A : R^⟦m, n⟧) (v : R^⟦n⟧) (i : ℕ)
    (hi : i < m) :
    (A.matVecMul v)[i] = unrolledSum fun (j : Fin n) => A[i, (j : ℕ)] * v[(j : ℕ)] := by
  simp

example [Add R] [Mul R] [Zero R] (A : R^⟦m, k⟧) (B : R^⟦k, n⟧) (i j : ℕ)
    (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = unrolledSum fun (l : Fin k) => A[i, (l : ℕ)] * B[(l : ℕ), j] := by
  simp [hi, hj]

/-! ### `ℝ` and `Float` -/

example (a : ℝ) (x y : ℝ^⟦3⟧) (i : ℕ) (hi : i < 3) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example (a : ℝ) (x y : ℝ^⟦3, 3⟧) :
    (x + a • y)[1, 2] = x[1, 2] + a * y[1, 2] := by simp

example (a : Float) (x y : Float^⟦3⟧) (i : ℕ) (hi : i < 3) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example (a : Float) (x y : Float^⟦3, 3⟧) (i j : Fin 3) :
    (x + a • y)[i, j] = x[(i : ℕ), (j : ℕ)] + a * y[(i : ℕ), (j : ℕ)] := by simp

/-! ### The normal form is `getElem`, never `get` -/

/--
info: Try this:
  [apply] simp only [Lemmas.getElem_add_nat]
-/
#guard_msgs in
example [Add R] (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) : (x + y)[i] = x[i] + y[i] := by
  simp?

example [Add R] (x y : R^⟦n⟧) (i : ℕ) (hi : i < n) : (x + y)[i] = x[i] + y[i] := by
  simp only [SmallTensor.Lemmas.getElem_add_nat]

/--
info: Try this:
  [apply] simp only [Lemmas.get_eq_getElem, Lemmas.getElem_ix1]
-/
#guard_msgs in
example (x : R^⟦n⟧) (i : Fin n) : x.get (ix1 i) = x[(i : ℕ)] := by
  simp?

end NumLean.Tests.SmallTensorSimpNF
