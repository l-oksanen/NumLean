module

public import NumLean.SmallTensor.Basic

/-!
# Index notation for `SmallTensor`

`x[i]` and `x[i, j]` on `SmallTensor R s`, generic in the family `[SmallTensorOps R Rs]`:

* any shape: the multi-index `FinHTuple s`;
* rank 1: `Fin n` and `Nat` (with `i < n`);
* rank 2: `Fin m × Fin n` and `Nat × Nat` (with `i < m ∧ j < n`).

The comma form `x[i, j]` is `getElem x (i, j) _`, and numerals take the `Nat × Nat` instance as for
`R^[m, n]`: the index is then a literal, with no run-time `% n` of a `Fin` numeral. Every
`getElem` is `SmallTensor.get` at `FinHTuple.ix1`/`ix2`, inline.

`SmallTensor` is a plain `def`, so the instances are keyed on `SmallTensor` itself and are found at a
variable shape; no star key or priority is involved.

The `simp` normal form of a component is `x[i]`, with a `Nat` index at ranks 1 and 2 (`x[i]`,
`x[i, j]`) as for `Array` and `Vector` in core, and with the multi-index `FinHTuple s` at a variable
rank: `x.get i` rewrites to `x[i]` (`get_eq_getElem`, `get_ix1`, `get_ix2`), the multi-indices
`ix1 i`, `ix2 i j` and the `Fin` indices to the `Nat` ones (`getElem_ix1`, `getElem_ix2`,
`getElem_fin`, `getElem_fin₂`, the analogues of core's `Fin.getElem_fin`, which does not apply to
this module's own `Fin` instances). The component laws are stated in that form (`getElem_ofFn`,
`getElem_const` and their `Nat` forms here, the operations in `Ops.lean`, `Notation.lean`, …). The
theorem `getElem_eq_get` unfolds the instance, for `rw`.

At rank 2 the `Nat` forms take the bounds as two hypotheses `hi : i < m`, `hj : j < n`. They are
side conditions of the rewrite (the bound of `x[i, j]` is one proof of the conjunction, from which
simp does not recover `hi` and `hj`): simp proves them for `↑i` of a `Fin` and for literals, and
needs them as arguments when they are local hypotheses (`simp [hi, hj]`). At rank 1 the bound is
the hypothesis itself and simp takes it from the term.

It serves `Basic.lean`: the `GetElem` instances of `SmallTensor` are declared here.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs]

instance {r : Rank} {s : Shape r} : GetElem (SmallTensor R s) (FinHTuple s) R (fun _ _ => True) where
  getElem x i _ := x.get i

instance {n : Nat} : GetElem (SmallTensor R h(n)) (Fin n) R (fun _ _ => True) where
  getElem x i _ := x.get (ix1 i)

instance {n : Nat} : GetElem (SmallTensor R h(n)) Nat R (fun _ i => i < n) where
  getElem x i h := x.get (ix1 ⟨i, h⟩)

instance {m n : Nat} : GetElem (SmallTensor R h(m, n)) (Fin m × Fin n) R (fun _ _ => True) where
  getElem x ij _ := x.get (ix2 ij.1 ij.2)

instance {m n : Nat} : GetElem (SmallTensor R h(m, n)) (Nat × Nat) R
    (fun _ ij => ij.1 < m ∧ ij.2 < n) where
  getElem x ij h := x.get (ix2 ⟨ij.1, h.1⟩ ⟨ij.2, h.2⟩)

section Laws

variable {r : Rank} {s : Shape r}

/-! ### Unfolding the instances (for `rw`) -/

theorem getElem_eq_get (x : SmallTensor R s) (i : FinHTuple s) : x[i] = x.get i := rfl

/-! ### The normal form `x[i]` -/

@[simp] theorem get_eq_getElem (x : SmallTensor R s) (i : FinHTuple s) : x.get i = x[i] := rfl

@[simp] theorem getElem_ix1 {n : Nat} (x : SmallTensor R h(n)) (i : Fin n) :
    x[ix1 i] = x[(i : ℕ)] := rfl

@[simp] theorem getElem_ix2 {m n : Nat} (x : SmallTensor R h(m, n)) (i : Fin m) (j : Fin n) :
    x[ix2 i j] = x[(i : ℕ), (j : ℕ)] := rfl

@[simp] theorem get_ix1 {n : Nat} (x : SmallTensor R h(n)) (i : Fin n) :
    x.get (ix1 i) = x[(i : ℕ)] := rfl

@[simp] theorem get_ix2 {m n : Nat} (x : SmallTensor R h(m, n)) (i : Fin m) (j : Fin n) :
    x.get (ix2 i j) = x[(i : ℕ), (j : ℕ)] := rfl

@[simp] theorem getElem_fin {n : Nat} (x : SmallTensor R h(n)) (i : Fin n) : x[i] = x[(i : ℕ)] := rfl

/-- Also `x[i, j] = x[(i : ℕ), (j : ℕ)]` for `i : Fin m`, `j : Fin n`. -/
@[simp] theorem getElem_fin₂ {m n : Nat} (x : SmallTensor R h(m, n)) (ij : Fin m × Fin n) :
    x[ij] = x[(ij.1 : ℕ), (ij.2 : ℕ)] := rfl

@[ext] theorem ext {x y : SmallTensor R s} (h : ∀ i : FinHTuple s, x[i] = y[i]) : x = y := by
  rw [← ofFn_get x, ← ofFn_get y]
  congr 1
  funext i
  exact h i

/-! ### `ofFn` and `const` -/

@[simp] theorem getElem_ofFn (f : FinHTuple s → R) (i : FinHTuple s) :
    (ofFn f : SmallTensor R s)[i] = f i :=
  SmallTensorOps.get_ofFn f i

@[simp] theorem getElem_ofFn_nat {n : Nat} (f : FinHTuple h(n) → R) (i : ℕ) (hi : i < n) :
    (ofFn f : SmallTensor R h(n))[i] = f (ix1 ⟨i, hi⟩) :=
  SmallTensorOps.get_ofFn f _

@[simp] theorem getElem_ofFn_nat₂ {m n : Nat} (f : FinHTuple h(m, n) → R) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (ofFn f : SmallTensor R h(m, n))[i, j] = f (ix2 ⟨i, hi⟩ ⟨j, hj⟩) :=
  SmallTensorOps.get_ofFn f _

@[simp] theorem getElem_const (c : R) (i : FinHTuple s) : (const c : SmallTensor R s)[i] = c :=
  SmallTensorOps.get_const c i

@[simp] theorem getElem_const_nat {n : Nat} (c : R) (i : ℕ) (hi : i < n) :
    (const c : SmallTensor R h(n))[i] = c :=
  SmallTensorOps.get_const c _

@[simp] theorem getElem_const_nat₂ {m n : Nat} (c : R) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (const c : SmallTensor R h(m, n))[i, j] = c :=
  SmallTensorOps.get_const c _

@[simp] theorem ofFn_getElem (x : SmallTensor R s) : (ofFn fun i => x[i]) = x :=
  SmallTensorOps.ofFn_get x

end Laws

end SmallTensor

end NumLean
