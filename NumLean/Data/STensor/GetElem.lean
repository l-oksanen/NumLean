module

public import NumLean.Data.STensor.Basic

/-!
# Index notation for `STensor`

`x[i]` and `x[i, j]` on `STensor R s`, generic in the family `[STensorOps R Rs]`:

* any shape: the multi-index `FinHTuple s`;
* rank 1: `Fin n` and `Nat` (with `i < n`);
* rank 2: `Fin m × Fin n` and `Nat × Nat` (with `i < m ∧ j < n`).

The comma form `x[i, j]` is `getElem x (i, j) _`, and numerals take the `Nat × Nat` instance as for
`R^[m, n]`: the index is then a literal, with no run-time `% n` of a `Fin` numeral. Every
`getElem` is `STensor.get` at `FinHTuple.ix1`/`ix2`, inline.

`STensor` is a plain `def`, so the instances are keyed on `STensor` itself and are found at a
variable shape; no star key or priority is involved.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs]

instance {r : Rank} {s : Shape r} : GetElem (STensor R s) (FinHTuple s) R (fun _ _ => True) where
  getElem x i _ := x.get i

instance {n : Nat} : GetElem (STensor R h(n)) (Fin n) R (fun _ _ => True) where
  getElem x i _ := x.get (ix1 i)

instance {n : Nat} : GetElem (STensor R h(n)) Nat R (fun _ i => i < n) where
  getElem x i h := x.get (ix1 ⟨i, h⟩)

instance {m n : Nat} : GetElem (STensor R h(m, n)) (Fin m × Fin n) R (fun _ _ => True) where
  getElem x ij _ := x.get (ix2 ij.1 ij.2)

instance {m n : Nat} : GetElem (STensor R h(m, n)) (Nat × Nat) R
    (fun _ ij => ij.1 < m ∧ ij.2 < n) where
  getElem x ij h := x.get (ix2 ⟨ij.1, h.1⟩ ⟨ij.2, h.2⟩)

section Laws

variable {r : Rank} {s : Shape r}

theorem getElem_eq_get (x : STensor R s) (i : FinHTuple s) : x[i] = x.get i := rfl

theorem getElem_fin_eq_get {n : Nat} (x : STensor R h(n)) (i : Fin n) :
    x[i] = x.get (ix1 i) := rfl

theorem getElem_nat_eq_get {n : Nat} (x : STensor R h(n)) (i : Nat) (h : i < n) :
    x[i] = x.get (ix1 ⟨i, h⟩) := rfl

theorem getElem_fin₂_eq_get {m n : Nat} (x : STensor R h(m, n)) (i : Fin m) (j : Fin n) :
    x[i, j] = x.get (ix2 i j) := rfl

theorem getElem_nat₂_eq_get {m n : Nat} (x : STensor R h(m, n)) (i j : Nat) (h : i < m ∧ j < n) :
    x[i, j] = x.get (ix2 ⟨i, h.1⟩ ⟨j, h.2⟩) := rfl

attribute [simp] getElem_eq_get getElem_fin_eq_get getElem_nat_eq_get getElem_fin₂_eq_get
  getElem_nat₂_eq_get

@[simp] theorem getElem_ofFn (f : FinHTuple s → R) (i : FinHTuple s) :
    (ofFn f : STensor R s)[i] = f i := get_ofFn f i

@[simp] theorem getElem_ofFn_fin {n : Nat} (f : FinHTuple h(n) → R) (i : Fin n) :
    (ofFn f : STensor R h(n))[i] = f (ix1 i) := get_ofFn f _

@[simp] theorem getElem_ofFn_nat {n : Nat} (f : FinHTuple h(n) → R) (i : Nat) (h : i < n) :
    (ofFn f : STensor R h(n))[i] = f (ix1 ⟨i, h⟩) := get_ofFn f _

@[simp] theorem getElem_ofFn_fin₂ {m n : Nat} (f : FinHTuple h(m, n) → R) (i : Fin m) (j : Fin n) :
    (ofFn f : STensor R h(m, n))[i, j] = f (ix2 i j) := get_ofFn f _

@[simp] theorem getElem_ofFn_nat₂ {m n : Nat} (f : FinHTuple h(m, n) → R) (i j : Nat)
    (h : i < m ∧ j < n) :
    (ofFn f : STensor R h(m, n))[i, j] = f (ix2 ⟨i, h.1⟩ ⟨j, h.2⟩) := get_ofFn f _

end Laws

end STensor

end NumLean
