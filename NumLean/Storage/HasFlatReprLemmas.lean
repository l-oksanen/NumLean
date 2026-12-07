/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.HasFlatRepr
public import NumLean.Tactic.TBounds

/-!
# Lemmas of `HasFlatRepr`

The theorems about the class `HasFlatRepr` of `NumLean/Storage/HasFlatRepr.lean`: the round trips
with the vector view (`HasFlatRepr.fromVector_toVector`, `HasFlatRepr.toVector_fromVector`),
extensionality of values and storages (`HasFlatRepr.ext`, `HasFlatRepr.array_ext`), `getComp` after
`setComp`, the bounds of the block operations (`HasFlatRepr.le_size_set`, …,
`HasFlatRepr.block_le_size_ofFn`) and the elements read after an update (`HasFlatRepr.get_set_eq`,
`HasFlatRepr.get_push_lt`, `HasFlatRepr.get_ofFn`, …).
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [ArrayType Ks K] [HasFlatRepr X Ks nX]

@[simp]
theorem fromVector_toVector (x : X) :
    HasFlatRepr.fromVector (Ks := Ks) (HasFlatRepr.toVector (Ks := Ks) x) = x :=
  HasFlatRepr.left_inv x

@[simp]
theorem toVector_fromVector (x : Vector K nX) :
    HasFlatRepr.toVector (Ks := Ks) (X := X) (HasFlatRepr.fromVector (Ks := Ks) x) = x :=
  HasFlatRepr.right_inv x

theorem ext (x y : X)
    (h : ∀ (i : Nat), (hi : i < nX) →
      HasFlatRepr.getComp (Ks := Ks) x i hi = HasFlatRepr.getComp (Ks := Ks) y i hi) : x = y := by
  apply (HasFlatRepr.left_inv (Ks := Ks)).injective
  simp only [HasFlatRepr.getComp_spec] at h
  ext i hi
  exact h i hi

/-- Two storages of `n` blocks of width `nX` are equal when all their blocks' entries are. -/
theorem array_ext {n : Nat} (xs ys : Ks) (hxs : ArrayType.size xs = n * nX)
    (hys : ArrayType.size ys = n * nX)
    (h : ∀ (i j : Nat), (hi : i * nX + nX ≤ n * nX) → (hj : j < nX) →
      ArrayType.get xs (i * nX + j) (block_lt_of_le hxs hi hj) =
        ArrayType.get ys (i * nX + j) (block_lt_of_le hys hi hj)) : xs = ys := by
  apply ArrayType.ext (hxs.trans hys.symm)
  intro k hk
  rw [hxs] at hk
  have hi : k / nX < n := Nat.div_lt_of_lt_mul_comm hk
  have hj : k % nX < nX := Nat.mod_lt_of_lt_mul hk
  have hblock : (k / nX) * nX + nX ≤ n * nX := by
    tbounds
  have hk' : (k / nX) * nX + k % nX = k := Nat.div_add_mod' k nX
  have := h (k / nX) (k % nX) hblock hj
  rw [ArrayType.get_congr xs hk'.symm (hxs ▸ hk),
    ArrayType.get_congr ys hk'.symm (hys ▸ hk)]
  exact this

@[simp]
theorem getComp_setComp_eq (x : X) (i : Nat) (xi : K) (h : i < nX) :
    HasFlatRepr.getComp (Ks := Ks) (HasFlatRepr.setComp (Ks := Ks) x i xi h) i h = xi := by
  rw [HasFlatRepr.getComp_spec, HasFlatRepr.setComp_spec, HasFlatRepr.toVector_fromVector]
  exact Vector.getElem_set_self h

@[simp]
theorem getComp_setComp_ne (x : X) (i j : Nat) (xi : K) (hi : i < nX) (hj : j < nX)
    (h : i ≠ j) :
    HasFlatRepr.getComp (Ks := Ks) (HasFlatRepr.setComp (Ks := Ks) x i xi hi) j hj =
      HasFlatRepr.getComp (Ks := Ks) x j hj := by
  rw [HasFlatRepr.getComp_spec, HasFlatRepr.setComp_spec, HasFlatRepr.toVector_fromVector,
    HasFlatRepr.getComp_spec]
  rw [Vector.getElem_set hi hj]
  simp [h]

/-! Bounds of the `get` laws below. -/

theorem le_size_set (ks : Ks) (off : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks) :
    off + nX ≤ ArrayType.size (set (X := X) ks off x hoff) := by
  have := size_set (X := X) ks off x hoff
  omega

theorem le_size_set_of_le (ks : Ks) (off off' : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks)
    (hoff'' : off' + nX ≤ ArrayType.size ks) :
    off' + nX ≤ ArrayType.size (set (X := X) ks off x hoff) := by
  have := size_set (X := X) ks off x hoff
  omega

theorem le_size_push (ks : Ks) (x : X) {off : Nat} (hoff : off + nX ≤ ArrayType.size ks) :
    off + nX ≤ ArrayType.size (push (X := X) ks x) := by
  have := size_push ks x
  omega

theorem size_add_le_size_push (ks : Ks) (x : X) :
    ArrayType.size ks + nX ≤ ArrayType.size (push (X := X) ks x) := by
  have := size_push ks x
  omega

theorem le_size_append_left (ks ls : Ks) {off : Nat} (hoff : off + nX ≤ ArrayType.size ks) :
    off + nX ≤ ArrayType.size (ArrayType.append ks ls) := by
  rw [ArrayType.size_append]
  omega

theorem le_size_append (ks ls : Ks) {off : Nat}
    (hoff : off + nX ≤ ArrayType.size ks + ArrayType.size ls) :
    off + nX ≤ ArrayType.size (ArrayType.append ks ls) := by
  rw [ArrayType.size_append]
  exact hoff

theorem sub_add_le_size {ks ls : Ks} {off : Nat} (hoff : ArrayType.size ks ≤ off)
    (hoff' : off + nX ≤ ArrayType.size ks + ArrayType.size ls) :
    off - ArrayType.size ks + nX ≤ ArrayType.size ls := by omega

theorem block_le_size_replicate (n : Nat) (x : X) {i : Nat} (hi : i < n) :
    i * nX + nX ≤ ArrayType.size (replicate (Ks := Ks) n x) :=
  (Nat.mul_add_le_mul_of_lt nX hi).trans_eq (size_replicate n x).symm

theorem block_le_size_ofFn (n : Nat) (f : Fin n → X) {i : Nat} (hi : i < n) :
    i * nX + nX ≤ ArrayType.size (ofFn (Ks := Ks) n f) :=
  (Nat.mul_add_le_mul_of_lt nX hi).trans_eq (size_ofFn n f).symm

/-- `get` depends on the offset only through its value, and on the storage only through its value. -/
theorem get_congr (ks ks' : Ks) (hks : ks = ks') (off off' : Nat) (hoff : off = off')
    (h : off + nX ≤ ArrayType.size ks) (h' : off' + nX ≤ ArrayType.size ks') :
    get (X := X) ks off h = get (X := X) ks' off' h' := by
  subst hks hoff; rfl

@[simp]
theorem get_set_eq (ks : Ks) (off : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks) :
    get (set ks off x hoff) off (le_size_set ks off x hoff) = x := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro i hi
  rw [getComp_get_eq_array_get, array_get_set_eq]
  all_goals grind

@[simp]
theorem get_set_ne (ks : Ks) (off off' : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks)
    (hoff' : off' + nX ≤ off ∨ off + nX ≤ off') (hoff'' : off' + nX ≤ ArrayType.size ks) :
    get (X := X) (set ks off x hoff) off' (le_size_set_of_le ks off off' x hoff hoff'') =
      get ks off' hoff'' := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro i hi
  simp only [getComp_get_eq_array_get]
  rw [array_get_set_ne]
  grind

@[simp]
theorem get_push_eq (ks : Ks) (x : X) :
    get (X := X) (push ks x) (ArrayType.size ks) (size_add_le_size_push ks x) = x := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro i hi
  rw [getComp_get_eq_array_get, array_get_push_eq]

@[simp]
theorem get_push_lt (ks : Ks) (off : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks) :
    get (X := X) (push ks x) off (le_size_push ks x hoff) =
      get (X := X) ks off hoff := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro i hi
  rw [getComp_get_eq_array_get, getComp_get_eq_array_get]
  have hlt : off + i < ArrayType.size ks := by
    have := hoff
    grind
  rw [array_get_push_lt (ks := ks) (x := x) (i := off + i) hlt]

theorem get_append_left (ks ls : Ks) (off : Nat) (hoff : off + nX ≤ ArrayType.size ks) :
    get (X := X) (ArrayType.append ks ls) off (le_size_append_left ks ls hoff) =
      get (X := X) ks off hoff := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro i hi
  rw [getComp_get_eq_array_get, getComp_get_eq_array_get]
  exact ArrayType.get_append_left ks ls (by grind) _

theorem get_append_right (ks ls : Ks) (off : Nat) (hoff : ArrayType.size ks ≤ off)
    (hoff' : off + nX ≤ ArrayType.size ks + ArrayType.size ls) :
    get (X := X) (ArrayType.append ks ls) off (le_size_append ks ls hoff') =
      get (X := X) ls (off - ArrayType.size ks) (sub_add_le_size hoff hoff') := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro i hi
  rw [getComp_get_eq_array_get, getComp_get_eq_array_get]
  rw [ArrayType.get_append_right ks ls (by grind) _]
  exact ArrayType.get_congr _ (by grind) _ _

@[simp]
theorem get_replicate_eq (n : Nat) (x : X) (i : Nat) (hi : i < n) :
    get (X := X) (replicate (Ks := Ks) n x) (i * nX)
      (block_le_size_replicate n x hi) = x := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j hj
  rw [getComp_get_eq_array_get]
  exact array_get_replicate (X := X) (Ks := Ks) n x i j hi hj

@[simp]
theorem get_ofFn (n : Nat) (f : Fin n → X) (i : Nat) (hi : i < n) :
    get (X := X) (ofFn (Ks := Ks) n f) (i * nX)
      (block_le_size_ofFn n f hi) = f ⟨i, hi⟩ := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro j hj
  rw [getComp_get_eq_array_get]
  exact array_get_ofFn (X := X) (Ks := Ks) n f i j hi hj

end HasFlatRepr

end NumLean
