module

public import NumLean.Index.IndexType

/-!
# `IndexType` instances

Instances of `IndexType` for `Empty`, `Unit`, `Fin n`, `Bool`, products `α × β` and sums `α ⊕ β`,
with the conversion lemmas `toFin_fin`/`fromFin_fin`, `toFin_bool`/`fromFin_bool`, `toFin_prod`/`fromFin_prod` and
`toFin_sum`/`fromFin_sum`. The class is in `NumLean/Index/IndexType.lean`.
-/

@[expose] public section

namespace NumLean

open Function


namespace IndexType

----------------------------------------------------------------------------------------------------
-- Instances ---------------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

section Instances

instance : IndexType Empty 0 where
  toFin x := x.elim
  fromFin i := i.elim0
  left_inv := fun x => x.elim
  right_inv := fun i => i.elim0

instance : IndexType Unit 1 where
  toFin _ := 0
  fromFin _ := ()
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _

instance : IndexType (Fin n) n where
  toFin x := x
  fromFin i := i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- At `Fin n` the flat index is the index itself. Not `@[simp]`: it would rewrite every `toFin` at
`Fin n` in statements that are about the generic `I`. -/
theorem toFin_fin (i : Fin n) : (toFin i : Fin n) = i := rfl

/-- At `Fin n` the index of a flat index is the flat index itself. Not `@[simp]`, as `toFin_fin`. -/
theorem fromFin_fin (i : Fin n) : (fromFin i : Fin n) = i := rfl

/-- `false ↦ 0`, `true ↦ 1` (the order of `finTwoEquiv`, see `toFin_bool`), written out so that
compiled code does not go through the `Equiv`. -/
@[inline]
instance : IndexType Bool 2 where
  toFin b := if b then 1 else 0
  fromFin i := i.1 == 1
  left_inv := by decide
  right_inv := by decide

theorem toFin_bool (b : Bool) : (toFin b : Fin 2) = finTwoEquiv.symm b := by
  revert b; decide

theorem fromFin_bool (i : Fin 2) : (fromFin i : Bool) = finTwoEquiv i := by
  revert i; decide

/-- Product of index types, row-major: `toFin (a, b) = toFin b + nJ * toFin a` and
`fromFin k = (fromFin (k / nJ), fromFin (k % nJ))`.

This is the same order as `finProdFinEquiv` (see `toFin_prod`/`fromFin_prod`, which hold by `rfl`),
but spelled out as `Nat` arithmetic so the compiler inlines it: going through the `Equiv` builds a
structure and applies its `toFun` closure on every access. -/
@[inline]
instance instProd {I J nI nJ} [IndexType I nI] [IndexType J nJ] : IndexType (I × J) (nI * nJ) where
  toFin := fun ab =>
    ⟨(toFin ab.2).1 + nJ * (toFin ab.1).1, (finProdFinEquiv (toFin ab.1, toFin ab.2)).2⟩
  fromFin := fun k => (fromFin k.divNat, fromFin k.modNat)
  toUSize := fun ab => toUSize ab.2 + sizeUSize J * toUSize ab.1
  toUSize_eq := fun h ab => by
    have ha := (toFin ab.1).2
    have hb := (toFin ab.2).2
    have hI : nI < USize.size / 2 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right nI (by omega)) h
    have hJ : nJ < USize.size / 2 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nJ (by omega)) h
    rw [toUSize_eq hI, toUSize_eq hJ, sizeUSize_eq hJ]
    show _ = USize.ofNat ((toFin ab.2).1 + nJ * (toFin ab.1).1)
    simp [Nat.toUSize]
  sizeUSize := sizeUSize I * sizeUSize J
  sizeUSize_eq := fun h => by
    have h0 : 0 < USize.size / 2 := by rcases USize.size_eq with h' | h' <;> rw [h'] <;> decide
    rcases Nat.eq_zero_or_pos nI with hI | hI
    · rw [sizeUSize_eq (I := I) (by omega), hI, Nat.zero_mul]; exact USize.zero_mul
    rcases Nat.eq_zero_or_pos nJ with hJ | hJ
    · rw [sizeUSize_eq (I := J) (by omega), hJ, Nat.mul_zero]; exact USize.mul_zero
    rw [sizeUSize_eq (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right nI hJ) h),
      sizeUSize_eq (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nJ hI) h)]
    simp [Nat.toUSize]
  left_inv := fun ab => by
    change
      (fromFin (finProdFinEquiv.symm (finProdFinEquiv (toFin ab.1, toFin ab.2))).1,
        fromFin (finProdFinEquiv.symm (finProdFinEquiv (toFin ab.1, toFin ab.2))).2) = ab
    rw [Equiv.symm_apply_apply]
    simp
  right_inv := fun i => by
    change finProdFinEquiv (toFin (fromFin (finProdFinEquiv.symm i).1 : I),
      toFin (fromFin (finProdFinEquiv.symm i).2 : J)) = i
    rw [IndexType.toFin_fromFin, IndexType.toFin_fromFin, Equiv.apply_symm_apply]

/-- The product instance's flat index is `finProdFinEquiv` of the factors' indices. -/
theorem toFin_prod {I J nI nJ} [IndexType I nI] [IndexType J nJ] (a : I) (b : J) :
    toFin (a, b) = finProdFinEquiv (toFin a, toFin b) := rfl

/-- The product instance's `fromFin` splits by `finProdFinEquiv.symm`. -/
theorem fromFin_prod {I J nI nJ} [IndexType I nI] [IndexType J nJ] (k : Fin (nI * nJ)) :
    (fromFin k : I × J) =
      (fromFin (finProdFinEquiv.symm k).1, fromFin (finProdFinEquiv.symm k).2) := rfl

/-- Disjoint union, `inl` first: `toFin (inl a) = toFin a`, `toFin (inr b) = m + toFin b`.

Same order as `finSumFinEquiv` (see `toFin_sum`/`fromFin_sum`), written out so that compiled code
does not go through the `Equiv`. -/
@[inline]
instance instSum {α β} [IndexType α m] [IndexType β n] : IndexType (α ⊕ β) (m + n) where
  toFin := fun x =>
    match x with
    | .inl a => ⟨(toFin a).1, by have := (toFin a).2; omega⟩
    | .inr b => ⟨m + (toFin b).1, by have := (toFin b).2; omega⟩
  fromFin := fun i =>
    if h : i.1 < m then .inl (fromFin ⟨i.1, h⟩)
    else .inr (fromFin ⟨i.1 - m, by have := i.2; omega⟩)
  left_inv := fun x => by
    cases x with
    | inl a => simp
    | inr b => simp
  right_inv := fun i => by
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte, IndexType.toFin_fromFin]
    · simp only [h, ↓reduceDIte, IndexType.toFin_fromFin]
      ext; simp; omega

theorem toFin_sum {α β} [IndexType α m] [IndexType β n] (x : α ⊕ β) :
    toFin x = finSumFinEquiv (Sum.map toFin toFin x) := by
  cases x <;> rfl

theorem fromFin_sum {α β} [IndexType α m] [IndexType β n] (i : Fin (m + n)) :
    (fromFin i : α ⊕ β) = Sum.map fromFin fromFin (finSumFinEquiv.symm i) := by
  have h := toFin_sum (fromFin i : α ⊕ β)
  rw [IndexType.toFin_fromFin] at h
  conv_rhs => rw [h, Equiv.symm_apply_apply]
  cases (fromFin i : α ⊕ β) <;> simp

end Instances

end IndexType

end NumLean
