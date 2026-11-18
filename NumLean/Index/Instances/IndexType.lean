module

public import NumLean.Index.IndexType
public import NumLean.Mathlib.Data.Nat.Block

/-!
# `IndexType` instances

Instances of `IndexType` for `Empty`, `Unit`, `Fin n`, `Bool`, products `α × β` and sums `α ⊕ β`,
with the conversion lemmas `toFin_bool`/`fromFin_bool`, `toFin_prod`/`fromFin_prod`, `toFin_pair` and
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
  toUSize_eq := fun ab => by
    rw [toUSize_eq, toUSize_eq, sizeUSize_eq]
    show _ = USize.ofNat ((toFin ab.2).1 + nJ * (toFin ab.1).1)
    simp [Nat.toUSize]
  sizeUSize := sizeUSize I * sizeUSize J
  sizeUSize_eq := by
    rw [sizeUSize_eq, sizeUSize_eq]; simp [Nat.toUSize]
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

/-- The flat position of `(a, l)` of an index type `A × L` is `toFin a * nL + toFin l`. -/
theorem toFin_pair {A L : Type _} {nA nL : Nat} [IndexType A nA] [IndexType L nL]
    (a : A) (l : L) :
    (toFin (a, l) : Fin (nA * nL)) =
      ⟨(toFin a).1 * nL + (toFin l).1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin a).2 (toFin l).2⟩ := by
  apply Fin.ext
  simp only [IndexType.toFin_prod, finProdFinEquiv_apply_val]
  have := Nat.mul_comm nL (toFin a).1
  omega

/-- The value of `toFin_pair`. -/
theorem val_toFin_pair {A L : Type _} {nA nL : Nat} [IndexType A nA] [IndexType L nL]
    (a : A) (l : L) : (toFin (a, l) : Fin (nA * nL)).1 = (toFin a).1 * nL + (toFin l).1 :=
  congrArg Fin.val (toFin_pair a l)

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
