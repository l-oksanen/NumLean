/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Prod
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Storage.HasFlatRepr
public import NumLean.Storage.HasFlatReprLemmas

/-!
# The `HasFlatRepr` instance of products

`X × Y` is stored as the block of `X` followed by the block of `Y`, `nX + nY` scalars: the helpers
`HasFlatRepr.prodToVector`, `prodFromVector`, `prodGetComp`, `prodSetComp`, `prodGet`, `prodSet`,
`prodPush`, `prodBlock` and `prodOfFn` with their lemmas, the instance `HasFlatRepr (X × Y) Ks (nX + nY)`
and `HasDefaultFlatRepr (X × Y) Ks`. It serves the class in `NumLean/Storage/HasFlatRepr.lean`.
-/

@[expose] public section

namespace NumLean

namespace HasFlatRepr

variable {X : Type} {Y : Type} {Ks : Type} {K : Type} {nX nY : Nat}
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [HasFlatRepr Y Ks nY]

def prodToVector (xy : X × Y) : Vector K (nX + nY) :=
  HasFlatRepr.toVector (Ks := Ks) xy.1 ++ HasFlatRepr.toVector (Ks := Ks) xy.2

def prodFromVector (xy : Vector K (nX + nY)) : X × Y :=
  (HasFlatRepr.fromVector (Ks := Ks) (X := X) (Vector.ofFn fun i : Fin nX => xy[i.1]),
   HasFlatRepr.fromVector (Ks := Ks) (X := Y) (Vector.ofFn fun i : Fin nY => xy[nX + i.1]))

def prodGetComp (xy : X × Y) (i : Nat) (h : i < nX + nY) : K :=
  if hi : i < nX then
    HasFlatRepr.getComp (Ks := Ks) xy.1 i hi
  else
    HasFlatRepr.getComp (Ks := Ks) xy.2 (i - nX) (by omega)

theorem prod_getComp_left (xy : X × Y) (i : Nat) (h : i < nX + nY) (hi : i < nX) :
    prodGetComp (Ks := Ks) xy i h = HasFlatRepr.getComp (Ks := Ks) xy.1 i hi := by
  simp [prodGetComp, hi]

theorem prod_getComp_right (xy : X × Y) (i : Nat) (h : i < nX + nY) (hi : ¬ i < nX) :
    prodGetComp (Ks := Ks) xy i h = HasFlatRepr.getComp (Ks := Ks) xy.2 (i - nX) (by omega) := by
  simp [prodGetComp, hi]

def prodSetComp (xy : X × Y) (i : Nat) (k : K) (h : i < nX + nY) : X × Y :=
  if hi : i < nX then
    (HasFlatRepr.setComp (Ks := Ks) xy.1 i k hi, xy.2)
  else
    (xy.1, HasFlatRepr.setComp (Ks := Ks) xy.2 (i - nX) k (by omega))

def prodGet (ks : Ks) (off : Nat) (h : off + (nX + nY) ≤ ArrayType.size ks) : X × Y :=
  (HasFlatRepr.get (X := X) ks off (by omega),
   HasFlatRepr.get (X := Y) ks (off + nX) (by omega))

/-- Write the first component at `off`, then the second at `off + nX`. -/
def prodSet (ks : Ks) (off : Nat) (xy : X × Y) (h : off + (nX + nY) ≤ ArrayType.size ks) : Ks :=
  HasFlatRepr.set (X := Y) (HasFlatRepr.set (X := X) ks off xy.1 (by omega)) (off + nX) xy.2
    (by have := HasFlatRepr.size_set (X := X) ks off xy.1 (by omega); omega)

/-- Push the first component, then the second. -/
def prodPush (ks : Ks) (xy : X × Y) : Ks :=
  HasFlatRepr.push (X := Y) (HasFlatRepr.push (X := X) ks xy.1) xy.2

theorem size_prodPush (ks : Ks) (xy : X × Y) :
    ArrayType.size (prodPush (Ks := Ks) ks xy) = ArrayType.size ks + (nX + nY) := by
  simp only [prodPush, HasFlatRepr.size_push]
  omega

/-- The block extraction used by `ofFn` and `replicate`: component `j` of an element. -/
def prodBlock (xy : X × Y) (j : Fin (nX + nY)) : K :=
  prodGetComp (Ks := Ks) xy j.1 j.2

/-- `n` elements, each stored as a block of `nX + nY` components. -/
def prodOfFn (n : Nat) (f : Fin n → X × Y) : Ks :=
  ArrayType.ofFnBlocks (Ks := Ks) n (nX + nY) f (prodBlock (Ks := Ks))

/-- The construction of the instance `HasFlatRepr (X × Y)` (declared in
`Storage/HasFlatRepr/Instances.lean`). -/
@[instance_reducible] def Internal.prodHasFlatRepr : HasFlatRepr (X × Y) Ks (nX + nY) where
  toVector := prodToVector (Ks := Ks)
  fromVector := prodFromVector (Ks := Ks)
  left_inv := by
    intro xy
    rcases xy with ⟨x, y⟩
    apply Prod.ext
    · change HasFlatRepr.fromVector (Ks := Ks) (X := X)
        (Vector.ofFn fun i : Fin nX => (prodToVector (Ks := Ks) (x, y))[i.1]) = x
      rw [← HasFlatRepr.fromVector_toVector (Ks := Ks) x]
      congr 1
      apply Vector.ext
      intro i hi
      simp [prodToVector]
    · change HasFlatRepr.fromVector (Ks := Ks) (X := Y)
        (Vector.ofFn fun i : Fin nY => (prodToVector (Ks := Ks) (x, y))[nX + i.1]) = y
      rw [← HasFlatRepr.fromVector_toVector (Ks := Ks) y]
      congr 1
      apply Vector.ext
      intro i hi
      simp [prodToVector]
  right_inv := by
    intro xy
    ext i ih
    by_cases h : i < nX
    · simp [prodToVector, prodFromVector, h]
    ·
      rw [prodToVector, Vector.getElem_append_right ih (by omega)]
      simp [prodFromVector]
      have hidx : nX + (i - nX) = i := Nat.add_sub_of_le (Nat.le_of_not_gt h)
      exact getElem_congr rfl hidx (by omega)
  getComp := prodGetComp (Ks := Ks)
  getComp_spec := by
    intro xy i h
    rcases xy with ⟨x, y⟩
    by_cases hi : i < nX
    · simp [prodGetComp, prodToVector, hi, HasFlatRepr.getComp_spec, Vector.getElem_append_left hi]
    · simp [prodGetComp, prodToVector, hi, HasFlatRepr.getComp_spec]
      rw [Vector.getElem_append_right h (by omega)]
  setComp := prodSetComp (Ks := Ks)
  setComp_spec := by
    intro xy i k h
    rcases xy with ⟨x, y⟩
    apply Prod.ext
    · by_cases hi : i < nX
      · dsimp [prodSetComp, prodFromVector]
        simp [hi]
        let v : Vector K nX := Vector.ofFn fun j : Fin nX => ((prodToVector (Ks := Ks) (x, y)).set i k h)[j.1]
        change HasFlatRepr.setComp (Ks := Ks) x i k hi = HasFlatRepr.fromVector (Ks := Ks) v
        apply HasFlatRepr.ext (Ks := Ks)
        intro j hj
        rw [HasFlatRepr.getComp_spec, HasFlatRepr.getComp_spec,
          HasFlatRepr.setComp_spec, HasFlatRepr.toVector_fromVector]
        rw [HasFlatRepr.toVector_fromVector]
        by_cases hji : j = i
        · subst hji
          simp [v]
        · rw [Vector.getElem_set]
          simp [show i ≠ j by omega, v, prodToVector,
            Vector.getElem_append_left hj]
      · dsimp [prodSetComp, prodFromVector]
        simp [hi]
        rw [← HasFlatRepr.fromVector_toVector (Ks := Ks) x]
        congr 1
        apply Vector.ext
        intro j hj
        rw [Vector.getElem_ofFn]
        rw [Vector.getElem_set]
        simp [show i ≠ j by omega]
        simp [prodToVector, Vector.getElem_append_left hj]
    · by_cases hi : i < nX
      · dsimp [prodSetComp, prodFromVector]
        simp [hi]
        rw [← HasFlatRepr.fromVector_toVector (Ks := Ks) y]
        congr 1
        apply Vector.ext
        intro j hj
        rw [Vector.getElem_ofFn]
        rw [Vector.getElem_set]
        simp [show i ≠ nX + j by omega]
        simp [prodToVector]
      · dsimp [prodSetComp, prodFromVector]
        simp [hi]
        let v : Vector K nY :=
          Vector.ofFn fun j : Fin nY => ((prodToVector (Ks := Ks) (x, y)).set i k h)[nX + j.1]
        change HasFlatRepr.setComp (Ks := Ks) y (i - nX) k (by omega) =
          HasFlatRepr.fromVector (Ks := Ks) v
        apply HasFlatRepr.ext (Ks := Ks)
        intro j hj
        rw [HasFlatRepr.getComp_spec, HasFlatRepr.getComp_spec,
          HasFlatRepr.setComp_spec, HasFlatRepr.toVector_fromVector]
        rw [HasFlatRepr.toVector_fromVector]
        change ((HasFlatRepr.toVector (Ks := Ks) y).set (i - nX) k (by omega))[j] = v[j]
        by_cases hji : j = i - nX
        · subst hji
          rw [Vector.getElem_set_self]
          simp [v, prodToVector, show nX + (i - nX) = i by omega]
        · rw [Vector.getElem_set]
          simp [show i - nX ≠ j by omega, v, prodToVector]
          rw [Vector.getElem_set]
          simp [show i ≠ nX + j by omega]
  get := prodGet (Ks := Ks)
  getComp_get_eq_array_get := by
    intro ks off i hoff hi
    by_cases hleft : i < nX
    · rw [prod_getComp_left (Ks := Ks) (prodGet (Ks := Ks) ks off hoff) i hi hleft]
      change HasFlatRepr.getComp (Ks := Ks) (HasFlatRepr.get (X := X) ks off (by omega)) i hleft =
        ArrayType.get ks (off + i) (by grind)
      rw [HasFlatRepr.getComp_get_eq_array_get]
    · rw [prod_getComp_right (Ks := Ks) (prodGet (Ks := Ks) ks off hoff) i hi hleft]
      change HasFlatRepr.getComp (Ks := Ks) (HasFlatRepr.get (X := Y) ks (off + nX) (by omega))
          (i - nX) (by omega) = ArrayType.get ks (off + i) (by grind)
      rw [HasFlatRepr.getComp_get_eq_array_get]
      exact ArrayType.get_congr _ (by omega) _ _
  set := prodSet (Ks := Ks)
  size_set := by
    intro ks off xy hoff
    simp only [prodSet, HasFlatRepr.size_set]
  array_get_set_eq := by
    intro ks off i xy hoff hi
    rcases xy with ⟨x, y⟩
    dsimp [prodSet]
    by_cases hleft : i < off + nX
    · rw [HasFlatRepr.array_get_set_ne (X := Y) _ _ _ _ _ (Or.inl hleft)]
      · rw [HasFlatRepr.array_get_set_eq (X := X) _ _ _ _ _ (And.intro (by omega) (by omega))]
        exact (prod_getComp_left (Ks := Ks) (x, y) (i - off) (by omega) (by omega)).symm
      · have := HasFlatRepr.size_set (X := X) ks off x (by omega)
        omega
    · rw [HasFlatRepr.array_get_set_eq (X := Y) _ _ _ _ _ (And.intro (by omega) (by omega))]
      rw [prod_getComp_right (Ks := Ks) (x, y) (i - off) (by omega) (by omega)]
      congr 1
      omega
  array_get_set_ne := by
    intro ks off i xy hoff hi hi'
    rcases xy with ⟨x, y⟩
    dsimp [prodSet]
    rw [HasFlatRepr.array_get_set_ne (X := Y) _ _ _ _ _ (by omega)]
    · rw [HasFlatRepr.array_get_set_ne (X := X) _ _ _ _ _ (by omega) hi']
    · have := HasFlatRepr.size_set (X := X) ks off x (by omega)
      omega
  push := prodPush (Ks := Ks)
  size_push := size_prodPush (Ks := Ks)
  array_get_push_lt := by
    intro ks xy i hi
    dsimp [prodPush]
    have h1 := HasFlatRepr.size_push (X := X) ks xy.1
    rw [HasFlatRepr.array_get_push_lt (X := Y) _ _ _ (by omega),
      HasFlatRepr.array_get_push_lt (X := X) _ _ _ hi]
  array_get_push_eq := by
    intro ks xy i hi
    dsimp [prodPush]
    have h1 := HasFlatRepr.size_push (X := X) ks xy.1
    by_cases hleft : i < nX
    · rw [HasFlatRepr.array_get_push_lt (X := Y) _ _ _ (by omega),
        HasFlatRepr.array_get_push_eq (X := X) _ _ _ hleft]
      exact (prod_getComp_left (Ks := Ks) xy i hi hleft).symm
    · have := HasFlatRepr.array_get_push_eq (X := Y) (HasFlatRepr.push (X := X) ks xy.1) xy.2
        (i - nX) (by omega)
      rw [prod_getComp_right (Ks := Ks) xy i hi hleft, ← this]
      exact ArrayType.get_congr _ (by omega) _ _
  replicate n xy := prodOfFn (Ks := Ks) n fun _ => xy
  size_replicate := by
    intro n xy
    simp [prodOfFn]
  array_get_replicate := by
    intro n xy i j hi hj
    exact ArrayType.get_ofFnBlocks (Ks := Ks) n (nX + nY) (fun _ => xy)
      (prodBlock (Ks := Ks)) ⟨i, hi⟩ ⟨j, hj⟩ _
  ofFn := prodOfFn (Ks := Ks)
  size_ofFn := by
    intro n f
    simp [prodOfFn]
  array_get_ofFn := by
    intro n f i j hi hj
    exact ArrayType.get_ofFnBlocks (Ks := Ks) n (nX + nY) f
      (prodBlock (Ks := Ks)) ⟨i, hi⟩ ⟨j, hj⟩ _

attribute [local instance] Internal.prodHasFlatRepr

end HasFlatRepr

end NumLean
