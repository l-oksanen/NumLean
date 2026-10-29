module

public import NumLean.Interfaces.ArrayType
public import NumLean.Tactic.TBounds

@[expose] public section

namespace NumLean

namespace HasFlatRepr

/-! Bounds of the `get`/`set` laws below, named so that the statements carry no `by` blocks. `t` is
the size of the storage after the operation, `s` the size before. -/

theorem add_lt_of_le_of_lt {off i nX s : Nat} (hoff : off + nX ≤ s) (hi : i < nX) :
    off + i < s := by omega

theorem sub_lt_of_mem_block {off i nX : Nat} (hi : off ≤ i ∧ i < off + nX) : i - off < nX := by
  omega

theorem lt_of_size_eq {i s t : Nat} (hs : t = s) (hi : i < s) : i < t := by omega

theorem lt_of_mem_block {off i nX s t : Nat} (hs : t = s) (hoff : off + nX ≤ s)
    (hi : off ≤ i ∧ i < off + nX) : i < t := by omega

theorem lt_of_lt_add {i nX s t : Nat} (hs : t = s + nX) (hi : i < s) : i < t := by omega

theorem add_lt_of_size_eq {i nX s t : Nat} (hs : t = s + nX) (hi : i < nX) : s + i < t := by
  omega

theorem block_add_lt {i j n nX t : Nat} (hs : t = n * nX) (hi : i < n) (hj : j < nX) :
    i * nX + j < t := by
  subst hs
  exact Nat.mul_add_lt_mul_of_lt_of_lt_right hi hj

theorem block_add_le {i n nX t : Nat} (hs : t = n * nX) (hi : i < n) : i * nX + nX ≤ t := by
  subst hs
  have := Nat.mul_le_mul_right nX hi
  rw [Nat.succ_mul] at this
  exact this

theorem block_lt_of_le {i j n nX s : Nat} (hxs : s = n * nX) (hi : i * nX + nX ≤ n * nX)
    (hj : j < nX) : i * nX + j < s := by omega

end HasFlatRepr

/-- Type `X` has a flat scalar representation stored in the array type `Ks`.

It combines the specification-level vector equivalence with operations for reading and writing
packed scalar storage. `Ks` is unsized: the offsets of `get`/`set` are bounded by
`ArrayType.size`, and the laws about sizes are fields. -/
class HasFlatRepr (X : Type u) (Ks : Type v) (nX : outParam Nat)
    {K : outParam (Type w)} [ArrayType Ks K] where

  /-- Specification-level conversion to a fixed-size scalar vector. -/
  toVector : X → Vector K nX
  /-- Specification-level conversion from a fixed-size scalar vector. -/
  fromVector : Vector K nX → X

  left_inv : Function.LeftInverse fromVector toVector
  right_inv : Function.RightInverse fromVector toVector

  /-- Scalar coordinate projection of an `X`. -/
  getComp (x : X) (i : Nat) (h : i < nX) : K
  getComp_spec (x : X) (i : Nat) (h : i < nX) :
    getComp x i h = (toVector x)[i]

  setComp (x : X) (i : Nat) (xi : K) (h : i < nX) : X
  setComp_spec (x : X) (i : Nat) (xi : K) (h : i < nX) :
    setComp x i xi h = fromVector ((toVector x).set i xi h)

  /-- Read `X` from `ks` starting at scalar offset `off`. -/
  get (ks : Ks) (off : Nat) (h : off + nX ≤ ArrayType.size ks) : X
  getComp_get_eq_array_get (ks : Ks) (off i : Nat)
      (hoff : off + nX ≤ ArrayType.size ks) (hi : i < nX) :
    getComp (get ks off hoff) i hi =
      ArrayType.get ks (off + i) (HasFlatRepr.add_lt_of_le_of_lt hoff hi)

  /-- Write `x` into `ks` starting at scalar offset `off`. -/
  set (ks : Ks) (off : Nat) (x : X) (h : off + nX ≤ ArrayType.size ks) : Ks
  size_set (ks : Ks) (off : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks) :
    ArrayType.size (set ks off x hoff) = ArrayType.size ks
  array_get_set_eq (ks : Ks) (off i : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks)
      (hi : off ≤ i ∧ i < off + nX) :
    ArrayType.get (set ks off x hoff) i
        (HasFlatRepr.lt_of_mem_block (size_set ks off x hoff) hoff hi) =
      getComp x (i - off) (HasFlatRepr.sub_lt_of_mem_block hi)
  array_get_set_ne (ks : Ks) (off i : Nat) (x : X) (hoff : off + nX ≤ ArrayType.size ks)
      (hi : i < off ∨ off + nX ≤ i) (hi' : i < ArrayType.size ks) :
    ArrayType.get (set ks off x hoff) i (HasFlatRepr.lt_of_size_eq (size_set ks off x hoff) hi') =
      ArrayType.get ks i hi'

  /-- Append `x` to the end of `ks` as one contiguous `X` block. -/
  push (ks : Ks) (x : X) : Ks
  size_push (ks : Ks) (x : X) : ArrayType.size (push ks x) = ArrayType.size ks + nX
  array_get_push_lt (ks : Ks) (x : X) (i : Nat) (hi : i < ArrayType.size ks) :
    ArrayType.get (push ks x) i (HasFlatRepr.lt_of_lt_add (size_push ks x) hi) =
      ArrayType.get ks i hi
  array_get_push_eq (ks : Ks) (x : X) (i : Nat) (hi : i < nX) :
    ArrayType.get (push ks x) (ArrayType.size ks + i)
        (HasFlatRepr.add_lt_of_size_eq (size_push ks x) hi) =
      getComp x i hi

  /-- `n` copies of `x`, without a fill. -/
  replicate (n : Nat) (x : X) : Ks
  size_replicate (n : Nat) (x : X) : ArrayType.size (replicate n x) = n * nX
  array_get_replicate (n : Nat) (x : X) (i j : Nat) (hi : i < n) (hj : j < nX) :
    ArrayType.get (replicate n x) (i * nX + j)
        (HasFlatRepr.block_add_lt (size_replicate n x) hi hj) =
      getComp x j hj

  /-- The storage of `f 0, …, f (n - 1)`, built without a fill. `f i` is evaluated once per
  element and nothing is written twice; composite instances use `ArrayType.ofFnBlocks`. -/
  ofFn (n : Nat) (f : Fin n → X) : Ks
  size_ofFn (n : Nat) (f : Fin n → X) : ArrayType.size (ofFn n f) = n * nX
  array_get_ofFn (n : Nat) (f : Fin n → X) (i j : Nat) (hi : i < n) (hj : j < nX) :
    ArrayType.get (ofFn n f) (i * nX + j) (HasFlatRepr.block_add_lt (size_ofFn n f) hi hj) =
      getComp (f ⟨i, hi⟩) j hj

/-- The default flat storage for `X`. -/
class HasDefaultFlatRepr (X : Type u) (Ks : outParam (Type v))

namespace HasFlatRepr

variable {X : Type u} {Ks : Type v} {K : Type w} {nX : Nat}
  [ArrayType Ks K] [HasFlatRepr X Ks nX]

attribute [simp]
  getComp_get_eq_array_get
  size_set
  array_get_set_eq
  array_get_set_ne
  size_push
  array_get_push_lt
  array_get_push_eq
  size_replicate
  array_get_replicate
  size_ofFn
  array_get_ofFn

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
  by_cases hnX : nX = 0
  · simp [hnX, hxs] at hk
  · have hnXpos : 0 < nX := Nat.pos_of_ne_zero hnX
    have hi : k / nX < n := by
      rw [Nat.div_lt_iff_lt_mul hnXpos]
      rw [hxs] at hk
      simpa [Nat.mul_comm] using hk
    have hj : k % nX < nX := Nat.mod_lt k hnXpos
    have hblock : (k / nX) * nX + nX ≤ n * nX := by
      tbounds
    have hk' : (k / nX) * nX + k % nX = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k nX
    have := h (k / nX) (k % nX) hblock hj
    rw [ArrayType.get_congr xs hk'.symm hk,
      ArrayType.get_congr ys hk'.symm (hxs.trans hys.symm ▸ hk)]
    exact this

@[simp]
theorem getComp_setComp_eq (x : X) (i : Nat) (xi : K) (h : i < nX) :
    HasFlatRepr.getComp (Ks := Ks) (HasFlatRepr.setComp (Ks := Ks) x i xi h) i h = xi := by
  rw [HasFlatRepr.getComp_spec, HasFlatRepr.setComp_spec, HasFlatRepr.toVector_fromVector]
  exact Vector.getElem_set_self h

@[simp]
theorem getComp_setComp_neq (x : X) (i j : Nat) (xi : K) (hi : i < nX) (hj : j < nX)
    (h : i ≠ j) :
    HasFlatRepr.getComp (Ks := Ks) (HasFlatRepr.setComp (Ks := Ks) x i xi hi) j hj =
      HasFlatRepr.getComp (Ks := Ks) x j hj := by
  rw [HasFlatRepr.getComp_spec, HasFlatRepr.setComp_spec, HasFlatRepr.toVector_fromVector,
    HasFlatRepr.getComp_spec]
  rw [Vector.getElem_set hi hj]
  simp [h]

/-- A scalar is stored as itself, one element at a time. -/
@[inline] instance {R : Type u} {Rs : Type v} [ArrayType Rs R] : HasFlatRepr R Rs 1 where
  toVector x := #v[x]
  fromVector x := x[0]
  left_inv := by intro _; simp
  right_inv := by intro _; simp; ext <;> grind
  getComp x _ _ := x
  getComp_spec := by intros; simp
  setComp _ _ x _ := x
  setComp_spec := by intros; simp; grind
  get xs i h := ArrayType.get xs i (by omega)
  getComp_get_eq_array_get := by
    intros _ _ i; intros
    have h : i = 0 := by grind
    subst h
    exact ArrayType.get_congr _ (by omega) _ _
  set xs off x h := ArrayType.set xs off x (by omega)
  size_set := by intros; simp
  array_get_set_eq := by
    intro xs off i x hoff hi
    have hioff : i = off := by grind
    subst hioff
    simp
  array_get_set_ne := by
    intro xs off i x hoff hi hi'
    have hne : off ≠ i := by
      intro h
      omega
    exact ArrayType.get_set_ne _ _ _ _ _ hne _
  push xs x := ArrayType.push xs x
  size_push := by intros; simp
  array_get_push_lt := by
    intro xs x i hi
    exact ArrayType.get_push_lt _ _ hi _
  array_get_push_eq := by
    intro xs x i hi
    have hi0 : i = 0 := by grind
    subst hi0
    exact ArrayType.get_push_eq _ _ _
  replicate n x := ArrayType.replicate n x
  size_replicate := by intros; simp
  array_get_replicate := by intros; simp
  ofFn n f := ArrayType.ofFn n f
  size_ofFn := by intros; simp
  array_get_ofFn := by
    intro n f i j hi hj
    have hj0 : j = 0 := by grind
    subst hj0
    simp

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
  block_add_le (size_replicate n x) hi

theorem block_le_size_ofFn (n : Nat) (f : Fin n → X) {i : Nat} (hi : i < n) :
    i * nX + nX ≤ ArrayType.size (ofFn (Ks := Ks) n f) :=
  block_add_le (size_ofFn n f) hi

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
  all_goals grind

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
