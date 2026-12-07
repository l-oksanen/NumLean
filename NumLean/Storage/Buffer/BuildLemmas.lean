/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer.Build

/-!
# Lemmas of the `Buffer` construction

The laws of the operations of `NumLean/Storage/Buffer/Build.lean`: `uninit_ext` and `size_toUninit`,
the sizes and elements of the filled buffers (`size_ofFnInPlace`, `get_ofFnInPlace`,
`toArray_ofFnInPlace`, `size_ofFn`, `get_ofFn`, `toArray_ofFn`, `get_ofUFn`, `get_replicateInPlace`),
of the maps (`get_mapIdxInPlace`, `get_mapInPlace`, `get_zipWithInPlace`, `get_map`, `get_zipWith`),
of `replicate` (`toArray_replicate`, `replicateInPlace_eq`) and of the block-wise construction
(`get_ofFnBlocksInPlace_flatten`, `get_ofFnBlocks`, `toArray_ofFnBlocks`).
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

open NumLean.Buffer.Lemmas
variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-! ### Uninitialised buffers -/

/-- Two uninitialised buffers of the same size are equal: their elements are all `()`. -/
theorem Lemmas.uninit_ext {xs ys : Buffer (Uninitialized n)} (h : xs.size = ys.size) : xs = ys :=
  ext_get h fun _ _ _ => rfl

@[simp] theorem Lemmas.size_toUninit (xs : Buffer K) : xs.toUninit.size = xs.size := by
  induction xs using Buffer.Lemmas.ind with | _ bs => rfl

/-! #### Laws -/

@[simp] theorem Lemmas.size_ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) : (ofFnInPlace xs f h).size = m :=
  size_ofFnInPlaceGen ..

@[simp] theorem Lemmas.get_ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) (i : Nat) (hi : i < (ofFnInPlace xs f h).size) :
    (ofFnInPlace xs f h).get i hi = f ⟨i, by simpa using hi⟩ :=
  get_ofFnInPlaceGen _ _ _ (fun _ _ => rfl) _ _ _

theorem Lemmas.toArray_ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) : (ofFnInPlace xs f h).toArray = Array.ofFn f := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp

section OfUFnInPlace

variable (xs : Buffer (Uninitialized n)) {m : Nat} (f : (i : USize) → i.toNat < m → K)
  (h : xs.size = m)

@[simp] theorem Lemmas.size_ofUFnInPlace : (ofUFnInPlace xs f h).size = m :=
  size_ofFnInPlaceGen ..

@[simp] theorem Lemmas.get_ofUFnInPlace (i : USize)
    (hi : i.toNat < (ofUFnInPlace xs f h).size) :
    (ofUFnInPlace xs f h).get i.toNat hi = f i (by simpa using hi) := by
  refine (get_ofFnInPlaceGen _ _ _ (fun j hj => by congr 1; exact (USize.ofNat_toNat (x := j)).symm)
    _ _ _).trans ?_
  congr 1; exact USize.ofNat_toNat (x := i)

end OfUFnInPlace

@[simp] theorem Lemmas.size_ofFn (m : Nat) (f : Fin m → K) : (ofFn m f).size = m :=
  size_ofFnInPlace ..

@[simp] theorem Lemmas.get_ofFn (m : Nat) (f : Fin m → K) (i : Nat) (hi : i < (ofFn m f).size) :
    (ofFn m f).get i hi = f ⟨i, by simpa using hi⟩ :=
  get_ofFnInPlace ..

theorem Lemmas.toArray_ofFn (m : Nat) (f : Fin m → K) : (ofFn m f).toArray = Array.ofFn f :=
  toArray_ofFnInPlace ..

section OfUFn

variable (m : Nat) (f : (i : USize) → i.toNat < m → K)

@[simp] theorem Lemmas.size_ofUFn : (ofUFn m f).size = m :=
  size_ofUFnInPlace ..

@[simp] theorem Lemmas.get_ofUFn (i : USize) (hi : i.toNat < (ofUFn m f).size) :
    (ofUFn m f).get i.toNat hi = f i (by simpa using hi) :=
  get_ofUFnInPlace ..

end OfUFn

@[simp] theorem Lemmas.size_replicateInPlace (xs : Buffer (Uninitialized n)) (x : K) :
    (replicateInPlace xs x).size = xs.size :=
  size_ofFnInPlace ..

@[simp] theorem Lemmas.get_replicateInPlace (xs : Buffer (Uninitialized n)) (x : K) (i : Nat)
    (hi : i < (replicateInPlace xs x).size) : (replicateInPlace xs x).get i hi = x :=
  get_ofFnInPlace ..

/-! ### Element-wise maps that reuse the memory -/

section MapInPlace

variable {L : Type} [ByteRepr L n]

@[simp] theorem Lemmas.size_mapIdxInPlace (xs : Buffer K) (f : Fin xs.size → K → L) :
    (mapIdxInPlace xs f).size = xs.size :=
  size_mapIdxInPlaceGen ..

@[simp] theorem Lemmas.get_mapIdxInPlace (xs : Buffer K) (f : Fin xs.size → K → L) (i : Nat)
    (hi : i < (mapIdxInPlace xs f).size) :
    (mapIdxInPlace xs f).get i hi = f ⟨i, by simpa using hi⟩ (xs.get i (by simpa using hi)) :=
  get_mapIdxInPlaceGen ..

@[simp] theorem Lemmas.size_mapUIdxInPlace (xs : Buffer K) (f : (i : USize) → i.toNat < xs.size → K → L) :
    (mapUIdxInPlace xs f).size = xs.size :=
  size_mapIdxInPlaceGen ..

@[simp] theorem Lemmas.get_mapUIdxInPlace (xs : Buffer K) (f : (i : USize) → i.toNat < xs.size → K → L)
    (i : USize) (hi : i.toNat < (mapUIdxInPlace xs f).size) :
    (mapUIdxInPlace xs f).get i.toNat hi = f i (by simpa using hi) (xs.get i.toNat (by simpa using hi)) :=
  (get_mapIdxInPlaceGen ..).trans (by congr 1; exact USize.ofNat_toNat)

@[simp] theorem Lemmas.size_mapInPlace (f : K → L) (xs : Buffer K) : (mapInPlace f xs).size = xs.size :=
  size_mapUIdxInPlace ..

@[simp] theorem Lemmas.get_mapInPlace (f : K → L) (xs : Buffer K) (i : Nat)
    (hi : i < (mapInPlace f xs).size) :
    (mapInPlace f xs).get i hi = f (xs.get i (by simpa using hi)) := by
  unfold mapInPlace mapUIdxInPlace
  exact get_mapIdxInPlaceGen xs _ _ _ _ i hi

@[simp] theorem Lemmas.size_zipWithInPlace {K' : Type} {n' : Nat} [ByteRepr K' n'] [NeZero n']
    (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') (h : ys.size = xs.size) :
    (zipWithInPlace f xs ys h).size = xs.size :=
  size_mapIdxInPlaceGen ..

@[simp] theorem Lemmas.get_zipWithInPlace {K' : Type} {n' : Nat} [ByteRepr K' n'] [NeZero n']
    (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') (h : ys.size = xs.size) (i : Nat)
    (hi : i < (zipWithInPlace f xs ys h).size) :
    (zipWithInPlace f xs ys h).get i hi =
      f (xs.get i (by simpa using hi)) (ys.get i (by rw [h]; simpa using hi)) := by
  unfold zipWithInPlace
  exact get_mapIdxInPlaceGen xs _ _ _ _ i hi

end MapInPlace

@[simp] theorem Lemmas.size_map {L : Type} {nL : Nat} [ByteRepr L nL] [NeZero nL] (f : K → L)
    (xs : Buffer K) : (map f xs).size = xs.size :=
  size_ofFnInPlaceGen ..

@[simp] theorem Lemmas.get_map {L : Type} {nL : Nat} [ByteRepr L nL] [NeZero nL] (f : K → L)
    (xs : Buffer K) (i : Nat) (hi : i < (map f xs).size) :
    (map f xs).get i hi = f (xs.get i (by simpa using hi)) :=
  get_ofFnInPlaceGen _ _ _ (fun _ _ => by rw [uget_eq_get]) _ _ _

@[simp] theorem Lemmas.size_zipWith {K' L : Type} {n' nL : Nat} [ByteRepr K' n'] [NeZero n']
    [ByteRepr L nL] [NeZero nL] (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') :
    (zipWith f xs ys).size = min xs.size ys.size :=
  size_ofFnInPlaceGen ..

@[simp] theorem Lemmas.get_zipWith {K' L : Type} {n' nL : Nat} [ByteRepr K' n'] [NeZero n']
    [ByteRepr L nL] [NeZero nL] (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') (i : Nat)
    (hi : i < (zipWith f xs ys).size) :
    (zipWith f xs ys).get i hi =
      f (xs.get i (by simp at hi; omega)) (ys.get i (by simp at hi; omega)) :=
  get_ofFnInPlaceGen _ _ _ (fun _ _ => by rw [uget_eq_get, uget_eq_get]) _ _ _

@[simp] theorem Lemmas.size_replicate (m : Nat) (x : K) : (replicate m x).size = m := by
  unfold replicate replicateMany
  split
  · simp
  · split
    · simp [Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]
    · split
      · simp
      · exact (replicateBlocks_spec m x).1

@[simp] theorem Lemmas.get_replicate (m : Nat) (x : K) {i : Nat} (h : i < (replicate m x).size) :
    (replicate m x).get i h = x := by
  unfold replicate replicateMany at h ⊢
  split
  · exact get_replicateInPlace ..
  · split
    · next hz => exact get_zeros_of_zeroEncoded x hz m i _
    · split
      · exact get_replicateInPlace ..
      · exact (replicateBlocks_spec m x).2 _ _

theorem Lemmas.toArray_replicate (m : Nat) (x : K) : (replicate m x).toArray = Array.replicate m x := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp

theorem Lemmas.replicateInPlace_eq (xs : Buffer (Uninitialized n)) (x : K) :
    replicateInPlace xs x = replicate xs.size x := by
  apply Buffer.Lemmas.ext
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp only [getElem_toArray, get_replicate, get_replicateInPlace]

/-! #### Laws -/

@[simp] theorem Lemmas.size_ofFnBlocksInPlace (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) :
    (ofFnBlocksInPlace xs f g h).size = m * w := by
  induction xs using Buffer.Lemmas.ind with | _ bs => exact size_ofFnBlocksBytes f g bs h

theorem Lemmas.get_ofFnBlocksInPlace_flatten (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) (e : Nat)
    (he : e < (ofFnBlocksInPlace xs f g h).size) :
    (ofFnBlocksInPlace xs f g h).get e he = ArrayType.flatten f g ⟨e, by simpa using he⟩ := by
  induction xs using Buffer.Lemmas.ind with | _ bs => exact get_ofFnBlocksBytes f g bs h e _ he

@[simp] theorem Lemmas.get_ofFnBlocksInPlace (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) (i : Fin m) (j : Fin w)
    (hij : i.val * w + j.val < (ofFnBlocksInPlace xs f g h).size) :
    (ofFnBlocksInPlace xs f g h).get (i.val * w + j.val) hij = g (f i) j :=
  (get_ofFnBlocksInPlace_flatten ..).trans (ArrayType.flatten_block_index f g i j)

theorem Lemmas.toArray_ofFnBlocksInPlace (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) :
    (ofFnBlocksInPlace xs f g h).toArray = Array.ofFn (ArrayType.flatten f g) := by
  apply Array.ext
  · simp
  · intro e h₁ h₂
    rw [getElem_toArray, get_ofFnBlocksInPlace_flatten, Array.getElem_ofFn]

@[simp] theorem Lemmas.size_ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K) :
    (ofFnBlocks m w f g).size = m * w :=
  size_ofFnBlocksInPlace ..

@[simp] theorem Lemmas.get_ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K)
    (i : Fin m) (j : Fin w) (h : i.val * w + j.val < (ofFnBlocks m w f g).size) :
    (ofFnBlocks m w f g).get (i.val * w + j.val) h = g (f i) j :=
  get_ofFnBlocksInPlace ..

/-- Element `k` of `ofFnBlocks m w f g` is `g (f (k / w)) (k % w)`. -/
theorem Lemmas.toArray_ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K) :
    (ofFnBlocks m w f g).toArray = Array.ofFn (ArrayType.flatten f g) :=
  toArray_ofFnBlocksInPlace ..

end Buffer

end NumLean
