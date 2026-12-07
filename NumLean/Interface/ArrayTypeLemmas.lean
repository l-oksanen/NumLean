/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ArrayType

/-!
# Lemmas of `ArrayType`

The theorems about the class `ArrayType` of `NumLean/Interface/ArrayType.lean`, all against the
specification view `toArray`: the laws of the default `ofFnBlocks` (`ArrayType.flatten_block_index`,
`ArrayType.toArray_size_ofFnBlocks_default`, `ArrayType.getElem_toArray_ofFnBlocks_default`), the
injectivity of `toArray` and `ofArray` and extensionality (`ArrayType.ext_toArray`, `ArrayType.ext`),
the sizes of the updates (`ArrayType.size_set`, `ArrayType.size_push`, …) and the elements read after
an update (`ArrayType.get_set_eq`, `ArrayType.get_push`, `ArrayType.get_copyRange`, …). The instance
on `Array K` is in `NumLean/Interface/Host/Internal/Array.lean`.
-/

@[expose] public section

namespace NumLean

universe u w

namespace ArrayType

theorem flatten_block_index {n w : Nat} {α : Type} {K : Type _} (f : Fin n → α)
    (g : α → Fin w → K) (i : Fin n) (j : Fin w) :
    flatten f g ⟨i.val * w + j.val, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 j.2⟩ =
      g (f i) j := by
  have h1 : (i.val * w + j.val) / w = i.val := Nat.mul_add_div_of_lt j.2
  have h2 : (i.val * w + j.val) % w = j.val := Nat.mul_add_mod_of_lt j.2
  simp only [flatten, h1, h2]

/-- The laws of the default `ofFnBlocks` (through `ofFn (n * w)`), for an instance that has
proved `toArray_ofFn`: `toArray_ofFnBlocks_size := ArrayType.toArray_size_ofFnBlocks_default h`. -/
theorem toArray_size_ofFnBlocks_default {Ks : Type u} {K : Type _} {toArray : Ks → Array K}
    {ofFn : (m : Nat) → (Fin m → K) → Ks} (h : ∀ m f, toArray (ofFn m f) = Array.ofFn f)
    (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K) :
    (toArray (ofFn (n * w) (flatten f g))).size = n * w := by
  rw [h]; simp

theorem getElem_toArray_ofFnBlocks_default {Ks : Type u} {K : Type _} {toArray : Ks → Array K}
    {ofFn : (m : Nat) → (Fin m → K) → Ks} (h : ∀ m f, toArray (ofFn m f) = Array.ofFn f)
    (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K) (i : Fin n) (j : Fin w) :
    (toArray (ofFn (n * w) (flatten f g)))[i.val * w + j.val]'(by
      rw [toArray_size_ofFnBlocks_default h]
      exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 j.2) = g (f i) j := by
  simp only [h, Array.getElem_ofFn]
  exact flatten_block_index f g i j


variable {Ks : Type u} {K : Type w} [ArrayType Ks K]

/-! ### The specification view -/

theorem toArray_injective : Function.Injective (toArray : Ks → Array K) := fun xs ys h => by
  rw [← ofArray_toArray xs, h, ofArray_toArray ys]

theorem ofArray_injective : Function.Injective (ofArray : Array K → Ks) := fun a b h => by
  have := congrArg toArray h
  simpa using this

theorem toArray_surjective : Function.Surjective (toArray : Ks → Array K) :=
  fun a => ⟨ofArray a, toArray_ofArray a⟩

theorem ofArray_surjective : Function.Surjective (ofArray : Array K → Ks) :=
  fun xs => ⟨toArray xs, ofArray_toArray xs⟩

theorem toArray_inj {xs ys : Ks} : toArray xs = toArray ys ↔ xs = ys :=
  toArray_injective.eq_iff

theorem ofArray_inj {a b : Array K} : (ofArray a : Ks) = ofArray b ↔ a = b :=
  ofArray_injective.eq_iff

/-- Induction on the specification view. -/
protected theorem ind {motive : Ks → Prop} (h : ∀ a : Array K, motive (ofArray a)) (xs : Ks) :
    motive xs := by
  rw [← ofArray_toArray xs]; exact h _

/-! ### Size -/

@[simp] theorem size_ofArray (a : Array K) : size (ofArray a : Ks) = a.size := by
  rw [size_eq, toArray_ofArray]

@[simp] theorem size_toArray (xs : Ks) : (toArray xs).size = size xs := (size_eq xs).symm

@[simp] theorem getElem_toArray (xs : Ks) (i : Nat) (h : i < (toArray xs).size) :
    (toArray xs)[i] = get xs i (by simpa using h) := (get_eq xs i _).symm

@[simp] theorem size_set (xs : Ks) (i : Nat) (x : K) (h : i < size xs) :
    size (set xs i x h) = size xs := by
  rw [size_eq, toArray_set]; simp

@[simp] theorem size_uset (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) :
    size (uset xs i x h) = size xs := by
  rw [uset_eq]; exact size_set ..

@[simp] theorem size_push (xs : Ks) (x : K) : size (push xs x) = size xs + 1 := by
  rw [size_eq, toArray_push]; simp

@[simp] theorem size_pop (xs : Ks) : size (pop xs) = size xs - 1 := by
  rw [size_eq, toArray_pop]; simp

@[simp] theorem size_append (xs ys : Ks) : size (append xs ys) = size xs + size ys := by
  rw [size_eq, toArray_append]; simp

@[simp] theorem size_swap (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) :
    size (swap xs i j hi hj) = size xs := by
  rw [size_eq, toArray_swap]; simp

@[simp] theorem size_replicate (m : Nat) (x : K) : size (replicate (Ks := Ks) m x) = m := by
  rw [size_eq, toArray_replicate]; simp

@[simp] theorem size_emptyWithCapacity (c : Nat) : size (emptyWithCapacity (Ks := Ks) c) = 0 := by
  rw [size_eq, toArray_emptyWithCapacity]; rfl

@[simp] theorem size_reserve (xs : Ks) (m : Nat) : size (reserve xs m) = size xs := by
  rw [size_eq, toArray_reserve, size_eq]

@[simp] theorem size_copyRange (src : Ks) (srcOff : Nat) (dst : Ks) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ size src) (hdst : dstOff + len ≤ size dst) :
    size (copyRange src srcOff dst dstOff len hsrc hdst) = size dst := by
  rw [size_eq, toArray_copyRange]
  simp only [Array.size_append, Array.size_extract, size_toArray]
  omega

@[simp] theorem size_ofFn (m : Nat) (f : Fin m → K) : size (ofFn (Ks := Ks) m f) = m := by
  rw [size_eq, toArray_ofFn]; simp

@[simp] theorem size_ofFnBlocks (n w : Nat) {α : Type} (f : Fin n → α)
    (g : α → Fin w → K) : size (ofFnBlocks (Ks := Ks) n w f g) = n * w := by
  rw [size_eq, toArray_ofFnBlocks_size]

/-! ### Extensionality -/

theorem ext_toArray {xs ys : Ks} (h : toArray xs = toArray ys) : xs = ys := toArray_injective h

@[simp] theorem reserve_eq_self (xs : Ks) (m : Nat) : reserve xs m = xs :=
  ext_toArray (toArray_reserve xs m)

@[simp] theorem get_reserve (xs : Ks) (m i : Nat) (h : i < size (reserve xs m)) :
    get (reserve xs m) i h = get xs i (by simpa using h) := by
  simp

/-- Storages with the same size and the same elements are equal. -/
@[ext (iff := false)] theorem ext {xs ys : Ks} (hs : size xs = size ys)
    (h : ∀ (i : Nat) (hi : i < size xs), get xs i hi = get ys i (hs ▸ hi)) : xs = ys := by
  apply toArray_injective
  apply Array.ext
  · simpa using hs
  · intro i h₁ h₂
    simp only [getElem_toArray]
    exact h i (by simpa using h₁)

/-! ### Reading and writing

The proofs read an element through a known value of `toArray`, since rewriting `toArray xs` inside
`(toArray xs)[i]` is a dependent rewrite. -/

/-- Read through an equation for the specification view. -/
theorem get_eq_of_toArray {xs : Ks} {a : Array K} (ha : toArray xs = a) (i : Nat)
    (h : i < size xs) (hi : i < a.size) : get xs i h = a[i] := by
  subst ha; exact get_eq xs i h

/-- Equal storages have equal elements. -/
theorem get_of_eq {xs ys : Ks} (e : xs = ys) (i : Nat) (h : i < size xs) (h' : i < size ys) :
    get xs i h = get ys i h' := by
  subst e; rfl

@[simp] theorem get_set_eq (xs : Ks) (i : Nat) (x : K) (h : i < size xs)
    (h' : i < size (set xs i x h)) : get (set xs i x h) i h' = x := by
  rw [get_eq_of_toArray (toArray_set xs i x h) i h' (by simpa using h)]
  simp

theorem get_set_ne (xs : Ks) (i j : Nat) (x : K) (h : i < size xs) (hij : i ≠ j)
    (hj : j < size (set xs i x h)) :
    get (set xs i x h) j hj = get xs j (by simpa using hj) := by
  rw [get_eq_of_toArray (toArray_set xs i x h) j hj (by simpa using hj),
    Array.getElem_set_ne _ (by simpa using hj) hij, getElem_toArray]

@[simp] theorem uget_uset_eq (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs)
    (h' : i.toNat < size (uset xs i x h)) : uget (uset xs i x h) i h' = x := by
  rw [uget_eq, get_of_eq (uset_eq xs i x h) _ h' (by simpa using h)]
  exact get_set_eq ..

theorem uget_uset_ne (xs : Ks) (i j : USize) (x : K) (h : i.toNat < size xs) (hij : i ≠ j)
    (hj : j.toNat < size (uset xs i x h)) :
    uget (uset xs i x h) j hj = uget xs j (by simpa using hj) := by
  rw [uget_eq, uget_eq, get_of_eq (uset_eq xs i x h) _ hj (by simpa using hj)]
  exact get_set_ne _ _ _ _ _ (fun e => hij (USize.toNat_inj.mp e)) _

theorem get_set (xs : Ks) (i j : Nat) (x : K) (h : i < size xs) (hj : j < size (set xs i x h)) :
    get (set xs i x h) j hj = if i = j then x else get xs j (by simpa using hj) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, get_set_ne _ _ _ _ _ hij]

theorem get_push (xs : Ks) (x : K) (i : Nat) (h : i < size (push xs x)) :
    get (push xs x) i h = if hi : i < size xs then get xs i hi else x := by
  rw [get_eq_of_toArray (toArray_push xs x) i h (by simpa using h)]
  simp [Array.getElem_push]

theorem get_push_lt (xs : Ks) (x : K) {i : Nat} (hi : i < size xs) (h : i < size (push xs x)) :
    get (push xs x) i h = get xs i hi := by
  rw [get_push]; simp [hi]

@[simp] theorem get_push_eq (xs : Ks) (x : K) (h : size xs < size (push xs x)) :
    get (push xs x) (size xs) h = x := by
  rw [get_push]; simp

theorem get_pop (xs : Ks) {i : Nat} (h : i < size (pop xs)) :
    get (pop xs) i h = get xs i (by simp at h; omega) := by
  rw [get_eq_of_toArray (toArray_pop xs) i h (by simpa using h)]
  simp

theorem get_append_left (xs ys : Ks) {i : Nat} (hi : i < size xs) (h : i < size (append xs ys)) :
    get (append xs ys) i h = get xs i hi := by
  rw [get_eq_of_toArray (toArray_append xs ys) i h (by simpa using h),
    Array.getElem_append_left (by simpa using hi)]
  simp

theorem get_append_right (xs ys : Ks) {i : Nat} (hi : size xs ≤ i) (h : i < size (append xs ys)) :
    get (append xs ys) i h = get ys (i - size xs) (by simp at h; omega) := by
  rw [get_eq_of_toArray (toArray_append xs ys) i h (by simpa using h),
    Array.getElem_append_right (by simpa using hi)]
  simp

/-- Element `i` of `copyRange`: element `i - dstOff + srcOff` of `src` inside the copied run,
element `i` of `dst` outside. -/
theorem get_copyRange (src : Ks) (srcOff : Nat) (dst : Ks) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ size src) (hdst : dstOff + len ≤ size dst) (i : Nat)
    (h : i < size (copyRange src srcOff dst dstOff len hsrc hdst)) :
    get (copyRange src srcOff dst dstOff len hsrc hdst) i h =
      if hi : dstOff ≤ i ∧ i < dstOff + len then get src (i - dstOff + srcOff) (by omega)
      else get dst i (by simpa using h) := by
  rw [get_eq_of_toArray (toArray_copyRange src srcOff dst dstOff len hsrc hdst) i h
    (by simp at h ⊢; omega)]
  simp only [Array.getElem_append, Array.getElem_extract, Array.size_extract, Array.size_append,
    size_toArray]
  have e₁ : min dstOff (size dst) = dstOff := Nat.min_eq_left (by omega)
  have e₂ : min (srcOff + len) (size src) = srcOff + len := Nat.min_eq_left hsrc
  simp only [e₁, e₂, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left, getElem_toArray]
  split <;> split <;> (try split) <;> first | omega | (congr 1 <;> omega)

theorem get_swap (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) (k : Nat)
    (hk : k < size (swap xs i j hi hj)) :
    get (swap xs i j hi hj) k hk =
      if k = i then get xs j hj else if k = j then get xs i hi else get xs k (by simpa using hk) := by
  rw [get_eq_of_toArray (toArray_swap xs i j hi hj) k hk (by simpa using hk), Array.getElem_swap]
  simp

@[simp] theorem get_swap_left (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs)
    (hk : i < size (swap xs i j hi hj)) : get (swap xs i j hi hj) i hk = get xs j hj := by
  rw [get_swap]; simp

theorem get_swap_right (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs)
    (hk : j < size (swap xs i j hi hj)) : get (swap xs i j hi hj) j hk = get xs i hi := by
  rw [get_swap]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem get_swap_ne (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) {k : Nat}
    (hki : k ≠ i) (hkj : k ≠ j) (hk : k < size (swap xs i j hi hj)) :
    get (swap xs i j hi hj) k hk = get xs k (by simpa using hk) := by
  rw [get_swap]; simp [hki, hkj]

@[simp] theorem get_replicate (m : Nat) (x : K) (i : Nat) (h : i < size (replicate (Ks := Ks) m x)) :
    get (replicate (Ks := Ks) m x) i h = x := by
  rw [get_eq_of_toArray (toArray_replicate m x) i h (by simpa using h)]
  simp

@[simp] theorem get_ofFn (m : Nat) (f : Fin m → K) (i : Nat) (h : i < size (ofFn (Ks := Ks) m f)) :
    get (ofFn (Ks := Ks) m f) i h = f ⟨i, by simpa using h⟩ := by
  rw [get_eq_of_toArray (toArray_ofFn m f) i h (by simpa using h)]
  simp

@[simp] theorem get_ofArray (a : Array K) (i : Nat) (h : i < size (ofArray a : Ks)) :
    get (ofArray a : Ks) i h = a[i]'(by simpa using h) :=
  get_eq_of_toArray (toArray_ofArray a) i h _

theorem get_ofFnBlocks (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K)
    (i : Fin n) (j : Fin w) (h : i.val * w + j.val < size (ofFnBlocks (Ks := Ks) n w f g)) :
    get (ofFnBlocks (Ks := Ks) n w f g) (i.val * w + j.val) h = g (f i) j := by
  rw [get_eq]; exact getElem_toArray_ofFnBlocks n w f g i j

/-- `get` only depends on the index, not on the bound proof or the representation of the index. -/
theorem get_congr (xs : Ks) {i j : Nat} (hij : i = j) (hi : i < size xs) (hj : j < size xs) :
    get xs i hi = get xs j hj := by
  subst hij; rfl

end ArrayType

end NumLean
