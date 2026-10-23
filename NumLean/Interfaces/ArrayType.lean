module

@[expose] public section

/-!
# `ArrayType`: unsized array storage

`ArrayType Ks K` says that `Ks` stores a sequence of elements of `K`. The storage is *unsized*: a
value `xs : Ks` has a `size xs : Nat`, a Prop-level fact, never a type index; indices carry bound
proofs (`get xs i (h : i < size xs)`, `uget xs (i : USize) (h : i.toNat < size xs)`). Sizes that
must be stable are stated on `Tensor`, where the size is in the type.

The laws are part of the class: they are about moving elements around, not about arithmetic, and
hold for every element type. They are stated against the specification view
`toArray : Ks → Array K`, which together with `ofArray` is a bijection (`toArray_ofArray`,
`ofArray_toArray`), so two storages are equal when their `toArray`s are (`ArrayType.ext_toArray`).
Instances: `Array K` (the specification storage, used at `ℝ` and `ℂ`) here, `Buffer K` for every
`ByteRepr K` in `NumLean.Data.Buffer`.

The operations are the ones that have a fast `USize`/in-place implementation in `Buffer`: `get`,
`uget`, `set`, `uset`, `push`, `pop`, `append`, `swap`, `replicate`, `emptyWithCapacity`, `reserve`,
`copyRange` (replace a run of elements by a run of another storage: one `memcpy` for `Buffer`),
`ofFn` and the blockwise `ofFnBlocks`. `uset`, `set` and the other updates (`copyRange` included) are
in place when the storage is exclusive.
-/

namespace NumLean

universe u w

namespace ArrayType

/-- Block `k / w` of an `n × w` row-major grid has index below `n`. -/
theorem div_lt_of_lt_mul' {n w k : Nat} (h : k < n * w) : k / w < n :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)

/-- Positions inside a block of width `w`. -/
theorem mod_lt_of_lt_mul' {n w k : Nat} (h : k < n * w) : k % w < w :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero fun hw => by simp [hw] at h)

/-- The flat index `i * w + j` of entry `j` of block `i` is below `n * w`. -/
theorem block_index_lt {n w : Nat} (i : Fin n) (j : Fin w) : i.val * w + j.val < n * w :=
  calc i.val * w + j.val < i.val * w + w := Nat.add_lt_add_left j.2 _
    _ = (i.val + 1) * w := (Nat.succ_mul ..).symm
    _ ≤ n * w := Nat.mul_le_mul_right _ i.2

/-- The flat function of `ofFnBlocks`: element `k` is component `k % w` of the block value
`f (k / w)`. -/
def flatten {n w : Nat} {α : Type} {K : Type _} (f : Fin n → α) (g : α → Fin w → K)
    (k : Fin (n * w)) : K :=
  g (f ⟨k.val / w, div_lt_of_lt_mul' k.2⟩) ⟨k.val % w, mod_lt_of_lt_mul' k.2⟩

theorem flatten_block_index {n w : Nat} {α : Type} {K : Type _} (f : Fin n → α)
    (g : α → Fin w → K) (i : Fin n) (j : Fin w) :
    flatten f g ⟨i.val * w + j.val, block_index_lt i j⟩ = g (f i) j := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have h1 : (i.val * w + j.val) / w = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt j.2, Nat.add_zero]
  have h2 : (i.val * w + j.val) % w = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt j.2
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
      rw [toArray_size_ofFnBlocks_default h]; exact block_index_lt i j) = g (f i) j := by
  simp only [h, Array.getElem_ofFn]
  exact flatten_block_index f g i j

end ArrayType

/-- `Ks` stores a sequence of `K`s: operations with their laws against `toArray`. -/
class ArrayType (Ks : Type u) (K : outParam (Type w)) where
  /-- The specification view. -/
  toArray : Ks → Array K
  ofArray : Array K → Ks
  toArray_ofArray (a : Array K) : toArray (ofArray a) = a
  ofArray_toArray (xs : Ks) : ofArray (toArray xs) = xs

  size : Ks → Nat
  size_eq (xs : Ks) : size xs = (toArray xs).size

  get (xs : Ks) (i : Nat) (h : i < size xs) : K
  get_eq (xs : Ks) (i : Nat) (h : i < size xs) :
    get xs i h = (toArray xs)[i]'(by have := size_eq xs; omega)

  uget (xs : Ks) (i : USize) (h : i.toNat < size xs) : K
  uget_eq (xs : Ks) (i : USize) (h : i.toNat < size xs) : uget xs i h = get xs i.toNat h

  set (xs : Ks) (i : Nat) (x : K) (h : i < size xs) : Ks
  toArray_set (xs : Ks) (i : Nat) (x : K) (h : i < size xs) :
    toArray (set xs i x h) = (toArray xs).set i x (by have := size_eq xs; omega)

  uset (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) : Ks
  uset_eq (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) :
    uset xs i x h = set xs i.toNat x h

  push (xs : Ks) (x : K) : Ks
  toArray_push (xs : Ks) (x : K) : toArray (push xs x) = (toArray xs).push x

  /-- Remove the last element (nothing if empty). -/
  pop (xs : Ks) : Ks
  toArray_pop (xs : Ks) : toArray (pop xs) = (toArray xs).pop

  append (xs ys : Ks) : Ks
  toArray_append (xs ys : Ks) : toArray (append xs ys) = toArray xs ++ toArray ys

  swap (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) : Ks
  toArray_swap (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs) :
    toArray (swap xs i j hi hj) =
      (toArray xs).swap i j (by have := size_eq xs; omega) (by have := size_eq xs; omega)

  replicate (m : Nat) (x : K) : Ks
  toArray_replicate (m : Nat) (x : K) : toArray (replicate m x) = Array.replicate m x

  /-- The empty storage with room for `c` elements. -/
  emptyWithCapacity (c : Nat) : Ks
  toArray_emptyWithCapacity (c : Nat) : toArray (emptyWithCapacity c) = #[]

  /-- Room for at least `m` elements afterwards, the elements unchanged: in place when `xs` is
  exclusive and its capacity already suffices. Storages without a notion of capacity keep the
  default, the identity. -/
  reserve (xs : Ks) (m : Nat) : Ks := xs
  toArray_reserve (xs : Ks) (m : Nat) : toArray (reserve xs m) = toArray xs := by intros; rfl

  /-- `dst` with the `len` elements at `dstOff` replaced by those of `src` at `srcOff`; one
  `memcpy` for `Buffer`; in place when `dst` is exclusive. No default: every storage says how it
  copies a run. -/
  copyRange (src : Ks) (srcOff : Nat) (dst : Ks) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ size src) (hdst : dstOff + len ≤ size dst) : Ks
  toArray_copyRange (src : Ks) (srcOff : Nat) (dst : Ks) (dstOff len : Nat)
    (hsrc : srcOff + len ≤ size src) (hdst : dstOff + len ≤ size dst) :
    toArray (copyRange src srcOff dst dstOff len hsrc hdst) =
      (toArray dst).extract 0 dstOff ++ (toArray src).extract srcOff (srcOff + len) ++
        (toArray dst).extract (dstOff + len) (size dst)

  /-- Build from a function, without writing anything else first. -/
  ofFn (m : Nat) (f : Fin m → K) : Ks
  toArray_ofFn (m : Nat) (f : Fin m → K) : toArray (ofFn m f) = Array.ofFn f

  /-- `n` blocks of width `w`: element `i * w + j` is `g (f i) j`, component `j` of the block
  value `f i`. Implementations evaluate `f i` once per block and `g` once per element (so `f` may
  be expensive and `g` a cheap extraction) and allocate without a fill. The default goes through
  `ofFn (n * w)` and evaluates `f` at every element. -/
  ofFnBlocks (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K) : Ks :=
    ofFn (n * w) (ArrayType.flatten f g)
  toArray_ofFnBlocks_size (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K) :
    (toArray (ofFnBlocks n w f g)).size = n * w
  getElem_toArray_ofFnBlocks (n w : Nat) {α : Type} (f : Fin n → α) (g : α → Fin w → K)
    (i : Fin n) (j : Fin w) :
    (toArray (ofFnBlocks n w f g))[i.val * w + j.val]'(by
      rw [toArray_ofFnBlocks_size]; exact ArrayType.block_index_lt i j) = g (f i) j

attribute [simp] ArrayType.toArray_ofArray ArrayType.ofArray_toArray ArrayType.uget_eq
  ArrayType.uset_eq ArrayType.toArray_set ArrayType.toArray_push ArrayType.toArray_pop
  ArrayType.toArray_append ArrayType.toArray_swap ArrayType.toArray_replicate
  ArrayType.toArray_emptyWithCapacity ArrayType.toArray_ofFn ArrayType.toArray_reserve
  ArrayType.toArray_copyRange

namespace ArrayType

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

theorem get_eq_getElem (xs : Ks) (i : Nat) (h : i < size xs) :
    get xs i h = (toArray xs)[i]'(by simpa using h) := get_eq xs i h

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

/-! ### The specification storage -/

/-! ### `copyRange` on `Array`

An in-place `O(len)` loop (`Array.setIfInBounds` on an exclusive `dst`), not `extract`/`++`: a
small run copied into a large exclusive array does not copy the array. -/

namespace ArrayType

/-- `dst[dstOff + j] := src[srcOff + j]` for `k ≤ j < len`. -/
def copyRangeLoop {K : Type w} (src : Array K) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (k : Nat) (dst : Array K) : Array K :=
  if h : k < len then
    copyRangeLoop src srcOff dstOff len hsrc (k + 1)
      (dst.setIfInBounds (dstOff + k) (src[srcOff + k]'(by omega)))
  else dst
termination_by len - k

theorem size_copyRangeLoop {K : Type w} (src : Array K) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (k : Nat) (dst : Array K) :
    (copyRangeLoop src srcOff dstOff len hsrc k dst).size = dst.size := by
  unfold copyRangeLoop
  split
  · rw [size_copyRangeLoop]; simp
  · rfl
termination_by len - k

theorem getElem_copyRangeLoop {K : Type w} (src : Array K) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (k : Nat) (dst : Array K) (i : Nat)
    (hi : i < (copyRangeLoop src srcOff dstOff len hsrc k dst).size) :
    (copyRangeLoop src srcOff dstOff len hsrc k dst)[i] =
      if h : dstOff + k ≤ i ∧ i < dstOff + len then src[i - dstOff + srcOff]'(by omega)
      else dst[i]'(by rwa [size_copyRangeLoop] at hi) := by
  have hi' : i < dst.size := by rwa [size_copyRangeLoop] at hi
  unfold copyRangeLoop
  split
  · next hk =>
    rw [getElem_copyRangeLoop, Array.getElem_setIfInBounds hi']
    split <;> split <;> (try split) <;> first | omega | rfl | (congr 1; omega)
  · next hk =>
    split <;> first | omega | rfl
termination_by len - k

theorem copyRangeLoop_zero {K : Type w} (src : Array K) (srcOff : Nat) (dst : Array K)
    (dstOff len : Nat) (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) :
    copyRangeLoop src srcOff dstOff len hsrc 0 dst =
      dst.extract 0 dstOff ++ src.extract srcOff (srcOff + len) ++
        dst.extract (dstOff + len) dst.size := by
  apply Array.ext
  · simp only [size_copyRangeLoop, Array.size_append, Array.size_extract]; omega
  · intro i h₁ h₂
    rw [getElem_copyRangeLoop]
    simp only [Array.getElem_append, Array.getElem_extract, Array.size_extract, Array.size_append]
    have e₁ : min dstOff dst.size = dstOff := Nat.min_eq_left (by omega)
    have e₂ : min (srcOff + len) src.size = srcOff + len := Nat.min_eq_left hsrc
    simp only [e₁, e₂, Nat.sub_zero, Nat.zero_add, Nat.add_sub_cancel_left]
    split <;> split <;> (try split) <;> first | omega | (congr 1 <;> omega)

end ArrayType

/-- `Array K` is its own specification storage. -/
instance {K : Type w} : ArrayType (Array K) K where
  toArray xs := xs
  ofArray a := a
  toArray_ofArray _ := rfl
  ofArray_toArray _ := rfl
  size xs := xs.size
  size_eq _ := rfl
  get xs i h := xs[i]
  get_eq _ _ _ := rfl
  uget xs i h := xs.uget i h
  uget_eq _ _ _ := rfl
  set xs i x h := xs.set i x h
  toArray_set _ _ _ _ := rfl
  uset xs i x h := xs.uset i x h
  uset_eq _ _ _ _ := rfl
  push xs x := xs.push x
  toArray_push _ _ := rfl
  pop xs := xs.pop
  toArray_pop _ := rfl
  append xs ys := xs ++ ys
  toArray_append _ _ := rfl
  swap xs i j hi hj := xs.swap i j hi hj
  toArray_swap _ _ _ _ _ := rfl
  replicate m x := Array.replicate m x
  toArray_replicate _ _ := rfl
  emptyWithCapacity c := Array.emptyWithCapacity c
  toArray_emptyWithCapacity _ := rfl
  copyRange src srcOff dst dstOff len hsrc _ :=
    ArrayType.copyRangeLoop src srcOff dstOff len hsrc 0 dst
  toArray_copyRange src srcOff dst dstOff len hsrc hdst :=
    ArrayType.copyRangeLoop_zero src srcOff dst dstOff len hsrc hdst
  ofFn m f := Array.ofFn f
  toArray_ofFn _ _ := rfl
  toArray_ofFnBlocks_size :=
    ArrayType.toArray_size_ofFnBlocks_default (toArray := fun xs => xs)
      (ofFn := fun _ f => Array.ofFn f) (fun _ _ => rfl)
  getElem_toArray_ofFnBlocks :=
    ArrayType.getElem_toArray_ofFnBlocks_default (toArray := fun xs => xs)
      (ofFn := fun _ f => Array.ofFn f) (fun _ _ => rfl)

end NumLean
