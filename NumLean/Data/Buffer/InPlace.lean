module

public import NumLean.Data.Buffer.Ops
public import NumLean.Interfaces.ArrayType

/-!
# `Buffer K`: uninitialised memory and in-place construction

A common pattern is to allocate a block of memory and then write every element once. With pure
`ByteArray`s that forces a zero fill first. Here the quotient does the work: the bytes of a buffer
that are not decoded elements are invisible, so a buffer of `Uninitialized n` elements is
determined by its size alone (`uninit_ext`), and its memory can be reused or freshly allocated
without initialisation.

* `toUninit` gives up the elements of a buffer and keeps its memory (free at run time);
  `uninit m` allocates `m` elements without writing them.
* `ofUFnInPlace` / `ofFnInPlace` fill an uninitialised buffer (in its memory when it is exclusive,
  otherwise in a fresh uninitialised allocation: the old bytes are never copied); `ofFn`,
  `replicateInPlace` and `replicate` are built on it.
* `mapUIdxInPlace` / `mapIdxInPlace` replace each element of a buffer by a function of it and its
  index, writing an element of another type of the same byte size at the same bytes (in place when
  the buffer is exclusive; otherwise reading the old and writing a fresh uninitialised buffer).
  `mapInPlace` and `zipWithInPlace` are built on it; `map` and `zipWith` allocate.
* `ofFnBlocksInPlace` / `ofFnBlocks` build `m` blocks of `w` elements: element `i * w + j` is
  `g (f i) j`. A nested loop evaluates the block value `f i` once per block and the component
  extraction `g` once per element (for elements that are products or nested tensors).

The logical definitions are the verified `ofUFn.loop`, `ofFnBlocks.loop` and `mapUIdx.loop` over
the representing bytes. The `unsafe` implementations choose which memory these loops start from
(reused, or fresh and uninitialised), which yields the same buffer because a loop's result does not
depend on the bytes it overwrites (`ofFnBytes_congr`, `ofFnBlocksBytes_congr`,
`mapIdxBytes_congr`), and they call the loop directly (arrays have fewer than `USize.size` elements
at run time), so the spec fallback for `m ≥ USize.size` is not compiled. The loops are
`@[specialize]`d on the element function, and the wrappers are `@[inline]`.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-! ### Uninitialised buffers -/

/-- Two uninitialised buffers of the same size are equal: their elements are all `()`. -/
theorem uninit_ext {xs ys : Buffer (Uninitialized n)} (h : xs.size = ys.size) : xs = ys :=
  ext_get h fun _ _ _ => rfl

/-- Gives up the elements of `xs` and keeps its memory: the same bytes, as a buffer of the same
number of uninitialised elements. Free at run time. -/
@[inline] def toUninit (xs : Buffer K) : Buffer (Uninitialized n) :=
  Quot.lift (fun bs => (ofByteArray bs : Buffer (Uninitialized n)))
    (fun _ _ h => Quot.sound ⟨h.1, fun _ _ _ => rfl⟩) xs

@[simp] theorem size_toUninit (xs : Buffer K) : xs.toUninit.size = xs.size := by
  induction xs using Buffer.ind with | _ bs => rfl

/-- Run-time body of `uninit`, attached with `@[implemented_by]`: `m * n` bytes from
`Bytes.allocUninit`, not written. Sound because the logical definition is `m * n` zero bytes and the
`Uninitialized` elements carry no data, so no operation can tell the two apart; `Buffer.ofByteArray`
takes the size `m * n` from the allocation, which `allocUninit` makes exact. -/
@[inline] unsafe def uninitImpl (m : Nat) : Buffer (Uninitialized n) :=
  ofByteArray (Bytes.allocUninit (m * n))

/-- `m` uninitialised elements. At run time one allocation of `m * n` bytes, which are not
written; logically the bytes are zeros, which no operation can tell apart. -/
@[implemented_by uninitImpl] def uninit (m : Nat) : Buffer (Uninitialized n) :=
  ofByteArray (Bytes.zeros (m * n))

@[simp] theorem size_uninit (m : Nat) : (uninit m : Buffer (Uninitialized n)).size = m := by
  simp [uninit, Nat.mul_div_cancel _ (Nat.pos_of_neZero n)]

/-! ### Filling with a function of the index -/

/-- Writes `f j` at the elements `j = i, …, m - 1` of `bs`. -/
@[specialize] def ofUFn.loop {m : Nat} (f : (i : USize) → i.toNat < m → K) (mu : USize)
    (hmu : mu.toNat = m) (i : USize) (bs : ByteArray) (hs : m * n ≤ bs.size) : ByteArray :=
  if hi : i < mu then
    have hi' : i.toNat < m := hmu ▸ USize.lt_iff_toNat_lt.mp hi
    loop f mu hmu (i + 1)
      (uwriteElem bs i (f i hi') (Nat.le_trans (Nat.mul_add_le_mul_of_lt n hi') hs))
      (by rw [size_uwriteElem]; exact hs)
  else
    bs
termination_by m - i.toNat
decreasing_by
  have := toNat_add_one_of_lt hi
  omega

omit [NeZero n] in
theorem size_ofUFn_loop {m : Nat} (f : (i : USize) → i.toNat < m → K) (mu : USize)
    (hmu : mu.toNat = m) (i : USize) (bs : ByteArray) (hs : m * n ≤ bs.size) :
    (ofUFn.loop f mu hmu i bs hs).size = bs.size := by
  fun_induction ofUFn.loop with
  | case1 i bs hs hi hi' ih => rw [ih, size_uwriteElem]
  | case2 => rfl

omit [NeZero n] in
/-- After `ofUFn.loop` from `i`, element `k < m` is `f k` if it was for `k < i`. -/
theorem read_ofUFn_loop {m : Nat} (f : (i : USize) → i.toNat < m → K) (mu : USize)
    (hmu : mu.toNat = m) (i : USize) (bs : ByteArray) (hs : m * n ≤ bs.size) {k : USize}
    (hk : k.toNat < m)
    (hbs : ∀ (_ : k.toNat < i.toNat) (h' : k.toNat * n + n ≤ bs.size),
      (read bs (k.toNat * n) h' : K) = f k hk)
    (h : k.toNat * n + n ≤ (ofUFn.loop f mu hmu i bs hs).size) :
    (read (ofUFn.loop f mu hmu i bs hs) (k.toNat * n) h : K) = f k hk := by
  fun_induction ofUFn.loop with
  | case1 i bs hs hi hi' ih =>
    apply ih
    intro hk' h'
    rw [toNat_add_one_of_lt hi] at hk'
    simp only [uwriteElem_eq]
    by_cases hki : k = i
    · subst hki; exact read_write
    · have hki' : k.toNat ≠ i.toNat := fun e => hki (USize.toNat_inj.mp e)
      rw [read_write_of_disjoint (W := K) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n hki')]
      exact hbs (by omega) (by simpa using h')
  | case2 i bs hs hi =>
    have : ¬ i.toNat < m := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    exact hbs (by omega) h

/-- `f` written over `bs` when `bs` holds exactly `m` elements. `g` is the same function with
`Nat` indices, used only by the spec fallback for `m ≥ USize.size` (which no allocation can hold). -/
@[inline] def ofFnBytes {m : Nat} (f : (i : USize) → i.toNat < m → K) (g : Fin m → K)
    (bs : ByteArray) : Buffer K :=
  if hs : bs.size / n = m then
    if hm : m < USize.size then
      ofByteArray (ofUFn.loop f (USize.ofNatLT m hm) (USize.toNat_ofNatLT ..) 0 bs
        (hs ▸ Nat.div_mul_le_self _ _))
    else
      ofArray (Array.ofFn g)
  else
    ofArray #[]

/-- The result of `ofFnBytes` depends only on the number of elements of `bs`. -/
theorem ofFnBytes_congr {m : Nat} (f : (i : USize) → i.toNat < m → K) (g : Fin m → K)
    {a b : ByteArray} (hab : a.size / n = b.size / n) : ofFnBytes f g a = ofFnBytes f g b := by
  unfold ofFnBytes
  by_cases ha : a.size / n = m
  · have hb : b.size / n = m := hab ▸ ha
    rw [dite_eq_left ha, dite_eq_left hb]
    split
    · rename_i hm
      apply Quot.sound
      refine ⟨by simp only [size_ofUFn_loop, hab], fun k hka hkb => ?_⟩
      have hka' : k < m := by rw [size_ofUFn_loop] at hka; omega
      have hk : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt (by omega)
      have hkm : (USize.ofNat k).toNat < m := by rw [hk]; exact hka'
      have e₁ := read_ofUFn_loop (n := n) f (USize.ofNatLT m hm) (USize.toNat_ofNatLT (h := hm)) 0 a
        (ha ▸ Nat.div_mul_le_self _ _) hkm (fun h => absurd h (by simp))
        (by rw [hk, size_ofUFn_loop]; exact Nat.mul_add_le_of_lt_div (by omega))
      have e₂ := read_ofUFn_loop (n := n) f (USize.ofNatLT m hm) (USize.toNat_ofNatLT (h := hm)) 0 b
        (hb ▸ Nat.div_mul_le_self _ _) hkm (fun h => absurd h (by simp))
        (by rw [hk, size_ofUFn_loop]; exact Nat.mul_add_le_of_lt_div (by omega))
      simp only [hk] at e₁ e₂
      exact e₁.trans e₂.symm
    · rfl
  · rw [dite_eq_right ha, dite_eq_right fun hb => ha (hab.trans hb)]

/-- `ofFnInPlaceGen` without the run-time choice of memory. -/
@[inline] def ofFnInPlaceCore (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (g : Fin m → K) : Buffer K :=
  Quot.lift (ofFnBytes f g) (fun _ _ h => ofFnBytes_congr f g h.1) xs

/-- Reuses the memory of `xs` when it is exclusive, else starts from a fresh uninitialised
allocation of the same size (the old bytes are not copied), and runs the loop directly: at run time
`m < USize.size` and `xs` holds `m` elements, so `ofFnBytes` would take this branch (no size
check, and no closure for the unreachable spec fallback). -/
@[inline] unsafe def ofFnInPlaceGenImpl (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (_g : Fin m → K) (_h : xs.size = m) : Buffer K :=
  ofByteArray (ofUFn.loop f m.toUSize lcProof 0 (Bytes.unshareUninit (unsafeToByteArray xs))
    lcProof)

/-- Fills the uninitialised buffer `xs` of `m` elements with `f 0, …, f (m - 1)`, in the memory of
`xs` when it is exclusive. `g` is `f` with `Nat` indices (for the spec only). -/
@[implemented_by ofFnInPlaceGenImpl] def ofFnInPlaceGen (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (g : Fin m → K) (_h : xs.size = m) : Buffer K :=
  ofFnInPlaceCore xs f g

/-- Fills the uninitialised buffer `xs` of `m` elements with `f 0, …, f (m - 1)` (`USize`
indices), in the memory of `xs` when it is exclusive. -/
@[inline] def ofUFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (h : xs.size = m) : Buffer K :=
  ofFnInPlaceGen xs f (fun i => f (USize.ofNat i) (by
    rw [USize.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.2)) h

/-- Fills the uninitialised buffer `xs` of `m` elements with `f 0, …, f (m - 1)`, in the memory of
`xs` when it is exclusive. -/
@[inline] def ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) : Buffer K :=
  ofFnInPlaceGen xs (fun i hi => f ⟨i.toNat, hi⟩) f h

/-- `f 0, …, f (m - 1)` with `USize` indices: one uninitialised allocation, each element written
once. -/
@[inline] def ofUFn (m : Nat) (f : (i : USize) → i.toNat < m → K) : Buffer K :=
  ofUFnInPlace (uninit m) f (size_uninit m)

/-- `f 0, …, f (m - 1)`: one uninitialised allocation, each element written once. -/
@[inline] def ofFn (m : Nat) (f : Fin m → K) : Buffer K :=
  ofFnInPlace (uninit m) f (size_uninit m)

/-- `xs.size` copies of `x`, in the memory of `xs` when it is exclusive. -/
@[inline] def replicateInPlace (xs : Buffer (Uninitialized n)) (x : K) : Buffer K :=
  ofFnInPlace xs (fun _ => x) rfl

/-! #### Laws -/

theorem ofFnInPlaceGen_ofByteArray (bs : ByteArray) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (g : Fin m → K)
    (h : (ofByteArray bs : Buffer (Uninitialized n)).size = m) :
    ofFnInPlaceGen (ofByteArray bs) f g h = ofFnBytes f g bs :=
  rfl

@[simp] theorem size_ofFnInPlaceGen (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (g : Fin m → K) (h : xs.size = m) :
    (ofFnInPlaceGen xs f g h).size = m := by
  induction xs using Buffer.ind with | _ bs => ?_
  have hs : bs.size / n = m := h
  rw [ofFnInPlaceGen_ofByteArray, ofFnBytes, dite_eq_left hs]
  split
  · simp [size_ofUFn_loop, hs]
  · simp

/-- Element `i` of `ofFnBytes` is `g i`, when `f` and `g` agree. -/
theorem get_ofFnBytes {m : Nat} (f : (i : USize) → i.toNat < m → K) (g : Fin m → K)
    (hfg : ∀ i hi, f i hi = g ⟨i.toNat, hi⟩) (bs : ByteArray) (hs : bs.size / n = m) (i : Nat)
    (him : i < m) : ∀ hi : i < (ofFnBytes f g bs).size, (ofFnBytes f g bs).get i hi = g ⟨i, him⟩ := by
  by_cases hm : m < USize.size
  · have e : ofFnBytes f g bs = ofByteArray (ofUFn.loop f (USize.ofNatLT m hm)
        (USize.toNat_ofNatLT ..) 0 bs (hs ▸ Nat.div_mul_le_self _ _)) := by
      rw [ofFnBytes, dite_eq_left hs, dite_eq_left hm]
    rw [e]
    intro hi
    have hk : (USize.ofNat i).toNat = i := USize.toNat_ofNat_of_lt (by omega)
    have hkm : (USize.ofNat i).toNat < m := by rw [hk]; exact him
    have e₁ := read_ofUFn_loop (n := n) f (USize.ofNatLT m hm) (USize.toNat_ofNatLT (h := hm)) 0 bs
      (hs ▸ Nat.div_mul_le_self _ _) hkm (fun h => absurd h (by simp))
      (by rw [hk, size_ofUFn_loop]; exact Nat.mul_add_le_of_lt_div (by omega))
    simp only [hk] at e₁
    refine e₁.trans ?_
    rw [hfg]
    simp only [hk]
  · have e : ofFnBytes f g bs = ofArray (Array.ofFn g) := by
      rw [ofFnBytes, dite_eq_left hs, dite_eq_right hm]
    rw [e]
    intro hi
    rw [get_ofArray]
    simp

/-- Element `i` of `ofFnInPlaceGen` is `g i`, when `f` and `g` agree. -/
theorem get_ofFnInPlaceGen (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (g : Fin m → K)
    (hfg : ∀ i hi, f i hi = g ⟨i.toNat, hi⟩) (h : xs.size = m) (i : Nat)
    (hi : i < (ofFnInPlaceGen xs f g h).size) :
    (ofFnInPlaceGen xs f g h).get i hi = g ⟨i, by simpa using hi⟩ := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact get_ofFnBytes f g hfg bs h i _ hi

@[simp] theorem size_ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) : (ofFnInPlace xs f h).size = m :=
  size_ofFnInPlaceGen ..

@[simp] theorem get_ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) (i : Nat) (hi : i < (ofFnInPlace xs f h).size) :
    (ofFnInPlace xs f h).get i hi = f ⟨i, by simpa using hi⟩ :=
  get_ofFnInPlaceGen _ _ _ (fun _ _ => rfl) _ _ _

theorem toArray_ofFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat} (f : Fin m → K)
    (h : xs.size = m) : (ofFnInPlace xs f h).toArray = Array.ofFn f := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp

@[simp] theorem size_ofUFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (h : xs.size = m) : (ofUFnInPlace xs f h).size = m :=
  size_ofFnInPlaceGen ..

omit [NeZero n] in
theorem congr_usizeFn {m : Nat} (f : (i : USize) → i.toNat < m → K) {a b : USize}
    (e : a = b) (ha : a.toNat < m) (hb : b.toNat < m) : f a ha = f b hb := by
  subst e; rfl

@[simp] theorem get_ofUFnInPlace (xs : Buffer (Uninitialized n)) {m : Nat}
    (f : (i : USize) → i.toNat < m → K) (h : xs.size = m) (i : USize)
    (hi : i.toNat < (ofUFnInPlace xs f h).size) :
    (ofUFnInPlace xs f h).get i.toNat hi = f i (by simpa using hi) := by
  refine (get_ofFnInPlaceGen _ _ _ (fun j hj => congr_usizeFn f (USize.ofNat_toNat (x := j)).symm _ _)
    _ _ _).trans ?_
  exact congr_usizeFn f (USize.ofNat_toNat (x := i)) _ _

@[simp] theorem size_ofFn (m : Nat) (f : Fin m → K) : (ofFn m f).size = m :=
  size_ofFnInPlace ..

@[simp] theorem get_ofFn (m : Nat) (f : Fin m → K) (i : Nat) (hi : i < (ofFn m f).size) :
    (ofFn m f).get i hi = f ⟨i, by simpa using hi⟩ :=
  get_ofFnInPlace ..

theorem toArray_ofFn (m : Nat) (f : Fin m → K) : (ofFn m f).toArray = Array.ofFn f :=
  toArray_ofFnInPlace ..

@[simp] theorem size_ofUFn (m : Nat) (f : (i : USize) → i.toNat < m → K) : (ofUFn m f).size = m :=
  size_ofUFnInPlace ..

@[simp] theorem get_ofUFn (m : Nat) (f : (i : USize) → i.toNat < m → K) (i : USize)
    (hi : i.toNat < (ofUFn m f).size) : (ofUFn m f).get i.toNat hi = f i (by simpa using hi) :=
  get_ofUFnInPlace ..

@[simp] theorem size_replicateInPlace (xs : Buffer (Uninitialized n)) (x : K) :
    (replicateInPlace xs x).size = xs.size :=
  size_ofFnInPlace ..

@[simp] theorem get_replicateInPlace (xs : Buffer (Uninitialized n)) (x : K) (i : Nat)
    (hi : i < (replicateInPlace xs x).size) : (replicateInPlace xs x).get i hi = x :=
  get_ofFnInPlace ..

/-! ### Element-wise maps that reuse the memory -/

section MapInPlace

variable {L : Type} [ByteRepr L n]

/-- Replaces element `j` by `f j x` for `j = i, …, m - 1`, where `x : K` is read from the bytes of
element `j` and the result `: L` is written at the same bytes. -/
@[specialize] def mapUIdx.loop {m : Nat} (f : (i : USize) → i.toNat < m → K → L) (mu : USize)
    (hmu : mu.toNat = m) (i : USize) (bs : ByteArray) (hs : m * n ≤ bs.size) : ByteArray :=
  if hi : i < mu then
    have hi' : i.toNat < m := hmu ▸ USize.lt_iff_toNat_lt.mp hi
    have hb : i.toNat * n + n ≤ bs.size := Nat.le_trans (Nat.mul_add_le_mul_of_lt n hi') hs
    loop f mu hmu (i + 1) (uwriteElem bs i (f i hi' (ureadElem bs i hb)) hb)
      (by rw [size_uwriteElem]; exact hs)
  else
    bs
termination_by m - i.toNat
decreasing_by
  have := toNat_add_one_of_lt hi
  omega

omit [NeZero n] in
theorem size_mapUIdx_loop {m : Nat} (f : (i : USize) → i.toNat < m → K → L) (mu : USize)
    (hmu : mu.toNat = m) (i : USize) (bs : ByteArray) (hs : m * n ≤ bs.size) :
    (mapUIdx.loop f mu hmu i bs hs).size = bs.size := by
  fun_induction mapUIdx.loop with
  | case1 i bs hs hi hi' hb ih => rw [ih, size_uwriteElem]
  | case2 => rfl

omit [NeZero n] in
/-- After `mapUIdx.loop` from `i`, element `k < m` is `f k` of element `k` of `orig`, if the
elements below `i` are done and those from `i` on are still those of `orig`. -/
theorem read_mapUIdx_loop {m : Nat} (f : (i : USize) → i.toNat < m → K → L) (mu : USize)
    (hmu : mu.toNat = m) (i : USize) (bs : ByteArray) (hs : m * n ≤ bs.size) (orig : ByteArray)
    (ho : m * n ≤ orig.size) {k : USize} (hk : k.toNat < m)
    (hdone : ∀ (_ : k.toNat < i.toNat) (h' : k.toNat * n + n ≤ bs.size),
      (read bs (k.toNat * n) h' : L) =
        f k hk (read orig (k.toNat * n) (Nat.le_trans (Nat.mul_add_le_mul_of_lt n hk) ho)))
    (hrest : ∀ j (_ : i.toNat ≤ j) (hj : j < m) (h' : j * n + n ≤ bs.size),
      (read bs (j * n) h' : K) =
        read orig (j * n) (Nat.le_trans (Nat.mul_add_le_mul_of_lt n hj) ho))
    (h : k.toNat * n + n ≤ (mapUIdx.loop f mu hmu i bs hs).size) :
    (read (mapUIdx.loop f mu hmu i bs hs) (k.toNat * n) h : L) =
      f k hk (read orig (k.toNat * n) (Nat.le_trans (Nat.mul_add_le_mul_of_lt n hk) ho)) := by
  fun_induction mapUIdx.loop with
  | case1 i bs hs hi hi' hb ih =>
    have hi1 := toNat_add_one_of_lt hi
    apply ih
    · intro hk' h'
      rw [hi1] at hk'
      simp only [uwriteElem_eq, ureadElem_eq]
      by_cases hki : k = i
      · subst hki
        rw [read_write, hrest _ (Nat.le_refl _) hi']
      · have hki' : k.toNat ≠ i.toNat := fun e => hki (USize.toNat_inj.mp e)
        rw [read_write_of_disjoint (W := L) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n hki')]
        exact hdone (by omega) (by simpa using h')
    · intro j hj hjm h'
      rw [hi1] at hj
      simp only [uwriteElem_eq]
      have hji : j ≠ i.toNat := by omega
      rw [read_write_of_disjoint (W := L) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n hji)]
      exact hrest j (by omega) hjm (by simpa using h')
  | case2 i bs hs hi =>
    have : ¬ i.toNat < m := fun h => hi (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    exact hdone (by omega) h

/-- `f` mapped over the elements of `bs` in place, when `bs` holds exactly `m` elements. `g` is
the same function with `Nat` indices, used only by the spec fallback for `m ≥ USize.size`. -/
@[inline] def mapIdxBytes {m : Nat} (f : (i : USize) → i.toNat < m → K → L)
    (g : Fin m → K → L) (bs : ByteArray) : Buffer L :=
  if hs : bs.size / n = m then
    if hm : m < USize.size then
      ofByteArray (mapUIdx.loop f (USize.ofNatLT m hm) (USize.toNat_ofNatLT (h := hm)) 0 bs
        (hs ▸ Nat.div_mul_le_self _ _))
    else
      ofArray (Array.ofFn fun i : Fin m =>
        g i (read bs (i * n) (Nat.mul_add_le_of_lt_div (hs ▸ i.2))))
  else
    ofArray #[]

/-- Element `i` of `mapIdxBytes` is `g i` of element `i` of `bs`, when `f` and `g` agree. -/
theorem read_mapIdxBytes {m : Nat} (f : (i : USize) → i.toNat < m → K → L) (g : Fin m → K → L)
    (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) (bs : ByteArray) (hs : bs.size / n = m)
    (i : Nat) (him : i < m) :
    ∀ hi : i < (mapIdxBytes f g bs).size, (mapIdxBytes f g bs).get i hi =
      g ⟨i, him⟩ (read bs (i * n) (Nat.mul_add_le_of_lt_div (hs ▸ him))) := by
  by_cases hm : m < USize.size
  · have e : mapIdxBytes f g bs = ofByteArray (mapUIdx.loop f (USize.ofNatLT m hm)
        (USize.toNat_ofNatLT (h := hm)) 0 bs (hs ▸ Nat.div_mul_le_self _ _)) := by
      rw [mapIdxBytes, dite_eq_left hs, dite_eq_left hm]
    rw [e]
    intro hi
    have hk : (USize.ofNat i).toNat = i := USize.toNat_ofNat_of_lt (by omega)
    have hkm : (USize.ofNat i).toNat < m := by rw [hk]; exact him
    have e₁ := read_mapUIdx_loop (n := n) f (USize.ofNatLT m hm) (USize.toNat_ofNatLT (h := hm)) 0
      bs (hs ▸ Nat.div_mul_le_self _ _) bs (hs ▸ Nat.div_mul_le_self _ _) hkm
      (fun h => absurd h (by simp)) (fun _ _ _ _ => rfl)
      (by rw [hk, size_mapUIdx_loop]; exact Nat.mul_add_le_of_lt_div (by omega))
    simp only [hk] at e₁
    refine e₁.trans ?_
    rw [hfg]
    simp only [hk]
  · have e : mapIdxBytes f g bs = ofArray (Array.ofFn fun i : Fin m =>
        g i (read bs (i * n) (Nat.mul_add_le_of_lt_div (hs ▸ i.2)))) := by
      rw [mapIdxBytes, dite_eq_left hs, dite_eq_right hm]
    rw [e]
    intro hi
    rw [get_ofArray]
    simp

omit [NeZero n] in
private theorem read_congr_rel {a b : ByteArray} (hab : Rel K a b) {i : Nat} (ha : i * n + n ≤ a.size)
    (hb : i * n + n ≤ b.size) (hia : i < a.size / n) : (read a (i * n) ha : K) = read b (i * n) hb :=
  hab.2 i hia (hab.1 ▸ hia)

/-- The result of `mapIdxBytes` depends only on the buffer that `bs` represents. -/
theorem mapIdxBytes_congr {m : Nat} (f : (i : USize) → i.toNat < m → K → L) (g : Fin m → K → L)
    (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) {a b : ByteArray} (hab : Rel K a b) :
    mapIdxBytes f g a = mapIdxBytes f g b := by
  by_cases ha : a.size / n = m
  · have hb : b.size / n = m := hab.1 ▸ ha
    have hsa : (mapIdxBytes f g a).size = m := by
      rw [mapIdxBytes, dite_eq_left ha]; split
      · simp [size_mapUIdx_loop, ha]
      · simp
    have hsb : (mapIdxBytes f g b).size = m := by
      rw [mapIdxBytes, dite_eq_left hb]; split
      · simp [size_mapUIdx_loop, hb]
      · simp
    refine ext_get (hsa.trans hsb.symm) fun i hia hib => ?_
    have him : i < m := hsa ▸ hia
    rw [read_mapIdxBytes f g hfg a ha i him, read_mapIdxBytes f g hfg b hb i him,
      read_congr_rel hab _ _ (by omega)]
  · rw [mapIdxBytes, mapIdxBytes, dite_eq_right ha, dite_eq_right fun hb => ha (hab.1.trans hb)]

/-- `mapIdxInPlaceGen` without the run-time choice of memory. -/
@[inline] def mapIdxInPlaceCore (xs : Buffer K) {m : Nat} (f : (i : USize) → i.toNat < m → K → L)
    (g : Fin m → K → L) (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) : Buffer L :=
  Quot.lift (mapIdxBytes f g) (fun _ _ h => mapIdxBytes_congr f g hfg h) xs

/-- In place when `xs` is exclusive; otherwise reads `xs` and writes a fresh uninitialised buffer
(instead of copying `xs` first). -/
@[inline] unsafe def mapIdxInPlaceGenImpl (xs : Buffer K) {m : Nat}
    (f : (i : USize) → i.toNat < m → K → L) (_g : Fin m → K → L)
    (_hfg : ∀ i hi x, f i hi x = _g ⟨i.toNat, hi⟩ x) (_h : xs.size = m) : Buffer L :=
  if isExclusiveUnsafe xs then
    ofByteArray (mapUIdx.loop f m.toUSize lcProof 0 (unsafeToByteArray xs) lcProof)
  else
    ofByteArray (ofUFn.loop (fun i hi => f i hi (xs.uget i lcProof)) m.toUSize lcProof 0
      (Bytes.allocUninit (m * n)) lcProof)

/-- Replaces each element `x` at index `i` of `xs` by `f i x`, writing the `L` at the bytes of the
`K` (same byte size `n`): in place when `xs` is exclusive. `g` is `f` with `Nat` indices (for the
spec only). -/
@[implemented_by mapIdxInPlaceGenImpl] def mapIdxInPlaceGen (xs : Buffer K) {m : Nat}
    (f : (i : USize) → i.toNat < m → K → L) (g : Fin m → K → L)
    (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) (_h : xs.size = m) : Buffer L :=
  mapIdxInPlaceCore xs f g hfg

omit [NeZero n] in
theorem congr_usizeFn₂ {m : Nat} (f : (i : USize) → i.toNat < m → K → L) {a b : USize}
    (e : a = b) (ha : a.toNat < m) (hb : b.toNat < m) (x : K) : f a ha x = f b hb x := by
  subst e; rfl

/-- Replaces each element `x` at index `i` (a `USize`) by `f i x`, writing the `L` at the bytes of
the `K`: in place when `xs` is exclusive. -/
@[inline] def mapUIdxInPlace (xs : Buffer K) (f : (i : USize) → i.toNat < xs.size → K → L) :
    Buffer L :=
  mapIdxInPlaceGen xs f (fun i => f (USize.ofNat i) (by
      rw [USize.toNat_ofNat']; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.2))
    (fun _ _ _ => congr_usizeFn₂ f USize.ofNat_toNat.symm _ _ _) rfl

/-- Replaces each element `x` at index `i` by `f i x`, writing the `L` at the bytes of the `K`:
in place when `xs` is exclusive. -/
@[inline] def mapIdxInPlace (xs : Buffer K) (f : Fin xs.size → K → L) : Buffer L :=
  mapIdxInPlaceGen xs (fun i hi => f ⟨i.toNat, hi⟩) f (fun _ _ _ => rfl) rfl

/-- `f` applied to every element, writing the `L` at the bytes of the `K`: in place when `xs` is
exclusive. -/
@[inline] def mapInPlace (f : K → L) (xs : Buffer K) : Buffer L :=
  mapUIdxInPlace xs fun _ _ x => f x

/-- `f xs[i] ys[i]`, written at the bytes of `xs`: in place when `xs` is exclusive. -/
@[inline] def zipWithInPlace {K' : Type} {n' : Nat} [ByteRepr K' n'] [NeZero n'] (f : K → K' → L)
    (xs : Buffer K) (ys : Buffer K') (h : ys.size = xs.size) : Buffer L :=
  mapIdxInPlaceGen xs (fun i hi x => f x (ys.uget i (by rw [h]; exact hi)))
    (fun i x => f x (ys.get i (by rw [h]; exact i.2))) (fun _ _ _ => by rw [uget_eq_get]) rfl

/-! #### Laws -/

@[simp] theorem size_mapIdxInPlaceGen (xs : Buffer K) {m : Nat}
    (f : (i : USize) → i.toNat < m → K → L) (g : Fin m → K → L)
    (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) (h : xs.size = m) :
    (mapIdxInPlaceGen xs f g hfg h).size = m := by
  induction xs using Buffer.ind with | _ bs => ?_
  have hs : bs.size / n = m := h
  show (mapIdxBytes f g bs).size = m
  rw [mapIdxBytes, dite_eq_left hs]
  split
  · simp [size_mapUIdx_loop, hs]
  · simp

theorem get_mapIdxInPlaceGen (xs : Buffer K) {m : Nat}
    (f : (i : USize) → i.toNat < m → K → L) (g : Fin m → K → L)
    (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) (h : xs.size = m) (i : Nat)
    (hi : i < (mapIdxInPlaceGen xs f g hfg h).size) :
    (mapIdxInPlaceGen xs f g hfg h).get i hi =
      g ⟨i, by simpa using hi⟩ (xs.get i (by rw [h]; simpa using hi)) := by
  induction xs using Buffer.ind with | _ bs => ?_
  exact read_mapIdxBytes f g hfg bs h i _ hi

@[simp] theorem size_mapIdxInPlace (xs : Buffer K) (f : Fin xs.size → K → L) :
    (mapIdxInPlace xs f).size = xs.size :=
  size_mapIdxInPlaceGen ..

@[simp] theorem get_mapIdxInPlace (xs : Buffer K) (f : Fin xs.size → K → L) (i : Nat)
    (hi : i < (mapIdxInPlace xs f).size) :
    (mapIdxInPlace xs f).get i hi = f ⟨i, by simpa using hi⟩ (xs.get i (by simpa using hi)) :=
  get_mapIdxInPlaceGen ..

@[simp] theorem size_mapUIdxInPlace (xs : Buffer K) (f : (i : USize) → i.toNat < xs.size → K → L) :
    (mapUIdxInPlace xs f).size = xs.size :=
  size_mapIdxInPlaceGen ..

@[simp] theorem get_mapUIdxInPlace (xs : Buffer K) (f : (i : USize) → i.toNat < xs.size → K → L)
    (i : USize) (hi : i.toNat < (mapUIdxInPlace xs f).size) :
    (mapUIdxInPlace xs f).get i.toNat hi = f i (by simpa using hi) (xs.get i.toNat (by simpa using hi)) :=
  (get_mapIdxInPlaceGen ..).trans (congr_usizeFn₂ f USize.ofNat_toNat _ _ _)

@[simp] theorem size_mapInPlace (f : K → L) (xs : Buffer K) : (mapInPlace f xs).size = xs.size :=
  size_mapUIdxInPlace ..

@[simp] theorem get_mapInPlace (f : K → L) (xs : Buffer K) (i : Nat)
    (hi : i < (mapInPlace f xs).size) :
    (mapInPlace f xs).get i hi = f (xs.get i (by simpa using hi)) := by
  unfold mapInPlace mapUIdxInPlace
  exact get_mapIdxInPlaceGen xs _ _ _ _ i hi

@[simp] theorem size_zipWithInPlace {K' : Type} {n' : Nat} [ByteRepr K' n'] [NeZero n']
    (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') (h : ys.size = xs.size) :
    (zipWithInPlace f xs ys h).size = xs.size :=
  size_mapIdxInPlaceGen ..

@[simp] theorem get_zipWithInPlace {K' : Type} {n' : Nat} [ByteRepr K' n'] [NeZero n']
    (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') (h : ys.size = xs.size) (i : Nat)
    (hi : i < (zipWithInPlace f xs ys h).size) :
    (zipWithInPlace f xs ys h).get i hi =
      f (xs.get i (by simpa using hi)) (ys.get i (by rw [h]; simpa using hi)) := by
  unfold zipWithInPlace
  exact get_mapIdxInPlaceGen xs _ _ _ _ i hi

end MapInPlace

/-! ### Allocating maps (any element sizes) and `replicate` -/

/-- `f` applied to every element, into a fresh uninitialised buffer (for `L` of the same byte size,
`mapInPlace` reuses the memory). -/
@[inline] def map {L : Type} {nL : Nat} [ByteRepr L nL] [NeZero nL] (f : K → L) (xs : Buffer K) :
    Buffer L :=
  ofFnInPlaceGen (uninit xs.size) (fun i hi => f (xs.uget i hi)) (fun i => f (xs.get i i.2))
    (size_uninit _)

/-- `f xs[i] ys[i]` for `i < min xs.size ys.size`, into a fresh uninitialised buffer. -/
@[inline] def zipWith {K' L : Type} {n' nL : Nat} [ByteRepr K' n'] [NeZero n'] [ByteRepr L nL]
    [NeZero nL] (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') : Buffer L :=
  ofFnInPlaceGen (uninit (min xs.size ys.size))
    (fun i hi => f (xs.uget i (by omega)) (ys.uget i (by omega)))
    (fun i => f (xs.get i (by omega)) (ys.get i (by omega))) (size_uninit _)

@[simp] theorem size_map {L : Type} {nL : Nat} [ByteRepr L nL] [NeZero nL] (f : K → L)
    (xs : Buffer K) : (map f xs).size = xs.size :=
  size_ofFnInPlaceGen ..

@[simp] theorem get_map {L : Type} {nL : Nat} [ByteRepr L nL] [NeZero nL] (f : K → L)
    (xs : Buffer K) (i : Nat) (hi : i < (map f xs).size) :
    (map f xs).get i hi = f (xs.get i (by simpa using hi)) :=
  get_ofFnInPlaceGen _ _ _ (fun _ _ => by rw [uget_eq_get]) _ _ _

@[simp] theorem size_zipWith {K' L : Type} {n' nL : Nat} [ByteRepr K' n'] [NeZero n']
    [ByteRepr L nL] [NeZero nL] (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') :
    (zipWith f xs ys).size = min xs.size ys.size :=
  size_ofFnInPlaceGen ..

@[simp] theorem get_zipWith {K' L : Type} {n' nL : Nat} [ByteRepr K' n'] [NeZero n']
    [ByteRepr L nL] [NeZero nL] (f : K → K' → L) (xs : Buffer K) (ys : Buffer K') (i : Nat)
    (hi : i < (zipWith f xs ys).size) :
    (zipWith f xs ys).get i hi =
      f (xs.get i (by simp at hi; omega)) (ys.get i (by simp at hi; omega)) :=
  get_ofFnInPlaceGen _ _ _ (fun _ _ => by rw [uget_eq_get, uget_eq_get]) _ _ _

/-- `m` copies of `x`: one uninitialised allocation and one write per element (no zero fill). -/
@[inline] def replicate (m : Nat) (x : K) : Buffer K :=
  replicateInPlace (uninit m) x

@[simp] theorem size_replicate (m : Nat) (x : K) : (replicate m x).size = m := by
  simp [replicate]

@[simp] theorem get_replicate (m : Nat) (x : K) {i : Nat} (h : i < (replicate m x).size) :
    (replicate m x).get i h = x :=
  get_replicateInPlace ..

theorem toArray_replicate (m : Nat) (x : K) : (replicate m x).toArray = Array.replicate m x := by
  apply Array.ext
  · simp
  · intro i h₁ h₂
    simp

theorem replicateInPlace_eq (xs : Buffer (Uninitialized n)) (x : K) :
    replicateInPlace xs x = replicate xs.size x := by
  rw [replicate, ← uninit_ext (xs := xs) (size_uninit xs.size).symm]

/-! ### Block-wise construction -/

omit [NeZero n] in
theorem toNat_add_of_lt_size {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt h

/-- Writes `g x j` at the elements `base + j` for `j, j + 1, …, w - 1` of `bs`. -/
@[specialize] def ofFnBlocks.inner {α : Type} {w : Nat} (g : α → Fin w → K) (x : α) (wu : USize)
    (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size) (j : USize)
    (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) : ByteArray :=
  if hj : j < wu then
    have hj' : j.toNat < w := hwu ▸ USize.lt_iff_toNat_lt.mp hj
    have he : (base + j).toNat = base.toNat + j.toNat := toNat_add_of_lt_size (by omega)
    inner g x wu hwu base hbu (j + 1)
      (uwriteElem bs (base + j) (g x ⟨j.toNat, hj'⟩)
        (by
          rw [he]
          exact Nat.le_trans (Nat.mul_add_le_mul_of_lt n (Nat.add_lt_add_left hj' _)) hs))
      (by rw [size_uwriteElem]; exact hs)
  else
    bs
termination_by w - j.toNat
decreasing_by
  have := toNat_add_one_of_lt hj
  omega

omit [NeZero n] in
theorem size_ofFnBlocks_inner {α : Type} {w : Nat} (g : α → Fin w → K) (x : α) (wu : USize)
    (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size) (j : USize)
    (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) :
    (ofFnBlocks.inner g x wu hwu base hbu j bs hs).size = bs.size := by
  fun_induction ofFnBlocks.inner with
  | case1 j bs hs hj hj' he ih => rw [ih, size_uwriteElem]
  | case2 => rfl

omit [NeZero n] in
/-- `ofFnBlocks.inner` does not change the elements below `base`. -/
theorem read_ofFnBlocks_inner_of_lt {α : Type} {w : Nat} (g : α → Fin w → K) (x : α)
    (wu : USize) (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size)
    (j : USize) (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) {e : Nat}
    (he : e < base.toNat) (h : e * n + n ≤ (ofFnBlocks.inner g x wu hwu base hbu j bs hs).size)
    (h' : e * n + n ≤ bs.size) :
    (read (ofFnBlocks.inner g x wu hwu base hbu j bs hs) (e * n) h : K) = read bs (e * n) h' := by
  fun_induction ofFnBlocks.inner with
  | case1 j bs hs hj hj' hbj ih =>
    rw [ih h (by simpa using h')]
    simp only [uwriteElem_eq]
    exact read_write_of_disjoint (W := K) _ _ (Or.inl (Nat.mul_add_le_mul_of_lt n (by omega)))
  | case2 => rfl

omit [NeZero n] in
/-- After `ofFnBlocks.inner` from `j`, element `base + b` (`b < w`) is `g x b` if it was for
`b < j`. -/
theorem read_ofFnBlocks_inner {α : Type} {w : Nat} (g : α → Fin w → K) (x : α) (wu : USize)
    (hwu : wu.toNat = w) (base : USize) (hbu : base.toNat + w ≤ USize.size) (j : USize)
    (bs : ByteArray) (hs : (base.toNat + w) * n ≤ bs.size) {b : Nat} (hb : b < w)
    (hbs : ∀ (_ : b < j.toNat) (h' : (base.toNat + b) * n + n ≤ bs.size),
      (read bs ((base.toNat + b) * n) h' : K) = g x ⟨b, hb⟩)
    (h : (base.toNat + b) * n + n ≤ (ofFnBlocks.inner g x wu hwu base hbu j bs hs).size) :
    (read (ofFnBlocks.inner g x wu hwu base hbu j bs hs) ((base.toNat + b) * n) h : K) =
      g x ⟨b, hb⟩ := by
  fun_induction ofFnBlocks.inner with
  | case1 j bs hs hj hj' hbj ih =>
    apply ih
    intro hb' h'
    rw [toNat_add_one_of_lt hj] at hb'
    simp only [uwriteElem_eq]
    by_cases hbj' : b = j.toNat
    · subst hbj'
      rw [read_eq_of_offset_eq (off' := (base + j).toNat * n) (by rw [hbj]) _
        (by simpa [hbj] using h'), read_write]
    · rw [read_write_of_disjoint (W := K) _ _ (Nat.mul_add_le_or_mul_add_le_of_ne n (by omega))]
      exact hbs (by omega) (by simpa using h')
  | case2 j bs hs hj =>
    have : ¬ j.toNat < w := fun h => hj (USize.lt_iff_toNat_lt.mpr (hwu ▸ h))
    exact hbs (by omega) h

/-- Writes the blocks `i, i + 1, …` below `m` (`g (f i) j` at element `i * w + j`) of `bs`, where
`k = i * w` is the first element of block `i` and `mu = m * w` the number of elements. The block
value `f i` is evaluated once per block, before the inner loop. -/
@[specialize] def ofFnBlocks.loop {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (mu : USize) (hmu : mu.toNat = m * w) (wu : USize) (hwu : wu.toNat = w) (i k : USize)
    (hk : k.toNat = i.toNat * w) (bs : ByteArray) (hs : m * w * n ≤ bs.size) : ByteArray :=
  if hlt : k < mu then
    have hkm : k.toNat < m * w := hmu ▸ USize.lt_iff_toNat_lt.mp hlt
    have hi : i.toNat < m := Nat.lt_of_mul_lt_mul_right (hk ▸ hkm)
    have hkw : k.toNat + w ≤ m * w := by
      rw [hk, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    have hmu' : m * w < USize.size := hmu ▸ mu.toNat_lt_size
    let x := f ⟨i.toNat, hi⟩
    loop f g mu hmu wu hwu (i + 1) (k + wu) (by
        have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hkm
        have hi1 : i < mu := USize.lt_iff_toNat_lt.mpr (by
          rw [hmu]; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) (hk ▸ hkm))
        rw [toNat_add_of_lt_size (by omega), toNat_add_one_of_lt hi1, hwu, Nat.succ_mul, hk])
      (ofFnBlocks.inner g x wu hwu k (by omega) 0 bs
        (Nat.le_trans (Nat.mul_le_mul_right _ hkw) hs))
      (by rw [size_ofFnBlocks_inner]; exact hs)
  else
    bs
termination_by m * w - k.toNat
decreasing_by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hkm
  rw [toNat_add_of_lt_size (by omega), hwu]
  omega

omit [NeZero n] in
theorem size_ofFnBlocks_loop {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (mu : USize) (hmu : mu.toNat = m * w) (wu : USize) (hwu : wu.toNat = w) (i k : USize)
    (hk : k.toNat = i.toNat * w) (bs : ByteArray) (hs : m * w * n ≤ bs.size) :
    (ofFnBlocks.loop f g mu hmu wu hwu i k hk bs hs).size = bs.size := by
  fun_induction ofFnBlocks.loop with
  | case1 i k hk bs hs hlt hkm hi hkw hmu' x ih => rw [ih, size_ofFnBlocks_inner]
  | case2 => rfl

omit [NeZero n] in
/-- After `ofFnBlocks.loop` from block `i`, element `a * w + b` is `g (f a) b` if it was for
`a < i`. -/
theorem read_ofFnBlocks_loop {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (mu : USize) (hmu : mu.toNat = m * w) (wu : USize) (hwu : wu.toNat = w) (i k : USize)
    (hk : k.toNat = i.toNat * w) (bs : ByteArray) (hs : m * w * n ≤ bs.size) {a b : Nat}
    (ha : a < m) (hb : b < w)
    (hbs : ∀ (_ : a < i.toNat) (h' : (a * w + b) * n + n ≤ bs.size),
      (read bs ((a * w + b) * n) h' : K) = g (f ⟨a, ha⟩) ⟨b, hb⟩)
    (h : (a * w + b) * n + n ≤ (ofFnBlocks.loop f g mu hmu wu hwu i k hk bs hs).size) :
    (read (ofFnBlocks.loop f g mu hmu wu hwu i k hk bs hs) ((a * w + b) * n) h : K) =
      g (f ⟨a, ha⟩) ⟨b, hb⟩ := by
  fun_induction ofFnBlocks.loop with
  | case1 i k hk bs hs hlt hkm hi hkw hmu' x ih =>
    have hw : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hkm
    have hi1 : i < mu := USize.lt_iff_toNat_lt.mpr (by
      rw [hmu]; exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw) (hk ▸ hkm))
    apply ih
    intro ha' h'
    rw [toNat_add_one_of_lt hi1] at ha'
    by_cases hai : a = i.toNat
    · subst hai
      have hoff : (i.toNat * w + b) * n = (k.toNat + b) * n := by rw [hk]
      rw [read_eq_of_offset_eq hoff _ (by rw [← hoff]; simpa using h')]
      exact read_ofFnBlocks_inner g (f ⟨i.toNat, hi⟩) wu hwu k _ 0 bs _ hb
        (fun h => absurd h (by simp)) _
    · have hlt' : a * w + b < k.toNat := by
        rw [hk]
        calc a * w + b < a * w + w := by omega
          _ = (a + 1) * w := (Nat.succ_mul ..).symm
          _ ≤ i.toNat * w := Nat.mul_le_mul_right _ (by omega)
      rw [read_ofFnBlocks_inner_of_lt _ _ _ _ _ _ _ _ _ hlt' _
        (by simpa [size_ofFnBlocks_inner] using h')]
      exact hbs (by omega) _
  | case2 i k hk bs hs hlt =>
    have hkm : ¬ k.toNat < m * w := fun h => hlt (USize.lt_iff_toNat_lt.mpr (hmu ▸ h))
    have : m ≤ i.toNat := by
      rw [hk] at hkm
      exact Nat.le_of_mul_le_mul_right (by omega) (Nat.lt_of_le_of_lt (Nat.zero_le _) hb)
    exact hbs (by omega) h

/-- The blocks written over `bs` when `bs` holds exactly `m * w` elements. The spec fallback is
for sizes that no allocation can hold. -/
@[inline] def ofFnBlocksBytes {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (bs : ByteArray) : Buffer K :=
  if hs : bs.size / n = m * w then
    if hm : m * w < USize.size ∧ w < USize.size then
      ofByteArray (ofFnBlocks.loop f g (USize.ofNatLT (m * w) hm.1) USize.toNat_ofNatLT
        (USize.ofNatLT w hm.2) USize.toNat_ofNatLT 0 0 (by simp) bs
        (hs ▸ Nat.div_mul_le_self _ _))
    else
      ofArray (Array.ofFn (ArrayType.flatten f g))
  else
    ofArray #[]

theorem size_ofFnBlocksBytes {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (bs : ByteArray) (hs : bs.size / n = m * w) : (ofFnBlocksBytes f g bs).size = m * w := by
  rw [ofFnBlocksBytes, dite_eq_left hs]
  split
  · simp [size_ofFnBlocks_loop, hs]
  · simp

/-- Element `e = i * w + j` of `ofFnBlocksBytes` is `g (f i) j`. -/
theorem get_ofFnBlocksBytes {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    (bs : ByteArray) (hs : bs.size / n = m * w) (e : Nat) (he : e < m * w) :
    ∀ h : e < (ofFnBlocksBytes f g bs).size,
      (ofFnBlocksBytes f g bs).get e h = ArrayType.flatten f g ⟨e, he⟩ := by
  by_cases hm : m * w < USize.size ∧ w < USize.size
  · rw [ofFnBlocksBytes, dite_eq_left hs, dite_eq_left hm]
    intro h
    rw [get_ofByteArray]
    have ha := Nat.div_lt_of_lt_mul_comm he
    have hb := Nat.mod_lt_of_lt_mul he
    have hoff : e * n = (e / w * w + e % w) * n := by rw [Nat.div_add_mod']
    rw [read_eq_of_offset_eq hoff _ (by rw [← hoff]; exact Nat.mul_add_le_of_lt_div h)]
    exact read_ofFnBlocks_loop f g _ _ _ _ 0 0 _ bs _ ha hb (fun h => absurd h (by simp)) _
  · rw [ofFnBlocksBytes, dite_eq_left hs, dite_eq_right hm]
    intro h
    rw [get_ofArray]
    simp

/-- The result of `ofFnBlocksBytes` depends only on the number of elements of `bs`. -/
theorem ofFnBlocksBytes_congr {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K)
    {a b : ByteArray} (hab : a.size / n = b.size / n) :
    ofFnBlocksBytes f g a = ofFnBlocksBytes f g b := by
  by_cases ha : a.size / n = m * w
  · have hb : b.size / n = m * w := hab ▸ ha
    refine ext_get ((size_ofFnBlocksBytes f g a ha).trans (size_ofFnBlocksBytes f g b hb).symm)
      fun e hea heb => ?_
    have he : e < m * w := size_ofFnBlocksBytes f g a ha ▸ hea
    rw [get_ofFnBlocksBytes f g a ha e he, get_ofFnBlocksBytes f g b hb e he]
  · rw [ofFnBlocksBytes, ofFnBlocksBytes, dite_eq_right ha,
      dite_eq_right fun hb => ha (hab.trans hb)]

/-- `ofFnBlocksInPlace` without the run-time choice of memory. -/
@[inline] def ofFnBlocksInPlaceCore (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) : Buffer K :=
  Quot.lift (ofFnBlocksBytes f g) (fun _ _ h => ofFnBlocksBytes_congr f g h.1) xs

/-- Reuses the memory of `xs` when it is exclusive, else starts from a fresh uninitialised
allocation of the same size, and runs the loop directly: at run time `m * w < USize.size` and `xs`
holds `m * w` elements, so `ofFnBlocksBytes` would take this branch. When `m * w = 0` the loop does
not start, so `w.toUSize` is only used when `w ≤ m * w`. -/
@[inline] unsafe def ofFnBlocksInPlaceImpl (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (_h : xs.size = m * w) : Buffer K :=
  ofByteArray (ofFnBlocks.loop f g (m * w).toUSize lcProof w.toUSize lcProof 0 0 lcProof
    (Bytes.unshareUninit (unsafeToByteArray xs)) lcProof)

/-- Fills the uninitialised buffer `xs` of `m * w` elements block-wise: element `i * w + j` is
`g (f i) j`, in the memory of `xs` when it is exclusive. `f i` is evaluated once per block, `g`
once per element. -/
@[implemented_by ofFnBlocksInPlaceImpl] def ofFnBlocksInPlace (xs : Buffer (Uninitialized n))
    {α : Type} {m w : Nat} (f : Fin m → α) (g : α → Fin w → K) (_h : xs.size = m * w) :
    Buffer K :=
  ofFnBlocksInPlaceCore xs f g

/-- `m` blocks of width `w`: element `i * w + j` is `g (f i) j`, component `j` of the block value
`f i`. One uninitialised allocation, each element written once; `f i` is evaluated once per block,
`g` once per element. -/
@[inline] def ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K) : Buffer K :=
  ofFnBlocksInPlace (uninit (m * w)) f g (size_uninit _)

/-! #### Laws -/

@[simp] theorem size_ofFnBlocksInPlace (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) :
    (ofFnBlocksInPlace xs f g h).size = m * w := by
  induction xs using Buffer.ind with | _ bs => exact size_ofFnBlocksBytes f g bs h

theorem get_ofFnBlocksInPlace_flatten (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) (e : Nat)
    (he : e < (ofFnBlocksInPlace xs f g h).size) :
    (ofFnBlocksInPlace xs f g h).get e he = ArrayType.flatten f g ⟨e, by simpa using he⟩ := by
  induction xs using Buffer.ind with | _ bs => exact get_ofFnBlocksBytes f g bs h e _ he

@[simp] theorem get_ofFnBlocksInPlace (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) (i : Fin m) (j : Fin w)
    (hij : i.val * w + j.val < (ofFnBlocksInPlace xs f g h).size) :
    (ofFnBlocksInPlace xs f g h).get (i.val * w + j.val) hij = g (f i) j :=
  (get_ofFnBlocksInPlace_flatten ..).trans (ArrayType.flatten_block_index f g i j)

theorem toArray_ofFnBlocksInPlace (xs : Buffer (Uninitialized n)) {α : Type} {m w : Nat}
    (f : Fin m → α) (g : α → Fin w → K) (h : xs.size = m * w) :
    (ofFnBlocksInPlace xs f g h).toArray = Array.ofFn (ArrayType.flatten f g) := by
  apply Array.ext
  · simp
  · intro e h₁ h₂
    rw [getElem_toArray, get_ofFnBlocksInPlace_flatten, Array.getElem_ofFn]

@[simp] theorem size_ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K) :
    (ofFnBlocks m w f g).size = m * w :=
  size_ofFnBlocksInPlace ..

@[simp] theorem get_ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K)
    (i : Fin m) (j : Fin w) (h : i.val * w + j.val < (ofFnBlocks m w f g).size) :
    (ofFnBlocks m w f g).get (i.val * w + j.val) h = g (f i) j :=
  get_ofFnBlocksInPlace ..

/-- Element `k` of `ofFnBlocks m w f g` is `g (f (k / w)) (k % w)`. -/
theorem toArray_ofFnBlocks (m w : Nat) {α : Type} (f : Fin m → α) (g : α → Fin w → K) :
    (ofFnBlocks m w f g).toArray = Array.ofFn (ArrayType.flatten f g) :=
  toArray_ofFnBlocksInPlace ..

end Buffer

end NumLean
