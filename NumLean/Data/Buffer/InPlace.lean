module

public import NumLean.Data.Buffer.Ops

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

The logical definitions are the verified `ofUFn.loop` and `mapUIdx.loop` over the representing
bytes. The `unsafe` implementations choose which memory these loops start from (reused, or fresh
and uninitialised), which yields the same buffer because a loop's result does not depend on the
bytes it overwrites (`ofFnBytes_congr`, `mapIdxBytes_congr`), and they call the loop directly
(arrays have fewer than `USize.size` elements at run time), so the spec fallback for
`m ≥ USize.size` is not compiled. The loops are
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

/-- `m * n` bytes, not written. -/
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
    loop f mu hmu (i + 1) (uwriteElem bs i (f i hi') (Nat.le_trans (mul_add_le_mul n hi') hs))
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
      rw [read_write_of_disjoint (W := K) _ _ (mul_add_le_or n hki')]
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
        (by rw [hk, size_ofUFn_loop]; exact mul_add_le_of_lt_div (by omega))
      have e₂ := read_ofUFn_loop (n := n) f (USize.ofNatLT m hm) (USize.toNat_ofNatLT (h := hm)) 0 b
        (hb ▸ Nat.div_mul_le_self _ _) hkm (fun h => absurd h (by simp))
        (by rw [hk, size_ofUFn_loop]; exact mul_add_le_of_lt_div (by omega))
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
      (by rw [hk, size_ofUFn_loop]; exact mul_add_le_of_lt_div (by omega))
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
    have hb : i.toNat * n + n ≤ bs.size := Nat.le_trans (mul_add_le_mul n hi') hs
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
        f k hk (read orig (k.toNat * n) (Nat.le_trans (mul_add_le_mul n hk) ho)))
    (hrest : ∀ j (_ : i.toNat ≤ j) (hj : j < m) (h' : j * n + n ≤ bs.size),
      (read bs (j * n) h' : K) = read orig (j * n) (Nat.le_trans (mul_add_le_mul n hj) ho))
    (h : k.toNat * n + n ≤ (mapUIdx.loop f mu hmu i bs hs).size) :
    (read (mapUIdx.loop f mu hmu i bs hs) (k.toNat * n) h : L) =
      f k hk (read orig (k.toNat * n) (Nat.le_trans (mul_add_le_mul n hk) ho)) := by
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
        rw [read_write_of_disjoint (W := L) _ _ (mul_add_le_or n hki')]
        exact hdone (by omega) (by simpa using h')
    · intro j hj hjm h'
      rw [hi1] at hj
      simp only [uwriteElem_eq]
      have hji : j ≠ i.toNat := by omega
      rw [read_write_of_disjoint (W := L) _ _ (mul_add_le_or n hji)]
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
        g i (read bs (i * n) (mul_add_le_of_lt_div (hs ▸ i.2))))
  else
    ofArray #[]

/-- Element `i` of `mapIdxBytes` is `g i` of element `i` of `bs`, when `f` and `g` agree. -/
theorem read_mapIdxBytes {m : Nat} (f : (i : USize) → i.toNat < m → K → L) (g : Fin m → K → L)
    (hfg : ∀ i hi x, f i hi x = g ⟨i.toNat, hi⟩ x) (bs : ByteArray) (hs : bs.size / n = m)
    (i : Nat) (him : i < m) :
    ∀ hi : i < (mapIdxBytes f g bs).size, (mapIdxBytes f g bs).get i hi =
      g ⟨i, him⟩ (read bs (i * n) (mul_add_le_of_lt_div (hs ▸ him))) := by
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
      (by rw [hk, size_mapUIdx_loop]; exact mul_add_le_of_lt_div (by omega))
    simp only [hk] at e₁
    refine e₁.trans ?_
    rw [hfg]
    simp only [hk]
  · have e : mapIdxBytes f g bs = ofArray (Array.ofFn fun i : Fin m =>
        g i (read bs (i * n) (mul_add_le_of_lt_div (hs ▸ i.2)))) := by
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


end Buffer

end NumLean
