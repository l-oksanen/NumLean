module

public import NumLean.Storage.Internal.BufferBuild

/-!
# The maps of a `Buffer` that reuse the memory

The loops, invariants and run-time machinery of `Buffer.mapUIdxInPlace`, `Buffer.mapIdxInPlace`,
`Buffer.mapInPlace` and `Buffer.zipWithInPlace` of `NumLean/Storage/BufferBuild.lean`:
`Buffer.mapUIdx.loop` with `size_mapUIdx_loop` and `read_mapUIdx_loop`, `Buffer.mapIdxBytes` with
`read_mapIdxBytes` and `mapIdxBytes_congr`, `Buffer.mapIdxInPlaceCore`, the `unsafe`
`Buffer.mapIdxInPlaceGenImpl` and `Buffer.mapIdxInPlaceGen`, with `size_mapIdxInPlaceGen` and
`get_mapIdxInPlaceGen`. The loop `Buffer.ofUFn.loop` of
`NumLean/Storage/Internal/BufferBuild.lean` writes the fresh buffer when the argument is shared.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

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
  have := USize.toNat_add_one_of_lt hi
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
    have hi1 := USize.toNat_add_one_of_lt hi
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
      hab.2 _ (by omega) (by omega)]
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

end MapInPlace

end Buffer

end NumLean
