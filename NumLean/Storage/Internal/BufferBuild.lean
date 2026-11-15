module

public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Internal.Array
public import NumLean.Mathlib.Data.UInt

/-!
# Filling a `Buffer` with a function of the index

The loops, invariants and run-time machinery of `Buffer.uninit`, `Buffer.ofUFnInPlace` and
`Buffer.ofFnInPlace` of `NumLean/Storage/BufferBuild.lean`: `Buffer.uninitImpl`, the loop
`Buffer.ofUFn.loop` with `size_ofUFn_loop` and `read_ofUFn_loop`, `Buffer.ofFnBytes` with
`ofFnBytes_congr` and `get_ofFnBytes`, `Buffer.ofFnInPlaceCore`, the `unsafe`
`Buffer.ofFnInPlaceGenImpl` and `Buffer.ofFnInPlaceGen`, with `ofFnInPlaceGen_ofByteArray`,
`size_ofFnInPlaceGen` and `get_ofFnInPlaceGen`.

The logical definitions are the verified loops over the representing bytes. The `unsafe`
implementations choose which memory the loop starts from (reused, or fresh and uninitialised), which
yields the same buffer because a loop's result does not depend on the bytes it overwrites
(`ofFnBytes_congr`), and they call the loop directly (arrays have fewer than `USize.size` elements
at run time), so the spec fallback for `m ≥ USize.size` is not compiled. The loops are
`@[specialize]`d on the element function. The maps are in `NumLean/Storage/Internal/BufferBuildMap.lean`
and the block-wise construction in `NumLean/Storage/Internal/BufferBuildBlocks.lean`.
-/

@[expose] public section

namespace NumLean

open ByteRepr

namespace Buffer

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n]

/-- Run-time body of `uninit`, attached with `@[implemented_by]`: `m * n` bytes from
`Bytes.allocUninit`, not written. Sound because the logical definition is `m * n` zero bytes and the
`Uninitialized` elements carry no data, so no operation can tell the two apart; `Buffer.ofByteArray`
takes the size `m * n` from the allocation, which `allocUninit` makes exact. -/
@[inline] unsafe def uninitImpl (m : Nat) : Buffer (Uninitialized n) :=
  ofByteArray (Bytes.allocUninit (m * n))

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
  have := USize.toNat_add_one_of_lt hi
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
    rw [USize.toNat_add_one_of_lt hi] at hk'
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

end Buffer

end NumLean
