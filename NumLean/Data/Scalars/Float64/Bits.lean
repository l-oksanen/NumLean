module

public import Init.Data.Float.Float
public import Init.Data.Float.Model.Float

/-!
# `Float.ofBits` is a left inverse of `Float.toBits`

Every `Float` round trips through its bit pattern: `Float.ofBits x.toBits = x`. The proof goes
through the logical model: `Float.Model.ofBits` unpacks the bit pattern into an `UnpackedFloat`
and packs it again, and unpacking then packing a valid bit pattern (one whose `NaN`s are the
canonical `NaN`) is the identity, generically in the `Format`
(`Float.Model.UnpackedFloat.pack_unpack`).

This file only imports `Init`, so it could be upstreamed to core. The converse direction (`unpack`
after `pack`, canonical unpacking, overflow) is in `NumLean.Data.Scalars.IEEE.Pack`.
-/

@[expose] public section

namespace Float.Model.UnpackedFloat

theorem Sign.toBitVec_ofBitVec (b : BitVec 1) : (Sign.ofBitVec b).toBitVec = b := by
  unfold Sign.ofBitVec
  split
  · simp_all [Sign.toBitVec]
  · simp only [Sign.toBitVec]
    bv_omega

/-- A packed float is the concatenation of its sign, exponent and mantissa fields. -/
theorem packComponents_unpack {spec : Format} (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) =
      b := by
  ext i hi
  simp only [packComponents, Sign.toBitVec_ofBitVec, unpackSign, unpackExponent, unpackMantissa,
    BitVec.getElem_append, BitVec.getElem_extractLsb']
  rw [← BitVec.getLsbD_eq_getElem]
  split
  · simp
  · split
    · congr 1; omega
    · congr 1; omega

/-- Prepending the implicit bit to a mantissa adds `2 ^ n`. -/
theorem toNat_one_append {n : Nat} (m : BitVec n) : (1#1 ++ m).toNat = 2 ^ n + m.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, BitVec.toNat_one, Nat.one_mul,
    ← Nat.mul_one (2 ^ n), Nat.two_pow_add_eq_or_of_lt m.isLt 1]
  decide

/--
Unpacking a valid bit pattern and packing it again gives back the same bit pattern. Validity is
needed because `unpack` forgets the payload of a `NaN` and `pack` produces the canonical `NaN`.
-/
theorem pack_unpack {spec : Format} {b : BitVec spec.numBits} (h : spec.Valid b) :
    pack spec (unpack spec b) = b := by
  have hW : 4 ≤ 2 ^ spec.exponentBits := Nat.pow_le_pow_right (n := 2) (by decide) spec.he
  simp only [unpack]
  by_cases hE : unpackExponent b = -1#_
  · rw [ite_eq_left hE]
    by_cases hm : unpackMantissa b = 0#_
    · -- infinity
      rw [ite_eq_left hm]
      conv => rhs; rw [← packComponents_unpack b]
      rw [pack, packedInfinity, hE, hm]
      rfl
    · -- `NaN`, which is the canonical one by validity
      rw [ite_eq_right hm, pack]
      exact (h.eq_packedNaN hE hm).symm
  · rw [ite_eq_right hE]
    have hE' : (unpackExponent b).toNat < 2 ^ spec.exponentBits - 1 := by
      have := (unpackExponent b).isLt
      have : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
        intro h'; apply hE
        rw [BitVec.neg_one_eq_allOnes, ← BitVec.toNat_inj, BitVec.toNat_allOnes, h']
      omega
    conv => rhs; rw [← packComponents_unpack b]
    by_cases hz : unpackExponent b = 0#_
    · rw [ite_eq_left hz]
      by_cases hm : unpackMantissa b = 0#_
      · -- zero
        rw [dite_eq_left hm, pack, packedZero, hz, hm]
        rfl
      · -- subnormal: the biased exponent is `1` and the mantissa has fewer than
        -- `mantissaBitsWithoutImplicit` significant bits
        rw [dite_eq_right hm, pack]
        have hm' : (unpackMantissa b).toNat ≠ 0 := fun h0 =>
          hm (BitVec.eq_of_toNat_eq (by rw [h0, BitVec.toNat_zero]))
        have hlog : (unpackMantissa b).toNat.log2 < spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_lt hm').2 (unpackMantissa b).isLt
        simp only [hz, BitVec.toNat_zero, Int.natCast_zero]
        rw [ite_eq_right, ite_eq_right, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        · simp only [Format.mantissaBits]; omega
        · omega
    · -- normal: the biased exponent is the exponent field and the mantissa with its implicit
      -- bit has exactly `mantissaBits` significant bits
      rw [ite_eq_right hz, pack]
      have hval : (((unpackExponent b).toNat : Int) -
          (spec.exponentBias + spec.mantissaBitsWithoutImplicit) + spec.exponentBias +
          spec.mantissaBitsWithoutImplicit).toNat = (unpackExponent b).toNat := by
        omega
      have hlog : (1#1 ++ unpackMantissa b).toNat.log2 = spec.mantissaBitsWithoutImplicit := by
        have := (unpackMantissa b).isLt
        rw [toNat_one_append, Nat.log2_eq_iff (Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.two_pow_pos _) (Nat.le_add_right _ _))), Nat.pow_succ]
        omega
      rw [hval, hlog, ite_eq_right (by omega),
        ite_eq_left (by simp only [Format.mantissaBits]; omega),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, toNat_one_append, Nat.add_mod_left,
        Nat.mod_eq_of_lt (unpackMantissa b).isLt]

end Float.Model.UnpackedFloat

namespace Float.Model

theorem ofBits_toBits (x : Float.Model) : Float.Model.ofBits x.toBits = x := by
  cases x with
  | mk bits valid =>
    simp only [ofBits, pack, UnpackedFloat.pack_unpack valid, UInt64.ofBitVec_toBitVec]

end Float.Model

namespace Float

@[simp]
theorem ofBits_toBits (x : Float) : Float.ofBits x.toBits = x := by
  cases x with
  | ofModel x => simp only [Float.ofBits, Float.toBits, Float.Model.ofBits_toBits]

theorem toBits_injective : Function.Injective Float.toBits := fun x y h => by
  rw [← ofBits_toBits x, h, ofBits_toBits]

end Float
