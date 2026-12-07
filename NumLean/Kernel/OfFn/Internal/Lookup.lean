/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.OfFn.Internal.Rules
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas

/-!
# Lookup maps as inputs of a kernel

`compile_ofFn` translates `map.get i` (`LookupMap m n`, `Tensor/Lookup.lean`) to a load of an input buffer of
integers: `AnyBuf.ofLookupMap map`, whose entries are the entries of the table and whose range is `[0, n]`
(`map.bounded`), so the integer analysis of a launch knows the bound of every index it reads.

**The storage the C reads** (`lookupStore`). A compiled kernel reads a buffer of `int` as 32-bit signed integers
(`Host.storeOK`). For `n ≤ 2 ^ 31` the table's entries are below `2 ^ 31`, and the 32-bit words of
`IndexArray.toBuffer UInt32` (no copy when the table is stored in 32-bit words) are the bytes of an `int32_t` array:
`Buffer.asInt32` reads the same bytes as `Int32` (no copy). For `n ≤ 2 ^ 63` the storage is the 64-bit words, which
no host text reads (such a launch runs the semantics; a device reads them); beyond, the entries themselves
(`HostInts.elems`), which no compiled code reads. The buffer's elements are those of its storage
(`Lemmas.get_lookupStore`).

The step lemma is `Compile.Lemmas.lookupGet`.
-/

@[expose] public section

namespace NumLean

/-- The same bytes read as `Int32` (no copy): `Int32`'s byte representation is `UInt32`'s, through
`Int32.ofUInt32`. -/
def Buffer.asInt32 (b : Buffer UInt32) : Buffer Int32 :=
  Quot.lift (fun bs => (Quot.mk _ bs : Buffer Int32))
    (fun a b h => Quot.sound ⟨h.1, fun i ha hb => by
      show Int32.ofUInt32 _ = Int32.ofUInt32 _
      rw [h.2 i ha hb]⟩) b

/-- `Buffer.asInt32` keeps the number of elements. -/
theorem Buffer.Lemmas.size_asInt32 (b : Buffer UInt32) : (Buffer.asInt32 b).size = b.size := by
  induction b using Quot.ind
  rfl

/-- An element of `Buffer.asInt32 b` is the element of `b` read as `Int32`. -/
theorem Buffer.Lemmas.get_asInt32 (b : Buffer UInt32) (j : Nat) (h : j < (Buffer.asInt32 b).size) :
    (Buffer.asInt32 b).get j h = Int32.ofUInt32 (b.get j (Buffer.Lemmas.size_asInt32 b ▸ h)) := by
  induction b using Quot.ind
  rfl

/-- A word below `2 ^ 31` read as `Int32` is its value. -/
theorem Lemmas.toInt_ofUInt32 (u : UInt32) (h : u.toNat < 2 ^ 31) : (Int32.ofUInt32 u).toInt = u.toNat := by
  rw [Int32.toInt]
  show u.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_of_msb]
  · rfl
  · rw [BitVec.msb_eq_decide]; simp only [UInt32.toNat_toBitVec, decide_eq_false_iff_not]; omega

end NumLean

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The storage of the table of a lookup map**: the 32-bit words of the table read as `Int32` (no copy when the
table is stored in 32-bit words) when `n ≤ 2 ^ 31`, the 64-bit words when `n ≤ 2 ^ 63`, and the entries for the
semantics alone beyond (`HostInts.elems`: no compiled code reads them). -/
def lookupStore {m n : Nat} (map : LookupMap m n) : IntStore :=
  if h : n ≤ 2 ^ 31 then
    .host (.i32 (Buffer.asInt32 (map.table.toBuffer UInt32 (fun i => Nat.lt_of_lt_of_le (map.bounded i) h))))
  else if h' : n ≤ 2 ^ 63 then
    .host (.u64 (map.table.toBuffer UInt64 (fun i => Nat.lt_of_lt_of_le (map.bounded i) h')))
  else .host (.elems m fun j => if hj : j < m then ((map.table[(⟨j, hj⟩ : Fin m)] : Nat) : Int) else 0)

/-- The storage of the table holds its `m` entries. -/
theorem Lemmas.size_lookupStore {m n : Nat} (map : LookupMap m n) : (lookupStore map).size = m := by
  unfold lookupStore
  split
  · show (Buffer.asInt32 _).size = m
    rw [Buffer.Lemmas.size_asInt32]; exact IndexArray.Lemmas.size_toBuffer (W := UInt32) _ _
  · split
    · show (IndexArray.toBuffer UInt64 _ _).size = m
      exact IndexArray.Lemmas.size_toBuffer (W := UInt64) _ _
    · rfl

/-- The integers of the storage of the table are its entries, and zero beyond. -/
theorem Lemmas.get_lookupStore {m n : Nat} (map : LookupMap m n) (j : Nat) :
    (lookupStore map).get j = if hj : j < m then ((map.table[(⟨j, hj⟩ : Fin m)] : Nat) : Int) else 0 := by
  unfold lookupStore
  split
  · rename_i hn
    let buf := map.table.toBuffer UInt32 (fun i => Nat.lt_of_lt_of_le (map.bounded i) hn)
    have hs : buf.size = m := IndexArray.Lemmas.size_toBuffer (W := UInt32) _ _
    have hs' : (Buffer.asInt32 buf).size = m := by rw [Buffer.Lemmas.size_asInt32, hs]
    show (if h : j < (Buffer.asInt32 buf).size then ((Buffer.asInt32 buf).get j h).toInt else 0) = _
    by_cases hj : j < m
    · have hj' : j < (Buffer.asInt32 buf).size := by omega
      simp only [hj, hj', ↓reduceDIte]
      rw [Buffer.Lemmas.get_asInt32]
      have e := IndexArray.Lemmas.get_toBuffer (W := UInt32) map.table
        (fun i => Nat.lt_of_lt_of_le (map.bounded i) hn) ⟨j, hj⟩
      have hb := map.bounded ⟨j, hj⟩
      have e' : (buf.get j (by omega)).toNat = map.table[(⟨j, hj⟩ : Fin m)] := e
      rw [Lemmas.toInt_ofUInt32 _ (by omega), e']
    · have hj' : ¬ j < (Buffer.asInt32 buf).size := by omega
      simp only [hj, hj', ↓reduceDIte]
  · split
    · rename_i _ hn
      let buf := map.table.toBuffer UInt64 (fun i => Nat.lt_of_lt_of_le (map.bounded i) hn)
      have hs : buf.size = m := IndexArray.Lemmas.size_toBuffer (W := UInt64) _ _
      show (if h : j < buf.size then ((buf.get j h).toNat : Int) else 0) = _
      by_cases hj : j < m
      · have hj' : j < buf.size := by omega
        simp only [hj, hj', ↓reduceDIte]
        have e := IndexArray.Lemmas.get_toBuffer (W := UInt64) map.table
          (fun i => Nat.lt_of_lt_of_le (map.bounded i) hn) ⟨j, hj⟩
        have e' : (buf.get j hj').toNat = map.table[(⟨j, hj⟩ : Fin m)] := e
        rw [e']
      · have hj' : ¬ j < buf.size := by omega
        simp only [hj, hj', ↓reduceDIte]
    · show (if j < m then _ else _) = _
      by_cases hj : j < m <;> simp [hj]

/-- **The table of a lookup map as an input buffer of integers**, with the range `[0, n]` of its entries. -/
def AnyBuf.ofLookupMap {m n : Nat} (map : LookupMap m n) : AnyBuf R .int :=
  .ints (lookupStore map) [m] ⟨0, n⟩
    (fun j => by
      show (0 : Int) ≤ _ ∧ _ ≤ (n : Int)
      rw [Lemmas.get_lookupStore]
      split
      · rename_i hj
        have := map.bounded ⟨j, hj⟩
        constructor <;> omega
      · constructor <;> omega)
    ⟨Int.le_refl 0, by show (0 : Int) ≤ (n : Int); omega⟩

namespace Compile

variable {S : Sig} {Γ : List Ty} {c : Ctx R S} {ρ : Env R Γ}

/-- **`map.get i`**: the load of the table at the position of `i`. -/
theorem Lemmas.lookupGet {m n : Nat} (b : Var S.bufs .int) (map : LookupMap m n)
    (hb : c.bufs.get b = (AnyBuf.ofLookupMap (R := R) map).view) {e : Expr S Γ .int} {i : Fin m}
    (he : e.eval c ρ = ((i : Nat) : Int)) :
    (Expr.load b e).eval c ρ = ((IndexType.toFin (map.get i)).val : Int) := by
  show (c.bufs.get b).read (e.eval c ρ) = _
  have hi : (i : Nat) < (AnyBuf.ofLookupMap (R := R) map).view.size := by
    show (i : Nat) < (lookupStore map).size
    rw [Lemmas.size_lookupStore]; exact i.isLt
  rw [hb, he, BufView.Lemmas.read_natCast _ _ hi]
  show (lookupStore map).get i = _
  rw [Lemmas.get_lookupStore]
  simp only [i.isLt, ↓reduceDIte]
  rfl

end Compile

end NumLean.KernelLang
