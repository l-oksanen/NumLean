module

public import NumLean.Kernel.Compile.Internal.Rules
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas

/-!
# Lookup maps as inputs of a kernel

`compile_ofFn` translates `map.get i` (`LookupMap m n`, `Tensor/Lookup.lean`) to a load of an input buffer of
integers: `AnyBuf.ofLookupMap map`, whose entries are the entries of the table and whose range is `[0, n]`
(`map.bounded`), so the integer analysis of a launch knows the bound of every index it reads.

**The storage the C reads.** A compiled kernel reads a buffer of `int` as 32-bit signed integers
(`Host.storeOK`). For `n ≤ 2 ^ 31` the table's entries are below `2 ^ 31`, and the 32-bit words of
`IndexArray.toBuffer UInt32` (no copy when the table is stored in 32-bit words) are the bytes of an `int32_t` array:
`Buffer.asInt32` reads the same bytes as `Int32` (no copy). Beyond `2 ^ 31` the storage is the 64-bit words
(`toBuffer64Wrapping`), which no compiled text reads: such a launch runs the semantics.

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

end NumLean

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The table of a lookup map as an input buffer of integers**, with the range `[0, n]` of its entries. -/
def AnyBuf.ofLookupMap {m n : Nat} (map : LookupMap m n) : AnyBuf R .int :=
  .ints m [m] (fun j => if h : j < m then ((map.table[(⟨j, h⟩ : Fin m)] : Nat) : Int) else 0)
    (if h : n ≤ 2 ^ 31 then
      .i32 (Buffer.asInt32 (map.table.toBuffer UInt32 (fun i => Nat.lt_of_lt_of_le (map.bounded i) h)))
    else .u64 map.table.toBuffer64Wrapping)
    ⟨0, n⟩
    (fun j => by
      show (0 : Int) ≤ _ ∧ _ ≤ (n : Int)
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
  rw [hb, he, BufView.Lemmas.read_natCast _ _ i.isLt]
  show (if h : (i : Nat) < m then ((map.table[(⟨i, h⟩ : Fin m)] : Nat) : Int) else 0) = _
  simp only [i.isLt, ↓reduceDIte]
  rfl

end Compile

end NumLean.KernelLang
