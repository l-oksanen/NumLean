module

/-!
# Untyped indices

The class `UntypedIndex idx idx' dom`: a raw index `i : idx'` with `dom i` names an index of the
type `idx`, by the partial inverse `ofRaw : (i : idx') → dom i → idx`, which is injective
(`ofRaw_injective`). The raw type `idx'` is an input, so one index type can accept several raw types
(`Fin n` reads at a `Nat`, an `Int`, an `Int64`, ...); the validity condition `dom` is an
out-parameter. There is no map back from `idx` to `idx'`: nothing reads an index through its raw form.

Instances: `Fin n` (raw `Nat`, with `(· < n)`), products (componentwise), and the low-priority
reflexive instance `UntypedIndex.instRefl` (an index type is its own raw type, with no condition).
The raw integer types of `Fin n` (`Int`, `Int64`, `Int32`, `USize`) are in
`NumLean/Index/Instances/UntypedIndex.lean`; those of `Idx lo hi` (`Int`, `Nat`, `Int64`, `Int32`) in
`NumLean/Index/Instances/Idx.lean`.
-/

@[expose] public section

namespace NumLean

/-- A raw index `i : idx'` with `dom i` names an index of `idx` (`ofRaw`), injectively. -/
class UntypedIndex (idx : Type u) (idx' : Type v) (dom : outParam (idx' → Prop)) where
  ofRaw : (i : idx') → dom i → idx
  ofRaw_injective : ∀ {i j : idx'} (hi : dom i) (hj : dom j), ofRaw i hi = ofRaw j hj → i = j

/-- The identity: an index type is its own raw type, with no validity condition. It lets a
product mix typed and raw components, such as `x[i, 0, j]` with `i j : Fin _`. Low priority,
so `Fin n` and `ℕ` components keep the instance with `(· < n)`. -/
instance (priority := low) UntypedIndex.instRefl {I : Type u} : UntypedIndex I I (fun _ => True) where
  ofRaw i _ := i
  ofRaw_injective _ _ h := h

instance instUntypedIndexFinNatLt {n : Nat} : UntypedIndex (Fin n) Nat (· < n) where
  ofRaw i h := ⟨i, h⟩
  ofRaw_injective _ _ h := congrArg Fin.val h

instance instUntypedIndexProdAndFstSnd {I J I' J' : Type _} {idom : I' → Prop} {jdom : J' → Prop}
    [UntypedIndex I I' idom] [UntypedIndex J J' jdom] :
    UntypedIndex (I × J) (I' × J') (fun ij => idom ij.1 ∧ jdom ij.2) where
  ofRaw ij h := (UntypedIndex.ofRaw ij.1 h.1, UntypedIndex.ofRaw ij.2 h.2)
  ofRaw_injective hi hj h :=
    Prod.ext (UntypedIndex.ofRaw_injective hi.1 hj.1 (congrArg Prod.fst h))
      (UntypedIndex.ofRaw_injective hi.2 hj.2 (congrArg Prod.snd h))
