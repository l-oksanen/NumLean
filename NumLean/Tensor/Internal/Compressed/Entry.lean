module

public import NumLean.Tensor.Basic

/-!
# `Tensor.Internal.entry`: the entry found at a position

`entry v r` is the value `v[k]` at the position `k` that a search found (`r = some k`), and `0` if nothing was
found: the body of `CompressedLayout.get` and of `SparseVector.get`. An operation on the values gives the
operation on the entries when it fixes `0` (`entry_map`, `entry_add`).
-/

@[expose] public section

namespace NumLean

universe u

namespace Tensor.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X]

variable {n : Nat} (v : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))

/-- The entry of `v` at a found position, `0` if nothing is found: the body of `SparseVector.get`. -/
def entry (r : Option (Fin n)) : X :=
  match r with
  | some k => v[k]
  | none => 0

/-- The entry found in values `w` that are `F` of the values `v`, for an `F` that fixes `0`. -/
theorem entry_map (r : Option (Fin n)) (w : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))
    (F : X → X) (hF : F 0 = 0) (hvw : ∀ k : Fin n, w[k] = F v[k]) :
    entry w r = F (entry v r) := by
  rcases r with _ | k
  · exact hF.symm
  · exact hvw k

/-- `entry_map` for a sum of two value tensors. -/
theorem entry_add [Add X] (r : Option (Fin n)) (v' w : Tensor X (Fin n) (Ks := Ks) (K := K) (nX := nX) (nI := n))
    (h0 : (0 : X) + 0 = 0) (hw : ∀ k : Fin n, w[k] = v[k] + v'[k]) :
    entry w r = entry v r + entry v' r := by
  rcases r with _ | k
  · exact h0.symm
  · exact hw k

end Tensor.Internal

end NumLean
