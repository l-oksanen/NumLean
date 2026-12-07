/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Idx.Instances

/-!
# Lemmas of `Index/Idx/Instances.lean`

The theorems about the instances of `Index/Idx/Instances.lean` that the instances do not need.
-/

@[expose] public section

namespace NumLean

namespace Idx

variable {lo hi : Int}

/-- The value of `fromFin k` is `lo + k`. -/
@[simp]
theorem Lemmas.val_fromFin (k : Fin (hi - lo).toNat) : ((IndexType.fromFin k : Idx lo hi) : Int) = lo + k := rfl

open NumLean.Idx.Lemmas

/-- The position `toFin i` of an index is `(i - lo).toNat`. -/
@[simp]
theorem Lemmas.indexType_toFin_val (i : Idx lo hi) :
    ((IndexType.toFin i : Fin (hi - lo).toNat) : Nat) = (i.val - lo).toNat :=
  rfl

end Idx

/-! ### Indexing by an `Idx` of other bounds

An `i : Idx lo hi` is a raw index into an index type `I` that accepts raw `Int` indices, through its
value: `UntypedIndex I (Idx lo hi) (fun i => dom i.val)` from `UntypedIndex I Int dom`, with
`ofRaw i h = ofRaw i.val h`. The `GetElem` and `SetElem` instances of `Tensor` at an untyped index then give
`x[i]` for `i : Idx 0 n` on `R^[Idx (-1) (n + 1)]` and on `R^[m]`, and `x[i, j]` with components of other
bounds, with the bound `-1 ≤ i.val ∧ i.val < n + 1` found by `idx_bounds`
(`NumLean/Tactic/IdxBounds.lean`). The simp lemmas `Idx.Lemmas.getElem_eq_getElem_val` and
`Idx.Lemmas.setElem_eq_setElem_val` that turn it into the raw `Int` read are in `Tensor/BasicLemmas.lean`.

Priority below the reflexive instance `UntypedIndex.instRefl` (`low`): a product component whose type is the
tensor's own `Idx lo hi` keeps the reflexive instance, with domain `True` and no bound to prove. -/

end NumLean
