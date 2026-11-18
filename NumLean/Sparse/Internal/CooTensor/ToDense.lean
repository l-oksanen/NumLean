module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Storage.IndexArrayLemmas

/-!
# `CooTensor.toDense`: the folds of the entries at one position

`CooTensor.toDense` at an index is `Fin.foldl n (fun acc k => if idx[k] = c then acc + v[k] else acc) 0`
over the stored entries, `c` being the position. The facts here are about that fold for the arrays
that `push`, `append` and `ofFn` build: no index type, no structure.
-/

@[expose] public section

namespace NumLean

universe u

namespace CooTensor.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X] [Add X]

/-- The entries of `v` at the positions where `idx` is `c`, added in order to `a`. -/
@[reducible] def condFold {n : Nat} (idx : IndexArray n) (v : Tensor X (Fin n)) (c : Nat) (a : X) : X :=
  Fin.foldl n (fun acc k => if idx[k] = c then acc + v[k] else acc) a

/-- Pushing an entry: the fold over the old entries, plus the new value if its position is `c`. -/
theorem condFold_push {n : Nat} (idx : IndexArray n) (v : Tensor X (Fin n)) (p : Nat) (w : X)
    (c : Nat) :
    condFold (idx.push p) (v.push w) c 0 =
      if p = c then condFold idx v c 0 + w else condFold idx v c 0 := by
  unfold condFold
  rw [Fin.foldl_succ_last]
  simp only [IndexArray.getElem_push_castSucc, IndexArray.getElem_push_last,
    Tensor.getElem_push_castSucc, Tensor.getElem_push_last]

/-- The entries of `ofFn`: the positions and values are those of the functions. -/
theorem condFold_ofFn {n : Nat} (bound : Nat) (p : Fin n → Nat) (hp : ∀ k, p k < bound)
    (w : Fin n → X) (c : Nat) :
    condFold (IndexArray.ofFn bound p hp) (Tensor.ofFn w) c 0 =
      Fin.foldl n (fun acc k => if p k = c then acc + w k else acc) 0 := by
  simp only [condFold, IndexArray.getElem_ofFn, Tensor.getElem_ofFn]

omit [Zero X] in
/-- With no entry at `c`, the fold is its start. -/
theorem condFold_of_forall_ne {n : Nat} (idx : IndexArray n) (v : Tensor X (Fin n)) (c : Nat)
    (h : ∀ k : Fin n, idx[k] ≠ c) (a : X) : condFold idx v c a = a := by
  unfold condFold
  simp only [h, ↓reduceIte]
  rw [Fin.foldl_eq_finRange_foldl]
  exact List.foldl_fixed _

/-- The entries of an append: the fold over the first part, then the fold over the second, which is
added to the first. -/
theorem condFold_append {n m : Nat} (idx : IndexArray n) (v : Tensor X (Fin n))
    (idy : IndexArray m) (w : Tensor X (Fin m)) (c : Nat)
    (assoc : ∀ a b d : X, a + b + d = a + (b + d)) (add_zero : ∀ a : X, a + 0 = a) :
    condFold (idx.append idy) (v.append w) c 0 = condFold idx v c 0 + condFold idy w c 0 := by
  unfold condFold
  rw [Fin.foldl_add]
  have e : ∀ k : Fin n, (idx.append idy)[k.castLE (Nat.le_add_right n m)] = idx[k] := fun k =>
    IndexArray.getElem_append_castAdd idx idy k
  have e' : ∀ k : Fin n, (v.append w)[k.castLE (Nat.le_add_right n m)] = v[k] := fun k =>
    Tensor.getElem_append_castAdd v w k
  simp only [e, e', IndexArray.getElem_append_natAdd, Tensor.getElem_append_natAdd]
  exact Fin.foldl_cond_start (fun k : Fin m => idy[k] = c) (fun k => w[k]) assoc add_zero _

end CooTensor.Internal

end NumLean
