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

theorem foldl_const_acc {α : Type u} (n : Nat) (a : α) :
    Fin.foldl n (fun acc (_ : Fin n) => acc) a = a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Fin.foldl_succ]; exact ih _

omit [Zero X] in
/-- With no entry at `c`, the fold is its start. -/
theorem condFold_of_forall_ne {n : Nat} (idx : IndexArray n) (v : Tensor X (Fin n)) (c : Nat)
    (h : ∀ k : Fin n, idx[k] ≠ c) (a : X) : condFold idx v c a = a := by
  unfold condFold
  simp only [h, ↓reduceIte]
  exact foldl_const_acc n a

/-- The fold of the conditional adds of `w` started at `a` is `a` plus the fold started at `0`, for an
associative `+` with right unit `0`. -/
theorem foldl_cond_start {n : Nat} (p : Fin n → Prop) [DecidablePred p] (w : Fin n → X)
    (assoc : ∀ a b d : X, a + b + d = a + (b + d)) (add_zero : ∀ a : X, a + 0 = a) (a : X) :
    Fin.foldl n (fun acc k => if p k then acc + w k else acc) a =
      a + Fin.foldl n (fun acc k => if p k then acc + w k else acc) 0 := by
  induction n generalizing a with
  | zero => exact (add_zero a).symm
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
      ih (fun k => p k.castSucc) (fun k => w k.castSucc) a]
    split_ifs
    · exact assoc ..
    · rfl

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
  exact foldl_cond_start (fun k : Fin m => idy[k] = c) (fun k => w[k]) assoc add_zero _

end CooTensor.Internal

end NumLean
