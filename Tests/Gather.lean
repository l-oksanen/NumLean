module

public import NumLean.Data.Tensor.Gather
public import NumLean.Interfaces.HasFlatRepr.Prod
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.Gather

instance : HasDefaultFlatRepr Nat (Array Nat) where
instance : HasDefaultFlatRepr (Nat × Nat) (Array Nat) where

def nonAffineMap : LookupMap 3 5 where
  table := USizeArray.mk #[4, 1, 3]
  table_size := rfl
  table_bound := by
    intro i
    fin_cases i <;> simp [USizeArray.get!]

def pairMap : LookupMap 2 3 where
  table := USizeArray.mk #[2, 0]
  table_size := rfl
  table_bound := by
    intro i
    fin_cases i <;> simp [USizeArray.get!]

def scalars : Tensor Nat (Fin 5) := Tensor.ofVector #v[10, 20, 30, 40, 50]
def pairs : Tensor (Nat × Nat) (Fin 3) := Tensor.ofFn fun i => (10 * (i.val + 1), 10 * (i.val + 1) + 1)

/-- A lookup map can select elements in an order no affine view can express. -/
example : (Tensor.gather scalars nonAffineMap)[(0 : Fin 3)] = scalars[nonAffineMap.get 0] := by
  exact Tensor.gather_access scalars nonAffineMap 0

example : (Tensor.gather scalars nonAffineMap)[(1 : Fin 3)] = scalars[nonAffineMap.get 1] := by
  exact Tensor.gather_access scalars nonAffineMap 1

/-- Gathering keeps both scalar components of each packed product element contiguous. -/
example : (Tensor.gather pairs pairMap)[(0 : Fin 2)] = pairs[pairMap.get 0] := by
  exact Tensor.gather_access pairs pairMap 0

example : (Tensor.gather pairs pairMap)[(1 : Fin 2)] = pairs[pairMap.get 1] := by
  exact Tensor.gather_access pairs pairMap 1

end NumLean.Tests.Gather
