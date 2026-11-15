module

public import NumLean
public import NumLean.Scalar.Internal.Float64.RealModel
public meta import NumLean
-- public meta import NumLean.Index.Internal.Pretty

@[expose] public section

open NumLean

namespace FloatTensor

instance : HasDefaultFlatRepr Nat (Array Nat) where
instance : HasDefaultFlatRepr Int (Array Int) where

/-- info: ⊞[1, 2, 3] : ℕ^[3] -/
#guard_msgs in
#check ⊞[1,2,3]

/-- info: ⊞[-1, 2, 3] : ℤ^[3] -/
#guard_msgs in
#check ⊞[-1,2,3]

-- #check (Float^[2])^[2]

-- #eval show IO Unit from do
--   for h : i in 0...2 do
--     for h : j in 0...2 do
--       IO.println (⊞[[1.0,2],[3,4]][i,j])

/-- info: 2.0 • ⊞[1.0, 2, 3, 4] : Float^[4] -/
#guard_msgs in
#check 2.0 • ⊞[1.0,2,3,4]

/-- info: ⊞[1.0, 2, 3, 4] - ⊞[100.0, 0, 0, 0] : Float^[4] -/
#guard_msgs in
#check ⊞[1.0,2,3,4] - ⊞[100.0,0,0,0]

/-- info: ⊞[[1.0, 2], [3, 4]] - ⊞[[100.0, 0], [0, 0]] : Float^[2, 2] -/
#guard_msgs in
#check ⊞[[1.0,2],[3,4]] - ⊞[[100.0,0],[0,0]]

-- missing product of TensorIndexType
/-- info: ⊞[[1.0, 2], [3, 4]] : Float^[2, 2] -/
#guard_msgs in
#check ⊞[[1.0,2],[3,4]]

/-! ### Nested tensors at `Buffer Float`

`Tensor.get` of a row of a `Tensor (Tensor Float (Fin 3)) (Fin 4)` (`readBlock`, a single-block
`ArrayType.ofFnBlocks` with `USize` offsets at run time) returns the stored components. -/

def nested : Tensor (Tensor Float (Fin 3)) (Fin 4) :=
  Tensor.ofFn fun i => Tensor.ofFn fun j => 10.0 * i.val.toFloat + j.val.toFloat

#guard (List.finRange 4).all fun i => (List.finRange 3).all fun j =>
  nested[i][j] == 10.0 * i.val.toFloat + j.val.toFloat

-- The row is a tensor of its own: it can be updated without touching `nested`.
#guard
  let row := nested[(2 : Fin 4)]
  let row' := row.set (1 : Fin 3) 99.0
  row[(1 : Fin 3)] == 21.0 && row'[(1 : Fin 3)] == 99.0 && nested[(2 : Fin 4)][(1 : Fin 3)] == 21.0
    && ArrayType.size row.data == 3
