module

public import NumLean.Data.Scalars.UInt8
public import NumLean.Data.Scalars.Integers
public import NumLean.Data.Tensor.Basic

/-!
Integer tensors on packed `Buffer T`: `Tensor.ofFn`, `x[i]`, `x[i] := v` and `Tensor.replicate` at
`UInt8`, `UInt16`, `UInt32`, `UInt64`, `Int8`, `Int16`, `Int32` and `Int64`, with the old tensor kept
intact when it is shared.
-/

@[expose] public section

namespace NumLean.Tests.IntegerTensors

open NumLean

def check (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"integer tensor check failed: {name}")

/-- `ofFn`, element reads, an element update on a shared tensor, and `replicate`. -/
def tensorChecks {T : Type} {m : Nat} [ByteRepr T m] [NeZero m] [HasDefaultFlatRepr T (Buffer T)]
    [BEq T] (name : String) (ofNat : Nat → T) : IO Unit := do
  let t : Tensor T (Fin 5) := Tensor.ofFn fun i => ofNat (3 * i.val + 1)
  check s!"{name} ofFn" <| (List.finRange 5).all fun i => t[i] == ofNat (3 * i.val + 1)
  let u := t.set (2 : Fin 5) (ofNat 100)
  check s!"{name} set" <| u[(2 : Fin 5)] == ofNat 100
  check s!"{name} set keeps the other entries" <|
    (List.finRange 5).all fun i => i.val == 2 || u[i] == ofNat (3 * i.val + 1)
  check s!"{name} set keeps the shared tensor" <|
    (List.finRange 5).all fun i => t[i] == ofNat (3 * i.val + 1)
  let r : Tensor T (Fin 4) := Tensor.replicate (ofNat 7)
  check s!"{name} replicate" <| (List.finRange 4).all fun i => r[i] == ofNat 7

def run : IO Unit := do
  tensorChecks "UInt8" Nat.toUInt8
  tensorChecks "UInt16" Nat.toUInt16
  tensorChecks "UInt32" Nat.toUInt32
  tensorChecks "UInt64" Nat.toUInt64
  tensorChecks "Int8" Int8.ofNat
  tensorChecks "Int16" Int16.ofNat
  tensorChecks "Int32" Int32.ofNat
  tensorChecks "Int64" Int64.ofNat
  -- signed values survive the byte round trip
  let s : Tensor Int32 (Fin 3) := Tensor.ofFn fun i => Int32.ofInt (-(i.val : Int) - 1)
  check "Int32 negative entries" <|
    s[(0 : Fin 3)] == -1 && s[(1 : Fin 3)] == -2 && s[(2 : Fin 3)] == -3
  let w : Tensor UInt64 (Fin 2) := Tensor.ofFn fun i => 0xFFFFFFFFFFFFFFFF - i.val.toUInt64
  check "UInt64 large entries" <|
    w[(0 : Fin 2)] == 0xFFFFFFFFFFFFFFFF && w[(1 : Fin 2)] == 0xFFFFFFFFFFFFFFFE

/-! ## Instances and indexing (moved from the library files) -/

example : Tensor Int32 (Fin 3) := Tensor.ofFn fun i : Fin 3 => (Int32.ofInt i.val)

example (x : Tensor Int32 (Fin 3)) : Int32 := x[(1 : Fin 3)]

example : Tensor UInt64 (Fin 3) := Tensor.ofFn fun i : Fin 3 => (i.val.toUInt64)

example (x : Tensor UInt64 (Fin 3)) : UInt64 := x[(2 : Fin 3)]

example : Interfaces.Algebra.SemiringOps UInt8 := inferInstance

end NumLean.Tests.IntegerTensors
