module

public import Batteries.Data.FloatArray
import all Init.Data.FloatArray.Basic
public import NumLean.Data.Scalars.Float32.Float32Array
public import NumLean.Data.ScalarArrays

@[expose] public section

open NumLean

example : (FloatArray.mk #[1.0, 2.0]).usize = 2 := rfl
example : (Float32Array.empty.push 1).size = 1 := rfl

example : (Int32Array.empty.push 1 |>.push 2).data = #[1, 2] := rfl
example : (Int32Array.empty.push 1 |>.push 2).usize = 2 := rfl
example : (Int32Array.mk #[1, 2, 3]).get! 1 = 2 := rfl
example : ((Int32Array.mk #[1, 2, 3]).set! 1 7).data = #[1, 7, 3] := rfl

example : (Int64Array.empty.push 1 |>.push 2).data = #[1, 2] := rfl
example : (Int64Array.empty.push 1 |>.push 2).usize = 2 := rfl
example : (Int64Array.mk #[1, 2, 3]).get! 1 = 2 := rfl
example : ((Int64Array.mk #[1, 2, 3]).set! 1 7).data = #[1, 7, 3] := rfl

example : (USizeArray.empty.push 1 |>.push 2).data = #[1, 2] := rfl
example : (USizeArray.empty.push 1 |>.push 2).usize = 2 := rfl
example : (USizeArray.mk #[1, 2, 3]).get! 1 = 2 := rfl
example : ((USizeArray.mk #[1, 2, 3]).set! 1 7).data = #[1, 7, 3] := rfl

example : (USizeArray.replicate 0 17).size = 0 := by simp
example : (USizeArray.replicate 3 17).size = 3 := by simp
example : (USizeArray.replicate 3 17).get 2 (by simp) = 17 := by simp

namespace NumLean.Tests.ScalarArrays

def replicationChecks : Bool :=
  let empty := USizeArray.replicate 0 17
  let filled := USizeArray.replicate 3 17
  empty.size == 0 &&
    empty.get! 0 == 0 &&
    filled.size == 3 &&
    filled.get! 0 == 17 &&
    filled.get! 1 == 17 &&
    filled.get! 2 == 17

def run : IO Unit := do
  unless replicationChecks do
    throw <| IO.userError "USizeArray packed replication test failed"

end NumLean.Tests.ScalarArrays
