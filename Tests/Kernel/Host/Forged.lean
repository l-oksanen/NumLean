/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Host.JitCore

/-!
# Values that a launch could be told to believe: rejected, or computed as the semantics

Inputs of the adversarial tests of NumLeanNativeFalse (`Host/Forged.lean`, `Host/Printed.lean`), against which compiled code once
disagreed with its theorems:

* **`int-buffer/*`**: buffers of integers whose elements (what the semantics reads), storage (what the C reads)
  and length disagree. `AnyBuf.ints` takes the storage only, and its elements and length are the storage's
  (`IntStore.get`, `IntStore.size`): the forged forms do not elaborate; what is left to a user (a storage of zeros,
  a storage of one element read at a million positions, a gather through it, integers that no compiled code
  reads) is launched and agrees with the semantics bit for bit.
* **`user-primitive`**: a primitive whose meaning is `1` and whose C text would be `0`. A primitive has no text of
  its own: a backend prints only the library's (`LibOp`), so a kernel that calls another has no C and its launch is the semantics.

The kernel of a launch is a value of the process that runs: its C is printed from this value, and the code that a module registers
is found by the text of that C. So there is nothing here to tell the host about a kernel (what a user cannot register or forge:
`Tests/Kernel/Host/JitAttacks.lean`).

`run` (from `lake test`) launches the kernels below.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.Forged

open NumLean NumLean.KernelLang NumLean.Tensor

/-- `out[i] = x[idx[i]]`. -/
def gather : ElemKernel .real := kernel% [idx : int, x] =>
  return x[idx[gid]]

/-- `out[i] = idx[i]`, as a real. -/
def readInts : ElemKernel .real := kernel% [idx : int] =>
  return real(idx[gid])

/-- `out[i] = t[i]`, as a real, for unsigned 32-bit integers. -/
def readU32 : ElemKernel .real := kernel% [t : u32] =>
  return ureal(t[gid])

/-- `out[i] = x[i]`. -/
def copy : ElemKernel .real := kernel% [x] =>
  return x[gid]

/-! ### `int-buffer/*`: the forged forms do not elaborate -/

/-- The integers of four zeros, as a 32-bit storage. -/
def zerosI32 (n : Nat) : Tensor Int32 (Fin n) := Tensor.ofFn fun _ => 0

/-- `elements-vs-storage`: elements that are `1` and a storage of zeros: `AnyBuf.ints` takes no elements. -/
example : True := by
  fail_if_success
    have := (AnyBuf.ints (R := Float32) 4 [4] (fun _ => 1) (.host (.i32 (zerosI32 4).data)) ⟨0, 1⟩ _ _)
  trivial

/-- `unsigned`: a buffer of `u32` whose storage is not of `u32`: its kind is checked by a proof. -/
example : True := by
  fail_if_success
    have := (AnyBuf.u32s (R := Float32) (.host (.i32 (zerosI32 4).data)) [4] rfl)
  trivial

/-- `longer-than-storage`: the number of elements is the storage's. -/
example : (AnyBuf.ofInt32 (R := Float32) (zerosI32 1)).size = 1 := (zerosI32 1).size_data

/-- `.dev` needs a `DevInts`, which safe Lean cannot make: there is no closed term of it. -/
example : True := by
  fail_if_success
    have : DevInts (.i32 (zerosI32 4).data) := by constructor
  trivial

/-! ### `user-primitive` -/

/-- A primitive whose meaning is `1`. It has no text: a backend prints only `LibOp`. -/
def fakeOne : Prim [] .real where
  name := "fakeOne"
  spec := fun _ => 1

/-- A primitive cannot claim the text of a library operation without its meaning (`lib_spec`). -/
example : True := by
  fail_if_success
    have : Prim [.real] .real := { name := "fake", spec := fun _ => 1, lib := some .tanh }
  trivial

/-- `out[i] = fakeOne()`. -/
def callFake : ElemKernel .real :=
  { sig := { params := [], bufs := [.real] }, body := .ret (.call fakeOne (fun i => i.elim0)) }

#guard callFake.toKernel.codegenIssues ==
  ["a call of the primitive `fakeOne`, which is not one of NumLean's library (`LibOp`): no backend prints it"]

/-! ### The launches -/

/-- The bits of a tensor of `Float32`. -/
def bits {n : Nat} (t : Tensor Float32 (Fin n)) : Array UInt32 := Array.ofFn fun (i : Fin n) => Float32.toBits (t[i])

/-- The launch and the semantics give the same bits; the test of the launch runs the C (`allowC`) or the semantics. -/
def same (name : String) (k : Kernel) (ps : Env Float32 k.sig.params) (ins : Ins Float32 k.sig.bufs) (n : Nat) (allowC : Bool) :
    IO Unit := do
  let init : Tensor Float32 (Fin n) := Tensor.ofFn fun _ => 0
  let c := Host.Jit.Prepared.ofKernelMemo k
  let v := JitCore.entryVerdict c hostScalar32 ps ins [n] (ms := [n]) (init, ()) false
  if allowC == (v == 0) then
    throw <| IO.userError s!"forged inputs test failed: {name}: the verdict is {v}"
  unless bits (JitCore.runBy c hostScalar32 ps ins [n] init) == bits (k.evalTensorAt ps ins [n] 0 init) do
    throw <| IO.userError s!"forged inputs test failed: {name}: the launch is not the semantics"

/-- The launches of the remaining inputs: each agrees with the semantics. -/
def run : IO Unit := do
  -- `elements-vs-storage`: a storage of zeros is four zeros for the semantics too
  same "elements = storage" readInts.toKernel () (AnyBuf.ofInt32 (zerosI32 4), ()) 4 true
  -- `unsigned`: the same for `u32`
  same "u32 elements = storage" readU32.toKernel ()
    (AnyBuf.ofUInt32 (Tensor.ofFn fun (_ : Fin 4) => (0 : UInt32)), ()) 4 true
  -- `longer-than-storage`: one stored integer read at a million positions: zero beyond the one, with bounds tests
  same "one integer, a million reads" readInts.toKernel ()
    (AnyBuf.ofInt32 (Tensor.ofFn fun (_ : Fin 1) => (7 : Int32)), ()) 1000000 true
  -- integers that no compiled code reads: the semantics runs
  same "integers for the semantics" readInts.toKernel ()
    (.ints (.host (.elems 1000000 fun j => if j == 0 then 7 else 0)) [1000000] ⟨0, 7⟩
      (fun j => by
        show (0 : Int) ≤ (if j < 1000000 then (if j == 0 then 7 else 0) else 0) ∧
          (if j < 1000000 then (if j == 0 then 7 else 0) else 0) ≤ 7
        split <;> (try split) <;> decide)
      (by decide), ()) 1000000 false
  -- `gather-past-storage`: 64 positions, one stored index
  same "gather past the storage" gather.toKernel ()
    (AnyBuf.ofInt32 (zerosI32 1), AnyBuf.ofTensor (Tensor.ofFn fun (i : Fin 64) => (i.val.toFloat32 + 1)), ())
    64 true
  -- `user-primitive`: the kernel has no C
  let one : Tensor Float32 (Fin 4) := callFake.runFlat () (AnyBuf.ofTensor (Tensor.ofFn fun (_ : Fin 4) => (0 : Float32)), ()) [4]
  unless bits one == Array.replicate 4 (1 : Float32).toBits do
    throw <| IO.userError "forged inputs test failed: the launch of `callFake` is not the semantics"
  IO.println "forged inputs: every launch agrees with the semantics"

end NumLean.Tests.KernelLang.Host.Forged
