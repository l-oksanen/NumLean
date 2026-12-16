/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Host.JitCore

/-!
# Helpers of the tests of the host backend

* `PrecOps R`, `p32`, `p64`: the bits of a scalar and deterministic data at a precision;
* `Tally`: counters of what the tests ran;
* `same`: two tensors have the same bits in every entry (two NaNs count as equal whatever their payloads: which
  payload an operation on two NaNs keeps is the C compiler's choice of the order of the operands);
* `check`: **one launch, checked**: the launch of a kernel by the JIT (`Host.Jit.Prepared`, its entry and its body) against the
  reference semantics `Kernel.evalTensorAt`, bit for bit. The verdict of the launch (`Host.verdict`) is compared with the
  expected one, when one is given, and with the verdict that the entry, in C, gives; a launch that reads or stores outside
  (`inside = false`) must not get the code without bounds tests.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

/-- A precision of the tests: the bits of a scalar and whether bits are a NaN. -/
structure PrecOps (R : Type) where
  name : String
  bits : R → UInt64
  ofFloat : Float → R
  isNaN : UInt64 → Bool

/-- `Float64`. -/
def p64 : PrecOps Float64 where
  name := "f64"
  bits x := x.toBits
  ofFloat x := x
  isNaN u := (u &&& 0x7ff0000000000000) == 0x7ff0000000000000 && (u &&& 0x000fffffffffffff) != 0

/-- `Float32`. -/
def p32 : PrecOps Float32 where
  name := "f32"
  bits x := x.toBits.toUInt64
  ofFloat x := x.toFloat32
  isNaN u := (u &&& 0x7f800000) == 0x7f800000 && (u &&& 0x007fffff) != 0

/-- What the tests ran. -/
structure Tally where
  /-- Launches compared with the semantics. -/
  launches : IO.Ref Nat
  /-- Calls of operations compared. -/
  calls : IO.Ref Nat
  /-- Launches whose test chose the code without bounds tests. -/
  allIn : IO.Ref Nat
  /-- Launches that ran the semantics. -/
  fallbacks : IO.Ref Nat

/-- A new tally. -/
def Tally.new : IO Tally := do
  pure { launches := ← IO.mkRef 0, calls := ← IO.mkRef 0, allIn := ← IO.mkRef 0, fallbacks := ← IO.mkRef 0 }

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- Deterministic data in `[-2, 2]`. -/
def g (X : PrecOps R) (seed i : Nat) : R := X.ofFloat ((Float.ofNat (((i + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- A tensor of reals from a function of the position. -/
def vec (n : Nat) (f : Nat → R) : Tensor R (Fin n) := Tensor.ofFn fun i => f i.val

/-- A tensor of small arrays from a function of the position and the component. -/
def vecs (n : Nat) {r : Rank} (s : Shape r) (f : Nat → Nat → R) : Tensor (SmallTensor R s) (Fin n) :=
  Tensor.ofFn fun i => SmallTensor.ofFlat fun c => f i.val c.val

/-- The positions at which two tensors differ in bits (NaNs are equal). -/
def diffs (X : PrecOps R) {m : Nat} (a b : Tensor R (Fin m)) : List Nat :=
  (List.finRange m).filterMap fun i =>
    let u := X.bits a[i]
    let v := X.bits b[i]
    if u == v || (X.isNaN u && X.isNaN v) then none else some i.val

/-- Fail unless two tensors have the same bits in every entry. -/
def same (X : PrecOps R) (what : String) {m : Nat} (got want : Tensor R (Fin m)) : IO Unit := do
  match diffs X got want with
  | [] => pure ()
  | i :: rest =>
    throw <| IO.userError
      s!"host backend test failed: {what} ({X.name}): {rest.length + 1} of {m} scalars differ; first at {i}: got bits {if h : i < m then X.bits got[(⟨i, h⟩ : Fin m)] else 0}, want {if h : i < m then X.bits want[(⟨i, h⟩ : Fin m)] else 0}"

/-- **The JIT runs a launch without bounds tests** (`Host.verdict`), or the test fails; a launch without any work item is not
asked. -/
def unchecked (X : PrecOps R) (name : String) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) : IO Unit := do
  let v := Host.verdict k params ins gdims [m] true
  unless v == .i64In do
    throw <| IO.userError s!"host backend test failed: {name} ({X.name}): the verdict is {repr v}, expected no bounds tests"

/-- **One launch, checked** (see the module documentation), into an output with the contents `init`. -/
def check [HasHostScalar R Rs] (T : Tally) (X : PrecOps R) (name : String) (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (inside : Bool)
    (expect : Option Host.Verdict := none) : IO Unit := do
  let fail (what : String) : IO Unit := throw <| IO.userError s!"host backend test failed: {name} ({X.name}): {what}"
  let some hs := HasHostScalar.hostScalar (R := R) (Rs := Rs) | fail "no host scalar"
  let want := k.evalTensorAt params ins gdims 0 init
  let v := Host.verdict k params ins gdims [m] false
  if let some e := expect then
    unless v == e do fail s!"the verdict is {repr v}, expected {repr e}"
  if v == .i64In && !inside then
    fail "the launch reads or stores outside, and its test chose the code without bounds tests"
  let c := Host.Jit.Prepared.ofKernelMemo k
  -- the entry may be safer, not less safe, and the numbers of these launches are small but for those of the semantics
  let w := JitCore.entryVerdict c hs params ins gdims (ms := [m]) (init, ()) false
  unless w == JitCore.verdictWord v do fail s!"the entry gives the verdict {w}, `Host.verdict` {repr v}"
  same X s!"{name}, the launch (verdict {repr v})" (JitCore.runBy c hs params ins gdims init) want
  T.launches.modify (· + 1)
  if v == .i64In then T.allIn.modify (· + 1)
  if v == .semantics then T.fallbacks.modify (· + 1)

end

end NumLean.Tests.KernelLang.Host
