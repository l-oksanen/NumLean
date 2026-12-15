/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Compiled.Code
public import NumLean.Kernel.Host.Jit.Entry

/-!
# Helpers of the tests of the host backend

* `PrecOps R`, `p32`, `p64`: the bits of a scalar and deterministic data at a precision;
* `Tally`: counters of what the tests ran;
* `same`: two tensors have the same bits in every entry (two NaNs count as equal whatever their payloads: which
  payload an operation on two NaNs keeps is the C compiler's choice of the order of the operands);
* `check`: **one launch, checked**. The compiled launch of a kernel (`Host.Compiled.runAt`) against the reference
  semantics `Kernel.evalTensorAt`, bit for bit; then every other compiled code that is valid for the launch,
  called directly (`Host.Compiled.trustedCallOfLaunch`, over `Host.Compiled.trustedCall`). The test that the launch asks (`Host.Compiled.test`, the straight-line
  code of the kernel) is compared with `Host.Plan.test` of the plan, and the literal of the plan with the plan.
  The other codes: with 64-bit integers when the test of the launch chose 32-bit ones,
  with the bounds tests when it chose the code without them, and without them when the caller knows that every
  load and store is inside (`inside`). The verdict of the test of the launch is compared with the expected one,
  when one is given, and a launch that reads or stores outside (`inside = false`) must not get the code without
  bounds tests.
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
  /-- Calls of compiled code compared with the semantics. -/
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

/-- The compiled codes to call directly for a launch with the verdict `v`: every code that is valid for it. With
`inside` (the caller knows that every load and store is inside) also the codes without bounds tests. -/
def variants (v : Host.Verdict) (inside : Bool) : List Host.Verdict :=
  let ws : List IntW := match v.width? with
    | none => []
    | some .i32 => [.i32, .i64]
    | some .i64 => [.i64]
  ws.flatMap fun w => Host.Verdict.ofWidth w false :: (if v.allIn || inside then [Host.Verdict.ofWidth w true] else [])

/-- **The JIT runs a launch without bounds tests** (`Host.Jit.verdict`), or the test fails; a launch without any work item is not
asked. -/
def unchecked (X : PrecOps R) (name : String) (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) : IO Unit := do
  let v := Host.Jit.verdict k params ins gdims [m] true
  unless v == .i64In do
    throw <| IO.userError s!"host backend test failed: {name} ({X.name}): the verdict is {repr v}, expected no bounds tests"

/-- **One launch, checked** (see the module documentation). `o` is the output that the launch stores to. -/
def check (T : Tally) (X : PrecOps R) (name : String) {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (inside : Bool)
    (expect : Option Host.Verdict := none) (o : Nat := 0) : IO Unit :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => do
    let want := c.k.evalTensorAt params ins gdims o init
    let v := (c.plan ()).test c.k params ins gdims o m
    if let some e := expect then
      unless v == e do
        throw <| IO.userError s!"host backend test failed: {name} ({X.name}): the verdict is {repr v}, expected {repr e}"
    -- the straight-line test of the kernel runs (its literal is the plan), and it is the test of the plan
    unless c.litOK () do
      throw <| IO.userError s!"host backend test failed: {name} ({X.name}): the plan literal of the kernel is not its plan"
    unless c.test params ins gdims o m == v do
      throw <| IO.userError
        s!"host backend test failed: {name} ({X.name}): the straight-line test gives {repr (c.test params ins gdims o m)}, the test of the plan {repr v}"
    if v.allIn && !inside then
      throw <| IO.userError
        s!"host backend test failed: {name} ({X.name}): the launch reads or stores outside, and its test chose the code without bounds tests"
    same X s!"{name}, the launch (verdict {repr v})" (c.runAt params ins gdims o init) want
    T.launches.modify (· + 1)
    if v.allIn then T.allIn.modify (· + 1)
    if v == .semantics then T.fallbacks.modify (· + 1)
    -- every code valid for the launch, called directly: the kernels here call no primitive with a precondition
    if hpre : c.k.hasPre = false then
      for v' in variants v inside do
        same X s!"{name}, the code {repr v'}"
          (c.trustedCallOfLaunch v' o c.noAlias params ins gdims init (Kernel.Lemmas.callsPre_of_hasPre c.k hpre)) want
        T.calls.modify (· + 1)
    else
      throw <| IO.userError s!"host backend test failed: {name} ({X.name}): the kernel calls a primitive with a precondition"

end

end NumLean.Tests.KernelLang.Host
