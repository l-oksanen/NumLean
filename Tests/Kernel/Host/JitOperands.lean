/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Host.JitOne

/-!
# The launch on operands, by one call of C

`Host.Jit.launchOn` (`c/numlean_jit.c`) runs a launch whose numbers and tensors are arguments, by the phase `2` of the entry of the
kernel, or gives its output back, and then the launch on tuples runs. So a test that compares results does not see whether the code
ran at all. `run` (the group `KernelLang.Host.JitOperands.run`) asks for both, at the two host scalars: after one launch
(`Host.Jit.launchOperandsWith`), `launchOn` runs it or not, as said, and either way the bits are those of the interpreter.

* `updatesAt`: a tensor updated in place (`updN`, `scalN`, `axpySelfN`): strides, a stride below zero, positions outside of the
  tensors, no axis, no work item;
* `sharedAt`: an output that someone else holds, or that is the input too, is copied, and the one who holds it sees no change;
* `aloneAt`: an output that no one else holds is updated without a copy;
* `reductionsAt`: an output that is no input (`sumChunkN4`, `dotChunkN4`), from a value that is not zero;
* `declinedAt`: integers that are no machine word, as many work items as may be worth a team, and a kernel that is not a constant
  are for the launch on tuples.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.JitOperands

open NumLean.KernelLang NumLean NumLean.Tensor

/-- A launch on operands: the kernel, the kinds of its operands, and the numbers. -/
structure Launch (R : Type) where
  /-- The kernel. -/
  k : Kernel
  /-- It has a real. -/
  real : Bool
  /-- The output is its first buffer. -/
  own : Bool
  /-- How many buffers it only reads. -/
  reads : Nat
  /-- The real. -/
  c : R
  /-- The integers, as many as the kernel has. -/
  ints : List Int
  /-- The grid has one axis. -/
  axis : Bool
  /-- The work items along it. -/
  e : Nat

variable {R Rs : Type} [RealModelOps R Rs]

/-- The run-time body of `launch`. The proofs that it does not ask for hold for the launches of this file. -/
unsafe def launchImpl (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : R^[m] :=
  let i := fun j => l.ints.getD j 0
  (Host.Jit.launchOperandsWith (HasHostScalar.hostScalar : Option (HostScalar R Rs)) l.k l.real l.ints.length l.own l.reads
    lcProof lcProof l.c (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) y x z l.axis l.e lcProof lcProof).1

/-- **The launch on operands**, as `KernelOps` runs it. -/
@[implemented_by launchImpl, noinline]
opaque launch (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : R^[m]

/-- The run-time body of `one`. -/
unsafe def oneImpl (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : Bool × R^[m] :=
  match (HasHostScalar.hostScalar : Option (HostScalar R Rs)) with
  | none => (false, y)
  | some hs =>
    let i := fun j => l.ints.getD j 0
    let r := Host.Jit.launchOn l.k (Host.Jit.precSlot (Host.Jit.precOf hs.prec)) l.own (hs.bits l.c) (i 0) (i 1) (i 2) (i 3)
      (i 4) (i 5) (i 6) (i 7) m y n x p z l.axis l.e
    if r.done then (true, unsafeCast r) else (false, (unsafeCast r : R^[m] × Unit).1)

/-- Whether `Host.Jit.launchOn` runs this launch, and the output that it gives: the result, or `y`. -/
@[implemented_by oneImpl, noinline]
opaque one (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : Bool × R^[m] := (false, y)

/-- The run-time body of `stays`. -/
unsafe def staysImpl (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : Bool × R^[m] :=
  let a := ptrAddrUnsafe y
  let (ran, r) := oneImpl l y x z
  (ran && ptrAddrUnsafe r == a, r)

/-- `one` for a tensor `y` that nothing else holds: whether `launchOn` ran the launch **and** its output is the object `y`, updated
without a copy. -/
@[implemented_by staysImpl, noinline]
opaque stays (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : Bool × R^[m] := (false, y)

/-- The run-time body of `wanted`. -/
unsafe def wantedImpl (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : R^[m] :=
  l.k.evalTensorAt (Env.cast lcProof (Operands.env l.c (fun j => l.ints.getD j 0) l.real l.ints.length))
    (Ins.cast lcProof (Operands.ins y x z l.own l.reads)) (Operands.grid l.axis l.e) 0 y

/-- What the interpreter gives for this launch. -/
@[implemented_by wantedImpl, noinline]
opaque wanted (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p]) : R^[m]

/-- Fails unless the launch `l` has the bits of the interpreter, twice, and between the two `launchOn` runs it (`runs`), with the
same bits, or gives `y` back. All are from one `y`, which is held here, and must not change. -/
@[noinline] def check (bits : R → UInt64) (what : String) (l : Launch R) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p])
    (runs : Bool := true) : IO Unit := do
  let before : List UInt64 := (List.finRange m).map fun i => bits y[i]
  let want := wanted l y x z
  let same (which : String) (r : R^[m]) : IO Unit := do
    for i in List.finRange m do
      unless bits r[i] == bits want[i] do
        throw <| IO.userError s!"jit operands: {what}, {which}, at {i}: {bits r[i]}, the interpreter {bits want[i]}"
  same "the first launch" (launch l y x z)
  let (ran, r) := one l y x z
  unless ran == runs do throw <| IO.userError s!"jit operands: {what}: `launchOn` ran the launch: {ran}, expected {runs}"
  if ran then same "`launchOn`" r
  same "the second launch" (launch l y x z)
  unless (List.finRange m).map (fun i => bits y[i]) == before do
    throw <| IO.userError s!"jit operands: {what}: a tensor that is held elsewhere has changed"

/-- A tensor that no one holds but the caller; `seed` is read when the program runs, so it is no constant. -/
@[noinline] def fresh (of : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => of (Float.ofNat ((i.val + seed) * 3 % 7) * 0.21 + 0.1)

/-- An update of a tensor that nothing else holds: `launchOn` copies nothing, and the bits are those of the interpreter. -/
def aloneAt (bits : R → UInt64) (of : Float → R) : IO Unit := do
  let seed ← IO.rand 0 6
  let x := fresh of 23 (seed + 1)
  let no : R^[0] := Tensor.replicate (of 0)
  for (what, k, ints, reads) in
      [("updN", updN.built .axpy 1, ([1, 3, 2, 2] : List Int), 1), ("scalN", scalN.built 1, [2, 3], 0)] do
    let l : Launch R := { k, real := true, own := true, reads, c := of 0.3, ints, axis := true, e := 7 }
    let want := wanted l (fresh of 23 seed) x no
    let first := launch l (fresh of 23 seed) x no
    let (inPlace, r) := stays l (fresh of 23 seed) x no
    unless inPlace do throw <| IO.userError s!"jit operands: {what}: an update of a tensor that nothing else holds copied it"
    for i in List.finRange 23 do
      unless bits first[i] == bits want[i] && bits r[i] == bits want[i] do
        throw <| IO.userError s!"jit operands: {what}, without a copy, at {i}: other bits"

/-- The updates of a tensor in place, at one scalar. -/
def updatesAt (bits : R → UInt64) (of : Float → R) : IO Unit := do
  let x : R^[23] := Tensor.ofFn fun i => of (Float.ofNat (i.val * 7 % 5) * 0.37 - 0.6)
  let y : R^[23] := Tensor.ofFn fun i => of (Float.ofNat (i.val * 3 % 7) * 0.21 + 0.1)
  let no : R^[0] := Tensor.replicate (of 0)
  for op in [Update.Op.axpy, .set, .mul, .xpby] do
    let up (ints : List Int) (e : Nat) : Launch R :=
      { k := updN.built op 1, real := true, own := true, reads := 1, c := of 0.3, ints, axis := true, e }
    let name := s!"updN {op.ctorIdx}"
    check bits s!"{name}, contiguous" (up [0, 1, 0, 1] 23) y x no
    check bits s!"{name}, strides" (up [1, 3, 2, 2] 7) y x no
    check bits s!"{name}, backwards" (up [22, -1, 3, 1] 20) y x no
    check bits s!"{name}, outside of the tensors" (up [5, 1, -4, 2] 19) y x no
    check bits s!"{name}, no work item" (up [0, 1, 0, 1] 0) y x no
    check bits s!"{name}, no axis" { up [4, 9] 1 with k := updN.built op 0, axis := false } y x no
  let one (k : Kernel) (ints : List Int) (axis : Bool) (e : Nat) : Launch R :=
    { k, real := true, own := true, reads := 0, c := of (-1.7), ints, axis, e }
  check bits "scalN" (one (scalN.built 1) [2, 3] true 7) y no no
  check bits "scalN, no axis" (one (scalN.built 0) [5] false 1) y no no
  check bits "axpySelfN" (one (axpySelfN.built 1) [0, 2, 1, 2] true 11) y no no
  check bits "axpySelfN, no axis" (one (axpySelfN.built 0) [3, 8] false 1) y no no

/-- The output of an update is held elsewhere, as the input of the same launch. -/
def sharedAt (bits : R → UInt64) (of : Float → R) : IO Unit := do
  let y : R^[16] := Tensor.ofFn fun i => of (Float.ofNat (i.val * 5 % 11) * 0.3 - 1.0)
  -- the output at `i` is computed from the entry `15 - i`, which an update of the one storage would have written
  let l : Launch R :=
    { k := updN.built .axpy 1, real := true, own := true, reads := 1, c := of 0.5, ints := [15, -1, 0, 1], axis := true, e := 16 }
  check bits "the output is the input" l y y (Tensor.replicate (of 0) : R^[0])

/-- The reductions, at one scalar: their output is no input. -/
def reductionsAt (bits : R → UInt64) (of : Float → R) : IO Unit := do
  let x : R^[67] := Tensor.ofFn fun i => of (Float.ofNat (i.val * 7 % 13) * 0.37 - 1.6)
  let z : R^[67] := Tensor.ofFn fun i => of (Float.ofNat (i.val * 3 % 17) * 0.21 - 0.4)
  let y : R^[1] := Tensor.replicate (of 5.0)
  let red (k : Kernel) (reads : Nat) (ints : List Int) : Launch R :=
    { k, real := false, own := false, reads, c := of 0, ints, axis := true, e := 1 }
  for e in [0, 1, 2, 15, 16, 17, 33, 67] do
    check bits s!"sumChunkN4, {e}" (red (sumChunkN4 1) 1 [e, 1, e, 0, 1]) y x x
    check bits s!"dotChunkN4, {e}" (red (dotChunkN4 1) 2 [e, 1, e, 0, 1, 0, 1]) y x z
  check bits "sumChunkN4, a stride" (red (sumChunkN4 1) 1 [22, 1, 22, 1, 3]) y x x
  check bits "dotChunkN4, strides" (red (dotChunkN4 1) 2 [22, 1, 22, 1, 3, 66, -2]) y x z
  check bits "sumChunkN4, no axis" (red (sumChunkN4 0) 1 [1, 7]) y x x
  check bits "dotChunkN4, no axis" (red (dotChunkN4 0) 2 [1, 7, 9]) y x z

/-- The launches that are for the launch on tuples, at one scalar. -/
def declinedAt (R : Type) {Rs : Type} [RealModelOps R Rs] (bits : R → UInt64) (of : Float → R) : IO Unit := do
  let y : R^[9] := Tensor.ofFn fun i => of (Float.ofNat i.val * 0.4 - 1.0)
  let no : R^[0] := Tensor.replicate (of 0)
  let scal (k : Kernel) (ints : List Int) (e : Nat) : Launch R :=
    { k, real := true, own := true, reads := 0, c := of 1.5, ints, axis := true, e }
  check bits "an offset that is no machine word" (scal (scalN.built 1) [2 ^ 70, 1] 9) y no no (runs := false)
  check bits "a stride that is no machine word" (scal (scalN.built 1) [0, -(2 ^ 70)] 9) y no no (runs := false)
  -- a number that the compiler does not know, so that the kernel is no constant of the program, nor in the table
  let r : Nat := 1 + (← IO.monoMsNow) / 2 ^ 60
  check bits "a kernel that is not a constant" (scal (scalN r).toKernel [0, 1] 9) y no no (runs := false)
  -- the work items next to the least number that may be worth a team
  let some floor := JitOne.floorOf R (scalN.built 1) | throw <| IO.userError "jit operands: no facts"
  if floor ≤ 2 ^ 20 then
    for (n, runs) in [(floor - 1, true), (floor, false)] do
      let x : R^[n] := Tensor.ofFn fun i => of (Float.ofNat (i.val % 1000) - 0.5)
      check bits s!"{n} work items, the least for a team is {floor}" (scal (scalN.built 1) [0, 1] n) x no no (runs := runs)

/-- All of it, at one scalar. -/
def runAt (R : Type) {Rs : Type} [RealModelOps R Rs] (bits : R → UInt64) (of : Float → R) : IO Unit := do
  updatesAt bits of
  sharedAt bits of
  aloneAt bits of
  reductionsAt bits of
  declinedAt R bits of

/-- The launches on operands, at the two host scalars. -/
def run : IO Unit := do
  runAt Float64 (·.toBits) id
  runAt Float32 (·.toBits.toUInt64) (·.toFloat32)
  IO.println "jit operands: the launches on operands have the bits of the interpreter, by one call of C where they should"

end NumLean.Tests.KernelLang.Host.JitOperands
