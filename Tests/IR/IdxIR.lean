/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of machine-integer indices

The reads and writes of `Float64` tensors at `Idx64`, `Idx32` and raw `Int64` indices, checked on the final IR
of this module (`NumLean.CodegenCheck`):

* (a) **Unboxed.** `Idx64 lo hi` and `Idx32 lo hi` are passed and returned as `u64` and `u32`: the proof field
  `mem` is erased, so the structure `IdxOf` is the machine integer itself.
* (b) **Machine reads on `Float64^[m, n]`.** `A[i, j]` with `i j : Idx64 0 _`, with raw `Int64` and bound
  hypotheses, with `Idx32`, and the write `setElem A (i, j) v` with `Idx64`, compile to `UInt64.toNat`
  (`UInt32.toNat`) of the two values, the row-major offset `j + m * i` in `USize` (one `USize.mul`, one
  `USize.add`: `IndexType.toUSize` of the product instance, through `Tensor.getImpl`/`setImpl`; the same
  instructions as the reference read at `Fin` indices), and one `ureadFloat`/`uwriteFloat`. There is no
  `Nat` arithmetic and no `Int` operation: the run-time bodies
  `instUntypedIndexFinInt64Impl`/`instUntypedIndexFinInt32Impl` (`@[csimp]`,
  `NumLean/Index/UntypedIndex.lean`) replace the logical `i.toInt.toNat` by the machine
  conversion. The branch on `fitsWord` leaves no trace.
* (c) **`Idx` tensors.** `A[i, j]` with `Idx64` indices on `Float64^[Idx 0 m, Idx 0 n]` has no float boxing,
  no closure and no constructor, but it does `Int` arithmetic, by design of the index type:
  `Idx.instIndexType` (`NumLean/Index/Idx/InstancesLemmas.lean`) has the size `(hi - lo).toNat` and the offset
  `toFin i = (i.val - lo).toNat`, both on `Int`, and the raw `Int64` index of `Idx lo hi` goes through its
  value `i.toInt`. The IR (the `_redArg` copy, `x_1 = m`, `x_3 x_4` the indices, `x_5 = (0 : Int)`) is

  ```
  let x_6 : tobj := Int.ofNat x_1;
  let x_7 : tobj := Int.sub x_6 x_5;
  let x_8 : tobj := Int.toNat x_7;
  let x_9 : tobj := Int64.toInt x_3;
  let x_10 : tobj := Int64.toInt x_4;
  let x_11 : tobj := Int.sub x_10 x_5;
  let x_12 : tobj := Int.toNat x_11;
  let x_13 : tobj := Int.sub x_9 x_5;
  let x_14 : tobj := Int.toNat x_13;
  let x_15 : tobj := Nat.mul x_8 x_14;
  let x_16 : tobj := Nat.add x_12 x_15;
  ```

  Removing it would need a run-time offset path for `Idx` (an offset computed on the machine integer, not
  through `IndexType.toFin` on `Int`), which is a design change; it is left as it is. The test pins
  these calls, so that a change of the path shows here.
* (f) **`Reverse`.** The reverse reads `x[i.rev]`, `x[n.toInt64 - 1 - i]` and `x[i.rev64]` on `Float64^[n]`:
  no allocation and no float boxing in all three; `Int` arithmetic on the bounds per read only for `rev64`.
* (g) **Slice then read.** The nearest expressible form of `x[:-1:]&[i]` (a slice, then one read) allocates a
  layout and a view per access, or a copy of the slice; the test pins it.
-/

namespace NumLean.Tests.IdxIR

open NumLean NumLean.CodegenCheck

/-! The names are chosen so that none is a substring of another: the family of a declaration is found by
name. -/

/-! ### (a) Unboxed indices -/

/-- An `Idx64` in and out. -/
@[noinline] def idx64Pass (i : Idx64 0 1000) : Idx64 0 1000 := i

/-- An `Idx32` in and out. -/
@[noinline] def idx32Pass (i : Idx32 0 1000) : Idx32 0 1000 := i

run_meta do
  assertIRHas ``idx64Pass ["(x_1 : u64) : u64"]
  assertIRHas ``idx32Pass ["(x_1 : u32) : u32"]
  for decl in [``idx64Pass, ``idx32Pass] do
    assertIRLacks decl ["obj"] (family := true) (boxed := false)

/-! ### (b) Machine reads and writes on `Float64^[m, n]` -/

/-- The reference: the read at `Fin` indices. -/
@[noinline] def readFinRef (m n : Nat) (A : @& Float64^[m, n]) (i : Fin m) (j : Fin n) : Float64 :=
  A[i, j]

/-- The read at `Idx64` indices. -/
@[noinline] def readIdx64Fin (m n : Nat) (A : @& Float64^[m, n]) (i : Idx64 0 m) (j : Idx64 0 n) :
    Float64 :=
  A[i, j]

/-- The read at raw `Int64` indices with bound hypotheses. -/
@[noinline] def readInt64Fin (m n : Nat) (A : @& Float64^[m, n]) (i j : Int64) (hi : 0 ≤ i.toInt)
    (hi' : i.toInt < m) (hj : 0 ≤ j.toInt) (hj' : j.toInt < n) : Float64 :=
  A[i, j]

/-- The read at `Idx32` indices. -/
@[noinline] def readIdx32Fin (m n : Nat) (A : @& Float64^[m, n]) (i : Idx32 0 m) (j : Idx32 0 n) :
    Float64 :=
  A[i, j]

/-- The write at `Idx64` indices (the tensor is owned, so it is updated in place when exclusive). -/
@[noinline] def writeIdx64Fin (m n : Nat) (A : Float64^[m, n]) (i : Idx64 0 m) (j : Idx64 0 n)
    (v : Float64) : Float64^[m, n] :=
  setElem A (i, j) v (by get_elem_tactic)

run_meta do
  -- The reference itself is the machine-word row-major offset and one read.
  assertHotPath ``readFinRef
  assertIRHas ``readFinRef ["NumLean.Bytes.ureadFloat"] (family := true)
  let refMul ← countIn ``readFinRef "USize.mul"
  let refAdd ← countIn ``readFinRef "USize.add"
  unless refMul == 1 && refAdd == 1 do
    throwError "readFinRef: expected one USize.mul and one USize.add, got {refMul} and {refAdd}"
  for decl in [``readFinRef, ``readIdx64Fin, ``readInt64Fin, ``readIdx32Fin, ``writeIdx64Fin] do
    assertIRLacks decl ["Int64.toInt", "Int32.toInt", "Int.toNat", "Int.sub", "Int.ofNat", "Nat.mul",
      "Nat.add", "fitsWord", "Nat.decLt"] (family := true)
    assertHotPath decl
    let mul ← countIn decl "USize.mul"
    let add ← countIn decl "USize.add"
    unless mul == refMul && add == refAdd do
      throwError "{decl}: {mul} USize.mul and {add} USize.add, the Fin read has {refMul} and {refAdd}"
  for decl in [``readIdx64Fin, ``readInt64Fin, ``writeIdx64Fin] do
    assertIRHas decl ["UInt64.toNat"] (family := true)
  assertIRHas ``readIdx32Fin ["UInt32.toNat"] (family := true)
  for decl in [``readIdx64Fin, ``readInt64Fin, ``readIdx32Fin] do
    assertIRHas decl ["NumLean.Bytes.ureadFloat"] (family := true)
  assertIRHas ``writeIdx64Fin ["NumLean.Bytes.uwriteFloat"] (family := true)

/-! ### (c) `Idx64` reads on `Float64^[Idx 0 m, Idx 0 n]` -/

/-- The read at `Idx64` indices of a tensor over `Idx`: `Int` offsets of `Idx.instIndexType`. -/
@[noinline] def readIdx64OnIdx (m n : Nat) (A : @& Float64^[Idx 0 m, Idx 0 n]) (i : Idx64 0 m)
    (j : Idx64 0 n) : Float64 :=
  A[i, j]

run_meta do
  -- What holds: no float boxing, no closure, no constructor; `Nat.mul`/`Nat.add` as in the `Fin` read.
  assertHotPath ``readIdx64OnIdx (allow := ["Nat.mul", "Nat.add"])
  assertIRHas ``readIdx64OnIdx ["NumLean.Bytes.ureadFloat"] (family := true)
  -- The finding: the `Int` offsets `(v - lo).toNat` and the size `(m - 0).toNat`.
  assertIRHas ``readIdx64OnIdx ["Int64.toInt", "Int.sub", "Int.toNat", "Int.ofNat"] (family := true)
  unless (← countIn ``readIdx64OnIdx "Int64.toInt") == 2 &&
      (← countIn ``readIdx64OnIdx "Int.toNat") == 3 do
    throwError "readIdx64OnIdx: the Int offset path changed; update the module docstring"

/-! ### (d) The loop `for_all (i : Idx64 0 n) in 0...n` (`NumLean/Loop/Range/Idx.lean`)

The forward stencil on `Float64^[n + 2]`. The loop function is the copy of `foldRcoNativeCore` specialised
for it (`foldRcoNativeCore._at_.….spec_…`): its counter is a `u64`, stepped by `Int64.add`, and it has no `Int`
operation, no allocation, no float boxing and no `Nat` arithmetic (a read is `UInt64.toNat` of the index and
one `ureadFloat`). The bounds are converted once, before the loop: `Int.ofNat` of `0` (an initialisation
constant) and of `n`, the clamp `max 0 n` (`Int.decLe`), and `Int64.ofInt` of each bound. -/

set_option backward.do.legacy false in
/-- The forward stencil, summed over the interior, as a form-1 loop. -/
@[noinline] def forwardLoopIdx64 (n : Nat) (hn : n + 2 < 2^63) (x : @& Float64^[n + 2]) : Float64 :=
  Id.run do
    let mut s : Float64 := 0
    for_all (i : Idx64 0 n) in 0...n do
      s := s + (x[i] - 2 * x[i + 1] + x[i + 2])
    return s

/-- The `Int` operations, all outside the loop: the conversion of the bounds to `Int64`. -/
def intNeedles : List String :=
  ["Int.ofNat", "Int.decLe", "Int.decLt", "Int.toNat", "Int.sub", "Int.add", "Int64.toInt", "Int64.ofInt"]

run_meta do
  let decl := ``forwardLoopIdx64
  -- The loop functions of the family: the specialised `foldRcoNativeCore` (and its `_redArg`).
  let loops := (← irDeclsOfFamily decl (boxed := false) (closed := false)).filter fun d =>
    containsStr d.name.toString "foldRcoNativeCore"
  if loops.isEmpty then throwError "{decl}: no specialised foldRcoNativeCore in the family"
  for d in loops do
    -- The whole preset, with nothing allowed, and no `Int` operation.
    assertHotPath d.name (family := false)
    assertIRLacks d.name intNeedles
  -- The counter is a `u64`, stepped by `Int64.add`, and tested by `Int64.decLt`.
  let mut loopIR := ""
  for d in loops do loopIR := loopIR ++ (← irOf d.name)
  for s in [": u64 := Int64.add", "Int64.decLt", "NumLean.Bytes.ureadFloat"] do
    unless containsStr loopIR s do throwError "{decl}: the loop lacks `{s}`:\n{loopIR}"
  -- Outside the loop: the conversion of the bounds, once per call (counts over the whole family,
  -- `_closed_` initialisation constants included): `Int64.ofInt` of each bound, the clamp `Int.decLe`, and
  -- `Int.ofNat n` (the constant `(0 : Int)` is shared with `readIdx64OnIdx`, so it may not be counted here).
  assertHotPath decl
  let ofInt ← countIn decl "Int64.ofInt"
  let decLe ← countIn decl "Int.decLe"
  let ofNat ← countIn decl "Int.ofNat"
  unless ofInt == 2 && decLe == 1 && (ofNat == 1 || ofNat == 2) do
    throwError "{decl}: expected two Int64.ofInt, one Int.decLe and one or two Int.ofNat (the bounds), \
      got {ofInt}, {decLe}, {ofNat}:\n{← irOfFamily decl (boxed := false)}"
  for s in ["Int.toNat", "Int.sub", "Int.add", "Int64.toInt"] do
    if (← countIn decl s) != 0 then throwError "{decl}: unexpected `{s}`"

/-! ### (e) Form 2: `for_all (i : Idx 0 n) in 0...n` (`NumLean/Loop/Range/Idx.lean`)

A read-only reduction on `Float64^[n]`. The body is elaborated twice, so the family has two specialised copies
of `foldRcoNativeCore`:

* the machine copy (`Int64.decLt`, `Int64.add`): a `u64` counter, the `Float` accumulator unboxed, a read is
  `UInt64.toNat` of the index and one `ureadFloat`; no `Int` operation, no allocation, nothing of the hot-path
  preset;
* the `Int` copy (`Int.decLt`, `Int.add`, `Int.toNat`), the specification-level loop taken when the range does
  not fit `Int64`.

The run-time check (`Int.decLe`/`Int.decLt` of the bounds against `∓2^63`) is in the function body, once per
call. -/

set_option backward.do.legacy false in
/-- The sum of squares as a form-2 loop. -/
@[noinline] def reduceSqForm2 (n : Nat) (x : @& Float64^[n]) : Float64 := Id.run do
  let mut s : Float64 := 0
  for_all (i : Idx 0 n) in 0...n do
    s := s + x[i] * x[i]
  return s

run_meta do
  let decl := ``reduceSqForm2
  let loops := (← irDeclsOfFamily decl (boxed := false) (closed := false)).filter fun d =>
    containsStr d.name.toString "foldRcoNativeCore"
  let mut machine := #[]
  let mut intLoops := #[]
  for d in loops do
    let ir ← irOf d.name
    if containsStr ir "Int64.decLt" then machine := machine.push (d.name, ir)
    else if containsStr ir "Int.decLt" then intLoops := intLoops.push (d.name, ir)
  -- Two separate loops: the machine copy and the `Int` copy.
  if machine.isEmpty || intLoops.isEmpty then
    throwError "{decl}: expected a machine loop and an Int loop in the family, got {loops.map (·.name)}"
  for (name, _) in machine do
    assertHotPath name (family := false)
    assertIRLacks name intNeedles
  let machineIR := machine.foldl (init := "") fun acc (_, ir) => acc ++ ir
  for s in [": u64 := Int64.add", ": float := Float.add", "UInt64.toNat", "NumLean.Bytes.ureadFloat"] do
    unless containsStr machineIR s do throwError "{decl}: the machine loop lacks `{s}`:\n{machineIR}"
  -- The `Int` loop steps an `Int` counter and reads at `Int.toNat` of it.
  let intIR := intLoops.foldl (init := "") fun acc (_, ir) => acc ++ ir
  for s in ["Int.add", "Int.toNat", "NumLean.Bytes.ureadFloat"] do
    unless containsStr intIR s do throwError "{decl}: the Int loop lacks `{s}`:\n{intIR}"
  -- No float boxing, closure or constructor anywhere in the family.
  assertHotPath decl

/-! ### (f) `Reverse`: the reverse read `x[n - 1 - i]` on `Float64^[n]`

Three spellings of the same read: `x[i.rev]` (`Fin`), `x[n.toInt64 - 1 - i]` (`Int64`, `hn : n < 2^63`) and
`x[i.rev64]` (`Idx64`). What holds for all three: no allocation, no float boxing, no closure, one `ureadFloat`.
The `Int` calls differ:

* `Fin`: `Nat.add` and `Nat.sub` on scalars (`n - (i + 1)`), no `Int` call;
* `Int64`: machine arithmetic only, `Int64.ofNat n` and two `Int64.sub`, no `Int` call;
* `Idx64`: the typed reverse `IdxOf.rev64` computes its value as `Int64.ofInt (lo + hi - 1) - i.val`, and the
  compiler neither inlines it nor hoists the bounds, so each read does `Int.ofNat n` and, in the call of
  `NumLean.IdxOf.rev64._redArg`, `Int.add`, `Int.sub` and `Int64.ofInt` on the bounds before the one
  `Int64.sub`. The `Int`s are small scalars, so these are inline fast paths of `lean_int_add`/`lean_int_sub`, not
  big-number code, but they are per access (`reverse1d_idx64` of `Benchmarks/IdxStencilBenchmark.lean` is
  about 2 to 3 times `reverse1d_int64`). -/

/-- The reverse read at a `Fin` index. -/
@[noinline] def reverseReadFin (n : Nat) (x : @& Float64^[n]) (i : Fin n) : Float64 := x[i.rev]

/-- The reverse read at an `Int64` index; the size enters as `n.toInt64`. -/
@[noinline] def reverseReadInt64 (n : Nat) (hn : n < 2 ^ 63) (x : @& Float64^[n]) (i : Int64)
    (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n) : Float64 :=
  x[n.toInt64 - 1 - i]

/-- The reverse read at an `Idx64` index. -/
@[noinline] def reverseReadIdx64 (n : Nat) (hn : n ≤ 2 ^ 63) (x : @& Float64^[n]) (i : Idx64 0 n) :
    Float64 :=
  x[i.rev64]

run_meta do
  -- The `Fin` read: scalar `Nat` arithmetic, no `Int` call.
  assertHotPath ``reverseReadFin (allow := ["Nat.add", "Nat.sub"])
  assertIRHas ``reverseReadFin ["NumLean.Bytes.ureadFloat"] (family := true)
  assertIRLacks ``reverseReadFin intNeedles (family := true)
  unless (← countIn ``reverseReadFin "Nat.add") == 1 && (← countIn ``reverseReadFin "Nat.sub") == 1 do
    throwError "reverseReadFin: expected one Nat.add and one Nat.sub"
  -- The `Int64` read: machine arithmetic only, nothing of the preset, no `Int` call.
  assertHotPath ``reverseReadInt64
  assertIRHas ``reverseReadInt64 ["NumLean.Bytes.ureadFloat", "Int64.ofNat", "Int64.sub"] (family := true)
  assertIRLacks ``reverseReadInt64 intNeedles (family := true)
  unless (← countIn ``reverseReadInt64 "Int64.sub") == 2 do
    throwError "reverseReadInt64: expected two Int64.sub"
  -- The `Idx64` read: no allocation, no boxing (`Int` values here are scalars), but `Int` arithmetic on the
  -- bounds, per read: `Int.ofNat n` in the caller and `Int.add`, `Int.sub`, `Int64.ofInt` in `rev64`.
  assertHotPath ``reverseReadIdx64
  assertIRHas ``reverseReadIdx64
    ["NumLean.Bytes.ureadFloat", "Int.ofNat", "NumLean.IdxOf.rev64._redArg"] (family := true)
  let rev ← irOf `NumLean.IdxOf.rev64._redArg
  for s in ["Int.add", "Int.sub", "Int64.ofInt", "Int64.sub"] do
    unless containsStr rev s do throwError "IdxOf.rev64._redArg: expected `{s}`:\n{rev}"
  if containsStr rev "ctor_" || containsStr rev "box" then
    throwError "IdxOf.rev64._redArg allocates or boxes:\n{rev}"

/-! ### (g) Slice then read, the nearest expressible form of `x[:-1:]&[i]`

`x[:-1:]&` is not syntax (the slice notation has `lo:hi` and no step, layouts are `FinHTupleMap` over `Nat`, so a
stride cannot be negative, and `View`/`InjectiveView` have no `GetElem`), and `x[:-1]&` is "all but the last".
The nearest forms are the slice of a contiguous range followed by a read of one entry:

* `(x[a:a + len]&).extract[i]`: `View.extract` gathers the whole slice into a fresh tensor, one allocation and
  `len` copied entries per access;
* `v.data[v.index i]` with `v := (x[a:a + len]&).toView`: no copy, but each access builds a `Layout`
  (`FinHTupleMap.contiguous1D`, two `HTuple.leaf` objects, `View.mk`) and evaluates it through the generic
  `HTupleMap.eval` on heap tuples (`toFinHTuple`, `fromFinHTuple`).

The tests pin that both have constructors on the access path, i.e. that the hot-path preset is violated. -/

/-- A slice, then the gather of the whole slice, then one read. -/
@[noinline] def sliceReadExtract (n a len : Nat) (h : a + len ≤ n) (x : @& Float64^[n])
    (i : Fin (a + len - a)) : Float64 :=
  (x[a:a + len]&).extract[i]

/-- A slice, then one read through the layout of the view. -/
@[noinline] def sliceReadIndexed (n a len : Nat) (h : a + len ≤ n) (x : @& Float64^[n])
    (i : Fin (a + len - a)) : Float64 :=
  let v := (x[a:a + len]&).toView
  v.data[v.index i]

run_meta do
  for decl in [``sliceReadExtract, ``sliceReadIndexed] do
    assertIRHas decl ["ctor_", "NumLean.FinHTupleMap.contiguous1D"] (family := true)
    if (← hotPathViolations decl).isEmpty then
      throwError "{decl}: expected allocations on the access path (the layout of the slice)"
  assertIRHas ``sliceReadIndexed ["ctor_0[NumLean.Tensor.View.mk]", "ctor_1[NumLean.HTuple.leaf]"] (family := true)
  assertIRHas ``sliceReadExtract ["NumLean.ArrayType.gatherStrided"] (family := true)

end NumLean.Tests.IdxIR
