/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Host.Ops.RealAction
public import Tests.Util
public meta import Tests.Util
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck

/-!
# The compiled kernels of the real action on `Complex64` tensors, bit for bit

`Complex64.realScalK`, `realAxpyK` (the compiled kernels `scalFlatS`, `axpyFlatS` on the flat storage,
`NumLean/Kernel/Host/Ops/RealAction.lean`) and `realScalCode`, `realAxpyCode` (with the size dispatch) against
NumLean's loops `Tensor.Internal.realScal`, `realAxpy` and against the operations `Complex64.realScal`,
`realAxpy` as the program runs them: **every bit of every component equal** (the kernels are not fused; the
theorems `Complex64.Lemmas.realScalK_eq`, `realAxpyK_eq` say so of the logic, this checks the compiled C), on
pseudo-random data (whose products round) at every size `0, …, 70`, at `1000` and `4097`, on a tensor of pairs
(`X = Complex64 × Complex64`), and on an input that is shared (the kernel must not store into it). The same
through the instances (`a • y`, `Axpy.axpy a x y`: `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64`).

**The code of the operations is the dispatch**: the IR of `opScal`, `opAxpy` (calls of `Complex64.realScal`,
`realAxpy`) and of `instScal`, `instAxpy` (the instances) calls the compiled kernels (`scalFlatS.callVIn64`,
`axpyFlatS.callVIn64`): the `@[csimp]` theorems of `NumLean/Kernel/Host/CsimpSwaps.lean` are in effect in a
module that imports `NumLean`. Checked when this module is elaborated.
-/

@[expose] public section

namespace NumLean.Tests.Complex64RealActionKernels

open NumLean NumLean.Tensor NumLean.Tests.Util

local instance : Inhabited Complex64 := ⟨0⟩

/-- Pseudo-random entries. -/
def mk (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

/-- The bits of every component are equal. -/
def same {n : Nat} (x y : Tensor Complex64 (Fin n)) : Bool :=
  (List.finRange n).all fun i => x[i].re.toBits == y[i].re.toBits && x[i].im.toBits == y[i].im.toBits

/-- `Complex64.realScal`, as a caller compiles it. -/
@[noinline] def opScal {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] := Complex64.realScal a y

/-- `Complex64.realAxpy`, as a caller compiles it. -/
@[noinline] def opAxpy {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Complex64.realAxpy a x y

/-- `a • y` by the instance `Tensor.instSMulRealComplex64`, as a caller compiles it. -/
@[noinline] def instScal {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] := a • y

/-- `Axpy.axpy a x y` by the instance `Tensor.instAxpyRealComplex64`, as a caller compiles it. -/
@[noinline] def instAxpy {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Axpy.axpy a x y

open NumLean.CodegenCheck in
#eval show Lean.CoreM Unit from do
  assertIRHas ``opScal ["scalFlatS.callVIn64"] (family := true)
  assertIRHas ``instScal ["scalFlatS.callVIn64"] (family := true)
  assertIRHas ``opAxpy ["axpyFlatS.callVIn64"] (family := true)
  assertIRHas ``instAxpy ["axpyFlatS.callVIn64"] (family := true)

/-- The checks at the size `n`. -/
def atSize (n : Nat) : IO Unit := do
  let a : Float64 := rand 7 n
  let x := mk n 1
  let y := mk n 2
  let s := Tensor.Internal.realScal a y
  let p := Tensor.Internal.realAxpy a x y
  check s!"realScalK n = {n}" (same (Complex64.realScalK a (mk n 2)) s)
  check s!"realScalCode n = {n}" (same (Complex64.realScalCode a (mk n 2)) s)
  check s!"realScal n = {n}" (same (Complex64.realScal a (mk n 2)) s)
  check s!"realAxpyK n = {n}" (same (Complex64.realAxpyK a x (mk n 2)) p)
  check s!"realAxpyCode n = {n}" (same (Complex64.realAxpyCode a x (mk n 2)) p)
  check s!"realAxpy n = {n}" (same (Complex64.realAxpy a x (mk n 2)) p)
  check s!"opScal n = {n}" (same (opScal a (mk n 2)) s)
  check s!"instScal n = {n}" (same (instScal a (mk n 2)) s)
  check s!"opAxpy n = {n}" (same (opAxpy a x (mk n 2)) p)
  check s!"instAxpy n = {n}" (same (instAxpy a x (mk n 2)) p)
  -- a shared output: the kernel computes into a copy, and the shared tensor keeps its entries
  let y2 := Complex64.realAxpyK a x y
  check s!"realAxpyK shared n = {n}" (same y2 p && same y (mk n 2))
  let y3 := Complex64.realScalK a y
  check s!"realScalK shared n = {n}" (same y3 s && same y (mk n 2))

/-- The test program. -/
def run : IO Unit := do
  -- 100003 and 1000003 complex entries run on several threads (`Complex64.realTeam`)
  for n in List.range 71 ++ [1000, 4097, 100003, 1000003] do
    atSize n
  -- a tensor of pairs of complex scalars: the flat storage has `4 n` doubles
  let x : Tensor (Complex64 × Complex64) (Fin 9) := Tensor.ofFn fun i => (⟨rand 3 i.val, 1⟩, ⟨-2, rand 4 i.val⟩)
  let y : Tensor (Complex64 × Complex64) (Fin 9) := Tensor.ofFn fun i => (⟨rand 5 i.val, 0.5⟩, ⟨3, rand 6 i.val⟩)
  let a : Float64 := 0.3
  check "realAxpyK pairs"
    (same (Complex64.elems (Complex64.realAxpyK a x y)) (Complex64.elems (Tensor.Internal.realAxpy a x y)))
  check "realScalK pairs"
    (same (Complex64.elems (Complex64.realScalK a y)) (Complex64.elems (Tensor.Internal.realScal a y)))

end NumLean.Tests.Complex64RealActionKernels
