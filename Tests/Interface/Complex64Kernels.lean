/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Util
public meta import Tests.Util

/-! The tensor algebra of `Complex64` that a program runs (the instance
`instTensorRingOpsBufferComplex64`; in compiled code the dispatch `KernelLang.Host.Cx.tensorRingOpsAuto64`:
NumLean's loops below the cutoffs, the compiled kernels from them on) against the `Vector`
reference model (`NumLean.Vector.tensorDot/Gemv/Gemm`, the model of the `Lawful*` instances) and
against the generic `USize` loops (`ArrayType.tensorDot/Gemv/Gemm` at `Buffer Complex64`).
The cases "large" are above the cutoffs, so in the test program they run the compiled kernels. (Until the
native C kernels of `dot`, `gemv` and `gemm` were retired this file compared those; the cases are the same,
with the large ones added.)

Tolerance: every real and imaginary component must satisfy
`|instance - reference| ≤ 4 ε max(|reference|, 1)` with `ε = 2⁻⁵²`.  Both branches of the dispatch evaluate
in the reference order without FP contraction, so the observed difference is `0`; the maximum is
printed. -/

@[expose] public section

namespace NumLean.Tests.Complex64Kernels

set_option backward.do.legacy false

open NumLean Tensor
open NumLean.Tests.Util

local instance : Inhabited Complex64 := ⟨0⟩

def mkVec (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

def eps : Float := 2.220446049250313e-16

def componentDiff (a b : Float) : Float := (a - b).abs / max b.abs 1.0

def complexDiff (a b : Complex64) : Float := max (componentDiff a.re b.re) (componentDiff a.im b.im)

/-- Relative difference (in units of `max(|ref|, 1)`) of all entries, untouched ones included. -/
def vecDiff {n : Nat} (got : Tensor Complex64 (Fin n)) (ref : _root_.Vector Complex64 n) : Float :=
  Id.run do
  let got := got.toVector
  let mut d := 0.0
  for i in List.range n do
    d := max d (complexDiff got[i]! ref[i]!)
  return d

def check (name : String) (diff : Float) : IO Unit := do
  unless diff ≤ 4.0 * eps do
    throw <| IO.userError s!"Complex64 tensor algebra test failed: {name}, relative diff {diff}"

def alpha : Complex64 := ⟨0.5, -1.25⟩
def beta : Complex64 := ⟨-0.75, 0.3⟩

def dotCase {r : Rank} {m n : Nat} {shape : Shape r} (name : String)
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m)) : IO Float := do
  let native := TensorRingOps.tensorDot xs xmap ys ymap
  let ref := NumLean.Vector.tensorDot xs.toVector xmap ys.toVector ymap
  let impl := ArrayType.tensorDot xs xmap ys ymap
  let d := max (complexDiff native ref) (complexDiff native impl)
  check s!"dot {name}" d
  return d

/-- `A` conjugated (`conjA`) and `beta := none` are options of the case, `false`/`some beta` by
default. -/
def gemvCase {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (name : String)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor Complex64 (Fin yn)) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) (conjA : Bool := false) (bo : Option Complex64 := some beta) :
    IO Float := do
  let native := TensorRingOps.tensorGemv conjA alpha bo A amap x xmap y ymap hymap
  let ref := NumLean.Vector.tensorGemv conjA alpha bo A.toVector amap x.toVector xmap y.toVector ymap hymap
  let impl := ArrayType.tensorGemv conjA alpha bo A amap x xmap y ymap hymap
  let d := max (vecDiff native ref) (vecDiff native impl.toVector)
  check s!"GEMV {name}" d
  return d

/-- Unbatched layouts, given a rank-0 batch through `unitBatch`; `conjA`, `conjB` and
`beta := none` are options of the case, `false`/`some beta` by default. -/
def gemmCase {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk} (name : String)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor Complex64 (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) (conjA conjB : Bool := false) (bo : Option Complex64 := some beta) :
    IO Float := do
  let hc := FinHTupleMap.Lemmas.injective_unitBatch hcmap
  let native := TensorRingOps.tensorGemm conjA conjB alpha bo A amap.unitBatch B bmap.unitBatch C
    cmap.unitBatch hc
  let ref := NumLean.Vector.tensorGemm conjA conjB alpha bo A.toVector amap.unitBatch
    B.toVector bmap.unitBatch C.toVector cmap.unitBatch hc
  let impl := ArrayType.tensorGemm conjA conjB alpha bo A amap.unitBatch B bmap.unitBatch C
    cmap.unitBatch hc
  let d := max (vecDiff native ref) (vecDiff native impl.toVector)
  check s!"GEMM {name}" d
  return d

/-- A shared output buffer must not be mutated. -/
def sharedOutputUnchanged : Bool :=
  let A := mkVec 4 1
  let x := mkVec 2 2
  let y := mkVec 2 3
  let y' := TensorRingOps.tensorGemv false alpha (some beta) A (FinHTupleMap.rowMajorMap h(2, 2))
    x (FinHTupleMap.rowMajorMap h(2)) y (FinHTupleMap.rowMajorMap h(2))
    (FinHTupleMap.Lemmas.injective_rowMajorMap _)
  vecDiff y (mkVec 2 3).toVector == 0 && vecDiff y' y.toVector != 0

def runKernels : IO Unit := do
  let mut maxDiff := 0.0
  -- dot
  maxDiff := max maxDiff (← dotCase "contiguous 37"
    (mkVec 37 1) (FinHTupleMap.rowMajorMap h(37)) (mkVec 37 2) (FinHTupleMap.rowMajorMap h(37)))
  maxDiff := max maxDiff (← dotCase "strided 11"
    (mkVec 40 3) (FinHTupleMap.strided1D 3 3 (by omega)) (mkVec 30 4)
    (FinHTupleMap.strided1D (len := 11) 7 2 (by omega)))
  maxDiff := max maxDiff (← dotCase "rank 2 transposed"
    (mkVec 15 5) (FinHTupleMap.rowMajorMap h(3, 5)) (mkVec 15 6) (FinHTupleMap.colMajorMap h(3, 5)))
  -- GEMV
  maxDiff := max maxDiff (← gemvCase "square 10"
    (mkVec 100 7) (FinHTupleMap.rowMajorMap h(10, 10))
    (mkVec 10 8) (FinHTupleMap.rowMajorMap h(10))
    (mkVec 10 9) (FinHTupleMap.rowMajorMap h(10)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemvCase "rectangular 7x13"
    (mkVec 91 10) (FinHTupleMap.rowMajorMap h(7, 13))
    (mkVec 13 11) (FinHTupleMap.rowMajorMap h(13))
    (mkVec 7 12) (FinHTupleMap.rowMajorMap h(7)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemvCase "transposed 7x13"
    (mkVec 91 13) (FinHTupleMap.colMajorMap h(7, 13))
    (mkVec 13 14) (FinHTupleMap.rowMajorMap h(13))
    (mkVec 7 15) (FinHTupleMap.rowMajorMap h(7)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemvCase "strided views 7x13"
    (mkVec (16 * 20) 16)
      ((FinHTupleMap.rowMajorMap h(16, 20)).comp
        ((FinHTupleMap.strided1D (len := 7) (n := 16) 1 2 (by omega)).pair
          (FinHTupleMap.strided1D (len := 13) (n := 20) 3 1 (by omega))))
    (mkVec 40 17) (FinHTupleMap.strided1D 1 3 (by omega))
    (mkVec 30 18) (FinHTupleMap.strided1D 2 4 (by omega))
    (FinHTupleMap.Lemmas.injective_strided1D _ _ _))
  maxDiff := max maxDiff (← gemvCase "batched rank 2 x rank 2"
    (mkVec 120 19) (FinHTupleMap.rowMajorMap (h(3, 4).prod h(2, 5)))
    (mkVec 10 20) (FinHTupleMap.rowMajorMap h(2, 5))
    (mkVec 12 21) (FinHTupleMap.rowMajorMap h(3, 4)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemvCase "broadcast x (stride 0)"
    (mkVec 91 22) (FinHTupleMap.rowMajorMap h(7, 13))
    (mkVec 1 23) (FinHTupleMap.const h(13) h(1) h(0))
    (mkVec 7 24) (FinHTupleMap.rowMajorMap h(7)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  -- GEMM
  maxDiff := max maxDiff (← gemmCase "square 10"
    (mkVec 100 25) (FinHTupleMap.rowMajorMap h(10, 10))
    (mkVec 100 26) (FinHTupleMap.rowMajorMap h(10, 10))
    (mkVec 100 27) (FinHTupleMap.rowMajorMap h(10, 10)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemmCase "rectangular 5x7x3"
    (mkVec 35 28) (FinHTupleMap.rowMajorMap h(5, 7))
    (mkVec 21 29) (FinHTupleMap.rowMajorMap h(7, 3))
    (mkVec 15 30) (FinHTupleMap.rowMajorMap h(5, 3)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemmCase "transposed A and B"
    (mkVec 35 31) (FinHTupleMap.colMajorMap h(5, 7))
    (mkVec 21 32) (FinHTupleMap.colMajorMap h(7, 3))
    (mkVec 15 33) (FinHTupleMap.rowMajorMap h(5, 3)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemmCase "transposed A and B, 6x5x9"
    (mkVec 30 40) (FinHTupleMap.colMajorMap h(6, 5))
    (mkVec 45 41) (FinHTupleMap.colMajorMap h(5, 9))
    (mkVec 54 42) (FinHTupleMap.rowMajorMap h(6, 9)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemmCase "strided C view"
    (mkVec 35 34) (FinHTupleMap.rowMajorMap h(5, 7))
    (mkVec 21 35) (FinHTupleMap.colMajorMap h(7, 3))
    (mkVec (12 * 11) 36)
      ((FinHTupleMap.rowMajorMap h(12, 11)).comp
        ((FinHTupleMap.strided1D (len := 5) (n := 12) 1 2 (by omega)).pair
          (FinHTupleMap.strided1D (len := 3) (n := 11) 2 3 (by omega))))
    (FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
      (FinHTupleMap.Lemmas.injective_of_pair (FinHTupleMap.Lemmas.injective_strided1D _ _ _)
        (FinHTupleMap.Lemmas.injective_strided1D _ _ _))))
  maxDiff := max maxDiff (← gemmCase "batched rank 2 everywhere"
    (mkVec 48 37) (FinHTupleMap.rowMajorMap (h(2, 3).prod h(2, 4)))
    (mkVec 48 38) (FinHTupleMap.rowMajorMap (h(2, 4).prod h(3, 2)))
    (mkVec 36 39) (FinHTupleMap.rowMajorMap (h(2, 3).prod h(3, 2)))
    (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  -- more than 64 `k`
  maxDiff := max maxDiff (← gemmCase "long k 3x70x9, transposed B"
    (mkVec 210 43) (FinHTupleMap.rowMajorMap h(3, 70))
    (mkVec 630 44) (FinHTupleMap.colMajorMap h(70, 9))
    (mkVec 27 45) (FinHTupleMap.rowMajorMap h(3, 9)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemmCase "long rank 2 k 3x(7x10)x5"
    (mkVec 210 46) (FinHTupleMap.rowMajorMap (h(3).prod h(7, 10)))
    (mkVec 350 47) (FinHTupleMap.rowMajorMap (h(7, 10).prod h(5)))
    (mkVec 15 48) (FinHTupleMap.rowMajorMap h(3, 5)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  -- conjugated operands and `beta := none` (`C` is not read)
  maxDiff := max maxDiff (← gemvCase "conjA 7x13"
    (mkVec 91 60) (FinHTupleMap.rowMajorMap h(7, 13))
    (mkVec 13 61) (FinHTupleMap.rowMajorMap h(13))
    (mkVec 7 62) (FinHTupleMap.rowMajorMap h(7)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (conjA := true))
  maxDiff := max maxDiff (← gemvCase "beta none 7x13"
    (mkVec 91 63) (FinHTupleMap.rowMajorMap h(7, 13))
    (mkVec 13 64) (FinHTupleMap.rowMajorMap h(13))
    (mkVec 7 65) (FinHTupleMap.rowMajorMap h(7)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (bo := none))
  maxDiff := max maxDiff (← gemvCase "conjA, beta none, transposed 10x4"
    (mkVec 40 66) (FinHTupleMap.colMajorMap h(10, 4))
    (mkVec 4 67) (FinHTupleMap.rowMajorMap h(4))
    (mkVec 10 68) (FinHTupleMap.rowMajorMap h(10)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (conjA := true) (bo := none))
  for (ca, cb) in [(true, false), (false, true), (true, true)] do
    maxDiff := max maxDiff (← gemmCase s!"conj {ca} {cb} 5x7x3"
      (mkVec 35 69) (FinHTupleMap.rowMajorMap h(5, 7))
      (mkVec 21 70) (FinHTupleMap.colMajorMap h(7, 3))
      (mkVec 15 71) (FinHTupleMap.rowMajorMap h(5, 3)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
      ca cb)
    maxDiff := max maxDiff (← gemmCase s!"conj {ca} {cb}, beta none, 3x70x9"
      (mkVec 210 72) (FinHTupleMap.rowMajorMap h(3, 70))
      (mkVec 630 73) (FinHTupleMap.colMajorMap h(70, 9))
      (mkVec 27 74) (FinHTupleMap.rowMajorMap h(3, 9)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
      ca cb none)
  maxDiff := max maxDiff (← gemmCase "beta none 5x7x3"
    (mkVec 35 75) (FinHTupleMap.rowMajorMap h(5, 7))
    (mkVec 21 76) (FinHTupleMap.rowMajorMap h(7, 3))
    (mkVec 15 77) (FinHTupleMap.rowMajorMap h(5, 3)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    false false none)
  -- above the floors of the tuning table `c64` (`KernelLang.Host.Choice.ofFloors`): the compiled kernels in a
  -- compiled program
  maxDiff := max maxDiff (← dotCase "large contiguous 600"
    (mkVec 600 80) (FinHTupleMap.rowMajorMap h(600)) (mkVec 600 81) (FinHTupleMap.rowMajorMap h(600)))
  maxDiff := max maxDiff (← dotCase "large strided 600"
    (mkVec 1800 82) (FinHTupleMap.strided1D (len := 600) 0 3 (by omega)) (mkVec 1200 83)
    (FinHTupleMap.strided1D (len := 600) 0 2 (by omega)))
  maxDiff := max maxDiff (← gemvCase "large square 48"
    (mkVec (48 * 48) 84) (FinHTupleMap.rowMajorMap h(48, 48))
    (mkVec 48 85) (FinHTupleMap.rowMajorMap h(48))
    (mkVec 48 86) (FinHTupleMap.rowMajorMap h(48)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  maxDiff := max maxDiff (← gemvCase "large transposed 48, conjA, beta none"
    (mkVec (48 * 48) 87) (FinHTupleMap.colMajorMap h(48, 48))
    (mkVec 48 88) (FinHTupleMap.rowMajorMap h(48))
    (mkVec 48 89) (FinHTupleMap.rowMajorMap h(48)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (conjA := true) (bo := none))
  maxDiff := max maxDiff (← gemmCase "large square 14"
    (mkVec 196 90) (FinHTupleMap.rowMajorMap h(14, 14))
    (mkVec 196 91) (FinHTupleMap.rowMajorMap h(14, 14))
    (mkVec 196 92) (FinHTupleMap.rowMajorMap h(14, 14)) (FinHTupleMap.Lemmas.injective_rowMajorMap _))
  for (ca, cb) in [(true, false), (false, true), (true, true)] do
    maxDiff := max maxDiff (← gemmCase s!"large conj {ca} {cb}, beta none, 12x20x16, transposed B"
      (mkVec 240 93) (FinHTupleMap.rowMajorMap h(12, 20))
      (mkVec 320 94) (FinHTupleMap.colMajorMap h(20, 16))
      (mkVec 192 95) (FinHTupleMap.rowMajorMap h(12, 16)) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
      ca cb none)
  unless sharedOutputUnchanged do
    throw <| IO.userError "Complex64 tensor algebra test failed: shared output buffer was mutated"
  IO.println s!"Complex64 tensor algebra: max relative diff {maxDiff} (bit-exact: {maxDiff == 0}), tolerance 4 * 2^-52"


/-! ### Real scal/axpy/dot kernels

`Complex64.realScal`, `realAxpy` and `realInner` (in compiled code the dispatch `Complex64.realScalCode`,
`realAxpyCode`: NumLean's loops below the floors of the tuning table `c64` (`realScal`, `realAxpy`), the compiled kernels
`scalFlatS`, `axpyFlatS` from there on; `realInner`: NumLean's four-lane loop) are compared with the route through
the complex scalar on the identity layout and with an independent per-element computation through `toVector`.
Scal and axpy must agree exactly (`==` per component, so `±0` agree) on finite data; the dot is summed in a
different order than the complex route and is checked within the tolerance above, and bit for bit against the
four lanes of its definition. The sizes lie on both sides of the thresholds. The checks run when this module is
elaborated, so a failure fails `lake build Tests`, and in the test program (`run`). (Until the C of the real
action was retired this file compared the native kernels; the cases are the same, with sizes added.) -/

def realA : Float := -0.6875

def componentsEq {n : Nat} (got : Tensor Complex64 (Fin n)) (ref : _root_.Vector Complex64 n) :
    Bool :=
  let got := got.toVector
  (List.range n).all fun i => got[i]!.re == ref[i]!.re && got[i]!.im == ref[i]!.im

def realCase (n : Nat) : IO Unit := do
  let xs := mkVec n 51
  let ys := mkVec n 52
  let lay : Layout h(n) h(n) := FinHTupleMap.rowMajorMap h(n)
  let inj := FinHTupleMap.Lemmas.injective_rowMajorMap h(n)
  let fail (what : String) : IO Unit :=
    throw <| IO.userError s!"Complex64 real kernel test failed: {what}, n = {n}"
  -- scal
  let scal := Complex64.realScal realA xs
  unless componentsEq scal (ArrayType.tensorScal ⟨realA, 0⟩ xs lay inj).toVector do
    fail "scal against the complex route"
  unless componentsEq scal
      (_root_.Vector.ofFn fun i => ⟨realA * xs.toVector[i].re, realA * xs.toVector[i].im⟩) do
    fail "scal against the per-element computation"
  -- axpy
  let axpy := Complex64.realAxpy realA xs ys
  unless componentsEq axpy (ArrayType.tensorAxpy ⟨realA, 0⟩ xs lay ys lay inj).toVector do
    fail "axpy against the complex route"
  unless componentsEq axpy
      (_root_.Vector.ofFn fun i => ⟨ys.toVector[i].re + realA * xs.toVector[i].re,
        ys.toVector[i].im + realA * xs.toVector[i].im⟩) do
    fail "axpy against the per-element computation"
  -- shared inputs are not mutated
  unless componentsEq xs (mkVec n 51).toVector && componentsEq ys (mkVec n 52).toVector do
    fail "a shared input was mutated"
  -- dot
  let dot := Complex64.realInner xs ys
  let viaComplex := (TensorRingOps.tensorDot xs lay ys lay).re
  unless componentDiff dot viaComplex ≤ 4.0 * eps * (n.toFloat + 1.0) do
    fail s!"dot against the complex route ({dot} vs {viaComplex})"
  let comp (v : Tensor Complex64 (Fin n)) (k : Nat) : Float :=
    if k % 2 == 0 then v.toVector[k / 2]!.re else v.toVector[k / 2]!.im
  let lane (j : Nat) : Float :=
    (List.range (2 * n)).foldl (fun acc k => if k % 4 == j then acc + comp xs k * comp ys k else acc) 0.0
  let manual := (lane 0 + lane 1) + (lane 2 + lane 3)
  unless dot == manual do
    fail s!"dot against the per-element computation ({dot} vs {manual})"

def runReal : IO Unit := do
  for n in [0, 1, 7, 15, 16, 19, 20, 37, 100, 1031] do
    realCase n

@[implemented_by runReal]
opaque realChecks : IO Unit

#eval realChecks

def run : IO Unit := do
  runKernels
  runReal

end NumLean.Tests.Complex64Kernels
