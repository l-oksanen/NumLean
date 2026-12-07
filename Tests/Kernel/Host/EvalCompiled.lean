/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

/-!
# `#eval` runs the compiled kernels

The library `NumLean` is compiled into a shared library that Lake loads for every module that imports it from
outside of it (`precompileLibrary` in `lakefile.lean`), and the interpreter of Lean calls the compiled code of a
declaration where it has it. So in this module, which is itself interpreted (the library `Tests` is not
compiled for the interpreter: a user's situation), the dispatches of the tensor algebra are the same functions as
in a compiled program, and a call above the thresholds runs a compiled kernel:

* a dot product of 1000 entries and a matrix product `24 x 24 x 24` (into a fresh output) at `Float64`, through
  the instance `TensorRingOps (Buffer Float64) Float64`: their bits are pinned (`dotBits`, `gemmBits`), equal to
  those of the compiled kernels alone (`Host.tensorRingOps64`) and different from those of NumLean's generic loops
  (`instTensorRingOpsOfArrayType`), here under `#guard` and in the compiled program (`runEvalCompiled`, called from
  the `main` of `Tests.lean`);
* the same calls at `Float32`, `Complex64` and `Complex32`, against the compiled kernels alone (`Float32`) and
  the generic loops (the complex scalars, where the kernels are lawful and so equal to them bit for bit);
* `gemmTileC8x48.cpu ()`, the question to the CPU that `@[kernel_extern (wide := …)]` declares, is C: it is
  called here too.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.EvalCompiled

open NumLean NumLean.Tensor NumLean.KernelLang

/-- A number that is not exactly representable, of both signs. -/
def num (i : Nat) : Float := (Float.ofNat ((i * 7919) % 1013) - 506.3) / 7.3

/-- The layout of a `24 x 24` matrix in rows. -/
def mm : Layout (h(24).prod h(24)) h(576) := (Layout.rowMajor (h(24).prod h(24))).cast _ _

section

variable {K Ks : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- A vector of `n` entries. -/
def vec (f : Nat → K) (n : Nat) : K^[n] := Tensor.ofFn fun i => f i.val

/-- The dot product of two vectors of 1000 entries. -/
def dotWith (A : TensorRingOps Ks K) (f : Nat → K) : K :=
  let row : Layout h(1000) h(1000) := Layout.rowMajor h(1000)
  A.tensorDot (vec f 1000) row (vec (fun i => f (i + 7)) 1000) row

/-- The product of two `24 x 24` matrices into a fresh output, its entries read with `bits` and hashed. -/
def gemmWith (A : TensorRingOps Ks K) (f : Nat → K) (bits : K → UInt64) : UInt64 :=
  let C := A.tensorGemmNew false false 1 (vec f 576) mm.unitBatch (vec (fun i => f (3 * i + 1)) 576) mm.unitBatch
  (List.finRange 576).foldl (fun h i => mixHash h (bits C[i])) 0

end

/-- The bits of the dot product at `Float64` by the compiled kernel. -/
def dotBits : UInt64 := 13912770596789411350

/-- A hash of the bits of the matrix product at `Float64` by the compiled kernels. -/
def gemmBits : UInt64 := 17754036667301981498

/-- The instance of `Float64`. -/
abbrev inst64 : TensorRingOps (Buffer Float64) Float64 := inferInstance

/-- The instance of `Float32`. -/
abbrev inst32 : TensorRingOps (Buffer Float32) Float32 := inferInstance

/-- The bits of a complex scalar of `Complex64`. -/
def bits64 (z : Complex64) : UInt64 := mixHash z.re.toBits z.im.toBits

/-- The bits of a complex scalar of `Complex32`. -/
def bits32 (z : Complex32) : UInt64 := mixHash z.re.toBits.toUInt64 z.im.toBits.toUInt64

/-- The entries of the operands at `Float32`. -/
def num32 (i : Nat) : Float32 := (num i).toFloat32

/-- The entries of the operands at `Complex64`. -/
def cnum64 (i : Nat) : Complex64 := ⟨num i, num (i + 5)⟩

/-- The entries of the operands at `Complex32`. -/
def cnum32 (i : Nat) : Complex32 := ⟨(num i).toFloat32, (num (i + 5)).toFloat32⟩

/-- The checks of this module: names and results. -/
def checks : List (String × Bool) :=
  [("Float64 dot: the pinned bits", (dotWith inst64 num).toBits == dotBits),
   ("Float64 dot: the compiled kernel", (dotWith Host.tensorRingOps64 num).toBits == dotBits),
   ("Float64 dot: not the generic loop", (dotWith instTensorRingOpsOfArrayType num).toBits != dotBits),
   ("Float64 gemm: the pinned bits", gemmWith inst64 num Float.toBits == gemmBits),
   ("Float64 gemm: the compiled kernel", gemmWith Host.tensorRingOps64 num Float.toBits == gemmBits),
   ("Float64 gemm: not the generic loop", gemmWith instTensorRingOpsOfArrayType num Float.toBits != gemmBits),
   ("Float32 dot: the compiled kernel",
     (dotWith inst32 num32).toBits == (dotWith Host.tensorRingOps32 num32).toBits),
   ("Float32 gemm: the compiled kernel",
     gemmWith inst32 num32 (·.toBits.toUInt64) == gemmWith Host.tensorRingOps32 num32 (·.toBits.toUInt64)),
   ("Complex64 dot: the generic loop",
     bits64 (dotWith (inferInstance : TensorRingOps (Buffer Complex64) Complex64) cnum64) ==
     bits64 (dotWith instTensorRingOpsOfArrayType cnum64)),
   ("Complex64 gemm: the generic loop",
     gemmWith (inferInstance : TensorRingOps (Buffer Complex64) Complex64) cnum64 bits64 ==
     gemmWith instTensorRingOpsOfArrayType cnum64 bits64),
   ("Complex32 dot: the generic loop",
     bits32 (dotWith (inferInstance : TensorRingOps (Buffer Complex32) Complex32) cnum32) ==
     bits32 (dotWith instTensorRingOpsOfArrayType cnum32)),
   ("Complex32 gemm: the generic loop",
     gemmWith (inferInstance : TensorRingOps (Buffer Complex32) Complex32) cnum32 bits32 ==
     gemmWith instTensorRingOpsOfArrayType cnum32 bits32)]

/-- The names of the checks that fail. -/
def failures : List String := (checks.filter (! ·.2)).map (·.1)

#guard failures == []

-- The question to the CPU of a kernel with a second build is C, called under the interpreter.
#guard gemmTileC8x48.cpu () || !gemmTileC8x48.cpu ()

/-- The same checks in the compiled program: the bits under `#guard` above are those of the compiled program. -/
def runEvalCompiled : IO Unit := do
  unless failures.isEmpty do
    throw <| IO.userError s!"#eval and the compiled program differ: {failures}"
  IO.println "host backend: the bits pinned under #guard are those of the compiled program"

end NumLean.Tests.KernelLang.Host.EvalCompiled
