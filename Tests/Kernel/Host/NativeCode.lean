module

public import NumLean
public meta import NumLean

/-!
# `Host.nativeCode`: `false` under the interpreter, `true` in a compiled program

* Under the interpreter (this file, when it is elaborated) `Host.nativeCode` is `false`, and the tensor algebra of
  the float and complex scalars runs NumLean's generic loops at sizes above the thresholds of the dispatch, where
  a compiled program launches a kernel: a dot product of 1000 entries, a matrix product `24 x 24 x 24` and a
  matrix-vector product at `Float64` and `Float32`, a dot product of 1000 entries and a matrix product at
  `Complex64` and `Complex32`, each equal bit for bit to the generic loops named
  (`instTensorRingOpsOfArrayType`). Before `Host.nativeCode` these calls failed under `#eval` with "could not
  find native implementation of external declaration".
* In a compiled program `Host.nativeCode` is `true`: `runNativeCode`, called from the `main` of `Tests.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.NativeCode

open NumLean NumLean.Tensor

/-- `Host.nativeCode` is `true` in a compiled program. -/
def runNativeCode : IO Unit := do
  unless NumLean.KernelLang.Host.nativeCode do
    throw <| IO.userError "Host.nativeCode is false in a compiled program: the dispatch would never run a compiled kernel"
  IO.println "host backend: Host.nativeCode is true in the compiled program"

/-- info: false -/
#guard_msgs in
#eval NumLean.KernelLang.Host.nativeCode

section

variable {K Ks : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- A vector of `n` entries. -/
def vec (f : Nat → K) (n : Nat) : K^[n] := Tensor.ofFn fun i => f i.val

/-- The methods of `A` and of `B` give the same tensors and scalars on operands above the thresholds, compared
by `eq`. -/
def agree (A B : TensorRingOps Ks K) (f : Nat → K) (eq : K → K → Bool) : Bool :=
  let n := 1000
  let x := vec f n
  let y := vec (fun i => f (i + 7)) n
  let row : Layout h(n) h(n) := Layout.rowMajor h(n)
  let m := 24
  let M := vec f (m * m)
  let N := vec (fun i => f (3 * i + 1)) (m * m)
  let mm : Layout (h(m).prod h(m)) h(m * m) := (Layout.rowMajor (h(m).prod h(m))).cast _ _
  let v := vec f m
  let vrow : Layout h(m) h(m) := Layout.rowMajor h(m)
  let all {k : Nat} (s t : K^[k]) : Bool := (List.finRange k).all fun i => eq s[i] t[i]
  eq (A.tensorDot x row y row) (B.tensorDot x row y row) &&
  eq (A.tensorSum x row) (B.tensorSum x row) &&
  all (A.tensorAxpy (f 3) x row y row (FinHTupleMap.Lemmas.injective_rowMajorMap _))
    (B.tensorAxpy (f 3) x row y row (FinHTupleMap.Lemmas.injective_rowMajorMap _)) &&
  all (A.tensorGemvNew false (f 2) M mm v vrow) (B.tensorGemvNew false (f 2) M mm v vrow) &&
  all (A.tensorGemmNew false false (f 2) M mm.unitBatch N mm.unitBatch)
    (B.tensorGemmNew false false (f 2) M mm.unitBatch N mm.unitBatch)

end

/-- A number that is not exactly representable. -/
def num (i : Nat) : Float := (Float.ofNat (i % 97) + 0.1) / 7.3

#guard agree (inferInstance : TensorRingOps (Buffer Float64) Float64) instTensorRingOpsOfArrayType num
  (fun a b => a.toBits == b.toBits)
#guard agree (inferInstance : TensorRingOps (Buffer Float32) Float32) instTensorRingOpsOfArrayType
  (fun i => (num i).toFloat32) (fun a b => a.toBits == b.toBits)
#guard agree (inferInstance : TensorRingOps (Buffer Complex64) Complex64) instTensorRingOpsOfArrayType
  (fun i => ⟨num i, num (i + 5)⟩) (fun a b => a.re.toBits == b.re.toBits && a.im.toBits == b.im.toBits)
#guard agree (inferInstance : TensorRingOps (Buffer Complex32) Complex32) instTensorRingOpsOfArrayType
  (fun i => ⟨(num i).toFloat32, (num (i + 5)).toFloat32⟩)
  (fun a b => a.re.toBits == b.re.toBits && a.im.toBits == b.im.toBits)

end NumLean.Tests.KernelLang.Host.NativeCode
