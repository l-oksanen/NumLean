/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Util

@[expose] public section

namespace NumLean.Tests.Complex64TensorAlgebraEval

open NumLean

def c (re im : Float) : Complex64 := ⟨re, im⟩

def vector2 (x0 x1 : Complex64) : Complex64^[2] :=
  Tensor.ofVector (I := Fin 2) #v[x0, x1]

def matrix22 (a00 a01 a10 a11 : Complex64) : Complex64^[2, 2] :=
  Tensor.ofVector (I := Fin 2 × Fin 2) #v[a00, a01, a10, a11]

def matrix23 (a00 a01 a02 a10 a11 a12 : Complex64) : Complex64^[2, 3] :=
  Tensor.ofVector (I := Fin 2 × Fin 3) #v[a00, a01, a02, a10, a11, a12]

open NumLean.Tests.Util

def x : Complex64^[2] := vector2 (c 1 2) (c 3 4)
def y : Complex64^[2] := vector2 (c 5 6) (c 7 8)

def axpy : Complex64^[2] := c 2 (-1) • x + y

def matrixA : Complex64^[2, 2] :=
  matrix22 (c 1 1) (c 2 0) (c 3 0) (c 4 (-1))

def matrixB : Complex64^[2, 2] :=
  matrix22 (c 1 0) (c 0 2) (c 3 (-1)) (c 4 0)

def vectorForGemv : Complex64^[2] := vector2 (c 1 (-1)) (c 2 1)

def gemv : Complex64^[2] := matrixA *ᵥ vectorForGemv
def gemm : Complex64^[2, 2] := matrixA *ᵥ matrixB

def stridedSource : Complex64^[2, 3] :=
  ⊞ (i : Fin 2) (j : Fin 3) =>
    let k := i.val * 3 + j.val + 1
    c k.toFloat (k + 10).toFloat

def stridedAxpy : Complex64^[6, 10] :=
  let zeros : Complex64^[6, 10] := 0
  let rowMap : FinHTupleMap h(2) h(6) :=
    FinHTupleMap.strided1D 1 2 (by omega)
  let colMap : FinHTupleMap h(3) h(10) :=
    FinHTupleMap.strided1D 2 2 (by omega)
  let layout : Tensor.Layout h(2, 3) h(6, 10) := rowMap.pair colMap
  have hLayout : layout.Injective :=
    FinHTupleMap.Lemmas.injective_of_pair
      (FinHTupleMap.Lemmas.injective_strided1D 1 2 (by omega))
      (FinHTupleMap.Lemmas.injective_strided1D 2 2 (by omega))
  let destination := (zeros.mkView layout).toInjective hLayout
  (destination + stridedSource).data

def transposeView : Tensor.View Complex64 (Fin 3 × Fin 2) (Fin 2 × Fin 3) :=
  let base : Complex64^[2, 3] :=
    matrix23 (c 1 0) (c 2 0) (c 3 0) (c 4 0) (c 5 0) (c 6 0)
  let transpose : Tensor.Layout h(3, 2) h(2, 3) :=
    Tensor.Layout.swap h(3) h(2)
  base.mkView transpose

def transposeGemm : Complex64^[3, 2] :=
  transposeView *ᵥ matrix22 (c 7 0) (c 8 0) (c 9 0) (c 10 0)

example : LawfulTensorRingOps (Array ℂ) ℂ := inferInstance

/-- Pseudo-random test vectors (deterministic, entries in `[-1, 1)` with varied magnitudes). -/
def randVec (n seed : Nat) : Complex64^[n] :=
  ⊞ (i : Fin n) =>
    let f (k : Nat) : Float :=
      let h := (seed * 2654435761 + k * 40503 + 12345) * 2246822519 % 1000003
      h.toFloat / 500001.5 - 1.0
    c (f (2 * i.val)) (f (2 * i.val + 1) * (10.0 : Float) ^ (seed % 3).toFloat)

/-- Sesquilinearity at run time (native kernel): `⟪x, x⟫` is real (imaginary part exactly `0`:
each term `a·b + (-b)·a` cancels exactly) and nonnegative, and `⟪x, y⟫ = conj ⟪y, x⟫` bitwise
(the reference order makes every term of `⟪y, x⟫` the exact negated-imaginary twin). -/
def checkSesquilinear (name : String) {n : Nat} (x y : Complex64^[n]) : IO Unit := do
  let xx := x.dot x
  check s!"dot self imaginary {name}" (xx.im == 0)
  check s!"dot self nonnegative {name}" (xx.re ≥ 0)
  let xy := x.dot y
  let yx := y.dot x
  check s!"dot conjugate symmetry {name}" (xy == star yx)

def run : IO Unit := do
  checkSesquilinear "x y" x y
  checkSesquilinear "rand 1" (randVec 1 1) (randVec 1 2)
  checkSesquilinear "rand 7" (randVec 7 3) (randVec 7 4)
  checkSesquilinear "rand 64" (randVec 64 5) (randVec 64 6)
  checkSesquilinear "rand 257" (randVec 257 7) (randVec 257 8)
  check "dot self nonzero" (((randVec 7 3).dot (randVec 7 3)).re > 0)
  -- sesquilinear: conj(1+2i)(5+6i) + conj(3+4i)(7+8i) = (17-4i) + (53-4i)
  check "dot" <| x.dot y == c 70 (-8)
  check "AXPY first" <| axpy[0] == c 9 9
  check "AXPY second" <| axpy[1] == c 17 13
  check "GEMV first" <| gemv[0] == c 6 2
  check "GEMV second" <| gemv[1] == c 12 (-1)
  check "GEMM 00" <| gemm[0, 0] == c 7 (-1)
  check "GEMM 01" <| gemm[0, 1] == c 6 2
  check "GEMM 10" <| gemm[1, 0] == c 14 (-7)
  check "GEMM 11" <| gemm[1, 1] == c 16 2
  check "strided AXPY first" <| stridedAxpy[1, 2] == c 1 11
  check "strided AXPY last" <| stridedAxpy[3, 6] == c 6 16
  check "strided AXPY row stride" <| stridedAxpy[2, 2] == c 0 0
  check "strided AXPY column stride" <| stridedAxpy[1, 3] == c 0 0
  check "strided AXPY untouched" <| stridedAxpy[0, 0] == c 0 0
  check "transposed GEMM 00" <| transposeGemm[0, 0] == c 43 0
  check "transposed GEMM 01" <| transposeGemm[0, 1] == c 48 0
  check "transposed GEMM 20" <| transposeGemm[2, 0] == c 75 0
  check "transposed GEMM 21" <| transposeGemm[2, 1] == c 84 0

/- The instance found at `Buffer Complex64` is the named one, which is the generic instance (its `tensorDot`,
`tensorGemvNew`, `tensorGemmNew` are the generic loops for the logic), and the code that runs for it is the
dispatch over the compiled kernels (`@[csimp]`, `Kernel/Host/Model.lean`). Until the native C kernels were
retired, these examples pinned the native wrappers `Complex64.tensorDot`, `tensorGemvNew`, `tensorGemmNew`. -/
example : (inferInstance : TensorRingOps (Buffer Complex64) Complex64) =
    instTensorRingOpsBufferComplex64 := by
  with_reducible rfl

example : instTensorRingOpsBufferComplex64 = instTensorRingOpsOfArrayType := by
  with_reducible_and_instances rfl

example : @instTensorRingOpsBufferComplex64 = @KernelLang.Host.Cx.tensorRingOpsAuto64 :=
  NumLean.Lemmas.instTensorRingOpsBufferComplex64_eq_code

open Tensor in
example {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor Complex64 (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor Complex64 (Fin m)) (ymap : Layout shape h(m)) :
    @TensorRingOps.tensorDot (Buffer Complex64) Complex64 _ _ _ _ inferInstance r m n shape
      xs xmap ys ymap = ArrayType.tensorDot xs xmap ys ymap := by
  with_reducible_and_instances rfl

open Tensor in
example {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor Complex64 (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    @TensorRingOps.tensorGemmNew (Buffer Complex64) Complex64 _ _ _ _ inferInstance an bn
      rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap =
    ArrayType.tensorGemmNew conjA conjB alpha A amap B bmap := by
  with_reducible_and_instances rfl

open Tensor in
example {an xn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : Complex64)
    (A : Tensor Complex64 (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor Complex64 (Fin xn)) (xmap : Layout cols h(xn)) :
    @TensorRingOps.tensorGemvNew (Buffer Complex64) Complex64 _ _ _ _ inferInstance an xn
      ra rc rows cols conjA alpha A amap x xmap =
    ArrayType.tensorGemvNew conjA alpha A amap x xmap := by
  with_reducible_and_instances rfl

end NumLean.Tests.Complex64TensorAlgebraEval
