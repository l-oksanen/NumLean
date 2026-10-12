module

public import NumLean

/-! Rank-0 index groups in the `@[implemented_by]` kernels of `Float64Vector` and
`Complex64Vector`, and in the kept `Complex64Vector.tensor*Impl` baselines.

A rank-0 shape `h()` has exactly one index: a rank-0 dot is one product, a GEMV with rank-0 rows
updates one entry, a GEMV with rank-0 columns sums one term, and so on.  Results are compared with
the `Vector` reference model.  `copySliceSelf`/`swapSliceSelf` (whose reference needs a
disjointness proof) are compared with the same operation over the one-element rank-1 shape
`h(1)` at the same offsets. -/

@[expose] public section

namespace NumLean.Tests.RankZeroKernels

set_option backward.do.legacy false

open NumLean Tensor VectorType

theorem injective_rank0 {n : Nat} (f : Layout h() h(n)) : f.Injective := by
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

theorem injective_rank00 {n : Nat} (f : Layout (h().prod h()) h(n)) : f.Injective := by
  intro ⟨.prod .unit .unit, _⟩ ⟨.prod .unit .unit, _⟩ _
  rfl

/-- `() ↦ off` on the rank-0 shape. -/
def at0 (n off : Nat) (h : off < n := by omega) : Layout h() h(n) :=
  FinHTupleMap.const h() h(n) h(off) (by simpa using h)

/-- `i ↦ off + i` on the one-element rank-1 shape. -/
def at1 (n off : Nat) (h : off < n := by omega) : Layout h(1) h(n) :=
  FinHTupleMap.strided1D off 1 (by omega)

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"rank-0 kernel test failed: {name}"

def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

section Generic

variable {V : Nat → Type} {K : Type} [RingOps K] [Star K] [VectorType V K] [TensorRingOps V K]
  [BEq K]

def vecEq {n : Nat} (x : V n) (y : _root_.Vector K n) : Bool :=
  (toVector x).toArray == y.toArray

/-- Rank-0 checks of every `TensorRingOps` operation against the `Vector` reference. -/
def runRing (label : String) (mk : (n seed : Nat) → V n) : IO Unit := do
  let x := mk 3 1
  let y := mk 4 2
  let a : K := (toVector (mk 1 4))[0]
  let b : K := (toVector (mk 1 5))[0]
  check s!"{label} sum" <|
    TensorRingOps.tensorSum (Ks := V) x (at0 3 2) == Vector.tensorSum (toVector x) (at0 3 2)
  check s!"{label} dot" <|
    TensorRingOps.tensorDot (Ks := V) x (at0 3 2) y (at0 4 1)
      == Vector.tensorDot (toVector x) (at0 3 2) (toVector y) (at0 4 1)
  check s!"{label} axpy" <| vecEq
    (TensorRingOps.tensorAxpy a x (at0 3 2) y (at0 4 1) (injective_rank0 _))
    (Vector.tensorAxpy a (toVector x) (at0 3 2) (toVector y) (at0 4 1) (injective_rank0 _))
  check s!"{label} scal" <| vecEq
    (TensorRingOps.tensorScal a y (at0 4 3) (injective_rank0 _))
    (Vector.tensorScal a (toVector y) (at0 4 3) (injective_rank0 _))
  check s!"{label} mul" <| vecEq
    (TensorRingOps.tensorMul (Ks := V) (K := K) x (at0 3 0) y (at0 4 2) (injective_rank0 _))
    (Vector.tensorMul (toVector x) (at0 3 0) (toVector y) (at0 4 2) (injective_rank0 _))
  -- GEMV with rank-0 rows: one output entry
  let A := mk 3 6
  let amap := FinHTupleMap.rowMajorMap (h().prod h(3))
  check s!"{label} GEMV rank-0 rows" <| vecEq
    (TensorRingOps.tensorGemv a b A amap x (FinHTupleMap.rowMajorMap h(3)) y (at0 4 1)
      (injective_rank0 _))
    (Vector.tensorGemv a b (toVector A) amap (toVector x) (FinHTupleMap.rowMajorMap h(3))
      (toVector y) (at0 4 1) (injective_rank0 _))
  -- GEMV with rank-0 columns: one term per row
  let amap := FinHTupleMap.rowMajorMap (h(3).prod h())
  let ymap := FinHTupleMap.rowMajorMap h(3)
  check s!"{label} GEMV rank-0 columns" <| vecEq
    (TensorRingOps.tensorGemv a b A amap y (at0 4 2) x ymap
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemv a b (toVector A) amap (toVector y) (at0 4 2) (toVector x) ymap
      (FinHTupleMap.injective_rowMajorMap _))
  -- GER with rank-0 rows / rank-0 columns
  let amap := FinHTupleMap.rowMajorMap (h().prod h(3))
  check s!"{label} GER rank-0 rows" <| vecEq
    (TensorRingOps.tensorGer a y (at0 4 3) x (FinHTupleMap.rowMajorMap h(3)) A amap
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGer a (toVector y) (at0 4 3) (toVector x) (FinHTupleMap.rowMajorMap h(3))
      (toVector A) amap (FinHTupleMap.injective_rowMajorMap _))
  let amap := FinHTupleMap.rowMajorMap (h(3).prod h())
  check s!"{label} GER rank-0 columns" <| vecEq
    (TensorRingOps.tensorGer a x (FinHTupleMap.rowMajorMap h(3)) y (at0 4 3) A amap
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGer a (toVector x) (FinHTupleMap.rowMajorMap h(3)) (toVector y) (at0 4 3)
      (toVector A) amap (FinHTupleMap.injective_rowMajorMap _))
  -- GEMM with a rank-0 group in each position
  let A := mk 2 7
  let B := mk 3 8
  let C := mk 6 9
  let am := FinHTupleMap.rowMajorMap (h(2).prod h())
  let bm := FinHTupleMap.rowMajorMap (h().prod h(3))
  let cm := FinHTupleMap.rowMajorMap h(2, 3)
  check s!"{label} GEMM rank-0 k" <| vecEq
    (TensorRingOps.tensorGemm a b A am B bm C cm (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemm a b (toVector A) am (toVector B) bm (toVector C) cm
      (FinHTupleMap.injective_rowMajorMap _))
  let am := FinHTupleMap.rowMajorMap (h().prod h(2))
  let bm := FinHTupleMap.rowMajorMap h(2, 3)
  let cm := FinHTupleMap.rowMajorMap (h().prod h(3))
  let B := mk 6 10
  let C := mk 3 11
  check s!"{label} GEMM rank-0 i" <| vecEq
    (TensorRingOps.tensorGemm a b A am B bm C cm (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemm a b (toVector A) am (toVector B) bm (toVector C) cm
      (FinHTupleMap.injective_rowMajorMap _))
  let A := mk 6 12
  let am := FinHTupleMap.rowMajorMap h(3, 2)
  let bm := FinHTupleMap.rowMajorMap (h(2).prod h())
  let cm := FinHTupleMap.rowMajorMap (h(3).prod h())
  let B := mk 2 13
  check s!"{label} GEMM rank-0 j" <| vecEq
    (TensorRingOps.tensorGemm a b A am B bm C cm (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemm a b (toVector A) am (toVector B) bm (toVector C) cm
      (FinHTupleMap.injective_rowMajorMap _))
  let am := FinHTupleMap.rowMajorMap (h().prod h())
  let cm : Layout (h().prod h()) h(3) := FinHTupleMap.const _ h(3) h(1)
  let A := mk 1 14
  let B := mk 1 15
  check s!"{label} GEMM all rank 0" <| vecEq
    (TensorRingOps.tensorGemm a b A am B am C cm (injective_rank00 _))
    (Vector.tensorGemm a b (toVector A) am (toVector B) am (toVector C) cm (injective_rank00 _))

end Generic

def mkFloat (n seed : Nat) : Float64Vector n :=
  fromVector (_root_.Vector.ofFn fun i => rand seed i.val)

def mkComplex (n seed : Nat) : Complex64Vector n :=
  fromVector (_root_.Vector.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩)

def floatArr {n : Nat} (x : Float64Vector n) : Array Float := (toVector x).toArray

/-- `Float64Vector` slice copies (`TensorType` kernels). -/
def runSlices : IO Unit := do
  let src := mkFloat 3 20
  let dst := mkFloat 4 21
  check "Float64 copySlice" <|
    floatArr (Float64Vector.copySlice src (at0 3 2) dst (at0 4 1))
      == (Vector.copySlice (toVector src) (at0 3 2) (toVector dst) (at0 4 1) (injective_rank0 _)).toArray
  check "Float64 copySliceSelf" <|
    floatArr (Float64Vector.copySliceSelf dst (at0 4 0) (at0 4 3))
      == floatArr (Float64Vector.copySliceSelf dst (at1 4 0) (at1 4 3))
  check "Float64 swapSliceSelf" <|
    floatArr (Float64Vector.swapSliceSelf dst (at0 4 0) (at0 4 3))
      == floatArr (Float64Vector.swapSliceSelf dst (at1 4 0) (at1 4 3))
  check "Float64 scatterAdd" <|
    floatArr (Float64Vector.tensorScatterAdd src (at0 3 2) dst (at0 4 1))
      == floatArr (Float64Vector.tensorScatterAdd src (at1 3 2) dst (at1 4 1))

/-- The kept `Complex64Vector.tensor*Impl` baselines (no longer dispatched for dot/GEMV/GEMM). -/
unsafe def runComplexImplUnsafe : IO Unit := do
  let x := mkComplex 3 30
  let y := mkComplex 4 31
  let A := mkComplex 3 32
  let a : Complex64 := ⟨0.5, -1.25⟩
  let b : Complex64 := ⟨-0.75, 0.3⟩
  check "Complex64 dot impl" <|
    Complex64Vector.tensorDotImpl x (at0 3 2) y (at0 4 1)
      == Vector.tensorDot (toVector x) (at0 3 2) (toVector y) (at0 4 1)
  let amap := FinHTupleMap.rowMajorMap (h().prod h(3))
  check "Complex64 GEMV impl rank-0 rows" <|
    (toVector (Complex64Vector.tensorGemvImpl a b A amap x (FinHTupleMap.rowMajorMap h(3))
      y (at0 4 1) (injective_rank0 _))).toArray
    == (Vector.tensorGemv a b (toVector A) amap (toVector x) (FinHTupleMap.rowMajorMap h(3))
      (toVector y) (at0 4 1) (injective_rank0 _)).toArray
  let amap := FinHTupleMap.rowMajorMap (h(3).prod h())
  check "Complex64 GEMV impl rank-0 columns" <|
    (toVector (Complex64Vector.tensorGemvImpl a b A amap y (at0 4 2) x
      (FinHTupleMap.rowMajorMap h(3)) (FinHTupleMap.injective_rowMajorMap _))).toArray
    == (Vector.tensorGemv a b (toVector A) amap (toVector y) (at0 4 2) (toVector x)
      (FinHTupleMap.rowMajorMap h(3)) (FinHTupleMap.injective_rowMajorMap _)).toArray
  let B := mkComplex 3 33
  let C := mkComplex 9 34
  let am := FinHTupleMap.rowMajorMap (h(3).prod h())
  let bm := FinHTupleMap.rowMajorMap (h().prod h(3))
  let cm := FinHTupleMap.rowMajorMap h(3, 3)
  check "Complex64 GEMM impl rank-0 k" <|
    (toVector (Complex64Vector.tensorGemmImpl a b A am B bm C cm
      (FinHTupleMap.injective_rowMajorMap _))).toArray
    == (Vector.tensorGemm a b (toVector A) am (toVector B) bm (toVector C) cm
      (FinHTupleMap.injective_rowMajorMap _)).toArray

@[implemented_by runComplexImplUnsafe]
opaque runComplexImpl : IO Unit

def run : IO Unit := do
  runRing "Float64" mkFloat
  runRing "Complex64" mkComplex
  runSlices
  runComplexImpl

end NumLean.Tests.RankZeroKernels
