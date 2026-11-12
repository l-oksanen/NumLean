module

public import NumLean
public meta import NumLean

/-! Rank-0 index groups in the `@[implemented_by]` kernels of the generic `ArrayType` instances
(at `Buffer Float`) and of the native-backed `Complex64` instance, and in the generic
`ArrayType.tensor*` loops at `Buffer Complex64`.

A rank-0 shape `h()` has exactly one index: a rank-0 dot is one product, a GEMV with rank-0 rows
updates one entry, a GEMV with rank-0 columns sums one term, and so on.  Results are compared with
the `Vector` reference model.  `copySliceSelf`/`swapSliceSelf` (whose reference needs a
disjointness proof) are compared with the same operation over the one-element rank-1 shape
`h(1)` at the same offsets. -/

@[expose] public section

namespace NumLean.Tests.RankZeroKernels

set_option backward.do.legacy false

open NumLean Tensor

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

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K] [BEq K]

def vecEq {n : Nat} (x : Tensor K (Fin n)) (y : _root_.Vector K n) : Bool :=
  x.toVector.toArray == y.toArray

/-- Rank-0 checks of every `TensorRingOps` operation against the `Vector` reference. -/
def runRing (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  let x := mk 3 1
  let y := mk 4 2
  let a : K := (mk 1 4).toVector[0]
  let b : K := (mk 1 5).toVector[0]
  check s!"{label} sum" <|
    TensorRingOps.tensorSum (Ks := Ks) x (at0 3 2) == Vector.tensorSum x.toVector (at0 3 2)
  check s!"{label} dot" <|
    TensorRingOps.tensorDot (Ks := Ks) x (at0 3 2) y (at0 4 1)
      == Vector.tensorDot x.toVector (at0 3 2) y.toVector (at0 4 1)
  check s!"{label} axpy" <| vecEq
    (TensorRingOps.tensorAxpy a x (at0 3 2) y (at0 4 1) (injective_rank0 _))
    (Vector.tensorAxpy a x.toVector (at0 3 2) y.toVector (at0 4 1) (injective_rank0 _))
  check s!"{label} scal" <| vecEq
    (TensorRingOps.tensorScal a y (at0 4 3) (injective_rank0 _))
    (Vector.tensorScal a y.toVector (at0 4 3) (injective_rank0 _))
  check s!"{label} mul" <| vecEq
    (TensorRingOps.tensorMul (Ks := Ks) (K := K) x (at0 3 0) y (at0 4 2) (injective_rank0 _))
    (Vector.tensorMul x.toVector (at0 3 0) y.toVector (at0 4 2) (injective_rank0 _))
  -- GEMV with rank-0 rows: one output entry
  let A := mk 3 6
  let amap := FinHTupleMap.rowMajorMap (h().prod h(3))
  check s!"{label} GEMV rank-0 rows" <| vecEq
    (TensorRingOps.tensorGemv false a (some b) A amap x (FinHTupleMap.rowMajorMap h(3)) y (at0 4 1)
      (injective_rank0 _))
    (Vector.tensorGemv false a (some b) A.toVector amap x.toVector (FinHTupleMap.rowMajorMap h(3))
      y.toVector (at0 4 1) (injective_rank0 _))
  -- GEMV with rank-0 columns: one term per row
  let amap := FinHTupleMap.rowMajorMap (h(3).prod h())
  let ymap := FinHTupleMap.rowMajorMap h(3)
  check s!"{label} GEMV rank-0 columns" <| vecEq
    (TensorRingOps.tensorGemv false a (some b) A amap y (at0 4 2) x ymap
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemv false a (some b) A.toVector amap y.toVector (at0 4 2) x.toVector ymap
      (FinHTupleMap.injective_rowMajorMap _))
  -- GER with rank-0 rows / rank-0 columns
  let amap := FinHTupleMap.rowMajorMap (h().prod h(3))
  check s!"{label} GER rank-0 rows" <| vecEq
    (TensorRingOps.tensorGer a y (at0 4 3) x (FinHTupleMap.rowMajorMap h(3)) A amap
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGer a y.toVector (at0 4 3) x.toVector (FinHTupleMap.rowMajorMap h(3))
      A.toVector amap (FinHTupleMap.injective_rowMajorMap _))
  let amap := FinHTupleMap.rowMajorMap (h(3).prod h())
  check s!"{label} GER rank-0 columns" <| vecEq
    (TensorRingOps.tensorGer a x (FinHTupleMap.rowMajorMap h(3)) y (at0 4 3) A amap
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGer a x.toVector (FinHTupleMap.rowMajorMap h(3)) y.toVector (at0 4 3)
      A.toVector amap (FinHTupleMap.injective_rowMajorMap _))
  -- GEMM with a rank-0 group in each position
  let A := mk 2 7
  let B := mk 3 8
  let C := mk 6 9
  let am := FinHTupleMap.rowMajorMap (h(2).prod h())
  let bm := FinHTupleMap.rowMajorMap (h().prod h(3))
  let cm := FinHTupleMap.rowMajorMap h(2, 3)
  check s!"{label} GEMM rank-0 k" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am.unitBatch B bm.unitBatch C cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _)))
    (Vector.tensorGemm false false a (some b) A.toVector am.unitBatch B.toVector bm.unitBatch
      C.toVector cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _)))
  let am := FinHTupleMap.rowMajorMap (h().prod h(2))
  let bm := FinHTupleMap.rowMajorMap h(2, 3)
  let cm := FinHTupleMap.rowMajorMap (h().prod h(3))
  let B := mk 6 10
  let C := mk 3 11
  check s!"{label} GEMM rank-0 i" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am.unitBatch B bm.unitBatch C cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _)))
    (Vector.tensorGemm false false a (some b) A.toVector am.unitBatch B.toVector bm.unitBatch
      C.toVector cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _)))
  let A := mk 6 12
  let am := FinHTupleMap.rowMajorMap h(3, 2)
  let bm := FinHTupleMap.rowMajorMap (h(2).prod h())
  let cm := FinHTupleMap.rowMajorMap (h(3).prod h())
  let B := mk 2 13
  check s!"{label} GEMM rank-0 j" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am.unitBatch B bm.unitBatch C cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _)))
    (Vector.tensorGemm false false a (some b) A.toVector am.unitBatch B.toVector bm.unitBatch
      C.toVector cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _)))
  let am := FinHTupleMap.rowMajorMap (h().prod h())
  let cm : Layout (h().prod h()) h(3) := FinHTupleMap.const _ h(3) h(1)
  let A := mk 1 14
  let B := mk 1 15
  check s!"{label} GEMM all rank 0" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am.unitBatch B am.unitBatch C
      cm.unitBatch (FinHTupleMap.injective_unitBatch (injective_rank00 _)))
    (Vector.tensorGemm false false a (some b) A.toVector am.unitBatch B.toVector am.unitBatch
      C.toVector cm.unitBatch (FinHTupleMap.injective_unitBatch (injective_rank00 _)))
  -- the batch position written out in the layouts: rank-0 batch with rank-0 `k`, `i`, `j`
  let A := mk 2 16
  let B := mk 3 17
  let C := mk 6 18
  let am := FinHTupleMap.rowMajorMap (h().prod (h(2).prod h()))
  let bm := FinHTupleMap.rowMajorMap (h().prod (h().prod h(3)))
  let cm := FinHTupleMap.rowMajorMap (h().prod (h(2).prod h(3)))
  check s!"{label} GEMM rank-0 batch, rank-0 k" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am B bm C cm
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemm false false a (some b) A.toVector am B.toVector bm C.toVector cm
      (FinHTupleMap.injective_rowMajorMap _))
  let am := FinHTupleMap.rowMajorMap (h().prod (h().prod h(2)))
  let bm := FinHTupleMap.rowMajorMap (h().prod h(2, 3))
  let cm := FinHTupleMap.rowMajorMap (h().prod (h().prod h(3)))
  let A := mk 2 19
  let B := mk 6 22
  let C := mk 3 23
  check s!"{label} GEMM rank-0 batch, rank-0 i" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am B bm C cm
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemm false false a (some b) A.toVector am B.toVector bm C.toVector cm
      (FinHTupleMap.injective_rowMajorMap _))
  let am := FinHTupleMap.rowMajorMap (h().prod h(3, 2))
  let bm := FinHTupleMap.rowMajorMap (h().prod (h(2).prod h()))
  let cm := FinHTupleMap.rowMajorMap (h().prod (h(3).prod h()))
  let A := mk 6 24
  let B := mk 2 25
  let C := mk 3 26
  check s!"{label} GEMM rank-0 batch, rank-0 j" <| vecEq
    (TensorRingOps.tensorGemm false false a (some b) A am B bm C cm
      (FinHTupleMap.injective_rowMajorMap _))
    (Vector.tensorGemm false false a (some b) A.toVector am B.toVector bm C.toVector cm
      (FinHTupleMap.injective_rowMajorMap _))

end Generic

def mkFloat (n seed : Nat) : Tensor Float (Fin n) :=
  Tensor.ofFn fun i => rand seed i.val

def mkComplex (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

def floatArr {n : Nat} (x : Tensor Float (Fin n)) : Array Float := x.toVector.toArray

theorem disjoint_at0 {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Disjoint (at0 n a ha).range (at0 n b hb).range := by
  rw [Set.disjoint_left]
  rintro y ⟨i, rfl⟩ ⟨j, hj⟩
  simp [at0] at hj
  exact hab hj.symm

theorem disjoint_at1 {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    Disjoint (at1 n a ha).range (at1 n b hb).range := by
  rw [Set.disjoint_left]
  rintro y ⟨i, rfl⟩ ⟨j, hj⟩
  simp [at1] at hj
  obtain ⟨iv, hi⟩ := i
  obtain ⟨jv, hj'⟩ := j
  cases iv with | leaf iv =>
  cases jv with | leaf jv =>
  simp only [HTuple.elementwiseLT_leaf] at hi hj'
  simp at hj
  omega

/-- Scatter-add through the class, at the rank-0 and the one-element rank-1 layouts. -/
def scatterAt {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [Add K]
    [TensorScatterAddOps Ks K] (src : Tensor K (Fin 3)) (dst : Tensor K (Fin 4)) :
    Tensor K (Fin 4) × Tensor K (Fin 4) :=
  (TensorScatterAddOps.tensorScatterAdd (Ks := Ks) src (at0 3 2) dst (at0 4 1),
   TensorScatterAddOps.tensorScatterAdd (Ks := Ks) src (at1 3 2) dst (at1 4 1))

/-- Slice copies and scatter-add (`TensorType`, `TensorScatterAddOps` kernels) at `Buffer Float`. -/
def runSlices : IO Unit := do
  let src := mkFloat 3 20
  let dst := mkFloat 4 21
  check "Float64 copySlice" <|
    floatArr (TensorType.copySlice src (at0 3 2) dst (at0 4 1) (injective_rank0 _))
      == (Vector.copySlice src.toVector (at0 3 2) dst.toVector (at0 4 1)
        (injective_rank0 _)).toArray
  check "Float64 copySliceSelf" <|
    floatArr (TensorType.copySliceSelf dst (at0 4 0) (at0 4 3) (injective_rank0 _)
        (disjoint_at0 (by omega) (by omega) (by omega)))
      == floatArr (TensorType.copySliceSelf dst (at1 4 0) (at1 4 3)
        (FinHTupleMap.injective_strided1D _ _ _)
        (disjoint_at1 (by omega) (by omega) (by omega)))
  check "Float64 swapSliceSelf" <|
    floatArr (TensorType.swapSliceSelf dst (at0 4 0) (at0 4 3) (injective_rank0 _)
        (injective_rank0 _) (disjoint_at0 (by omega) (by omega) (by omega)))
      == floatArr (TensorType.swapSliceSelf dst (at1 4 0) (at1 4 3)
        (FinHTupleMap.injective_strided1D _ _ _) (FinHTupleMap.injective_strided1D _ _ _)
        (disjoint_at1 (by omega) (by omega) (by omega)))
  check "Float64 scatterAdd" <|
    floatArr (scatterAt src dst).1 == floatArr (scatterAt src dst).2

/-- The generic `ArrayType.tensor*` loops at `Buffer Complex64` (the native instance dispatches
dot/GEMV/GEMM to C). -/
def runComplexGeneric : IO Unit := do
  let x := mkComplex 3 30
  let y := mkComplex 4 31
  let A := mkComplex 3 32
  let a : Complex64 := ⟨0.5, -1.25⟩
  let b : Complex64 := ⟨-0.75, 0.3⟩
  check "Complex64 dot generic" <|
    ArrayType.tensorDot x (at0 3 2) y (at0 4 1)
      == Vector.tensorDot x.toVector (at0 3 2) y.toVector (at0 4 1)
  let amap := FinHTupleMap.rowMajorMap (h().prod h(3))
  check "Complex64 GEMV generic rank-0 rows" <|
    (ArrayType.tensorGemv false a (some b) A amap x (FinHTupleMap.rowMajorMap h(3))
      y (at0 4 1) (injective_rank0 _)).toVector.toArray
    == (Vector.tensorGemv false a (some b) A.toVector amap x.toVector (FinHTupleMap.rowMajorMap h(3))
      y.toVector (at0 4 1) (injective_rank0 _)).toArray
  let amap := FinHTupleMap.rowMajorMap (h(3).prod h())
  check "Complex64 GEMV generic rank-0 columns" <|
    (ArrayType.tensorGemv false a (some b) A amap y (at0 4 2) x
      (FinHTupleMap.rowMajorMap h(3)) (FinHTupleMap.injective_rowMajorMap _)).toVector.toArray
    == (Vector.tensorGemv false a (some b) A.toVector amap y.toVector (at0 4 2) x.toVector
      (FinHTupleMap.rowMajorMap h(3)) (FinHTupleMap.injective_rowMajorMap _)).toArray
  let B := mkComplex 3 33
  let C := mkComplex 9 34
  let am := FinHTupleMap.rowMajorMap (h(3).prod h())
  let bm := FinHTupleMap.rowMajorMap (h().prod h(3))
  let cm := FinHTupleMap.rowMajorMap h(3, 3)
  check "Complex64 GEMM generic rank-0 k" <|
    (ArrayType.tensorGemm false false a (some b) A am.unitBatch B bm.unitBatch C cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _))).toVector.toArray
    == (Vector.tensorGemm false false a (some b) A.toVector am.unitBatch B.toVector bm.unitBatch
      C.toVector cm.unitBatch
      (FinHTupleMap.injective_unitBatch (FinHTupleMap.injective_rowMajorMap _))).toArray

def run : IO Unit := do
  runRing (Ks := Buffer Float) "Float64" mkFloat
  runRing (Ks := Buffer Complex64) "Complex64" mkComplex
  runSlices
  runComplexGeneric

end NumLean.Tests.RankZeroKernels
