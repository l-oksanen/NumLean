module

public import NumLean
public meta import NumLean

/-! `TensorType.copySlice` of contiguous and non-contiguous layouts against the reference
`Vector.copySlice`, at `Buffer Float`, `Buffer Int32` and `Buffer Complex64`.

`ArrayType.copySliceImpl` (`NumLean/Data/ArrayType/StridedTensorType.lean`) copies two contiguous
layouts (`Tensor.layoutContiguous`: every axis of extent `≠ 1` has the product of the later extents
as its stride, and the shape is not empty) with one `ArrayType.copyRange`, and runs the element loop
(`Tensor.walk2` with `copyStrided`) for every other layout. Contiguous cases: `contiguous1D` at nonzero offsets, a row-major rank-2 and
rank-3 block at an offset, rank 0, an axis of extent 1 with an arbitrary stride. Loop cases: a
sub-block of wider rows, stride 2, a transpose, a broadcast source, an empty shape (the loop copies
nothing). A shared destination must stay unchanged. -/

@[expose] public section

namespace NumLean.Tests.CopySliceContiguous

set_option backward.do.legacy false

open NumLean Tensor

/-- A row-major block of `shape` at offset `off` of `M` elements. -/
def blockMap {p : Rank} (shape : Shape p) (off M : Nat) (h : off + shape.numel ≤ M) :
    Layout shape h(M) :=
  (FinHTupleMap.contiguous1D off h).comp (FinHTupleMap.rowMajorMap shape)

theorem injective_blockMap {p : Rank} (shape : Shape p) (off M : Nat) (h : off + shape.numel ≤ M) :
    (blockMap shape off M h).Injective :=
  FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_contiguous1D off h)
    (FinHTupleMap.injective_rowMajorMap shape)

/-- The column-major block of `shape` at offset `off`: a transpose of the row-major one. -/
def transposeMap {p : Rank} (shape : Shape p) (off M : Nat) (h : off + shape.numel ≤ M) :
    Layout shape h(M) :=
  (FinHTupleMap.contiguous1D off h).comp (FinHTupleMap.colMajorMap shape)

theorem injective_transposeMap {p : Rank} (shape : Shape p) (off M : Nat)
    (h : off + shape.numel ≤ M) : (transposeMap shape off M h).Injective :=
  FinHTupleMap.injective_comp _ _ (FinHTupleMap.injective_contiguous1D off h)
    (FinHTupleMap.bijective_colMajorMap shape).1

/-- The `2 × 3` block of rows of width `5` (row stride `5`, column stride `1`) at offset `off`. -/
def wideRows (off : Nat) (h : off + 5 + 2 < 20 := by omega) : Layout h(2, 3) h(20) where
  toHTupleMap := ⟨h(off), h(h(5), h(1))⟩
  inBounds := by
    intro i hi
    cases i with | prod a b =>
    cases a with | leaf a =>
    cases b with | leaf b =>
    simp [HTupleMap.eval, HTuple.inner, HTuple.innerWith] at hi ⊢
    omega

theorem injective_wideRows (off : Nat) (h : off + 5 + 2 < 20) : (wideRows off h).Injective := by
  intro ⟨.prod (.leaf a) (.leaf b), ha⟩ ⟨.prod (.leaf c) (.leaf d), hc⟩ e
  apply FinHTuple.ext
  have hval := congrArg FinHTuple.val e
  simp [FinHTupleMap.evalFin, FinHTupleMap.eval, wideRows, HTupleMap.eval, HTuple.inner,
    HTuple.innerWith] at hval ha hc ⊢
  omega

/-- Source `i ↦ off` for `i < 4` (stride 0). -/
def broadcast4 (off : Nat) (h : off < 20 := by omega) : Layout h(4) h(20) where
  toHTupleMap := ⟨h(off), h(h(0))⟩
  inBounds := by
    intro i hi
    cases i with | leaf a =>
    simp [HTupleMap.eval, HTuple.inner, HTuple.innerWith]
    omega

/-- Rank 0: the single index maps to `off`. -/
def at0 (n off : Nat) (h : off < n := by omega) : Layout h() h(n) :=
  FinHTupleMap.const h() h(n) h(off) (by simpa using h)

theorem injective_rank0 {n : Nat} (f : Layout h() h(n)) : f.Injective := by
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"copySlice test failed: {name}"

section Generic

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [TensorType Ks] [BEq K]

/-- `TensorType.copySlice` against `Vector.copySlice`. -/
def checkCopy {n m : Nat} {r : Rank} {shape : Shape r} (name : String)
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) (h : dstMap.Injective) : IO Unit := do
  let out := TensorType.copySlice src srcMap dst dstMap h
  let ref := Vector.copySlice src.toVector srcMap dst.toVector dstMap h
  check s!"{name}" (out.toVector.toArray == ref.toArray)

/-- The shared-destination check proper: the destination is read after the copy, compared with a
copy of its elements taken before. -/
def checkShared {n m : Nat} {r : Rank} {shape : Shape r} (name : String)
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) (h : dstMap.Injective) : IO Unit := do
  let before := dst.toVector.toArray
  let out := TensorType.copySlice src srcMap dst dstMap h
  check s!"{name}: result" (out.toVector.toArray ==
    (Vector.copySlice src.toVector srcMap dst.toVector dstMap h).toArray)
  check s!"{name}: shared dst unchanged" (dst.toVector.toArray == before)

def runCases (label : String) (mk : (n seed : Nat) → Tensor K (Fin n)) : IO Unit := do
  let src := mk 12 1
  let dst := mk 14 2
  let name (s : String) := s!"{label} {s}"
  -- contiguous: `memcpy`
  checkCopy (name "contiguous1D") src (Layout.contiguous1D (len := 5) (n := 12) 3 (by omega))
    dst (Layout.contiguous1D (len := 5) (n := 14) 4 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)
  checkCopy (name "contiguous1D whole") src (Layout.contiguous1D (len := 12) (n := 12) 0 (by omega))
    dst (Layout.contiguous1D (len := 12) (n := 14) 2 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)
  checkCopy (name "rank-2 block") src (blockMap h(2, 3) 2 12 (by simp [HTuple.numel]))
    dst (blockMap h(2, 3) 5 14 (by simp [HTuple.numel])) (injective_blockMap _ _ _ _)
  checkCopy (name "rank-3 block") src (blockMap h(2, 2, 3) 0 12 (by simp [HTuple.numel]))
    dst (blockMap h(2, 2, 3) 1 14 (by simp [HTuple.numel])) (injective_blockMap _ _ _ _)
  checkCopy (name "rank 0") src (at0 12 7) dst (at0 14 3) (injective_rank0 _)
  checkCopy (name "extent-1 axis, stride 7") src
    (FinHTupleMap.strided1D (len := 1) (n := 12) 2 7 (by omega))
    dst (FinHTupleMap.strided1D (len := 1) (n := 14) 3 9 (by omega))
    (FinHTupleMap.injective_strided1D _ _ _)
  checkCopy (name "empty shape") src (Layout.contiguous1D (len := 0) (n := 12) 5 (by omega))
    dst (Layout.contiguous1D (len := 0) (n := 14) 14 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)
  -- non-contiguous: the loop
  checkCopy (name "wider rows (src)") (mk 20 3) (wideRows 1 (by omega))
    dst (blockMap h(2, 3) 5 14 (by simp [HTuple.numel])) (injective_blockMap _ _ _ _)
  checkCopy (name "wider rows (dst)") (mk 20 3) (blockMap h(2, 3) 4 20 (by simp [HTuple.numel]))
    (mk 20 4) (wideRows 2 (by omega)) (injective_wideRows _ _)
  checkCopy (name "stride 2 (src)") src
    (FinHTupleMap.strided1D (len := 5) (n := 12) 1 2 (by omega))
    dst (Layout.contiguous1D (len := 5) (n := 14) 4 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)
  checkCopy (name "stride 2 (dst)") src (Layout.contiguous1D (len := 5) (n := 12) 3 (by omega))
    dst (FinHTupleMap.strided1D (len := 5) (n := 14) 1 2 (by omega))
    (FinHTupleMap.injective_strided1D _ _ _)
  checkCopy (name "transpose (src)") src (transposeMap h(2, 3) 1 12 (by simp [HTuple.numel]))
    dst (blockMap h(2, 3) 4 14 (by simp [HTuple.numel])) (injective_blockMap _ _ _ _)
  checkCopy (name "transpose (dst)") src (blockMap h(2, 3) 1 12 (by simp [HTuple.numel]))
    dst (transposeMap h(2, 3) 4 14 (by simp [HTuple.numel])) (injective_transposeMap _ _ _ _)
  checkCopy (name "broadcast src") (mk 20 5) (broadcast4 3 (by omega))
    (mk 20 6) (Layout.contiguous1D (len := 4) (n := 20) 8 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)
  -- a shared destination stays unchanged
  checkShared (name "contiguous1D") src (Layout.contiguous1D (len := 5) (n := 12) 3 (by omega))
    dst (Layout.contiguous1D (len := 5) (n := 14) 4 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)
  checkShared (name "rank-2 block") src (blockMap h(2, 3) 2 12 (by simp [HTuple.numel]))
    dst (blockMap h(2, 3) 5 14 (by simp [HTuple.numel])) (injective_blockMap _ _ _ _)
  checkShared (name "stride 2") src (FinHTupleMap.strided1D (len := 5) (n := 12) 1 2 (by omega))
    dst (Layout.contiguous1D (len := 5) (n := 14) 4 (by omega))
    (FinHTupleMap.injective_contiguous1D _ _)

end Generic

def mkFloat (n seed : Nat) : Tensor Float (Fin n) :=
  Tensor.ofFn fun i => Float.ofNat ((i.val * 7 + seed * 13 + 1) % 97) / 8.0

def mkInt32 (n seed : Nat) : Tensor Int32 (Fin n) :=
  Tensor.ofFn fun i => Int32.ofNat ((i.val * 7 + seed * 13 + 1) % 1000) - 500

def mkComplex (n seed : Nat) : Tensor Complex64 (Fin n) :=
  Tensor.ofFn fun i =>
    ⟨Float.ofNat ((i.val * 7 + seed * 13 + 1) % 97) / 8.0,
     Float.ofNat ((i.val * 11 + seed * 5 + 3) % 89) / 4.0⟩

def run : IO Unit := do
  runCases (Ks := Buffer Float) "Float64" mkFloat
  runCases (Ks := Buffer Int32) "Int32" mkInt32
  runCases (Ks := Buffer Complex64) "Complex64" mkComplex
  IO.println "copySlice contiguous tests passed"

end NumLean.Tests.CopySliceContiguous
