import NumLean.Data.Buffer
import NumLean.Data.ByteRepr.Scalars
import NumLean.Data.HTuple.RangeIterator
import NumLean.Data.Vector.RangeIterator
import NumLean.Meta.ForAll
import NumLean.Data.Tensor.Shape

open NumLean NumLean.Tensor

namespace Benchmarks.FloatArrayTensorBenchmark

def matrixSize : Nat := 192
def rank3Dim0 : Nat := 96
def rank3Dim1 : Nat := 64
def rank3Dim2 : Nat := 32

def makeFloatArray (n salt : Nat) : FloatArray :=
  FloatArray.mk <| Array.ofFn fun i : Fin n =>
    Float.ofNat ((i.1 * 17 + salt * 31 + 13) % 1024) / 1024.0

theorem makeFloatArray_size (n salt : Nat) : (makeFloatArray n salt).size = n := by
  change (Array.ofFn (fun i : Fin n =>
    Float.ofNat ((i.1 * 17 + salt * 31 + 13) % 1024) / 1024.0)).size = n
  rw [Array.size_ofFn]

def checksum (xs : FloatArray) : Float := Id.run do
  let stride := max 1 (xs.size / 4096)
  let mut acc := 0.0
  let mut i := 0
  while i < xs.size do
    if h : i < xs.size then
      acc := acc + xs.get i h
    i := i + stride
  return acc

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def printBenchHeader : IO Unit := do
  IO.println s!"{padRight 54 "name"}{padRight 12 "total"}{padRight 18 "per-run"}checksum"
  IO.println (String.ofList (List.replicate 108 '-'))

def printBenchRow (name total perRun checksum : String) : IO Unit := do
  IO.println s!"{padRight 54 name}{padRight 12 total}{padRight 18 perRun}{checksum}"

def timeRun (name : String) (runs : Nat) (body : Nat → IO Float) : IO Unit := do
  let warmToken ← IO.monoMsNow
  let warm ← body warmToken
  let start ← IO.monoNanosNow
  let mut guard := warm
  for run in [0:runs] do
    let token ← IO.monoMsNow
    guard ← body (token + run)
  let stop ← IO.monoNanosNow
  let elapsedNs := stop - start
  let elapsed := elapsedNs / 1000000
  -- ms per run from the nanosecond clock (printed with 6 decimals: ns resolution)
  let perRun := if runs == 0 then 0.0 else Float.ofNat elapsedNs / 1e6 / Float.ofNat runs
  printBenchRow name s!"{elapsed}ms" s!"{perRun}ms/run" s!"{guard}"

@[inline] def fset (xs : FloatArray) (i : Nat) (x : Float) : FloatArray :=
  if h : i < xs.size then xs.set i x h else xs

theorem flat3_lt {d0 d1 d2 i j k : Nat}
    (hi : i < d0) (hj : j < d1) (hk : k < d2) :
    (i * d1 + j) * d2 + k < d0 * d1 * d2 := by
  have hprefix : i * d1 + j < d0 * d1 := by
    have hiSucc : i + 1 ≤ d0 := Nat.succ_le_of_lt hi
    calc
      i * d1 + j < i * d1 + d1 := Nat.add_lt_add_left hj _
      _ = (i + 1) * d1 := by rw [Nat.succ_mul]
      _ ≤ d0 * d1 := Nat.mul_le_mul_right d1 hiSucc
  have hprefixSucc : i * d1 + j + 1 ≤ d0 * d1 := Nat.succ_le_of_lt hprefix
  calc
    (i * d1 + j) * d2 + k < (i * d1 + j) * d2 + d2 := Nat.add_lt_add_left hk _
    _ = (i * d1 + j + 1) * d2 := by rw [Nat.succ_mul]
    _ ≤ (d0 * d1) * d2 := Nat.mul_le_mul_right d2 hprefixSucc
    _ = d0 * d1 * d2 := by rw [Nat.mul_assoc]

theorem shape3_bounds {d0 d1 d2 i j k : Nat} {idx : Shape _}
    (e : idx = h(i, j, k)) (h : idx ∈ ((0 : Shape _)...h(d0, d1, d2))) :
    i < d0 ∧ j < d1 ∧ k < d2 := by
  subst e
  have hv := HTuple.Range.mem_iff_Valid.mp h
  exact ⟨(Std.Rco.mem_iff.mp hv.1).2, (Std.Rco.mem_iff.mp hv.2.1).2,
    (Std.Rco.mem_iff.mp hv.2.2).2⟩

theorem vector_tail_head3 (v : Vector Nat 3) : v.tail.head = v[1] := by
  simp only [Vector.head, Vector.tail, Vector.getElem_cast]
  rw [Vector.getElem_extract (by omega)]

theorem vector_tail_tail_head3 (v : Vector Nat 3) : v.tail.tail.head = v[2] := by
  simp only [Vector.head, Vector.tail, Vector.getElem_cast]
  rw [Vector.getElem_extract (by omega)]
  simp only [Vector.getElem_cast]
  rw [Vector.getElem_extract (by omega)]

theorem vector3_bounds {d0 d1 d2 : Nat} {lo hi idx : Vector Nat 3}
    (hhi : hi = Vector.ofFn fun i : Fin 3 => match i.1 with | 0 => d0 | 1 => d1 | _ => d2)
    (h : idx ∈ lo...hi) : idx[0] < d0 ∧ idx[1] < d1 ∧ idx[2] < d2 := by
  obtain ⟨h0, h1, h2, -⟩ := (h : Vector.Range.Valid lo hi idx)
  have h0 := (Std.Rco.mem_iff.mp h0).2
  have h1 := (Std.Rco.mem_iff.mp h1).2
  have h2 := (Std.Rco.mem_iff.mp h2).2
  subst hhi
  simp only [vector_tail_head3, vector_tail_tail_head3, Vector.getElem_ofFn] at h1 h2
  simp only [Vector.head, Vector.getElem_ofFn] at h0
  exact ⟨h0, h1, h2⟩

def matmulDirect (n token : Nat) (a b : FloatArray)
    (ha : a.size = n * n) (hb : b.size = n * n) : FloatArray := Id.run do
  let mut c := FloatArray.mk (Array.replicate (n * n) 0.0)
  let bias := Float.ofNat (token % 7) * 0.000001
  for hi : i in 0...n do
    have hiLt : i < n := by
      simp only [Membership.mem] at hi
      omega
    for hj : j in 0...n do
      have hjLt : j < n := by
        simp only [Membership.mem] at hj
        omega
      let mut acc := bias
      for hk : k in 0...n do
        have hkLt : k < n := by
          simp only [Membership.mem] at hk
          omega
        have haIdx : i * n + k < a.size := by
          rw [ha]
          nlinarith
        have hbIdx : k * n + j < b.size := by
          rw [hb]
          nlinarith
        acc := acc + a.get (i * n + k) haIdx * b.get (k * n + j) hbIdx
      c := fset c (i * n + j) acc
  return c

def matmulHTupleRange (n token : Nat) (a b : FloatArray)
    (ha : a.size = n * n) (hb : b.size = n * n) : FloatArray := Id.run do
  let shape : Shape (.prod .leaf .leaf) := .prod (.leaf n) (.leaf n)
  let mut c := FloatArray.mk (Array.replicate (n * n) 0.0)
  let bias := Float.ofNat (token % 7) * 0.000001
  for h : idx in (0 : Shape (.prod .leaf .leaf))...shape do
    match idx, HTuple.Range.mem_iff_Valid.mp h with
    | .prod (.leaf i) (.leaf j), hbounds =>
      let row := i
      let col := j
      let mut acc := bias
      for hk : k in 0...n do
        have hkLt : k < n := by
          simp only [Membership.mem] at hk
          omega
        have hi : row < n := (Std.Rco.mem_iff.mp hbounds.1).2
        have hj : col < n := (Std.Rco.mem_iff.mp hbounds.2).2
        have haIdx : row * n + k < a.size := by
          rw [ha]
          nlinarith
        have hbIdx : k * n + col < b.size := by
          rw [hb]
          nlinarith
        acc := acc + a.get (row * n + k) haIdx * b.get (k * n + col) hbIdx
      let out := row * n + col
      c := fset c out acc
  return c

def inner3Direct (d0 d1 d2 token : Nat) (a b : FloatArray)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for hi : i in 0...d0 do
    have hiLt : i < d0 := by
      simp only [Membership.mem] at hi
      omega
    for hj : j in 0...d1 do
      have hjLt : j < d1 := by
        simp only [Membership.mem] at hj
        omega
      for hk : k in 0...d2 do
        have hkLt : k < d2 := by
          simp only [Membership.mem] at hk
          omega
        let linear := (i * d1 + j) * d2 + k
        have hlinear : linear < a.size := by
          rw [ha]
          exact flat3_lt hiLt hjLt hkLt
        have hlinearB : linear < b.size := by
          rw [hb]
          exact flat3_lt hiLt hjLt hkLt
        acc := acc + a.get linear hlinear * b.get linear hlinearB
  return acc

def inner3HTupleRange (d0 d1 d2 token : Nat) (a b : FloatArray)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : Shape _ := h(d0, d1, d2)
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : idx in 0...shape do
    match hidx : idx with
    | h(i,j,k) =>
      have hbounds := shape3_bounds hidx h
      have hi : i < d0 := hbounds.1
      have hj : j < d1 := hbounds.2.1
      have hk : k < d2 := hbounds.2.2
      let flat := (i * d1 + j) * d2 + k
      have hflat : flat < a.size := by
        rw [ha]
        exact flat3_lt hi hj hk
      have hflatB : flat < b.size := by
        rw [hb]
        exact flat3_lt hi hj hk
      acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

def inner3HTupleEnumRange (d0 d1 d2 token : Nat) (a b : FloatArray)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : Shape _ := h(d0, d1, d2)
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : out in (0...shape).enum do
    match hout : out.2 with
    | h(i,j,k) =>
      have hbounds := shape3_bounds hout h.1
      have hi : i < d0 := hbounds.1
      have hj : j < d1 := hbounds.2.1
      have hk : k < d2 := hbounds.2.2
      let flat := (i * d1 + j) * d2 + k
      have hflat : flat < a.size := by
        rw [ha]
        exact flat3_lt hi hj hk
      have hflatB : flat < b.size := by
        rw [hb]
        exact flat3_lt hi hj hk
      acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

unsafe def inner3DirectUInt64Uget (d0 d1 d2 token : Nat) (a b : FloatArray)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let d0u := UInt64.ofNat d0
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for i in 0...d0u do
    for j in 0...d1u do
      for k in 0...d2u do
        let flat := (i * d1u + j) * d2u + k
        let flatIdx := flat.toUSize
        acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64RangeUget (d0 d1 d2 token : Nat) (a b : FloatArray)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h(i,j,k) in 0...shape do
    let flat := (i * d1u + j) * d2u + k
    let flatIdx := flat.toUSize
    acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64ShapeDirectUget (d0 d1 d2 token : Nat) (a b : FloatArray)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let h(d0u,d1u,d2u) := shape
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for i in 0...d0u do
    for j in 0...d1u do
      for k in 0...d2u do
        let flat := (i * d1u + j) * d2u + k
        let flatIdx := flat.toUSize
        acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64FoldRangeUget (d0 d1 d2 token : Nat) (a b : FloatArray)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float :=
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let init := Float.ofNat (token % 7) * 0.000001
  HTuple.Range.foldRange (0...shape) init fun h(i,j,k) _ acc =>
    let flat := (i * d1u + j) * d2u + k
    let flatIdx := flat.toUSize
    acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof

set_option backward.do.legacy false in
unsafe def inner3HTupleUInt64ForAllUget (d0 d1 d2 token : Nat) (a b : FloatArray)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for_all h(i,j,k) in 0...shape do
    let flat := (i * d1u + j) * d2u + k
    let flatIdx := flat.toUSize
    acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64FoldStepRangeUget (d0 d1 d2 token : Nat) (a b : FloatArray)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float :=
  let shape := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let init := Float.ofNat (token % 7) * 0.000001
  match HTuple.Range.foldRange (0...shape) (ForInStep.yield init) (fun h(i,j,k) _ step =>
      match step with
      | .done acc => .done acc
      | .yield acc =>
          let flat := (i * d1u + j) * d2u + k
          let flatIdx := flat.toUSize
          .yield (acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof)) with
  | .done acc => acc
  | .yield acc => acc

def inner3VectorRange (d0 d1 d2 token : Nat) (a b : FloatArray)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let lo : Vector Nat 3 := Vector.ofFn fun _ => 0
  let hi : Vector Nat 3 := Vector.ofFn fun i =>
    match i.1 with
    | 0 => d0
    | 1 => d1
    | _ => d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : idx in lo...hi do
    let i := idx[0]
    let j := idx[1]
    let k := idx[2]
    have hbounds : i < d0 ∧ j < d1 ∧ k < d2 := by
      exact vector3_bounds rfl h
    have hi : i < d0 := hbounds.1
    have hj : j < d1 := hbounds.2.1
    have hk : k < d2 := hbounds.2.2
    let flat := (i * d1 + j) * d2 + k
    have hflat : flat < a.size := by
      rw [ha]
      exact flat3_lt hi hj hk
    have hflatB : flat < b.size := by
      rw [hb]
      exact flat3_lt hi hj hk
    acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

def inner3VectorEnumRange (d0 d1 d2 token : Nat) (a b : FloatArray)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let lo : Vector Nat 3 := Vector.ofFn fun _ => 0
  let hi : Vector Nat 3 := Vector.ofFn fun i =>
    match i.1 with
    | 0 => d0
    | 1 => d1
    | _ => d2
  let r := lo...hi
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : out in r.enum do
    let idx := out.2
    let i := idx[0]
    let j := idx[1]
    let k := idx[2]
    have hbounds : i < d0 ∧ j < d1 ∧ k < d2 := by
      exact vector3_bounds (lo := lo) (hi := hi) rfl h.1
    have hi : i < d0 := hbounds.1
    have hj : j < d1 := hbounds.2.1
    have hk : k < d2 := hbounds.2.2
    let flat := (i * d1 + j) * d2 + k
    have hflat : flat < a.size := by
      rw [ha]
      exact flat3_lt hi hj hk
    have hflatB : flat < b.size := by
      rw [hb]
      exact flat3_lt hi hj hk
    acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

def matmulDirectChecksum (a b : FloatArray)
    (ha : a.size = matrixSize * matrixSize) (hb : b.size = matrixSize * matrixSize)
    (token : Nat) : Float :=
  checksum (matmulDirect matrixSize token a b ha hb)

def matmulHTupleRangeChecksum (a b : FloatArray)
    (ha : a.size = matrixSize * matrixSize) (hb : b.size = matrixSize * matrixSize)
    (token : Nat) : Float :=
  checksum (matmulHTupleRange matrixSize token a b ha hb)

def inner3DirectChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3Direct rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3HTupleRangeChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleRange rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3HTupleEnumRangeChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleEnumRange rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3DirectUInt64UgetChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3DirectUInt64Uget rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64RangeUgetChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64RangeUget rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64ShapeDirectUgetChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64ShapeDirectUget rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64FoldRangeUgetChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64FoldRangeUget rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64ForAllUgetChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64ForAllUget rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64FoldStepRangeUgetChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64FoldStepRangeUget rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3VectorRangeChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3VectorRange rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3VectorEnumRangeChecksum (a b : FloatArray)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3VectorEnumRange rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

/-! ### `Buffer Float` variants

The same loops over the packed `Buffer Float` payload of `Float^[…]` (the storage of the tensor
library); the `FloatArray` rows above stay as the baseline. -/

def makeBuffer (n salt : Nat) : Buffer Float :=
  Buffer.ofFn n fun i =>
    Float.ofNat ((i.1 * 17 + salt * 31 + 13) % 1024) / 1024.0

theorem makeBuffer_size (n salt : Nat) : (makeBuffer n salt).size = n := by
  simp [makeBuffer]

def checksumBuf (xs : Buffer Float) : Float := Id.run do
  let stride := max 1 (xs.size / 4096)
  let mut acc := 0.0
  let mut i := 0
  while i < xs.size do
    if h : i < xs.size then
      acc := acc + xs.get i h
    i := i + stride
  return acc

@[inline] def bset (xs : Buffer Float) (i : Nat) (x : Float) : Buffer Float :=
  if h : i < xs.size then xs.set i x h else xs

def matmulDirectBuf (n token : Nat) (a b : Buffer Float)
    (ha : a.size = n * n) (hb : b.size = n * n) : Buffer Float := Id.run do
  let mut c := Buffer.replicate (n * n) 0.0
  let bias := Float.ofNat (token % 7) * 0.000001
  for hi : i in 0...n do
    have hiLt : i < n := by
      simp only [Membership.mem] at hi
      omega
    for hj : j in 0...n do
      have hjLt : j < n := by
        simp only [Membership.mem] at hj
        omega
      let mut acc := bias
      for hk : k in 0...n do
        have hkLt : k < n := by
          simp only [Membership.mem] at hk
          omega
        have haIdx : i * n + k < a.size := by
          rw [ha]
          nlinarith
        have hbIdx : k * n + j < b.size := by
          rw [hb]
          nlinarith
        acc := acc + a.get (i * n + k) haIdx * b.get (k * n + j) hbIdx
      c := bset c (i * n + j) acc
  return c

def matmulHTupleRangeBuf (n token : Nat) (a b : Buffer Float)
    (ha : a.size = n * n) (hb : b.size = n * n) : Buffer Float := Id.run do
  let shape : Shape (.prod .leaf .leaf) := .prod (.leaf n) (.leaf n)
  let mut c := Buffer.replicate (n * n) 0.0
  let bias := Float.ofNat (token % 7) * 0.000001
  for h : idx in (0 : Shape (.prod .leaf .leaf))...shape do
    match idx, HTuple.Range.mem_iff_Valid.mp h with
    | .prod (.leaf i) (.leaf j), hbounds =>
      let row := i
      let col := j
      let mut acc := bias
      for hk : k in 0...n do
        have hkLt : k < n := by
          simp only [Membership.mem] at hk
          omega
        have hi : row < n := (Std.Rco.mem_iff.mp hbounds.1).2
        have hj : col < n := (Std.Rco.mem_iff.mp hbounds.2).2
        have haIdx : row * n + k < a.size := by
          rw [ha]
          nlinarith
        have hbIdx : k * n + col < b.size := by
          rw [hb]
          nlinarith
        acc := acc + a.get (row * n + k) haIdx * b.get (k * n + col) hbIdx
      let out := row * n + col
      c := bset c out acc
  return c

def inner3DirectBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for hi : i in 0...d0 do
    have hiLt : i < d0 := by
      simp only [Membership.mem] at hi
      omega
    for hj : j in 0...d1 do
      have hjLt : j < d1 := by
        simp only [Membership.mem] at hj
        omega
      for hk : k in 0...d2 do
        have hkLt : k < d2 := by
          simp only [Membership.mem] at hk
          omega
        let linear := (i * d1 + j) * d2 + k
        have hlinear : linear < a.size := by
          rw [ha]
          exact flat3_lt hiLt hjLt hkLt
        have hlinearB : linear < b.size := by
          rw [hb]
          exact flat3_lt hiLt hjLt hkLt
        acc := acc + a.get linear hlinear * b.get linear hlinearB
  return acc

def inner3HTupleRangeBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : Shape _ := h(d0, d1, d2)
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : idx in 0...shape do
    match hidx : idx with
    | h(i,j,k) =>
      have hbounds := shape3_bounds hidx h
      have hi : i < d0 := hbounds.1
      have hj : j < d1 := hbounds.2.1
      have hk : k < d2 := hbounds.2.2
      let flat := (i * d1 + j) * d2 + k
      have hflat : flat < a.size := by
        rw [ha]
        exact flat3_lt hi hj hk
      have hflatB : flat < b.size := by
        rw [hb]
        exact flat3_lt hi hj hk
      acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

def inner3HTupleEnumRangeBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : Shape _ := h(d0, d1, d2)
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : out in (0...shape).enum do
    match hout : out.2 with
    | h(i,j,k) =>
      have hbounds := shape3_bounds hout h.1
      have hi : i < d0 := hbounds.1
      have hj : j < d1 := hbounds.2.1
      have hk : k < d2 := hbounds.2.2
      let flat := (i * d1 + j) * d2 + k
      have hflat : flat < a.size := by
        rw [ha]
        exact flat3_lt hi hj hk
      have hflatB : flat < b.size := by
        rw [hb]
        exact flat3_lt hi hj hk
      acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

unsafe def inner3DirectUInt64UgetBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let d0u := UInt64.ofNat d0
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for i in 0...d0u do
    for j in 0...d1u do
      for k in 0...d2u do
        let flat := (i * d1u + j) * d2u + k
        let flatIdx := flat.toUSize
        acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64RangeUgetBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h(i,j,k) in 0...shape do
    let flat := (i * d1u + j) * d2u + k
    let flatIdx := flat.toUSize
    acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64ShapeDirectUgetBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let h(d0u,d1u,d2u) := shape
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for i in 0...d0u do
    for j in 0...d1u do
      for k in 0...d2u do
        let flat := (i * d1u + j) * d2u + k
        let flatIdx := flat.toUSize
        acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64FoldRangeUgetBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float :=
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let init := Float.ofNat (token % 7) * 0.000001
  HTuple.Range.foldRange (0...shape) init fun h(i,j,k) _ acc =>
    let flat := (i * d1u + j) * d2u + k
    let flatIdx := flat.toUSize
    acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof

set_option backward.do.legacy false in
unsafe def inner3HTupleUInt64ForAllUgetBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let shape : HTuple UInt64 _ := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for_all h(i,j,k) in 0...shape do
    let flat := (i * d1u + j) * d2u + k
    let flatIdx := flat.toUSize
    acc := acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof
  return acc

unsafe def inner3HTupleUInt64FoldStepRangeUgetBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (_ha : a.size = d0 * d1 * d2) (_hb : b.size = d0 * d1 * d2) : Float :=
  let shape := h(UInt64.ofNat d0, UInt64.ofNat d1, UInt64.ofNat d2)
  let d1u := UInt64.ofNat d1
  let d2u := UInt64.ofNat d2
  let init := Float.ofNat (token % 7) * 0.000001
  match HTuple.Range.foldRange (0...shape) (ForInStep.yield init) (fun h(i,j,k) _ step =>
      match step with
      | .done acc => .done acc
      | .yield acc =>
          let flat := (i * d1u + j) * d2u + k
          let flatIdx := flat.toUSize
          .yield (acc + a.uget flatIdx lcProof * b.uget flatIdx lcProof)) with
  | .done acc => acc
  | .yield acc => acc

def inner3VectorRangeBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let lo : Vector Nat 3 := Vector.ofFn fun _ => 0
  let hi : Vector Nat 3 := Vector.ofFn fun i =>
    match i.1 with
    | 0 => d0
    | 1 => d1
    | _ => d2
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : idx in lo...hi do
    let i := idx[0]
    let j := idx[1]
    let k := idx[2]
    have hbounds : i < d0 ∧ j < d1 ∧ k < d2 := by
      exact vector3_bounds rfl h
    have hi : i < d0 := hbounds.1
    have hj : j < d1 := hbounds.2.1
    have hk : k < d2 := hbounds.2.2
    let flat := (i * d1 + j) * d2 + k
    have hflat : flat < a.size := by
      rw [ha]
      exact flat3_lt hi hj hk
    have hflatB : flat < b.size := by
      rw [hb]
      exact flat3_lt hi hj hk
    acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

def inner3VectorEnumRangeBuf (d0 d1 d2 token : Nat) (a b : Buffer Float)
    (ha : a.size = d0 * d1 * d2) (hb : b.size = d0 * d1 * d2) : Float := Id.run do
  let lo : Vector Nat 3 := Vector.ofFn fun _ => 0
  let hi : Vector Nat 3 := Vector.ofFn fun i =>
    match i.1 with
    | 0 => d0
    | 1 => d1
    | _ => d2
  let r := lo...hi
  let mut acc := Float.ofNat (token % 7) * 0.000001
  for h : out in r.enum do
    let idx := out.2
    let i := idx[0]
    let j := idx[1]
    let k := idx[2]
    have hbounds : i < d0 ∧ j < d1 ∧ k < d2 := by
      exact vector3_bounds (lo := lo) (hi := hi) rfl h.1
    have hi : i < d0 := hbounds.1
    have hj : j < d1 := hbounds.2.1
    have hk : k < d2 := hbounds.2.2
    let flat := (i * d1 + j) * d2 + k
    have hflat : flat < a.size := by
      rw [ha]
      exact flat3_lt hi hj hk
    have hflatB : flat < b.size := by
      rw [hb]
      exact flat3_lt hi hj hk
    acc := acc + a.get flat hflat * b.get flat hflatB
  return acc

def matmulDirectChecksumBuf (a b : Buffer Float)
    (ha : a.size = matrixSize * matrixSize) (hb : b.size = matrixSize * matrixSize)
    (token : Nat) : Float :=
  checksumBuf (matmulDirectBuf matrixSize token a b ha hb)

def matmulHTupleRangeChecksumBuf (a b : Buffer Float)
    (ha : a.size = matrixSize * matrixSize) (hb : b.size = matrixSize * matrixSize)
    (token : Nat) : Float :=
  checksumBuf (matmulHTupleRangeBuf matrixSize token a b ha hb)

def inner3DirectChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3DirectBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3HTupleRangeChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleRangeBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3HTupleEnumRangeChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleEnumRangeBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3DirectUInt64UgetChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3DirectUInt64UgetBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64RangeUgetChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64RangeUgetBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64ShapeDirectUgetChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64ShapeDirectUgetBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64FoldRangeUgetChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64FoldRangeUgetBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64ForAllUgetChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64ForAllUgetBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def inner3HTupleUInt64FoldStepRangeUgetChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3HTupleUInt64FoldStepRangeUgetBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3VectorRangeChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3VectorRangeBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

def inner3VectorEnumRangeChecksumBuf (a b : Buffer Float)
    (ha : a.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (hb : b.size = rank3Dim0 * rank3Dim1 * rank3Dim2)
    (token : Nat) : Float :=
  inner3VectorEnumRangeBuf rank3Dim0 rank3Dim1 rank3Dim2 token a b ha hb

unsafe def run : IO Unit := do
  IO.println s!"FloatArray (baseline) and Buffer Float iterator benchmark payload: matmul={matrixSize}x{matrixSize}, dense-inner3={rank3Dim0}x{rank3Dim1}x{rank3Dim2}"
  IO.println "Comparisons are direct nested dimension loops vs HTuple range loops."
  IO.println "Inputs and per-run scalars depend on runtime IO.monoMsNow tokens to avoid compile-time folding."
  printBenchHeader
  let salt ← IO.monoMsNow
  let matA := makeFloatArray (matrixSize * matrixSize) (salt + 1)
  let matB := makeFloatArray (matrixSize * matrixSize) (salt + 2)
  let tensorA := makeFloatArray (rank3Dim0 * rank3Dim1 * rank3Dim2) (salt + 3)
  let tensorB := makeFloatArray (rank3Dim0 * rank3Dim1 * rank3Dim2) (salt + 4)
  have hmatA : matA.size = matrixSize * matrixSize := by
    simpa [matA] using makeFloatArray_size (matrixSize * matrixSize) (salt + 1)
  have hmatB : matB.size = matrixSize * matrixSize := by
    simpa [matB] using makeFloatArray_size (matrixSize * matrixSize) (salt + 2)
  have htensorA : tensorA.size = rank3Dim0 * rank3Dim1 * rank3Dim2 := by
    simpa [tensorA] using makeFloatArray_size (rank3Dim0 * rank3Dim1 * rank3Dim2) (salt + 3)
  have htensorB : tensorB.size = rank3Dim0 * rank3Dim1 * rank3Dim2 := by
    simpa [tensorB] using makeFloatArray_size (rank3Dim0 * rank3Dim1 * rank3Dim2) (salt + 4)
  let bufA := makeBuffer (matrixSize * matrixSize) (salt + 1)
  let bufB := makeBuffer (matrixSize * matrixSize) (salt + 2)
  let bufTA := makeBuffer (rank3Dim0 * rank3Dim1 * rank3Dim2) (salt + 3)
  let bufTB := makeBuffer (rank3Dim0 * rank3Dim1 * rank3Dim2) (salt + 4)
  have hbufA : bufA.size = matrixSize * matrixSize := makeBuffer_size _ _
  have hbufB : bufB.size = matrixSize * matrixSize := makeBuffer_size _ _
  have hbufTA : bufTA.size = rank3Dim0 * rank3Dim1 * rank3Dim2 := makeBuffer_size _ _
  have hbufTB : bufTB.size = rank3Dim0 * rank3Dim1 * rank3Dim2 := makeBuffer_size _ _
  timeRun "matmul direct nested loops" 2 (fun token => pure (matmulDirectChecksum matA matB hmatA hmatB token))
  timeRun "matmul direct nested loops [Buffer Float]" 2 (fun token => pure (matmulDirectChecksumBuf bufA bufB hbufA hbufB token))
  timeRun "matmul HTuple range" 2 (fun token => pure (matmulHTupleRangeChecksum matA matB hmatA hmatB token))
  timeRun "matmul HTuple range [Buffer Float]" 2 (fun token => pure (matmulHTupleRangeChecksumBuf bufA bufB hbufA hbufB token))
  timeRun "dense inner3 direct nested loops" 64 (fun token => pure (inner3DirectChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 direct nested loops [Buffer Float]" 64 (fun token => pure (inner3DirectChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 direct UInt64 uget loops" 64 (fun token => pure (inner3DirectUInt64UgetChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 direct UInt64 uget loops [Buffer Float]" 64 (fun token => pure (inner3DirectUInt64UgetChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple range" 64 (fun token => pure (inner3HTupleRangeChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple range [Buffer Float]" 64 (fun token => pure (inner3HTupleRangeChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple enum range" 64 (fun token => pure (inner3HTupleEnumRangeChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple enum range [Buffer Float]" 64 (fun token => pure (inner3HTupleEnumRangeChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple UInt64 uget range" 64 (fun token => pure (inner3HTupleUInt64RangeUgetChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple UInt64 uget range [Buffer Float]" 64 (fun token => pure (inner3HTupleUInt64RangeUgetChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple UInt64 foldRange uget" 64 (fun token => pure (inner3HTupleUInt64FoldRangeUgetChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple UInt64 foldRange uget [Buffer Float]" 64 (fun token => pure (inner3HTupleUInt64FoldRangeUgetChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple UInt64 for_all uget" 64 (fun token => pure (inner3HTupleUInt64ForAllUgetChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple UInt64 for_all uget [Buffer Float]" 64 (fun token => pure (inner3HTupleUInt64ForAllUgetChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple UInt64 foldStepRange uget" 64 (fun token => pure (inner3HTupleUInt64FoldStepRangeUgetChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple UInt64 foldStepRange uget [Buffer Float]" 64 (fun token => pure (inner3HTupleUInt64FoldStepRangeUgetChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 HTuple UInt64 shape direct uget" 64 (fun token => pure (inner3HTupleUInt64ShapeDirectUgetChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 HTuple UInt64 shape direct uget [Buffer Float]" 64 (fun token => pure (inner3HTupleUInt64ShapeDirectUgetChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 Vector range" 64 (fun token => pure (inner3VectorRangeChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 Vector range [Buffer Float]" 64 (fun token => pure (inner3VectorRangeChecksumBuf bufTA bufTB hbufTA hbufTB token))
  timeRun "dense inner3 Vector enum range" 64 (fun token => pure (inner3VectorEnumRangeChecksum tensorA tensorB htensorA htensorB token))
  timeRun "dense inner3 Vector enum range [Buffer Float]" 64 (fun token => pure (inner3VectorEnumRangeChecksumBuf bufTA bufTB hbufTA hbufTB token))

end Benchmarks.FloatArrayTensorBenchmark

unsafe def main : IO Unit :=
  Benchmarks.FloatArrayTensorBenchmark.run
