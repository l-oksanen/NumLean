module

public import NumLean.Scalar.Integers
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Float64.Storage
public import NumLean.Tensor.IndirectLemmas
public import Tests.Tensor.Ragged
public meta import NumLean.Tensor.IndirectLemmas
public meta import NumLean.Scalar.Integers
public meta import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float64.Storage

/-!
# `Ragged.segmentFold` and `Ragged.segmentGatherDot`

The fold of every segment of a ragged tensor, in stored order and with the accumulator on the left, on small cases:
empty segments, offsets tables of 32-bit and 64-bit storage (`IndexArray.ofBuffer`, no copy) and of the storage that
`IndexArray.ofArray` chooses, a fold that is not commutative (so the order and the side of the accumulator show), and
the segment sum law at `ℝ` (`Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum`).

The segmented reduction with a gathered operand at `Float64`, run by its fused kernel, against its fold law
(`Tensor.Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment`) bit for bit: offsets and index tables of 32-bit and
64-bit words and of the storage `IndexArray.ofArray` chooses, empty segments, repeated indices, and values whose sum
depends on the order of the additions.
-/

@[expose] public section

open NumLean NumLean.Tensor

namespace Tests.RaggedProducts

/-- The values `1, 2, 3, 4, 5`. -/
def values : Tensor UInt64 (Fin 5) := Tensor.ofFn fun i => (i.1 + 1).toUInt64

/-- The offsets `[0, 2) [2, 2) [2, 5)` in 32-bit words, 64-bit words and the storage `IndexArray.ofArray` chooses. -/
def offsets32 : IndexArray (3 + 1) :=
  IndexArray.ofBuffer (Buffer.ofArray (#[0, 2, 2, 5].map Nat.toUInt32)) (by simp)

def offsets64 : IndexArray (3 + 1) :=
  IndexArray.ofBuffer (Buffer.ofArray (#[0, 2, 2, 5].map Nat.toUInt64)) (by simp)

def offsetsArray : IndexArray (3 + 1) := IndexArray.ofArray #[0, 2, 2, 5]

/-- The entries of a tensor as a list. -/
def toList {n : Nat} (xs : Tensor UInt64 (Fin n)) : List UInt64 := List.ofFn fun i : Fin n => xs[i]

/-- `segmentFold init f` of the values cut at `offsets`, as a list; `none` if the offsets are rejected. -/
def foldList {nSegments nValues : Nat} (values : Tensor UInt64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (init : UInt64) (f : UInt64 → UInt64 → UInt64) :
    Option (List UInt64) :=
  (Tensor.Ragged.mk? values offsets).map fun xs => toList (xs.segmentFold init f)

-- The sums of the segments, an empty one giving the start value.
#guard foldList values offsets32 0 (· + ·) == some [3, 0, 12]
#guard foldList values offsets64 0 (· + ·) == some [3, 0, 12]
#guard foldList values offsetsArray 0 (· + ·) == some [3, 0, 12]

-- The start value is the entry of an empty segment and the start of the others.
#guard foldList values offsets32 100 (· + ·) == some [103, 100, 112]

-- The values are visited in increasing position, with the accumulator on the left: `((7 · 10 + 3) · 10 + 4) · 10 + 5`
-- for the segment `[3, 4, 5]`.
#guard foldList values offsets32 7 (fun acc v => acc * 10 + v) == some [712, 7, 7345]
#guard foldList values offsets64 7 (fun acc v => acc * 10 + v) == some [712, 7, 7345]
#guard foldList values offsetsArray 7 (fun acc v => acc * 10 + v) == some [712, 7, 7345]

/-- Only empty segments. -/
def emptyValues : Tensor UInt64 (Fin 0) := Tensor.ofFn fun i => i.elim0

#guard foldList emptyValues (IndexArray.ofArray #[0, 0, 0] : IndexArray (2 + 1)) 5 (· + ·) == some [5, 5]

-- A single segment of all the values.
#guard foldList values (IndexArray.ofArray #[0, 5] : IndexArray (1 + 1)) 0 (· + ·) == some [15]

-- No segment (and so no value).
#guard foldList emptyValues (IndexArray.ofArray #[0] : IndexArray (0 + 1)) 0 (· + ·) == some []

-- The first offset is not `0`: rejected.
#guard foldList values (IndexArray.ofArray #[5] : IndexArray (0 + 1)) 0 (· + ·) == none

-- Offsets that are not valid give no ragged tensor, so no fold.
#guard foldList values (IndexArray.ofArray #[0, 4, 3] : IndexArray (2 + 1)) 0 (· + ·) == none

/-- The segment sum law at `ℝ`: the sum of the third segment of `Tests.Ragged.ragged` is `2 + 3 + 4`. -/
example : (Tests.Ragged.ragged.segmentFold (0 : ℝ) (· + ·))[(2 : Fin 3)] = 9 := by
  rw [Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum]
  have h : (Finset.univ.filter fun k : Fin 5 => Tests.Ragged.ragged.offsets.segmentOf k = 2) =
      {2, 3, 4} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Tensor.Lemmas.Offsets.segmentOf_eq_iff,
      Finset.mem_insert, Finset.mem_singleton]
    simp [Tensor.Offsets.start, Tensor.Offsets.finish, Fin.ext_iff]
    omega
  rw [h]
  simp [Tests.Ragged.values]
  norm_num

/-! ### `segmentGatherDot` at `Float64` -/

/-- The values `1, 2, …, 6` and, for the order of the additions, `1e16` and `1`s. -/
def fvalues : Tensor Float64 (Fin 6) := Tensor.ofFn fun i => (i.1 + 1).toFloat

def bigValues : Tensor Float64 (Fin 6) := Tensor.ofFn fun i => if i.1 = 2 then 1e16 else 1

/-- The operand `x = [10, 20, 30, 40]`. -/
def fx : Tensor Float64 (Fin 4) := Tensor.ofFn fun i => ((i.1 + 1) * 10).toFloat

/-- The offsets `[0, 2) [2, 2) [2, 6) [6, 6)`, in 32-bit words, 64-bit words and the storage `IndexArray.ofArray`
chooses. -/
def foffsets32 : IndexArray (4 + 1) :=
  IndexArray.ofBuffer (Buffer.ofArray (#[0, 2, 2, 6, 6].map Nat.toUInt32)) (by simp)

def foffsets64 : IndexArray (4 + 1) :=
  IndexArray.ofBuffer (Buffer.ofArray (#[0, 2, 2, 6, 6].map Nat.toUInt64)) (by simp)

def foffsetsArray : IndexArray (4 + 1) := IndexArray.ofArray #[0, 2, 2, 6, 6]

/-- The index table `[3, 0, 1, 1, 3, 1]` (the index `1` three times, `3` twice), in 32-bit words, 64-bit words and the
storage `IndexArray.ofArray` chooses. -/
def table32 : IndexArray 6 := IndexArray.ofBuffer (Buffer.ofArray (#[3, 0, 1, 1, 3, 1].map Nat.toUInt32)) (by simp)

def table64 : IndexArray 6 := IndexArray.ofBuffer (Buffer.ofArray (#[3, 0, 1, 1, 3, 1].map Nat.toUInt64)) (by simp)

def tableArray : IndexArray 6 := IndexArray.ofArray #[3, 0, 1, 1, 3, 1]

/-- The bits of the entries of a `Float64` tensor. -/
def bits {n : Nat} (y : Tensor Float64 (Fin n)) : List UInt64 := List.ofFn fun i : Fin n => y[i].toBits

/-- The bits of `segmentGatherDot` (the kernel) and of its fold law (the fold computed from its definition), or
`none` if the offsets or the table are rejected. -/
def dotBits {nSegments nValues n : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (x : Tensor Float64 (Fin n)) :
    Option (List UInt64 × List UInt64) :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map =>
    some (bits (xs.segmentGatherDot map x),
      List.ofFn fun s : Fin nSegments =>
        (xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k] * x[map.get k]).toBits)
  | _, _ => none

/-- The kernel agrees with the fold law bit for bit. -/
def agrees {nSegments nValues n : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (x : Tensor Float64 (Fin n)) : Bool :=
  match dotBits values offsets table x with
  | some (a, b) => a == b
  | none => false

/-- The entries of `segmentGatherDot`, or `[]` if the offsets or the table are rejected. -/
def dotList {nSegments nValues n : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (x : Tensor Float64 (Fin n)) :
    List Float64 :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map => List.ofFn fun s : Fin nSegments => (xs.segmentGatherDot map x)[s]
  | _, _ => []

-- Every pair of widths of the two tables: the kernel is the fold law, bit for bit.
#guard agrees fvalues foffsets32 table32 fx
#guard agrees fvalues foffsets32 table64 fx
#guard agrees fvalues foffsets32 tableArray fx
#guard agrees fvalues foffsets64 table32 fx
#guard agrees fvalues foffsets64 table64 fx
#guard agrees fvalues foffsets64 tableArray fx
#guard agrees fvalues foffsetsArray table32 fx
#guard agrees fvalues foffsetsArray table64 fx
#guard agrees fvalues foffsetsArray tableArray fx

-- The values: `1 * 40 + 2 * 10`, an empty segment, `3 * 20 + 4 * 20 + 5 * 40 + 6 * 20` with the repeated indices,
-- and a trailing empty segment.
#guard dotList fvalues foffsets32 table32 fx == [60, 0, 460, 0]
#guard dotList fvalues foffsets64 table64 fx == [60, 0, 460, 0]
#guard dotList fvalues foffsetsArray tableArray fx == [60, 0, 460, 0]

-- The order of the additions: in the segment `[2, 6)` the products are `1e16 * 20`, then `20`, `40`, `20`, added in
-- increasing position from `0`; the kernel and the fold agree bit for bit at every width.
#guard agrees bigValues foffsets32 table32 fx
#guard agrees bigValues foffsets64 table64 fx
#guard agrees bigValues foffsetsArray tableArray fx
-- In order the sum of the segment `[2, 6)` rounds up three times (the spacing of the floats near `2e17` is `32`):
-- `2e17 + 96`, where the exact sum is `2e17 + 80`.
#guard dotList bigValues foffsets32 table32 fx == [50, 0, 200000000000000096, 0]
#guard dotList bigValues foffsets64 table64 fx == [50, 0, 200000000000000096, 0]

-- Only empty segments, and no segment.
#guard agrees (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0, 0, 0] : IndexArray (2 + 1)) (IndexArray.ofArray #[] : IndexArray 0) fx
#guard dotList (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0, 0, 0] : IndexArray (2 + 1)) (IndexArray.ofArray #[] : IndexArray 0) fx == [0, 0]
#guard dotList (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0] : IndexArray (0 + 1)) (IndexArray.ofArray #[] : IndexArray 0) fx == []

-- An index table with an entry out of the range of `x` is not a lookup map.
#guard dotBits fvalues foffsets32 (IndexArray.ofArray #[3, 0, 1, 1, 4, 1] : IndexArray 6) fx == none

end Tests.RaggedProducts
