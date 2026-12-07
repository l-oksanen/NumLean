/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
# `Ragged.segmentFold`, `Ragged.segmentGatherDot`, `Ragged.scatterAddScaled` and their row-block forms

The fold of every segment of a ragged tensor, in stored order and with the accumulator on the left, on small cases:
empty segments, offsets tables of 32-bit and 64-bit storage (`IndexArray.ofBuffer`, no copy) and of the storage that
`IndexArray.ofArray` chooses, a fold that is not commutative (so the order and the side of the accumulator show), and
the segment sum law at `ℝ` (`Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum`).

The segmented reduction with a gathered operand at `Float64`, run by its fused kernel, against its fold law
(`Tensor.Lemmas.Ragged.getElem_segmentGatherDot_eq_foldSegment`) bit for bit: offsets and index tables of 32-bit and
64-bit words and of the storage `IndexArray.ofArray` chooses, empty segments, repeated indices, and values whose sum
depends on the order of the additions.

The scaled scatter-add at `Float64`, run by its fused kernel, against its fold law
(`Tensor.Lemmas.Ragged.getElem_scatterAddScaled_eq_foldl`) bit for bit at every pair of widths of the offsets and of
the index table: targets that repeat across segments and inside one, a non-zero `dst`, empty segments, values whose sum
depends on the order of the additions, and a `dst` that is updated in place when it is exclusive.

The row-block forms `Ragged.segmentGatherRowsDot` and `Ragged.scatterAddScaledRows` at `Float64`, with a block width `w = 1`
(the scalar forms: the same values) and `w = 3`, run by their fused kernels, against their fold laws
(`Tensor.Lemmas.Ragged.getElem_segmentGatherRowsDot_eq_foldSegment`, `getElem_scatterAddScaledRows_eq_foldl`) bit for bit at
every pair of widths of the offsets and of the table, with a non-zero `dst` that is updated in place when it is exclusive.

The sum laws of the five operations are applied as `example`s at `ℝ` and checked at run time at `UInt64` on all nine
pairs of widths (section `The sum laws`); `segmentFold` is also checked against its fold law at `Float64`.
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

/-! ### `scatterAddScaled` at `Float64` -/

/-- The scales of the four segments (those of the empty segments are not used). -/
def fscale : Tensor Float64 (Fin 4) := Tensor.ofFn fun i => #[2, 100, 10, 7][i.1]!

/-- A non-zero start `[1000, 2000, 3000, 4000]` of the result. -/
def fdst : Tensor Float64 (Fin 4) := Tensor.ofFn fun i => ((i.1 + 1) * 1000).toFloat

/-- A start with `0` at the entry `1`, where the large value of `bigValues` is added first. -/
def zeroDst : Tensor Float64 (Fin 4) := Tensor.ofFn fun i => if i.1 = 1 then 0 else ((i.1 + 1) * 1000).toFloat

/-- The bits of `scatterAddScaled` (the kernel) and of its fold law (the fold computed from its definition), or `none`
if the offsets or the table are rejected. -/
def scatterBits {nSegments nValues n : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (scale : Tensor Float64 (Fin nSegments))
    (dst : Tensor Float64 (Fin n)) : Option (List UInt64 × List UInt64) :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map =>
    some (bits (xs.scatterAddScaled map scale dst),
      List.ofFn fun i : Fin n =>
        (Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
          if map.get k = i then acc' + xs.values[k] * scale[s] else acc') dst[i]).toBits)
  | _, _ => none

/-- The kernel agrees with the fold law bit for bit. -/
def scatterAgrees {nSegments nValues n : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (scale : Tensor Float64 (Fin nSegments))
    (dst : Tensor Float64 (Fin n)) : Bool :=
  match scatterBits values offsets table scale dst with
  | some (a, b) => a == b
  | none => false

/-- The entries of `scatterAddScaled`, or `[]` if the offsets or the table are rejected. -/
def scatterList {nSegments nValues n : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (scale : Tensor Float64 (Fin nSegments))
    (dst : Tensor Float64 (Fin n)) : List Float64 :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map => List.ofFn fun i : Fin n => (xs.scatterAddScaled map scale dst)[i]
  | _, _ => []

-- Every pair of widths of the two tables: the kernel is the fold law, bit for bit.
#guard scatterAgrees fvalues foffsets32 table32 fscale fdst
#guard scatterAgrees fvalues foffsets32 table64 fscale fdst
#guard scatterAgrees fvalues foffsets32 tableArray fscale fdst
#guard scatterAgrees fvalues foffsets64 table32 fscale fdst
#guard scatterAgrees fvalues foffsets64 table64 fscale fdst
#guard scatterAgrees fvalues foffsets64 tableArray fscale fdst
#guard scatterAgrees fvalues foffsetsArray table32 fscale fdst
#guard scatterAgrees fvalues foffsetsArray table64 fscale fdst
#guard scatterAgrees fvalues foffsetsArray tableArray fscale fdst

-- The values, from `dst = [1000, 2000, 3000, 4000]` and the scales `[2, 100, 10, 7]`. The segments `[0, 2)` and `[2, 6)`
-- hold the positions `0, 1` (entries `3, 0`) and `2, 3, 4, 5` (entries `1, 1, 3, 1`), so the entry `3` is added to in
-- two segments and the entry `1` three times in one: `1004` (`2 * 2`), `2130` (`3 * 10 + 4 * 10 + 6 * 10`), `3000`
-- (never a target), `4052` (`1 * 2 + 5 * 10`). The empty segments `[2, 2)` and `[6, 6)` add nothing.
#guard scatterList fvalues foffsets32 table32 fscale fdst == [1004, 2130, 3000, 4052]
#guard scatterList fvalues foffsets64 table64 fscale fdst == [1004, 2130, 3000, 4052]
#guard scatterList fvalues foffsetsArray tableArray fscale fdst == [1004, 2130, 3000, 4052]

-- The order of the additions: into the entry `1` the products are `1e16 * 10`, then `1 * 10`, `1 * 10`, from `0`. In
-- order the sum rounds up twice (the spacing of the floats near `1e17` is `16`): `1e17 + 32`, where the exact sum is
-- `1e17 + 20`.
#guard scatterAgrees bigValues foffsets32 table32 fscale zeroDst
#guard scatterAgrees bigValues foffsets64 table64 fscale zeroDst
#guard scatterAgrees bigValues foffsetsArray tableArray fscale zeroDst
#guard (scatterList bigValues foffsets32 table32 fscale zeroDst)[1]! == 1e17 + 32
#guard (scatterList bigValues foffsets64 table64 fscale zeroDst)[1]! == 1e17 + 32

-- Only empty segments: `dst` is unchanged. No segment: likewise.
#guard scatterList (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0, 0, 0] : IndexArray (2 + 1)) (IndexArray.ofArray #[] : IndexArray 0)
  (Tensor.ofFn fun i : Fin 2 => (i.1 + 1).toFloat) fdst == [1000, 2000, 3000, 4000]
#guard scatterList (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0] : IndexArray (0 + 1)) (IndexArray.ofArray #[] : IndexArray 0)
  (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0)) fdst == [1000, 2000, 3000, 4000]

-- An index table with an entry out of the range of `dst` is not a lookup map.
#guard scatterBits fvalues foffsets32 (IndexArray.ofArray #[3, 0, 1, 1, 4, 1] : IndexArray 6) fscale fdst == none

/-! #### In place

An exclusive `dst` is updated in place: the data of the result is the data of `dst`. `dst` is built at run time, so
that it is not a shared constant, and read once, by the call. -/

/-- Fails unless `a` and `b` are the same object exactly when `expected`. -/
unsafe def checkSame {α : Type} (msg : String) (expected : Bool) (a b : α) : IO Unit :=
  unless (ptrAddrUnsafe a == ptrAddrUnsafe b) == expected do throw (IO.userError msg)

/-- The scatter-add into an exclusive `dst` reuses its data, whatever the widths of the offsets and of the table. -/
unsafe def inPlace (what : String) (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : IO Unit := do
  let seed := (← IO.monoNanosNow) % 2
  match Tensor.Ragged.mk? fvalues offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    let dst : Tensor Float64 (Fin 4) := Tensor.ofFn fun i => ((i.1 + 1) * 1000 + seed).toFloat
    let before := ptrAddrUnsafe dst.data
    let out := xs.scatterAddScaled map fscale dst
    unless before == ptrAddrUnsafe out.data do
      throw (IO.userError s!"scatterAddScaled did not update an exclusive dst in place: {what}")
  | _, _ => throw (IO.userError s!"scatterAddScaled in place: rejected: {what}")

#eval inPlace "32-bit words" foffsets32 table32
#eval inPlace "64-bit words" foffsets64 table64
#eval inPlace "ofArray" foffsetsArray tableArray

-- A shared `dst` is not changed: the result is a copy.
unsafe def sharedKept : IO Unit := do
  let seed := (← IO.monoNanosNow) % 2
  match Tensor.Ragged.mk? fvalues foffsets32, Tensor.LookupMap.mk? 4 table32 with
  | some xs, some map =>
    let dst : Tensor Float64 (Fin 4) := Tensor.ofFn fun i => ((i.1 + 1) * 1000 + seed).toFloat
    let out := xs.scatterAddScaled map fscale dst
    unless dst[(0 : Fin 4)] == (1000 + seed).toFloat && out[(0 : Fin 4)] == (1004 + seed).toFloat do
      throw (IO.userError "scatterAddScaled changed a shared dst")
  | _, _ => throw (IO.userError "scatterAddScaled shared: rejected")

#eval sharedKept

/-! ### The row-block forms at `Float64`, `w = 1` and `w = 3` -/

/-- The dense operand with `4` rows and `w` columns, entry `(j, l)` equal to `(j + 1) * 10 + l`. -/
def fB (w : Nat) : Tensor Float64 (Fin 4 × Fin w) := Tensor.ofFn fun jl => ((jl.1.1 + 1) * 10 + jl.2.1).toFloat

/-- The scales of the four segments, entry `(s, l)` equal to `#[2, 100, 10, 7][s] + l`. -/
def fScaleRows (w : Nat) : Tensor Float64 (Fin 4 × Fin w) :=
  Tensor.ofFn fun sl => #[(2 : Float64), 100, 10, 7][sl.1.1]! + sl.2.1.toFloat

/-- A non-zero start with `4` rows and `w` columns, entry `(i, l)` equal to `(i + 1) * 1000 + l`. -/
def fDstRows (w : Nat) : Tensor Float64 (Fin 4 × Fin w) := Tensor.ofFn fun il => ((il.1.1 + 1) * 1000 + il.2.1).toFloat

/-- The entries of a matrix, row by row. -/
def rowsList {a w : Nat} (t : Tensor Float64 (Fin a × Fin w)) : List (List Float64) :=
  List.ofFn fun i : Fin a => List.ofFn fun l : Fin w => t[i, l]

/-- The bits of a matrix, row by row. -/
def rowsBits {a w : Nat} (t : Tensor Float64 (Fin a × Fin w)) : List (List UInt64) :=
  List.ofFn fun i : Fin a => List.ofFn fun l : Fin w => t[i, l].toBits

/-- The bits of `segmentGatherRowsDot` (the kernel) and of its fold law (computed from the definition), or `none` if the
offsets or the table are rejected. -/
def gatherRowsBits {nSegments nValues n w : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (B : Tensor Float64 (Fin n × Fin w)) :
    Option (List (List UInt64) × List (List UInt64)) :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map =>
    some (rowsBits (xs.segmentGatherRowsDot map B),
      List.ofFn fun s : Fin nSegments => List.ofFn fun l : Fin w =>
        (xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k] * B[map.get k, l]).toBits)
  | _, _ => none

/-- The bits of `scatterAddScaledRows` (the kernel) and of its fold law, or `none` if the offsets or the table are
rejected. -/
def scatterRowsBits {nSegments nValues n w : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (scale : Tensor Float64 (Fin nSegments × Fin w))
    (dst : Tensor Float64 (Fin n × Fin w)) : Option (List (List UInt64) × List (List UInt64)) :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map =>
    some (rowsBits (xs.scatterAddScaledRows map scale dst),
      List.ofFn fun i : Fin n => List.ofFn fun l : Fin w =>
        (Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
          if map.get k = i then acc' + xs.values[k] * scale[s, l] else acc') (dst[i, l])).toBits)
  | _, _ => none

/-- The kernel agrees with the fold law bit for bit. -/
def gatherRowsAgrees {nSegments nValues n w : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (B : Tensor Float64 (Fin n × Fin w)) : Bool :=
  match gatherRowsBits values offsets table B with
  | some (a, b) => a == b
  | none => false

/-- The kernel agrees with the fold law bit for bit. -/
def scatterRowsAgrees {nSegments nValues n w : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues)
    (scale : Tensor Float64 (Fin nSegments × Fin w)) (dst : Tensor Float64 (Fin n × Fin w)) : Bool :=
  match scatterRowsBits values offsets table scale dst with
  | some (a, b) => a == b
  | none => false

/-- The entries of `segmentGatherRowsDot`, or `[]` if the offsets or the table are rejected. -/
def gatherRowsList {nSegments nValues n w : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues) (B : Tensor Float64 (Fin n × Fin w)) :
    List (List Float64) :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map => rowsList (xs.segmentGatherRowsDot map B)
  | _, _ => []

/-- The entries of `scatterAddScaledRows`, or `[]` if the offsets or the table are rejected. -/
def scatterRowsList {nSegments nValues n w : Nat} (values : Tensor Float64 (Fin nValues))
    (offsets : IndexArray (nSegments + 1)) (table : IndexArray nValues)
    (scale : Tensor Float64 (Fin nSegments × Fin w)) (dst : Tensor Float64 (Fin n × Fin w)) : List (List Float64) :=
  match Tensor.Ragged.mk? values offsets, Tensor.LookupMap.mk? n table with
  | some xs, some map => rowsList (xs.scatterAddScaledRows map scale dst)
  | _, _ => []

-- Every pair of widths of the two tables, at both block widths: the kernel is the fold law, bit for bit.
#guard gatherRowsAgrees fvalues foffsets32 table32 (fB 1)
#guard gatherRowsAgrees fvalues foffsets32 table64 (fB 1)
#guard gatherRowsAgrees fvalues foffsets32 tableArray (fB 1)
#guard gatherRowsAgrees fvalues foffsets64 table32 (fB 1)
#guard gatherRowsAgrees fvalues foffsets64 table64 (fB 1)
#guard gatherRowsAgrees fvalues foffsets64 tableArray (fB 1)
#guard gatherRowsAgrees fvalues foffsetsArray table32 (fB 1)
#guard gatherRowsAgrees fvalues foffsetsArray table64 (fB 1)
#guard gatherRowsAgrees fvalues foffsetsArray tableArray (fB 1)
#guard gatherRowsAgrees fvalues foffsets32 table32 (fB 3)
#guard gatherRowsAgrees fvalues foffsets32 table64 (fB 3)
#guard gatherRowsAgrees fvalues foffsets32 tableArray (fB 3)
#guard gatherRowsAgrees fvalues foffsets64 table32 (fB 3)
#guard gatherRowsAgrees fvalues foffsets64 table64 (fB 3)
#guard gatherRowsAgrees fvalues foffsets64 tableArray (fB 3)
#guard gatherRowsAgrees fvalues foffsetsArray table32 (fB 3)
#guard gatherRowsAgrees fvalues foffsetsArray table64 (fB 3)
#guard gatherRowsAgrees fvalues foffsetsArray tableArray (fB 3)
#guard scatterRowsAgrees fvalues foffsets32 table32 (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsets32 table64 (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsets32 tableArray (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsets64 table32 (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsets64 table64 (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsets64 tableArray (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsetsArray table32 (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsetsArray table64 (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsetsArray tableArray (fScaleRows 1) (fDstRows 1)
#guard scatterRowsAgrees fvalues foffsets32 table32 (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsets32 table64 (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsets32 tableArray (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsets64 table32 (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsets64 table64 (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsets64 tableArray (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsetsArray table32 (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsetsArray table64 (fScaleRows 3) (fDstRows 3)
#guard scatterRowsAgrees fvalues foffsetsArray tableArray (fScaleRows 3) (fDstRows 3)

-- The values at `w = 1` are those of the scalar forms (`[60, 0, 460, 0]`, `[1004, 2130, 3000, 4052]`).
#guard gatherRowsList fvalues foffsets32 table32 (fB 1) == [[60], [0], [460], [0]]
#guard gatherRowsList fvalues foffsets64 table64 (fB 1) == [[60], [0], [460], [0]]
#guard scatterRowsList fvalues foffsets32 table32 (fScaleRows 1) (fDstRows 1) == [[1004], [2130], [3000], [4052]]
#guard scatterRowsList fvalues foffsets64 table64 (fScaleRows 1) (fDstRows 1) == [[1004], [2130], [3000], [4052]]

-- At `w = 3` the column `l` adds `l` times the sum of the values of the segment (`3`, `18`) to the gather: `60 + 3 l`,
-- `460 + 18 l`; and the scatter adds `l` to every entry of `dst` and to every scale: `1004 + 3 l`, `2130 + 14 l`,
-- `3000 + l`, `4052 + 7 l`.
#guard gatherRowsList fvalues foffsets32 table32 (fB 3) ==
  [[60, 63, 66], [0, 0, 0], [460, 478, 496], [0, 0, 0]]
#guard gatherRowsList fvalues foffsetsArray tableArray (fB 3) ==
  [[60, 63, 66], [0, 0, 0], [460, 478, 496], [0, 0, 0]]
#guard scatterRowsList fvalues foffsets32 table32 (fScaleRows 3) (fDstRows 3) ==
  [[1004, 1007, 1010], [2130, 2144, 2158], [3000, 3001, 3002], [4052, 4059, 4066]]
#guard scatterRowsList fvalues foffsets64 table64 (fScaleRows 3) (fDstRows 3) ==
  [[1004, 1007, 1010], [2130, 2144, 2158], [3000, 3001, 3002], [4052, 4059, 4066]]
#guard scatterRowsList fvalues foffsetsArray tableArray (fScaleRows 3) (fDstRows 3) ==
  [[1004, 1007, 1010], [2130, 2144, 2158], [3000, 3001, 3002], [4052, 4059, 4066]]

-- The order of the additions, at `w = 3`: the large value of `bigValues` enters the segment `[2, 6)` first, so the
-- fold law and the kernel agree bit for bit, and the entry `(1, 0)` of the scatter, from `0`, is `1e17 + 32`.
#guard gatherRowsAgrees bigValues foffsets32 table32 (fB 3)
/-- A start with `0` in the row `1`, where the large value of `bigValues` is added first. -/
def zeroDstRows : Tensor Float64 (Fin 4 × Fin 3) :=
  Tensor.ofFn fun il => if il.1.1 = 1 then 0 else ((il.1.1 + 1) * 1000 + il.2.1).toFloat

#guard scatterRowsAgrees bigValues foffsets32 table32 (fScaleRows 3) zeroDstRows
#guard ((scatterRowsList bigValues foffsets64 table64 (fScaleRows 3) zeroDstRows)[1]!)[0]! == 1e17 + 32

-- Only empty segments: `dst` is unchanged, the gather is `0`.
#guard scatterRowsList (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0, 0, 0] : IndexArray (2 + 1)) (IndexArray.ofArray #[] : IndexArray 0)
  (Tensor.ofFn fun _ : Fin 2 × Fin 3 => 1) (fDstRows 3) ==
  [[1000, 1001, 1002], [2000, 2001, 2002], [3000, 3001, 3002], [4000, 4001, 4002]]
#guard gatherRowsList (Tensor.ofFn fun i : Fin 0 => i.elim0 : Tensor Float64 (Fin 0))
  (IndexArray.ofArray #[0, 0, 0] : IndexArray (2 + 1)) (IndexArray.ofArray #[] : IndexArray 0) (fB 3) ==
  [[0, 0, 0], [0, 0, 0]]

-- An index table with an entry out of the range of the operand is not a lookup map.
#guard gatherRowsBits fvalues foffsets32 (IndexArray.ofArray #[3, 0, 1, 1, 4, 1] : IndexArray 6) (fB 3) == none
#guard scatterRowsBits fvalues foffsets32 (IndexArray.ofArray #[3, 0, 1, 1, 4, 1] : IndexArray 6) (fScaleRows 3)
  (fDstRows 3) == none

/-! #### In place

An exclusive `dst` of the row-block scatter is updated in place. -/

/-- The scatter-add of the scaled rows into an exclusive `dst` reuses its data, whatever the widths of the offsets and of
the table. -/
unsafe def inPlaceRows (what : String) (w : Nat) (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : IO Unit := do
  let seed := (← IO.monoNanosNow) % 2
  match w with
  | 3 =>
    match Tensor.Ragged.mk? fvalues offsets, Tensor.LookupMap.mk? 4 table with
    | some xs, some map =>
      let dst : Tensor Float64 (Fin 4 × Fin 3) := Tensor.ofFn fun il => ((il.1.1 + 1) * 1000 + il.2.1 + seed).toFloat
      let before := ptrAddrUnsafe dst.data
      let out := xs.scatterAddScaledRows map (fScaleRows 3) dst
      unless before == ptrAddrUnsafe out.data do
        throw (IO.userError s!"scatterAddScaledRows did not update an exclusive dst in place: {what}")
    | _, _ => throw (IO.userError s!"scatterAddScaledRows in place: rejected: {what}")
  | _ => throw (IO.userError "inPlaceRows: only w = 3")

#eval inPlaceRows "32-bit words" 3 foffsets32 table32
#eval inPlaceRows "64-bit words" 3 foffsets64 table64
#eval inPlaceRows "ofArray" 3 foffsetsArray tableArray

/-! ### The sum laws

Every operation is checked against its sum law (`getElem_segmentFold_add_eq_sum`, `getElem_segmentGatherDot`,
`getElem_scatterAddScaled`, `getElem_segmentGatherRowsDot`, `getElem_scatterAddScaledRows` of
`Tensor.Lemmas.Ragged`) in two ways. The laws are applied as `example`s at `ℝ`, where they are stated. And the kernels
are run at `UInt64`, whose addition is exact and commutative (it wraps), on the offsets and the tables of all three
storages (32-bit words, 64-bit words and `IndexArray.ofArray`, nine pairs), and compared with the sum of the law,
taken over the positions of the segment (`segmentOf`) or the positions that hit the target, with an empty segment at
the start, in the middle and at the end and the targets `1` (three times) and `3` (twice) repeated. -/

/-- The six values `1, 4, …, 16`, the operand `x`, the scales of the segments and the start of the result. -/
def zvalues : Tensor UInt64 (Fin 6) := Tensor.ofFn fun i => (i.1 * 3 + 1).toUInt64

def zx : Tensor UInt64 (Fin 4) := Tensor.ofFn fun j => (j.1 * 5 + 2).toUInt64

def zscale : Tensor UInt64 (Fin 4) := Tensor.ofFn fun s => (s.1 * 11 + 3).toUInt64

def zdst : Tensor UInt64 (Fin 4) := Tensor.ofFn fun i => (i.1 * 1000 + 7).toUInt64

/-- The dense matrices of the row forms, `w = 3`: the gathered `B`, the scales of the segments and the start of the
result. -/
def zB : Tensor UInt64 (Fin 4 × Fin 3) := Tensor.ofFn fun jl => (jl.1.1 * 7 + jl.2.1 * 3 + 1).toUInt64

def zScaleRows : Tensor UInt64 (Fin 4 × Fin 3) := Tensor.ofFn fun sl => (sl.1.1 * 5 + sl.2.1 * 13 + 2).toUInt64

def zDstRows : Tensor UInt64 (Fin 4 × Fin 3) := Tensor.ofFn fun il => (il.1.1 * 100 + il.2.1 + 9).toUInt64

/-- The sum of `f k` over the positions `k` of `ps`, from `0`. -/
def sumOver (ps : List (Fin 6)) (f : Fin 6 → UInt64) : UInt64 := ps.foldl (fun a k => a + f k) 0

/-- Every operation equals its sum law on the offsets and the table: the sums over the positions of the segment
(`segmentOf k = s`) or over the positions with the target (`map.get k = i`). -/
def sumLawsHold (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Bool :=
  match Tensor.Ragged.mk? zvalues offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    let inSegment (s : Fin 4) := (List.finRange 6).filter fun k => xs.offsets.segmentOf k == s
    let hits (i : Fin 4) := (List.finRange 6).filter fun k => map.get k == i
    (List.finRange 4).all (fun s => (xs.segmentFold (0 : UInt64) (· + ·))[s] == sumOver (inSegment s) fun k => xs.values[k]) &&
    (List.finRange 4).all (fun s =>
      (xs.segmentGatherDot map zx)[s] == sumOver (inSegment s) fun k => xs.values[k] * zx[map.get k]) &&
    (List.finRange 4).all (fun i =>
      (xs.scatterAddScaled map zscale zdst)[i] ==
        zdst[i] + sumOver (hits i) fun k => xs.values[k] * zscale[xs.offsets.segmentOf k]) &&
    (List.finRange 4).all (fun s => (List.finRange 3).all fun l =>
      (xs.segmentGatherRowsDot map zB)[s, l] == sumOver (inSegment s) fun k => xs.values[k] * zB[map.get k, l]) &&
    (List.finRange 4).all (fun i => (List.finRange 3).all fun l =>
      (xs.scatterAddScaledRows map zScaleRows zDstRows)[i, l] ==
        zDstRows[i, l] + sumOver (hits i) fun k => xs.values[k] * zScaleRows[xs.offsets.segmentOf k, l])
  | _, _ => false

#guard sumLawsHold foffsets32 table32
#guard sumLawsHold foffsets32 table64
#guard sumLawsHold foffsets32 tableArray
#guard sumLawsHold foffsets64 table32
#guard sumLawsHold foffsets64 table64
#guard sumLawsHold foffsets64 tableArray
#guard sumLawsHold foffsetsArray table32
#guard sumLawsHold foffsetsArray table64
#guard sumLawsHold foffsetsArray tableArray

-- The laws themselves, applied at `ℝ`.
example (xs : Tensor.Ragged ℝ 4 6) (s : Fin 4) :
    (xs.segmentFold (0 : ℝ) (· + ·))[s] = ∑ k : Fin 6 with xs.offsets.segmentOf k = s, xs.values[k] :=
  Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum xs s

example (xs : Tensor.Ragged ℝ 4 6) (map : Tensor.LookupMap 6 4) (x : Tensor ℝ (Fin 4)) (s : Fin 4) :
    (xs.segmentGatherDot map x)[s] = ∑ k : Fin 6 with xs.offsets.segmentOf k = s, xs.values[k] * x[map.get k] :=
  Tensor.Lemmas.Ragged.getElem_segmentGatherDot xs map x s

example (xs : Tensor.Ragged ℝ 4 6) (map : Tensor.LookupMap 6 4) (scale dst : Tensor ℝ (Fin 4)) (i : Fin 4) :
    (xs.scatterAddScaled map scale dst)[i] =
      dst[i] + ∑ k : Fin 6 with map.get k = i, xs.values[k] * scale[xs.offsets.segmentOf k] :=
  Tensor.Lemmas.Ragged.getElem_scatterAddScaled xs map scale dst i

example (xs : Tensor.Ragged ℝ 4 6) (map : Tensor.LookupMap 6 4) (B : Tensor ℝ (Fin 4 × Fin 3)) (s : Fin 4)
    (l : Fin 3) :
    (xs.segmentGatherRowsDot map B)[s, l] =
      ∑ k : Fin 6 with xs.offsets.segmentOf k = s, xs.values[k] * B[map.get k, l] :=
  Tensor.Lemmas.Ragged.getElem_segmentGatherRowsDot xs map B s l

example (xs : Tensor.Ragged ℝ 4 6) (map : Tensor.LookupMap 6 4) (scale dst : Tensor ℝ (Fin 4 × Fin 3)) (i : Fin 4)
    (l : Fin 3) :
    (xs.scatterAddScaledRows map scale dst)[i, l] =
      dst[i, l] + ∑ k : Fin 6 with map.get k = i, xs.values[k] * scale[xs.offsets.segmentOf k, l] :=
  Tensor.Lemmas.Ragged.getElem_scatterAddScaledRows xs map scale dst i l

-- The fold of `segmentFold` at `Float64` against the fold computed from its definition, bit for bit, at the three
-- storages of the offsets (the fold law of `segmentFold`, `getElem_segmentFold`).
def segmentFoldAgrees (offsets : IndexArray (4 + 1)) : Bool :=
  match Tensor.Ragged.mk? fvalues offsets with
  | some xs =>
    (List.ofFn fun s : Fin 4 => ((xs.segmentFold (1.5 : Float64) (fun acc v => acc / 3 + v))[s]).toBits) ==
      List.ofFn fun s : Fin 4 =>
        (xs.offsets.foldSegment s (1.5 : Float64) fun acc k => acc / 3 + xs.values[k]).toBits
  | none => false

#guard segmentFoldAgrees foffsets32
#guard segmentFoldAgrees foffsets64
#guard segmentFoldAgrees foffsetsArray

end Tests.RaggedProducts
