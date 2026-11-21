module

public import NumLean.Scalar.Integers
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Tensor.IndirectLemmas
public import Tests.Tensor.Ragged
public meta import NumLean.Tensor.IndirectLemmas
public meta import NumLean.Scalar.Integers

/-!
# `Ragged.segmentFold`

The fold of every segment of a ragged tensor, in stored order and with the accumulator on the left, on small cases:
empty segments, offsets tables of 32-bit and 64-bit storage (`IndexArray.ofBuffer`, no copy) and of the storage that
`IndexArray.ofArray` chooses, a fold that is not commutative (so the order and the side of the accumulator show), and
the segment sum law at `ℝ` (`Tensor.Lemmas.Ragged.getElem_segmentFold_add_eq_sum`).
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

end Tests.RaggedProducts
