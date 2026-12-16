/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor
public import NumLean.SmallTensor.RaggedLemmas
public import NumLean.Scalar.Float64.Storage
public import NumLean.Scalar.Integers
public import NumLean.Scalar.Real
public import NumLean.Scalar.Real.Storage
public import NumLean.Tensor
public meta import NumLean.SmallTensor
public meta import NumLean.Scalar.Float64.Storage
public meta import NumLean.Scalar.Integers
public meta import NumLean.Tensor

/-!
# `Tensor.Ragged.segmentGatherBlockMatVec` and `Tensor.Ragged.scatterAddBlockMatVec`

The segmented block product with a gathered operand at `Float64`, run by its kernel (the segment walk with the block
step built at a literal shape), bit for bit (`Float64.toBits`) against two references: its fold law
(`Tensor.Lemmas.Ragged.getElem_segmentGatherBlockMatVec_eq_foldSegment`, the fold computed from its statement) and a
model on lists that knows only the order of the additions (the blocks of a segment in increasing position from
`0.0`, each small product the left-associated sum of `v[a, b] * x[j][b]`, the stored scalar on the left).

The shapes are `h(3, 3)` and the non-square `h(2, 3)`. The offsets `[0, 2) [2, 2) [2, 6) [6, 6)` have two empty
segments, and the index table `[3, 0, 1, 1, 3, 1]` repeats the block `1` three times and the block `3` twice. Both
tables are in 32-bit words, 64-bit words (`IndexArray.ofBuffer`, no copy) and the storage that `IndexArray.ofArray`
chooses, in all nine pairs. The scalars are fractions (`/ 7`, `/ 3`), so the bits depend on the order of the
additions.
-/

@[expose] public section

open NumLean NumLean.Tensor

namespace Tests.RaggedBlock

/-- The scalar `(a, b)` of the block `k` of the values, and the scalar `b` of the block `j` of `x`. -/
def vf (k a b : Nat) : Float64 := (100 * k + 10 * a + b + 1).toFloat / 7

def xf (j b : Nat) : Float64 := (10 * j + b + 1).toFloat / 3

/-- The six blocks of the values at the shape `h(m, n)`, and the four blocks of `x` at `h(n)`. -/
def values33 : Tensor (SmallTensor Float64 h(3, 3)) (Fin 6) :=
  Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => vf k.1 a.1 b.1

def values23 : Tensor (SmallTensor Float64 h(2, 3)) (Fin 6) :=
  Tensor.ofFn fun k => SmallTensor.ofFn2 fun a b => vf k.1 a.1 b.1

def x3 : Tensor (SmallTensor Float64 h(3)) (Fin 4) := Tensor.ofFn fun j => SmallTensor.ofFn1 fun b => xf j.1 b.1

/-- The offsets `[0, 2) [2, 2) [2, 6) [6, 6)` in 32-bit words, 64-bit words and the storage `IndexArray.ofArray`
chooses. -/
def offsets32 : IndexArray (4 + 1) :=
  IndexArray.ofBuffer (Buffer.ofArray (#[0, 2, 2, 6, 6].map Nat.toUInt32)) (by simp)

def offsets64 : IndexArray (4 + 1) :=
  IndexArray.ofBuffer (Buffer.ofArray (#[0, 2, 2, 6, 6].map Nat.toUInt64)) (by simp)

def offsetsArray : IndexArray (4 + 1) := IndexArray.ofArray #[0, 2, 2, 6, 6]

/-- The index table `[3, 0, 1, 1, 3, 1]` in the three storages. -/
def table32 : IndexArray 6 := IndexArray.ofBuffer (Buffer.ofArray (#[3, 0, 1, 1, 3, 1].map Nat.toUInt32)) (by simp)

def table64 : IndexArray 6 := IndexArray.ofBuffer (Buffer.ofArray (#[3, 0, 1, 1, 3, 1].map Nat.toUInt64)) (by simp)

def tableArray : IndexArray 6 := IndexArray.ofArray #[3, 0, 1, 1, 3, 1]

/-- The bits of the components of a tensor of small vectors, block by block. -/
def blockBits {m nSegments : Nat} (y : Tensor (SmallTensor Float64 h(m)) (Fin nSegments)) : List UInt64 :=
  (List.ofFn fun s : Fin nSegments => List.ofFn fun a : Fin m => (y[s])[(a : ℕ)].toBits).flatten

/-- The model: block `s`, component `a`, is the sum from `0.0` over the positions `k` of the segment `s`, in increasing
position, of the left-associated sum of `vf k a b * xf (table k) b` over `b < n`. -/
def model (m n : Nat) (offsets table : List Nat) : List UInt64 :=
  ((List.range (offsets.length - 1)).map fun s => (List.range m).map fun a =>
    ((List.range' offsets[s]! (offsets[s + 1]! - offsets[s]!)).foldl (fun acc k =>
      let j := table[k]!
      acc + (List.range (n - 1)).foldl (fun t b => t + vf k a (b + 1) * xf j (b + 1)) (vf k a 0 * xf j 0))
      0).toBits).flatten

/-- The model of the offsets and the table of the tests. -/
def model33 : List UInt64 := model 3 3 [0, 2, 2, 6, 6] [3, 0, 1, 1, 3, 1]

def model23 : List UInt64 := model 2 3 [0, 2, 2, 6, 6] [3, 0, 1, 1, 3, 1]

/-- At `h(3, 3)`: the bits of the product (the kernel) and of its fold law, or `none` if a table is rejected. -/
def bits33 (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Option (List UInt64 × List UInt64) :=
  match Tensor.Ragged.mk? values33 offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    some (blockBits (xs.segmentGatherBlockMatVec map x3),
      blockBits (Tensor.ofFn fun s => xs.offsets.foldSegment s 0 fun acc k =>
        acc + xs.values[k].matVecMul x3[map.get k] : Tensor (SmallTensor Float64 h(3)) (Fin 4)))
  | _, _ => none

/-- At `h(2, 3)`, as `bits33`. -/
def bits23 (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Option (List UInt64 × List UInt64) :=
  match Tensor.Ragged.mk? values23 offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    some (blockBits (xs.segmentGatherBlockMatVec map x3),
      blockBits (Tensor.ofFn fun s => xs.offsets.foldSegment s 0 fun acc k =>
        acc + xs.values[k].matVecMul x3[map.get k] : Tensor (SmallTensor Float64 h(2)) (Fin 4)))
  | _, _ => none

/-- The product equals its fold law and the model, bit for bit. -/
def agrees (r : Option (List UInt64 × List UInt64)) (model : List UInt64) : Bool :=
  match r with
  | some (a, b) => a == b && a == model
  | none => false

-- `h(3, 3)`, every pair of storages of the offsets and of the index table.
#guard agrees (bits33 offsets32 table32) model33
#guard agrees (bits33 offsets32 table64) model33
#guard agrees (bits33 offsets32 tableArray) model33
#guard agrees (bits33 offsets64 table32) model33
#guard agrees (bits33 offsets64 table64) model33
#guard agrees (bits33 offsets64 tableArray) model33
#guard agrees (bits33 offsetsArray table32) model33
#guard agrees (bits33 offsetsArray table64) model33
#guard agrees (bits33 offsetsArray tableArray) model33

-- `h(2, 3)`, every pair of storages.
#guard agrees (bits23 offsets32 table32) model23
#guard agrees (bits23 offsets32 table64) model23
#guard agrees (bits23 offsets32 tableArray) model23
#guard agrees (bits23 offsets64 table32) model23
#guard agrees (bits23 offsets64 table64) model23
#guard agrees (bits23 offsets64 tableArray) model23
#guard agrees (bits23 offsetsArray table32) model23
#guard agrees (bits23 offsetsArray table64) model23
#guard agrees (bits23 offsetsArray tableArray) model23

-- The empty segments `1` and `3` are the zero blocks: the components `3` to `5` and `9` to `11` at `h(3, 3)`.
#guard model33.length == 12 && (model33.drop 3).take 3 == [0, 0, 0] && model33.drop 9 == [0, 0, 0]

-- An index table with an entry out of the range of `x` is not a lookup map.
#guard bits33 offsets32 (IndexArray.ofArray #[3, 0, 1, 1, 4, 1] : IndexArray 6) == none

/-! ### `scatterAddBlockMatVec`

The scaled block scatter at `Float64`, run by its kernel (the segment walk with the load and the block step built at a
literal shape, from the data of `dst`), bit for bit against its fold law
(`Tensor.Lemmas.Ragged.getElem_scatterAddBlockMatVec_eq_foldl`) and a model on lists that knows only the order of the
additions: the entry `b` of the block `j` is `dst[j][b]`, then for the segments `s` in increasing order and the positions
`k` of `s` with the table entry `j`, in increasing position, `acc + ` the left-associated sum over `a` of
`v[a, b] * scale[s][a]` (the transposed block times the block of `scale`). The same offsets and tables, at the shapes
`h(3, 3)` and `h(2, 3)`: the block `3` is added to by two segments, the block `1` three times in one segment, the block
`2` by none. An exclusive `dst` is updated in place. -/

/-- The scalar `a` of the block `s` of `scale`, and the scalar `b` of the block `j` of `dst`. -/
def sf (s a : Nat) : Float64 := (7 * s + a + 1).toFloat / 5

def df (j b : Nat) : Float64 := (13 * j + b + 1).toFloat / 11

/-- The four blocks of `scale` at `h(m)`, and the four blocks of `dst` at `h(n)`. -/
def scale3 : Tensor (SmallTensor Float64 h(3)) (Fin 4) := Tensor.ofFn fun s => SmallTensor.ofFn1 fun a => sf s.1 a.1

def scale2 : Tensor (SmallTensor Float64 h(2)) (Fin 4) := Tensor.ofFn fun s => SmallTensor.ofFn1 fun a => sf s.1 a.1

def dst3 : Tensor (SmallTensor Float64 h(3)) (Fin 4) := Tensor.ofFn fun j => SmallTensor.ofFn1 fun b => df j.1 b.1

/-- The scatter model: see the docstring of this section. -/
def scatterModel (m n nd : Nat) (offsets table : List Nat) : List UInt64 :=
  ((List.range nd).map fun j => (List.range n).map fun b =>
    ((List.range (offsets.length - 1)).foldl (fun acc s =>
      (List.range' offsets[s]! (offsets[s + 1]! - offsets[s]!)).foldl (fun acc' k =>
        if table[k]! = j then
          acc' + (List.range (m - 1)).foldl (fun t a => t + vf k (a + 1) b * sf s (a + 1)) (vf k 0 b * sf s 0)
        else acc') acc) (df j b)).toBits).flatten

def smodel33 : List UInt64 := scatterModel 3 3 4 [0, 2, 2, 6, 6] [3, 0, 1, 1, 3, 1]

def smodel23 : List UInt64 := scatterModel 2 3 4 [0, 2, 2, 6, 6] [3, 0, 1, 1, 3, 1]

/-- At `h(3, 3)`: the bits of the scatter (the kernel) and of its fold law, or `none` if a table is rejected. -/
def sbits33 (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Option (List UInt64 × List UInt64) :=
  match Tensor.Ragged.mk? values33 offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    some (blockBits (xs.scatterAddBlockMatVec map scale3 dst3),
      blockBits (Tensor.ofFn fun j => Fin.foldl 4 (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = j then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale3[s] else acc') dst3[j] :
        Tensor (SmallTensor Float64 h(3)) (Fin 4)))
  | _, _ => none

/-- At `h(2, 3)`, as `sbits33`: the blocks of `scale` are `h(2)`. -/
def sbits23 (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Option (List UInt64 × List UInt64) :=
  match Tensor.Ragged.mk? values23 offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    some (blockBits (xs.scatterAddBlockMatVec map scale2 dst3),
      blockBits (Tensor.ofFn fun j => Fin.foldl 4 (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = j then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale2[s] else acc') dst3[j] :
        Tensor (SmallTensor Float64 h(3)) (Fin 4)))
  | _, _ => none

-- `h(3, 3)`, every pair of storages of the offsets and of the index table.
#guard agrees (sbits33 offsets32 table32) smodel33
#guard agrees (sbits33 offsets32 table64) smodel33
#guard agrees (sbits33 offsets32 tableArray) smodel33
#guard agrees (sbits33 offsets64 table32) smodel33
#guard agrees (sbits33 offsets64 table64) smodel33
#guard agrees (sbits33 offsets64 tableArray) smodel33
#guard agrees (sbits33 offsetsArray table32) smodel33
#guard agrees (sbits33 offsetsArray table64) smodel33
#guard agrees (sbits33 offsetsArray tableArray) smodel33

-- `h(2, 3)`, every pair of storages.
#guard agrees (sbits23 offsets32 table32) smodel23
#guard agrees (sbits23 offsets32 table64) smodel23
#guard agrees (sbits23 offsets32 tableArray) smodel23
#guard agrees (sbits23 offsets64 table32) smodel23
#guard agrees (sbits23 offsets64 table64) smodel23
#guard agrees (sbits23 offsets64 tableArray) smodel23
#guard agrees (sbits23 offsetsArray table32) smodel23
#guard agrees (sbits23 offsetsArray table64) smodel23
#guard agrees (sbits23 offsetsArray tableArray) smodel23

-- The block `2` is no entry of the table: it is `dst[2]`, unchanged (the components `6` to `8` at `h(3, 3)`).
#guard smodel33.length == 12 && (smodel33.drop 6).take 3 == (List.range 3).map fun b => (df 2 b).toBits

-- An index table with an entry out of the range of `dst` is not a lookup map.
#guard sbits33 offsets32 (IndexArray.ofArray #[3, 0, 1, 1, 4, 1] : IndexArray 6) == none

/-- The scatter into an exclusive `dst` reuses its data, whatever the widths of the offsets and of the table. `dst` is
built at run time, so that it is not a shared constant, and read once, by the call. -/
unsafe def inPlace (what : String) (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : IO Unit := do
  let seed := (← IO.monoNanosNow) % 2
  match Tensor.Ragged.mk? values33 offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    let dst : Tensor (SmallTensor Float64 h(3)) (Fin 4) :=
      Tensor.ofFn fun j => SmallTensor.ofFn1 fun b => df j.1 b.1 + seed.toFloat
    let before := ptrAddrUnsafe dst.data
    let out := xs.scatterAddBlockMatVec map scale3 dst
    unless before == ptrAddrUnsafe out.data do
      throw (IO.userError s!"scatterAddBlockMatVec did not update an exclusive dst in place: {what}")
  | _, _ => throw (IO.userError s!"scatterAddBlockMatVec in place: rejected: {what}")

#eval inPlace "32-bit words" offsets32 table32
#eval inPlace "64-bit words" offsets64 table64
#eval inPlace "ofArray" offsetsArray tableArray

/-! ### The sum laws

Both operations against their sum laws (`Tensor.Lemmas.Ragged.getElem_segmentGatherBlockMatVec` and
`getElem_scatterAddBlockMatVec` in `SmallTensor/RaggedLemmas.lean`), in two ways. The laws are applied as `example`s at
`ℝ`, where they are stated (`[CommRing R]`). And the kernels are run at `Float64` on small integers, whose sums are
exact in any order, at the shapes `h(3, 3)` and `h(2, 3)`, on the offsets and the tables of all three storages (nine
pairs), and compared with the sum of the law, taken over the positions of the segment (`segmentOf`) or the positions
that hit the target, with two empty segments and the targets `1` (three times) and `3` (twice) repeated. -/

/-- The blocks of the values at `Float64`, of the operand, of the scales and of the start of the result. -/
def uvalues (m n : Nat) (k : Nat) : SmallTensor Float64 h(m, n) :=
  SmallTensor.ofFn2 fun a b => (100 * k + 10 * a.1 + b.1 + 1).toFloat

def ux : Tensor (SmallTensor Float64 h(3)) (Fin 4) :=
  Tensor.ofFn fun j => SmallTensor.ofFn1 fun b => (10 * j.1 + b.1 + 3).toFloat

def uscale (m : Nat) : Tensor (SmallTensor Float64 h(m)) (Fin 4) :=
  Tensor.ofFn fun s => SmallTensor.ofFn1 fun a => (7 * s.1 + a.1 + 2).toFloat

def udst : Tensor (SmallTensor Float64 h(3)) (Fin 4) :=
  Tensor.ofFn fun j => SmallTensor.ofFn1 fun b => (13 * j.1 + b.1 + 5).toFloat

/-- The components of a tensor of small vectors, block by block. -/
def comps {m a : Nat} (y : Tensor (SmallTensor Float64 h(m)) (Fin a)) : List UInt64 :=
  (List.ofFn fun s : Fin a => List.ofFn fun c : Fin m => (y[s])[(c : ℕ)].toBits).flatten

/-- The sum of `f k` over the positions `ps`, from the zero block. -/
def sumBlocks {m : Nat} (ps : List (Fin 6)) (f : Fin 6 → SmallTensor Float64 h(m)) : SmallTensor Float64 h(m) :=
  ps.foldl (fun a k => a + f k) 0

/-- Both operations equal their sum laws at the shape `h(3, 3)` on the offsets and the table. -/
def sumLaws33 (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Bool :=
  match Tensor.Ragged.mk? (Tensor.ofFn fun k : Fin 6 => uvalues 3 3 k.1) offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    let inSegment (s : Fin 4) := (List.finRange 6).filter fun k => xs.offsets.segmentOf k == s
    let hits (j : Fin 4) := (List.finRange 6).filter fun k => map.get k == j
    comps (xs.segmentGatherBlockMatVec map ux) ==
        comps (Tensor.ofFn fun s => sumBlocks (inSegment s) fun k => xs.values[k].matVecMul ux[map.get k] :
          Tensor (SmallTensor Float64 h(3)) (Fin 4)) &&
      comps (xs.scatterAddBlockMatVec map (uscale 3) udst) ==
        comps (Tensor.ofFn fun j => udst[j] + sumBlocks (hits j) fun k =>
          (SmallTensor.transpose xs.values[k]).matVecMul (uscale 3)[xs.offsets.segmentOf k] :
          Tensor (SmallTensor Float64 h(3)) (Fin 4))
  | _, _ => false

/-- The same at the non-square shape `h(2, 3)`. -/
def sumLaws23 (offsets : IndexArray (4 + 1)) (table : IndexArray 6) : Bool :=
  match Tensor.Ragged.mk? (Tensor.ofFn fun k : Fin 6 => uvalues 2 3 k.1) offsets, Tensor.LookupMap.mk? 4 table with
  | some xs, some map =>
    let inSegment (s : Fin 4) := (List.finRange 6).filter fun k => xs.offsets.segmentOf k == s
    let hits (j : Fin 4) := (List.finRange 6).filter fun k => map.get k == j
    comps (xs.segmentGatherBlockMatVec map ux) ==
        comps (Tensor.ofFn fun s => sumBlocks (inSegment s) fun k => xs.values[k].matVecMul ux[map.get k] :
          Tensor (SmallTensor Float64 h(2)) (Fin 4)) &&
      comps (xs.scatterAddBlockMatVec map (uscale 2) udst) ==
        comps (Tensor.ofFn fun j => udst[j] + sumBlocks (hits j) fun k =>
          (SmallTensor.transpose xs.values[k]).matVecMul (uscale 2)[xs.offsets.segmentOf k] :
          Tensor (SmallTensor Float64 h(3)) (Fin 4))
  | _, _ => false

#guard sumLaws33 offsets32 table32
#guard sumLaws33 offsets32 table64
#guard sumLaws33 offsets32 tableArray
#guard sumLaws33 offsets64 table32
#guard sumLaws33 offsets64 table64
#guard sumLaws33 offsets64 tableArray
#guard sumLaws33 offsetsArray table32
#guard sumLaws33 offsetsArray table64
#guard sumLaws33 offsetsArray tableArray
#guard sumLaws23 offsets32 table32
#guard sumLaws23 offsets32 table64
#guard sumLaws23 offsets32 tableArray
#guard sumLaws23 offsets64 table32
#guard sumLaws23 offsets64 table64
#guard sumLaws23 offsets64 tableArray
#guard sumLaws23 offsetsArray table32
#guard sumLaws23 offsetsArray table64
#guard sumLaws23 offsetsArray tableArray

-- The laws themselves, applied at `ℝ`.
example (xs : Tensor.Ragged ℝ^⟦3, 2⟧ 4 6) (map : Tensor.LookupMap 6 5) (x : ℝ^⟦2⟧^[5]) (s : Fin 4) :
    (xs.segmentGatherBlockMatVec map x)[s] =
      ∑ k : Fin 6 with xs.offsets.segmentOf k = s, xs.values[k].matVecMul x[map.get k] :=
  Tensor.Lemmas.Ragged.getElem_segmentGatherBlockMatVec xs map x s

example (xs : Tensor.Ragged ℝ^⟦3, 2⟧ 4 6) (map : Tensor.LookupMap 6 5) (scale : ℝ^⟦3⟧^[4]) (dst : ℝ^⟦2⟧^[5])
    (i : Fin 5) :
    (xs.scatterAddBlockMatVec map scale dst)[i] =
      dst[i] + ∑ k : Fin 6 with map.get k = i,
        (SmallTensor.transpose xs.values[k]).matVecMul scale[xs.offsets.segmentOf k] :=
  Tensor.Lemmas.Ragged.getElem_scatterAddBlockMatVec xs map scale dst i

end Tests.RaggedBlock
