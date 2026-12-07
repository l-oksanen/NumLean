/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop
public import NumLean.Index.Layout
public import NumLean.Index.FinHTuple.MapLemmas
public import NumLean.Index.Internal.LayoutInjective
public import NumLean.Index.Internal.LayoutRange
import all NumLean.Index.Layout
import all NumLean.Index.FinHTuple.Map
import all NumLean.Index.FinHTuple.MapLemmas
import all NumLean.Index.Internal.LayoutInjective
import all NumLean.Index.Internal.LayoutRange
import all NumLean.Index.HTuple
import all NumLean.Index.HTupleLemmas
import all NumLean.Index.HTuple.Notation
import all NumLean.Index.HTuple.RefinesLemmas
import all NumLean.Index.Internal.Descriptor
import all NumLean.Index.HTuple.Range
import all NumLean.Index.HTuple.RangeLemmas

@[expose] public section

set_option backward.do.legacy false

open NumLean

namespace Tests.ForAllNotation

def sum2 : Nat := Id.run do
  let shape := h((2:Nat), 3)
  let mut acc := 0
  for_all h(i, j) in 0...shape do
    acc := acc + i * 10 + j
  return acc

#guard sum2 = 36

def sum2WithProof : Nat := Id.run do
  let shape := h((2:Nat), 3)
  let mut acc := 0
  for_all hmem : h(i, j) in 0...shape do
    have _hmem := hmem
    acc := acc + i * 10 + j
  return acc

#guard sum2WithProof = 36

def sum2TwoAcc : Nat × Nat := Id.run do
  let shape := h((2:Nat), 3)
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all h(i, j) in 0...shape do
    sum := sum + i * 10 + j
    count := count + 1
  return (sum, count)

#guard sum2TwoAcc = (36, 6)

def sumMapIndexWithoutNamedProof : Nat := Id.run do
  let shape := h((2:Nat), 3)
  let idxMap := FinHTupleMap.id shape
  let mut acc := 0
  for_all i in 0...shape do
    let idx := idxMap i
    acc := acc + idx.rowMajorIndex shape
  return acc

#guard sumMapIndexWithoutNamedProof = 15

def sumUInt64 : Nat := Id.run do
  let mut acc := 0
  for_all _h : i in ((0 : UInt64)...(4 : UInt64)) do
    acc := acc + i.toNat
  return acc

#guard sumUInt64 = 6

def sumUInt64TwoAcc : Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all _h : i in ((0 : UInt64)...(4 : UInt64)) do
    sum := sum + i.toNat
    count := count + 1
  return (sum, count)

#guard sumUInt64TwoAcc = (6, 4)

def sumUInt64Fast : Nat := Id.run do
  let mut acc := 0
  for_all_fast _h : i in ((0 : UInt64)...(4 : UInt64)) do
    acc := acc + i.toNat
  return acc

#guard sumUInt64Fast = 6

def sumContinue : Nat := Id.run do
  let mut acc := 0
  for_all i in (0 : Nat)...5 do
    acc := acc + 1
    if i % 2 = 0 then
      continue
    acc := acc + 10
  return acc

#guard sumContinue = 25

def sumContinueTwoAcc : Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all i in (0 : Nat)...5 do
    if i % 2 = 0 then
      continue
    sum := sum + i
    count := count + 1
  return (sum, count)

#guard sumContinueTwoAcc = (4, 2)

def sumContinueFast : Nat := Id.run do
  let mut acc := 0
  for_all_fast i in (0 : Nat)...5 do
    if i % 2 = 0 then
      continue
    acc := acc + i
  return acc

#guard sumContinueFast = 4

def sumInt : Int := Id.run do
  let mut acc := 0
  for_all _h : i in ((-2 : Int)...(3 : Int)) do
    acc := acc + i
  return acc

#guard sumInt = 0

/--
info: (let acc := 0;
  do
  let __s ←
    Fold.fold (0...3) acc fun i __h __s =>
        (let acc := __s;
          let acc := acc + i;
          pure acc).run
  let acc : ℕ := __s
  pure acc).run : ℕ
-/
#guard_msgs in
#check Id.run do
  let mut acc := 0
  for_all i in (0 : Nat)...3 do
    acc := acc + i
  return acc

/--
info: (let acc := 0;
  do
  let __s ←
    Fold.fold (0...2) acc fun i __h __s =>
        (let acc := __s;
          do
          let __s ←
            Fold.fold (0...3) acc fun j __h __s =>
                (let acc := __s;
                  let acc := acc + i + j;
                  pure acc).run
          let acc : ℕ := __s
          pure acc).run
  let acc : ℕ := __s
  pure acc).run : ℕ
-/
#guard_msgs in
#check Id.run do
  let mut acc := 0
  for_all i in (0 : Nat)...2 do
    for_all j in (0 : Nat)...3 do
      acc := acc + i + j
  return acc

/--
info: (let sum := 0;
  let count := 0;
  do
  let __s ←
    Fold.fold (0...3) ⟨sum, count⟩ fun i __h __s =>
        (let sum := __s.fst;
          let __s := __s.snd;
          let count := __s;
          let sum := sum + i;
          let count := count + 1;
          pure ⟨sum, count⟩).run
  let sum : ℕ := __s.fst
  let __s : ℕ := __s.snd
  let count : ℕ := __s
  pure (sum, count)).run : ℕ × ℕ
-/
#guard_msgs in
#check Id.run do
  let mut sum := 0
  let mut count := 0
  for_all i in (0 : Nat)...3 do
    sum := sum + i
    count := count + 1
  return (sum, count)

/--
info: (let sum := 0;
  let count := 0;
  do
  let __s ←
    Fold.fold (0...2) ⟨sum, count⟩ fun i __h __s =>
        (let sum := __s.fst;
          let __s := __s.snd;
          let count := __s;
          do
          let __s ←
            Fold.fold (0...3) ⟨sum, count⟩ fun j __h __s =>
                (let sum := __s.fst;
                  let __s := __s.snd;
                  let count := __s;
                  let sum := sum + i + j;
                  let count := count + 1;
                  pure ⟨sum, count⟩).run
          let sum : ℕ := __s.fst
          let __s : ℕ := __s.snd
          let count : ℕ := __s
          pure ⟨sum, count⟩).run
  let sum : ℕ := __s.fst
  let __s : ℕ := __s.snd
  let count : ℕ := __s
  pure (sum, count)).run : ℕ × ℕ
-/
#guard_msgs in
#check Id.run do
  let mut sum := 0
  let mut count := 0
  for_all i in (0 : Nat)...2 do
    for_all j in (0 : Nat)...3 do
      sum := sum + i + j
      count := count + 1
  return (sum, count)

/--
info: (let acc := 0;
  do
  let __s ←
    ForAllIn'.forAllIn' (0...3) acc fun i __h __s =>
        (let acc := __s;
          let acc := acc + i;
          pure acc).run
  let acc : ℕ := __s
  pure acc).run : ℕ
-/
#guard_msgs in
#check Id.run do
  let mut acc := 0
  for_all_fast i in (0 : Nat)...3 do
    acc := acc + i
  return acc

/--
info: (let sum := 0;
  let count := 0;
  do
  let __s ←
    ForAllIn'.forAllIn' (0...3) ⟨sum, count⟩ fun i __h __s =>
        (let sum := __s.fst;
          let __s := __s.snd;
          let count := __s;
          let sum := sum + i;
          let count := count + 1;
          pure ⟨sum, count⟩).run
  let sum : ℕ := __s.fst
  let __s : ℕ := __s.snd
  let count : ℕ := __s
  pure (sum, count)).run : ℕ × ℕ
-/
#guard_msgs in
#check Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all_fast i in (0 : Nat)...3 do
    sum := sum + i
    count := count + 1
  return (sum, count)

/-- error: `for_all` does not support `break`; use `for` for early exit -/
#guard_msgs in
example : Nat := Id.run do
  let mut acc := 0
  for_all i in (0 : Nat)...3 do
    if i == 1 then break
    acc := acc + i
  return acc

/-- error: `for_all` does not support `return` from the loop body -/
#guard_msgs in
example : Nat := Id.run do
  let mut acc := 0
  for_all i in (0 : Nat)...3 do
    if i == 1 then return 7
    acc := acc + i
  return acc

/-- error: `for_all_fast` does not support `break`; use `for` for early exit -/
#guard_msgs in
example : Nat := Id.run do
  let mut acc := 0
  for_all_fast i in (0 : Nat)...3 do
    if i == 1 then break
    acc := acc + i
  return acc

/-- error: `for_all_fast` does not support `return` from the loop body -/
#guard_msgs in
example : Nat := Id.run do
  let mut acc := 0
  for_all_fast i in (0 : Nat)...3 do
    if i == 1 then return 7
    acc := acc + i
  return acc

namespace NestedInstanceCheck

example :
    NumLean.ForAllIn' (Std.Rco Nat) Nat Nat inferInstance :=
  inferInstance

example :
    NumLean.FoldEntries (Std.Rco Nat) Nat inferInstance := by
  infer_instance

example :
    NumLean.Fold (Std.Rco Nat) := by
  infer_instance

example :
    NumLean.FoldEntries (Std.Rco UInt64) UInt64 inferInstance := by
  infer_instance

example :
    NumLean.Fold (Std.Rco UInt64) := by
  infer_instance

example :
    NumLean.FoldEntries (Std.Rco Int) Int inferInstance := by
  infer_instance

example :
    NumLean.Fold (Std.Rco Int) := by
  infer_instance

example :
    NumLean.LawfulFold (Std.Rco Nat) Nat inferInstance := by
  infer_instance

example :
    NumLean.LawfulFold (Std.Rco Int) Int inferInstance := by
  infer_instance

example :
    NumLean.LawfulFold (Std.Rco UInt64) UInt64 inferInstance := by
  infer_instance

example :
    NumLean.LawfulRcoNativeStep USize := by
  infer_instance

example :
    NumLean.LawfulFold (Std.Rco USize) USize inferInstance := by
  infer_instance

example :
    NumLean.LawfulForAllIn' (Std.Rco USize) USize Nat inferInstance := by
  infer_instance

example {α : Type} [LE α] [LT α] [DecidableLT α]
    [NumLean.RcoNativeStep α]
    [NumLean.LawfulRcoNativeStep α] :
    NumLean.LawfulFold (Std.Rco α) α inferInstance := by
  infer_instance

example :
    NumLean.FoldEntries
      (Std.Rco (HTuple Nat (.prod .leaf .leaf)))
      (HTuple Nat (.prod .leaf .leaf)) HTuple.Range.instMembershipRcoHTuple := by
  infer_instance

example :
    NumLean.Fold
      (Std.Rco (HTuple Nat (.prod .leaf .leaf))) := by
  infer_instance

example :
    NumLean.ForAllIn' (Std.Rco Nat) Nat
      (MProd Nat (MProd Nat (MProd Nat Nat))) inferInstance := by
  infer_instance

example :
    NumLean.LawfulForAllIn' (Std.Rco Nat) Nat
      (MProd Nat (MProd Nat (MProd Nat Nat))) inferInstance := by
  infer_instance

example :
    NumLean.LawfulForAllIn'
      (Std.Rco (HTuple Nat (.prod .leaf .leaf)))
      (HTuple Nat (.prod .leaf .leaf)) (MProd Nat Nat) inferInstance := by
  infer_instance

example :
    NumLean.ForAllIn' (Std.Rco UInt64) UInt64
      (MProd Nat Nat) inferInstance := by
  infer_instance

example :
    NumLean.LawfulForAllIn' (Std.Rco UInt64) UInt64
      (MProd Nat Nat) inferInstance := by
  infer_instance

end NestedInstanceCheck

/-! ### `for_all_fast` over `USize` and `UInt64` ranges with bounds that are function arguments

The loops read the bound as a parameter (the run-time bodies `foldRcoNativeCore`, `forAllInRcoNativeMProd{2,3}Core`),
with 1, 2 and 3 mutable variables. The functions are `@[noinline]` and take the bounds as
arguments, so the generated C (`.lake/build/ir/Tests/Loop/ForAllNotation.c`) has loops with an unboxed
`upper` and call sites without a range object. -/

section RcoBounds

@[noinline] def sumUSize (lo hi : USize) : Nat := Id.run do
  let mut sum : Nat := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toNat
  return sum

#guard sumUSize 2 6 = 14
#guard sumUSize 5 5 = 0
#guard sumUSize 6 2 = 0

@[noinline] def sumCountUSize (lo hi : USize) : Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toNat
    count := count + 1
  return (sum, count)

#guard sumCountUSize 2 6 = (14, 4)
#guard sumCountUSize 5 5 = (0, 0)

@[noinline] def sumCountSquaresUSize (lo hi : USize) : Nat × Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  let mut squares : Nat := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toNat
    count := count + 1
    squares := squares + i.toNat * i.toNat
  return (sum, count, squares)

#guard sumCountSquaresUSize 2 6 = (14, 4, 54)
#guard sumCountSquaresUSize 5 5 = (0, 0, 0)

@[noinline] def sumUInt64Bounds (lo hi : UInt64) : Nat := Id.run do
  let mut sum : Nat := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toNat
  return sum

#guard sumUInt64Bounds 2 6 = 14
#guard sumUInt64Bounds 6 2 = 0

@[noinline] def sumCountUInt64Bounds (lo hi : UInt64) : Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toNat
    count := count + 1
  return (sum, count)

#guard sumCountUInt64Bounds 2 6 = (14, 4)
#guard sumCountUInt64Bounds 5 5 = (0, 0)

@[noinline] def sumCountSquaresUInt64Bounds (lo hi : UInt64) : Nat × Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  let mut squares : Nat := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toNat
    count := count + 1
    squares := squares + i.toNat * i.toNat
  return (sum, count, squares)

#guard sumCountSquaresUInt64Bounds 2 6 = (14, 4, 54)
#guard sumCountSquaresUInt64Bounds 5 5 = (0, 0, 0)

/-- Five mutable variables: `forAllInRcoNativeMProd5Loop`. -/
@[noinline] def powerSums5USize (lo hi : USize) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut s0 : Nat := 0
  let mut s1 : Nat := 0
  let mut s2 : Nat := 0
  let mut s3 : Nat := 0
  let mut s4 : Nat := 0
  for_all_fast _h : i in lo...hi do
    let k := i.toNat
    s0 := s0 + 1
    s1 := s1 + k
    s2 := s2 + k ^ 2
    s3 := s3 + k ^ 3
    s4 := s4 + k ^ 4
  return (s0, s1, s2, s3, s4)

#guard powerSums5USize 2 6 = (4, 14, 54, 224, 978)
#guard powerSums5USize 5 5 = (0, 0, 0, 0, 0)

/-- Six mutable variables: `forAllInRcoNativeMProd6Loop`. -/
@[noinline] def powerSums6UInt64 (lo hi : UInt64) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut s0 : Nat := 0
  let mut s1 : Nat := 0
  let mut s2 : Nat := 0
  let mut s3 : Nat := 0
  let mut s4 : Nat := 0
  let mut s5 : Nat := 0
  for_all_fast _h : i in lo...hi do
    let k := i.toNat
    s0 := s0 + 1
    s1 := s1 + k
    s2 := s2 + k ^ 2
    s3 := s3 + k ^ 3
    s4 := s4 + k ^ 4
    s5 := s5 + k ^ 5
  return (s0, s1, s2, s3, s4, s5)

#guard powerSums6UInt64 2 6 = (4, 14, 54, 224, 978, 4424)
#guard powerSums6UInt64 6 2 = (0, 0, 0, 0, 0, 0)

end RcoBounds

/-! ### `for_all` over `USize` and `UInt64` ranges with run-time bounds

`for_all` runs `foldRcoNativeCore` (the run-time body of `foldRcoNativeLoop`), which takes the bound as a parameter. As above, the generated C
has `foldRcoNativeCore___at___…` loops with an unboxed `upper` and callers without a range object. -/

section FoldBounds

@[noinline] def forAllUSizeSum (lo hi : USize) : Nat := Id.run do
  let mut sum : Nat := 0
  for_all _h : i in lo...hi do
    sum := sum + i.toNat
  return sum

#guard forAllUSizeSum 2 6 = 14
#guard forAllUSizeSum 5 5 = 0
#guard forAllUSizeSum 6 2 = 0

@[noinline] def forAllUSizeSumCount (lo hi : USize) : Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all _h : i in lo...hi do
    sum := sum + i.toNat
    count := count + 1
  return (sum, count)

#guard forAllUSizeSumCount 2 6 = (14, 4)
#guard forAllUSizeSumCount 5 5 = (0, 0)
#guard forAllUSizeSumCount 6 2 = (0, 0)

@[noinline] def forAllUInt64Sum (lo hi : UInt64) : Nat := Id.run do
  let mut sum : Nat := 0
  for_all _h : i in lo...hi do
    sum := sum + i.toNat
  return sum

#guard forAllUInt64Sum 2 6 = 14
#guard forAllUInt64Sum 5 5 = 0
#guard forAllUInt64Sum 6 2 = 0

@[noinline] def forAllUInt64SumCount (lo hi : UInt64) : Nat × Nat := Id.run do
  let mut sum : Nat := 0
  let mut count : Nat := 0
  for_all _h : i in lo...hi do
    sum := sum + i.toNat
    count := count + 1
  return (sum, count)

#guard forAllUInt64SumCount 2 6 = (14, 4)
#guard forAllUInt64SumCount 5 5 = (0, 0)
#guard forAllUInt64SumCount 6 2 = (0, 0)

end FoldBounds

/-! ### Plain `simp` reduces a block to the bare loop -/

section Simp

def oneVar (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast i in 0...n do
    acc := acc + i
  return acc

example (n : Nat) :
    oneVar n = ForAllIn'.forAllIn' (0...n) 0 (fun i _ acc => acc + i) := by
  simp [oneVar]

example (n : Nat) :
    oneVar n = (LawfulForAllIn'.entries (β := ℕ) (0...n)).unattach.foldl (· + ·) 0 := by
  simp [oneVar]
  rw [LawfulForAllIn'.forAllIn'_eq_foldl]
  simp only [List.unattach, List.foldl_map]

def twoVar (n : Nat) : Nat × Nat := Id.run do
  let mut s : Nat := 0
  let mut c : Nat := 0
  for_all_fast i in 0...n do
    s := s + i
    c := c + 1
  return (s, c)

example (n : Nat) : twoVar n = (
    (ForAllIn'.forAllIn' (0...n) (MProd.mk (0 : ℕ) (0 : ℕ)) (fun i _ (r : MProd ℕ ℕ) => MProd.mk (r.1 + i) (r.2 + 1))).1,
    (ForAllIn'.forAllIn' (0...n) (MProd.mk (0 : ℕ) (0 : ℕ)) (fun i _ (r : MProd ℕ ℕ) => MProd.mk (r.1 + i) (r.2 + 1))).2) := by
  simp [twoVar]

def nested (n m : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast i in 0...n do
    for_all_fast j in 0...m do
      acc := acc + i * j
  return acc

example (n m : Nat) : nested n m = ForAllIn'.forAllIn' (0...n) 0 (fun i _ acc =>
    ForAllIn'.forAllIn' (0...m) acc (fun j _ acc => acc + i * j)) := by
  simp [nested]

end Simp

/-! ### Fin binder -/

section FinBinder

def finRevSum (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast (i : Fin n) in 0...n do
    acc := acc + i.rev.val
  return acc

#guard finRevSum 5 = 10
#guard finRevSum 0 = 0

def finSum (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast (i : Fin n) in 0...n do
    acc := acc + i.val
  return acc

#guard finSum 5 = 10

def finTwoVar (n : Nat) : Nat × Nat := Id.run do
  let mut s : Nat := 0
  let mut c : Nat := 0
  for_all_fast (i : Fin n) in 0...n do
    s := s + i.rev.val
    c := c + 1
  return (s, c)

#guard finTwoVar 4 = (6, 4)

def finNamed (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast h : (i : Fin n) in 0...n do
    have : i.val < n := h.2
    acc := acc + i.val + 1
  return acc

#guard finNamed 4 = 10

def finForAll (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all (i : Fin n) in 0...n do
    acc := acc + i.rev.val
  return acc

#guard finForAll 5 = 10

def finNested (n m : Nat) : Nat := Id.run do
  let mut acc := 0
  for_all_fast (i : Fin n) in 0...n do
    for_all_fast (j : Fin m) in 0...m do
      acc := acc + i.val * j.val
  return acc

#guard finNested 3 4 = 18

example (n : Nat) :
    finSum n = ForAllIn'.forAllIn' (0...n) 0 (fun j (h : j ∈ (0...n)) acc => acc + (⟨j, h.2⟩ : Fin n).val) := by
  simp [finSum]

end FinBinder

/-! ### `Int64` ranges: a machine counter, signed bounds, no wraparound -/

section Int64

def sumInt64Range : Int := Id.run do
  let mut acc : Int := 0
  for_all _h : i in ((-3 : Int64)...(4 : Int64)) do
    acc := acc + i.toInt
  return acc

def sumInt64RangeFast : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast _h : i in ((-3 : Int64)...(4 : Int64)) do
    acc := acc + i.toInt
  return acc

#guard sumInt64Range = 0
#guard sumInt64RangeFast = 0

@[noinline] def sumInt64Bounds (lo hi : Int64) : Int := Id.run do
  let mut acc : Int := 0
  for_all _h : i in lo...hi do
    acc := acc + i.toInt
  return acc

@[noinline] def sumInt64BoundsFast (lo hi : Int64) : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast _h : i in lo...hi do
    acc := acc + i.toInt
  return acc

#guard sumInt64Bounds (-3) 4 = 0
#guard sumInt64BoundsFast (-3) 4 = 0
#guard sumInt64Bounds 5 5 = 0
#guard sumInt64BoundsFast 5 5 = 0
#guard sumInt64Bounds 5 (-5) = 0
#guard sumInt64BoundsFast 5 (-5) = 0

/-- A range ending at `Int64.maxValue` stops there: `i + 1` is not computed past the last element. -/
@[noinline] def countInt64ToMax (lo : Int64) : Nat := Id.run do
  let mut count : Nat := 0
  for_all _h : _i in lo...Int64.maxValue do
    count := count + 1
  return count

@[noinline] def countInt64ToMaxFast (lo : Int64) : Nat := Id.run do
  let mut count : Nat := 0
  for_all_fast _h : _i in lo...Int64.maxValue do
    count := count + 1
  return count

#guard countInt64ToMax (Int64.maxValue - 3) = 3
#guard countInt64ToMaxFast (Int64.maxValue - 3) = 3
#guard countInt64ToMax Int64.maxValue = 0
#guard countInt64ToMaxFast Int64.maxValue = 0

@[noinline] def sumCountInt64Bounds (lo hi : Int64) : Int × Nat := Id.run do
  let mut sum : Int := 0
  let mut count : Nat := 0
  for_all _h : i in lo...hi do
    sum := sum + i.toInt
    count := count + 1
  return (sum, count)

@[noinline] def sumCountSquaresInt64BoundsFast (lo hi : Int64) : Int × Nat × Int := Id.run do
  let mut sum : Int := 0
  let mut count : Nat := 0
  let mut squares : Int := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toInt
    count := count + 1
    squares := squares + i.toInt * i.toInt
  return (sum, count, squares)

#guard sumCountInt64Bounds (-3) 4 = (0, 7)
#guard sumCountInt64Bounds 5 5 = (0, 0)
#guard sumCountSquaresInt64BoundsFast (-3) 4 = (0, 7, 28)
#guard sumCountSquaresInt64BoundsFast 5 5 = (0, 0, 0)

example : NumLean.FoldEntries (Std.Rco Int64) Int64 inferInstance := by infer_instance
example : NumLean.Fold (Std.Rco Int64) := by infer_instance
example : NumLean.LawfulRcoNativeStep Int64 := by infer_instance
example : NumLean.LawfulFold (Std.Rco Int64) Int64 inferInstance := by infer_instance
example : NumLean.LawfulForAllIn' (Std.Rco Int64) Int64 Nat inferInstance := by infer_instance
example : NumLean.LawfulForAllIn' (Std.Rco Int64) Int64 (MProd Nat Nat) inferInstance := by
  infer_instance

end Int64

/-! ### `Int32` ranges: a machine counter, signed bounds, no wraparound -/

section Int32

def sumInt32Range : Int := Id.run do
  let mut acc : Int := 0
  for_all _h : i in ((-3 : Int32)...(4 : Int32)) do
    acc := acc + i.toInt
  return acc

def sumInt32RangeFast : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast _h : i in ((-3 : Int32)...(4 : Int32)) do
    acc := acc + i.toInt
  return acc

#guard sumInt32Range = 0
#guard sumInt32RangeFast = 0

@[noinline] def sumInt32Bounds (lo hi : Int32) : Int := Id.run do
  let mut acc : Int := 0
  for_all _h : i in lo...hi do
    acc := acc + i.toInt
  return acc

@[noinline] def sumInt32BoundsFast (lo hi : Int32) : Int := Id.run do
  let mut acc : Int := 0
  for_all_fast _h : i in lo...hi do
    acc := acc + i.toInt
  return acc

#guard sumInt32Bounds (-3) 4 = 0
#guard sumInt32BoundsFast (-3) 4 = 0
#guard sumInt32Bounds 5 5 = 0
#guard sumInt32BoundsFast 5 5 = 0
#guard sumInt32Bounds 5 (-5) = 0
#guard sumInt32BoundsFast 5 (-5) = 0

/-- A range ending at `Int32.maxValue` stops there: `i + 1` is not computed past the last element. -/
@[noinline] def countInt32ToMax (lo : Int32) : Nat := Id.run do
  let mut count : Nat := 0
  for_all _h : _i in lo...Int32.maxValue do
    count := count + 1
  return count

@[noinline] def countInt32ToMaxFast (lo : Int32) : Nat := Id.run do
  let mut count : Nat := 0
  for_all_fast _h : _i in lo...Int32.maxValue do
    count := count + 1
  return count

#guard countInt32ToMax (Int32.maxValue - 3) = 3
#guard countInt32ToMaxFast (Int32.maxValue - 3) = 3
#guard countInt32ToMax Int32.maxValue = 0
#guard countInt32ToMaxFast Int32.maxValue = 0

@[noinline] def sumCountInt32Bounds (lo hi : Int32) : Int × Nat := Id.run do
  let mut sum : Int := 0
  let mut count : Nat := 0
  for_all _h : i in lo...hi do
    sum := sum + i.toInt
    count := count + 1
  return (sum, count)

@[noinline] def sumCountSquaresInt32BoundsFast (lo hi : Int32) : Int × Nat × Int := Id.run do
  let mut sum : Int := 0
  let mut count : Nat := 0
  let mut squares : Int := 0
  for_all_fast _h : i in lo...hi do
    sum := sum + i.toInt
    count := count + 1
    squares := squares + i.toInt * i.toInt
  return (sum, count, squares)

#guard sumCountInt32Bounds (-3) 4 = (0, 7)
#guard sumCountInt32Bounds 5 5 = (0, 0)
#guard sumCountSquaresInt32BoundsFast (-3) 4 = (0, 7, 28)
#guard sumCountSquaresInt32BoundsFast 5 5 = (0, 0, 0)

example : NumLean.FoldEntries (Std.Rco Int32) Int32 inferInstance := by infer_instance
example : NumLean.Fold (Std.Rco Int32) := by infer_instance
example : NumLean.LawfulRcoNativeStep Int32 := by infer_instance
example : NumLean.LawfulFold (Std.Rco Int32) Int32 inferInstance := by infer_instance
example : NumLean.LawfulForAllIn' (Std.Rco Int32) Int32 Nat inferInstance := by infer_instance
example : NumLean.LawfulForAllIn' (Std.Rco Int32) Int32 (MProd Nat Nat) inferInstance := by
  infer_instance

end Int32

end Tests.ForAllNotation
