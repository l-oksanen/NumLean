/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range.HTuple
public meta import NumLean.Index.HTuple
public meta import NumLean.Index.HTupleLemmas
public meta import NumLean.Index.HTuple.Notation
public meta import NumLean.Index.HTuple.RefinesLemmas
public meta import NumLean.Index.Internal.Descriptor
public meta import NumLean.Index.HTuple.Range
public meta import NumLean.Index.HTuple.RangeLemmas
public meta import NumLean.Loop.Range.HTuple

@[expose] public section

open NumLean

namespace Tests.HTupleRangeIterators

abbrev Rank2 := HTuple.Profile.prod .leaf .leaf

def coords2D (lo hi : HTuple Nat Rank2) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  for idx in lo...hi do
    match idx with
    | h(i, j) => out := out.push (i, j)
  return out

def enum2D (lo hi : HTuple Nat Rank2) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for (lin, idx) in (lo...hi).enum do
    match idx with
    | h(i, j) => out := out.push (lin, i, j)
  return out

#guard
    coords2D h(1, 2) h(3, 5) = #[(1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4)]

#guard
    enum2D h(1, 2) h(3, 5) = #[(0, 1, 2), (1, 1, 3), (2, 1, 4), (3, 2, 2), (4, 2, 3), (5, 2, 4)]

def a := 0...1
def b := h(0)
def c := h(0)...h(3)
def d := h(0,0)...h(3,5)

#guard
    Id.run (do
      let mut ok := true
      for _hmem : h(i,j) in 0...h((2:Nat), 3) do
        ok := ok && (i < 2) && (j < 3)
      return ok) = true

#guard
    Id.run (do
      let mut ok := true
      for _hmem : h(i,j) in h((-1:ℤ),2)...h(2, 5) do
        ok := ok && (-1 ≤ i ∧ i < 2) && (2 ≤ j ∧ j < 5)
      return ok) = true

#guard HTuple.Range.card (0 : HTuple Nat Rank2) h(2, 3) = 6


end Tests.HTupleRangeIterators
