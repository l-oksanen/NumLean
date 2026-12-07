/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of `IndexArray.foldl` and `IndexArray.map`: the dispatching kernels against models
computed on `toList`, for every input storage and, for `map`, every output storage. -/

namespace NumLean.Tests.IndexArrayKernels

open NumLean.Tests.IndexArray

/-- The bounds of the input arrays, one per storage; the entries are pseudo-random below the bound
and the first one is `bound - 1`. -/
def inputBounds : List Nat := [2 ^ 31, 2 ^ 40, 2 ^ 70]

/-- `foldl` against the fold of the list, with a sum, a maximum and an order-sensitive function. -/
def checkFoldl (n bound seed : Nat) (hb : 0 < bound) : IO Unit := do
  let x := IndexArray.ofFn (n := n) bound (fun i => entry bound seed i.1)
    (fun i => entry_lt bound seed i.1 hb)
  let w := width x
  check (w == expectedWidth bound) s!"foldl input width {w}"
  check (x.foldl (· + ·) 0 == x.toList.foldl (· + ·) 0) s!"foldl sum (n = {n}, width {w})"
  check (x.foldl max 0 == x.toList.foldl max 0) s!"foldl max (n = {n}, width {w})"
  let g : Nat → Nat → Nat := fun acc e => (acc * 31 + e) % 1000000007
  check (x.foldl g 17 == x.toList.foldl g 17) s!"foldl order (n = {n}, width {w})"
  let h : List Nat → Nat → List Nat := fun acc e => e :: acc
  check (x.foldl h [] == x.toList.foldl h []) s!"foldl list (n = {n}, width {w})"

/-- `map` into the output storage chosen by `outBound`: the width and the entries. -/
def checkMap (n bound seed outBound : Nat) (hb : 0 < bound) (hob : 0 < outBound) : IO Unit := do
  let x := IndexArray.ofFn (n := n) bound (fun i => entry bound seed i.1)
    (fun i => entry_lt bound seed i.1 hb)
  let f : Nat → Nat := fun v => (v * 7 + 3) % outBound
  let y := x.map outBound f (fun _ => Nat.mod_lt _ hob)
  let wi := width x
  let wo := width y
  check (wo == expectedWidth outBound)
    s!"map output width {wo}, expected {expectedWidth outBound} (input width {wi}, n = {n})"
  check (y.toList == x.toList.map f) s!"map entries (input width {wi}, output width {wo}, n = {n})"
  check (agrees y ((x.toList.map f).toArray)) s!"map entries by index (widths {wi}, {wo})"

def run : IO Unit := do
  for n in [0, 1, 2, 300] do
    for bound in inputBounds do
      if hb : 0 < bound then checkFoldl n bound (n + 5) hb else throw (IO.userError "bound")
      for outBound in [1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 70] do
        if hb : 0 < bound then
          if hob : 0 < outBound then checkMap n bound (n + 9) outBound hb hob
          else throw (IO.userError "bound")
        else throw (IO.userError "bound")

end NumLean.Tests.IndexArrayKernels
