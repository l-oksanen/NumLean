/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of `SparseVector`: `x[i]` (binary search) and the scatter body of `toDense`
against a model, bit for bit (`Float.toBits`, so `-0.0` and NaN are distinguished), on the three
storages of the indices. The dense model is an `Array Float64`; on the index spaces `Fin (2 ^ 40)` and
`Fin (2 ^ 70)`, where no dense tensor exists, `x[i]` is compared with the stored pairs. -/

namespace NumLean.Tests.SparseVector

open NumLean.Tests.IndexArray

/-- The stored values: `-0.0`, `0.0`, a NaN with a payload, ordinary numbers, arbitrary bit
patterns and a huge number. -/
def value (seed k : Nat) : Float64 :=
  match prng (seed + 31 * k) / 2 ^ 7 % 7 with
  | 0 => -0.0
  | 1 => 0.0
  | 2 => Float.ofBits 0x7ff8000000000123
  | 3 => k.toFloat + 0.5
  | 4 => Float.ofBits (prng (seed + k)).toUInt64
  | 5 => -1e300
  | _ => -(k.toFloat)

/-- The positions: `k * spread + r` with `r < spread` pseudo-random, below `bound`. Strictly
increasing, and below `nnz * spread`. -/
def position (bound spread seed k : Nat) : Nat :=
  (k * spread + prng (seed + k) % spread) % bound

/-- The positions to look up: the stored ones with their neighbours, and some others. -/
def queries (n : Nat) (pairs : List (Nat × Float64)) : List Nat :=
  let around := pairs.flatMap fun (q, _) => [q, q - 1, q + 1]
  (around ++ [0, 1, 2, n / 2, n - 2, n - 1, n / 3 + 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32,
    2 ^ 40 - 1, 2 ^ 63, 2 ^ 64]).filter (· < n)

/-- The value of the model at `q`: the stored one, or `0`. -/
def modelAt (pairs : List (Nat × Float64)) (q : Nat) : Float64 :=
  match pairs.find? (·.1 == q) with
  | some (_, v) => v
  | none => 0.0

/-- The sparse vector of the positions `position bound spread seed k`, `k < nnz`, on `Fin n`, with
the indices stored for `bound`; its width is checked. `x[i]` is compared with the model at the
queries and, if `dense`, `x[i]` and `toDense x` at every position. -/
def check1 (n nnz bound spread seed : Nat) (hb : 0 < bound) (dense : Bool) : IO Unit := do
  let indices := IndexArray.ofFn (n := nnz) bound (fun k => position bound spread seed k.1)
    (fun _ => Nat.mod_lt _ hb)
  let values : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => value seed k.1
  let w := width indices
  check (w == expectedWidth bound) s!"sparse vector index width {w}, bound {bound}"
  let pairs := (List.range nnz).map fun k => (position bound spread seed k, value seed k)
  match SparseVector.mk? (I := Fin n) indices values with
  | none => throw (IO.userError s!"SparseVector test failed: mk? rejects (n = {n}, nnz = {nnz}, bound {bound})")
  | some x =>
    check (x.nnz == nnz) s!"nnz (n = {n}, nnz = {nnz})"
    for q in queries n pairs do
      if h : q < n then
        check ((x[(⟨q, h⟩ : Fin n)]).toBits == (modelAt pairs q).toBits)
          s!"x[{q}] (n = {n}, nnz = {nnz}, width {w}): {x[(⟨q, h⟩ : Fin n)]}, expected {modelAt pairs q}"
    if dense then
      let d := SparseVector.toDense x
      let model := pairs.foldl (fun (a : Array Float64) (q, v) => a.set! q v) (Array.replicate n 0.0)
      for q in [0:n] do
        if h : q < n then
          check ((x[(⟨q, h⟩ : Fin n)]).toBits == model[q]!.toBits)
            s!"x[{q}] dense model (n = {n}, nnz = {nnz}, width {w})"
          check ((d[(⟨q, h⟩ : Fin n)]).toBits == model[q]!.toBits)
            s!"toDense[{q}] (n = {n}, nnz = {nnz}, width {w}): {d[(⟨q, h⟩ : Fin n)]}, expected {model[q]!}"
          check ((d[(⟨q, h⟩ : Fin n)]).toBits == (x[(⟨q, h⟩ : Fin n)]).toBits)
            s!"toDense[{q}] = x[{q}] (n = {n}, nnz = {nnz}, width {w})"

/-- The entries of a dense vector: `variant` 0 mixes `0.0`, `-0.0`, NaN and numbers, 1 has only `0.0`
and `-0.0`, 2 has no zero (NaN and numbers). -/
def denseValue (variant seed k : Nat) : Float64 :=
  match variant with
  | 0 => match prng (seed + k) / 2 ^ 9 % 5 with
    | 0 => 0.0
    | 1 => -0.0
    | 2 => Float.ofBits 0x7ff8000000000123
    | 3 => value seed k
    | _ => 0.0
  | 1 => if prng (seed + k) / 2 ^ 9 % 2 == 0 then 0.0 else -0.0
  | _ => if prng (seed + k) / 2 ^ 9 % 3 == 0 then Float.ofBits 0x7ff8000000000123 else k.toFloat + 1.5

/-- The model of `ofDense`: the entries with `!(v == 0)` and their positions. -/
def keptModel (n variant seed : Nat) : List (Nat × Float64) :=
  (List.range n).filterMap fun k =>
    let v := denseValue variant seed k
    if v == 0 then none else some (k, v)

/-- `ofDense` on a dense tensor against the model: `nnz`, indices, values and the width. -/
def checkOfDense (n variant seed : Nat) : IO Unit := do
  let d : Tensor Float64 (Fin n) := Tensor.ofFn fun i => denseValue variant seed i.1
  let model := keptModel n variant seed
  let x := SparseVector.ofDense d
  let w := width x.indices.table
  check (x.nnz == model.length) s!"ofDense nnz (n = {n}, variant {variant}): {x.nnz}, {model.length}"
  check (w == expectedWidth n) s!"ofDense width {w}, expected {expectedWidth n} (n = {n})"
  check (x.indices.table.toList == model.map fun (p : Nat × Float64) => p.1) s!"ofDense indices (n = {n}, variant {variant})"
  for h : k in [0:x.nnz] do
    check ((x.values[(⟨k, h.2.1⟩ : Fin x.nnz)]).toBits == (model.map fun (p : Nat × Float64) => p.2)[k]!.toBits)
      s!"ofDense values[{k}] (n = {n}, variant {variant})"
  -- reading back: the dense vector has the kept entries and `0` elsewhere
  let back := SparseVector.toDense x
  for q in [0:n] do
    if h : q < n then
      let want := match model.find? (·.1 == q) with | some (_, v) => v | none => 0.0
      check ((back[(⟨q, h⟩ : Fin n)]).toBits == want.toBits)
        s!"toDense (ofDense d)[{q}] (n = {n}, variant {variant})"

/-- The compaction kernel called at the entry type `κ`: the width of the indices, the indices and the
values against the model. -/
def checkKernel (κ : Type) [IndexInteger κ] (w : Nat) (n variant seed : Nat) : IO Unit := do
  let d : Tensor Float64 (Fin n) := Tensor.ofFn fun i => denseValue variant seed i.1
  let model := keptModel n variant seed
  -- the size test of the caller (`ofDense`): the sizes fit a `USize`
  if hfit : SparseVector.Internal.CompactFit n 1 then
    let c := SparseVector.Internal.compactKernel κ d hfit
    check (c.nnz == model.length) s!"compactKernel nnz at width {w} (n = {n}, variant {variant})"
    check (c.indices.width == w) s!"compactKernel width {c.indices.width}, expected {w}"
    let vals : Tensor Float64 (Fin c.nnz) := ⟨c.values, c.size_values⟩
    for h : k in [0:c.nnz] do
      check (c.indices.get ⟨k, h.2.1⟩ == model[k]!.1) s!"compactKernel index {k} at width {w} (n = {n})"
      check ((vals[(⟨k, h.2.1⟩ : Fin c.nnz)]).toBits == model[k]!.2.toBits)
        s!"compactKernel value {k} at width {w} (n = {n})"
  else
    check false s!"compactKernel: the sizes do not fit a USize (n = {n})"

def runOfDense : IO Unit := do
  for n in [0, 1, 2, 300] do
    for variant in [0, 1, 2] do
      checkOfDense n variant (n + variant)
      checkKernel UInt32 32 n variant (n + variant)
      checkKernel UInt64 64 n variant (n + variant)
      checkKernel Nat 0 n variant (n + variant)

def run : IO Unit := do
  runOfDense
  -- dense: all three storages, nnz of 0, 1, a few, and all of `n`
  for n in [1, 2, 7, 300] do
    for nnz in [0, 1, 3, n] do
      if nnz ≤ n then
        for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
          if hb : 0 < bound then
            check1 n nnz bound (if nnz = 0 then 1 else n / nnz) (n + nnz) hb true
          else throw (IO.userError "bound")
  -- no dense tensor: positions spread over `Fin (2 ^ 40)` and `Fin (2 ^ 70)`
  for nnz in [0, 1, 3, 50] do
    check1 (2 ^ 40) nnz (2 ^ 31) (2 ^ 20) (nnz + 5) (by decide) false
    check1 (2 ^ 40) nnz (2 ^ 40) (2 ^ 30) (nnz + 6) (by decide) false
    check1 (2 ^ 70) nnz (2 ^ 70) (2 ^ 60) (nnz + 7) (by decide) false

end NumLean.Tests.SparseVector
