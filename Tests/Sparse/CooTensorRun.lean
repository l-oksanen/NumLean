/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Sparse.SparseVectorRun

@[expose] public section

/-! Run-time tests of `CooTensor`: `mk?` on the three storages of the indices, `push`, `append` and `ofFn`
with duplicate indices, and `toDense` against a model that adds the entries in stored order from `0.0`,
bit for bit (`Float.toBits`: `-0.0` and NaN are distinguished). On the index spaces `Fin (2 ^ 40)` and
`Fin (2 ^ 70)`, where no dense tensor exists, the stored indices and values are compared. -/

namespace NumLean.Tests.CooTensor

open NumLean.Tests.IndexArray NumLean.Tests.SparseVector

/-- The position of entry `k` in `Fin n`: every position appears for two neighbouring `k`. -/
def pos (n seed k : Nat) : Nat := entry n seed (k / 2)

/-- The dense model: `0.0` at every position, then the entries added in stored order. -/
def denseModel (n : Nat) (pairs : List (Nat × Float64)) : Array Float64 :=
  pairs.foldl (fun (a : Array Float64) (q, v) => a.modify q (· + v)) (Array.replicate n 0.0)

/-- The pairs `(position, value)` of the entries `k < cnt`. -/
def pairsOf (n seed cnt : Nat) : List (Nat × Float64) :=
  (List.range cnt).map fun k => (pos n seed k, value seed k)

/-- `x` against the pairs: the number of entries, the positions, the values bit for bit, and, if
`dense`, `toDense` against the model at every position. -/
def checkTensor {n : Nat} (x : CooTensor Float64 (Fin n)) (pairs : List (Nat × Float64))
    (dense : Bool) (what : String) : IO Unit := do
  check (x.nnz == pairs.length) s!"{what}: nnz {x.nnz}, expected {pairs.length}"
  check (x.indices.table.toList == pairs.map (·.1)) s!"{what}: positions"
  for h : k in [0:x.nnz] do
    if hk : k < x.nnz then
      check (x.values[(⟨k, hk⟩ : Fin x.nnz)].toBits == (pairs[k]!).2.toBits) s!"{what}: value {k}"
  if dense then
    let d := CooTensor.toDense x
    let model := denseModel n pairs
    for q in [0:n] do
      if h : q < n then
        check ((d[(⟨q, h⟩ : Fin n)]).toBits == model[q]!.toBits)
          s!"{what}: toDense[{q}] = {d[(⟨q, h⟩ : Fin n)]}, expected {model[q]!}"

/-- `mk?` with the indices stored for `bound` (positions below `n ≤ bound`): the width, acceptance, and
the entries; an index `n` is rejected. -/
def checkMk (n cnt bound seed : Nat) (hn : 0 < n) (hnb : n ≤ bound) (dense : Bool) : IO Unit := do
  let indices := IndexArray.ofFn (n := cnt) bound (fun k => pos n seed k.1)
    (fun _ => Nat.lt_of_lt_of_le (entry_lt n seed _ hn) hnb)
  let values : Tensor Float64 (Fin cnt) := Tensor.ofFn fun k => value seed k.1
  check (width indices == expectedWidth bound) s!"mk? indices width, bound {bound}"
  match CooTensor.mk? (I := Fin n) indices values with
  | none => throw (IO.userError s!"CooTensor test failed: mk? rejects (n = {n}, cnt = {cnt}, bound {bound})")
  | some x =>
    check (width x.indices.table == expectedWidth bound) s!"mk? keeps the storage, bound {bound}"
    checkTensor x (pairsOf n seed cnt) dense s!"mk? (n = {n}, cnt = {cnt}, bound {bound})"
  if hlt : n < bound then
    let bad := IndexArray.ofFn (n := 1) bound (fun _ => n) (fun _ => hlt)
    match CooTensor.mk? (I := Fin n) bad (Tensor.ofFn fun _ : Fin 1 => (1.0 : Float64)) with
    | none => pure ()
    | some _ => throw (IO.userError s!"CooTensor test failed: mk? accepts the index {n} of Fin {n}")

/-- `empty`, `push`, `append` and `ofFn` on `Fin n`, with duplicates: the entries against the pairs and
the width, which the bound `n` chooses. -/
def checkAssemble (n cnt seed : Nat) (hn : 0 < n) (dense : Bool) : IO Unit := do
  let ent (k : Nat) : Fin n × Float64 := (⟨pos n seed k, entry_lt n seed _ hn⟩, value seed k)
  let w := expectedWidth n
  let empty : CooTensor Float64 (Fin n) := CooTensor.empty
  checkTensor empty [] dense "empty"
  check (width empty.indices.table == w) s!"empty width, n = {n}"
  -- push one entry at a time
  let mut x := empty
  for k in [0:cnt] do
    let (i, v) := ent k
    x := x.push i v
  checkTensor x (pairsOf n seed cnt) dense s!"push (n = {n}, cnt = {cnt})"
  check (width x.indices.table == w) s!"push width {width x.indices.table}, n = {n}"
  -- `ofFn`
  let y : CooTensor Float64 (Fin n) := CooTensor.ofFn (n := cnt) fun k => ent k.1
  checkTensor y (pairsOf n seed cnt) dense s!"ofFn (n = {n}, cnt = {cnt})"
  check (width y.indices.table == w) s!"ofFn width {width y.indices.table}, n = {n}"
  -- `append`: two halves, with the duplicates across the seam, the empty tensor on both sides
  let half := cnt / 2
  let a : CooTensor Float64 (Fin n) := CooTensor.ofFn (n := half) fun k => ent k.1
  let b : CooTensor Float64 (Fin n) := CooTensor.ofFn (n := cnt - half) fun k => ent (half + k.1)
  let z := a.append b
  checkTensor z (pairsOf n seed cnt) dense s!"append (n = {n}, cnt = {cnt})"
  check (width z.indices.table == w) s!"append width {width z.indices.table}, n = {n}"
  checkTensor (empty ++ y) (pairsOf n seed cnt) dense "empty ++ y"
  checkTensor (y ++ empty) (pairsOf n seed cnt) dense "y ++ empty"
  -- the entries of `y` twice: every position's sum is added twice, in stored order
  let yy := y ++ y
  checkTensor yy (pairsOf n seed cnt ++ pairsOf n seed cnt) dense s!"y ++ y (n = {n}, cnt = {cnt})"

/-- The fold of `getElem_toDense` at the position `q`, evaluated directly: the entries stored at `q`
added in stored order, starting from `0.0`. -/
def refAt {n : Nat} (x : CooTensor Float64 (Fin n)) (q : Nat) : Float64 :=
  Fin.foldl x.nnz (fun acc k => if x.indices.table[k] = q then acc + x.values[k] else acc) 0

/-- Many duplicates, unsorted: the positions are pseudo-random in a range smaller than the number of
entries, stored with the bound `bound`. `toDense` (the kernel) is compared bit for bit with the model
and with the fold of `getElem_toDense` at every position. -/
def checkDup (n cnt range bound seed : Nat) (hr : 0 < range) (hrn : range ≤ n)
    (hnb : n ≤ bound) : IO Unit := do
  let p (k : Nat) : Nat := prng (seed + 17 * k) / 2 ^ 7 % range
  let indices := IndexArray.ofFn (n := cnt) bound (fun k => p k.1)
    (fun _ => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrn) hnb)
  let values : Tensor Float64 (Fin cnt) := Tensor.ofFn fun k => value seed k.1
  check (width indices == expectedWidth bound) s!"dup indices width, bound {bound}"
  match CooTensor.mk? (I := Fin n) indices values with
  | none => throw (IO.userError "CooTensor test failed: mk? rejects the duplicates")
  | some x =>
    let pairs := (List.range cnt).map fun k => (p k, value seed k)
    checkTensor x pairs true s!"dup (n = {n}, cnt = {cnt}, range {range}, bound {bound})"
    let d := CooTensor.toDense x
    for q in [0:n] do
      if h : q < n then
        check ((d[(⟨q, h⟩ : Fin n)]).toBits == (refAt x q).toBits)
          s!"dup: toDense[{q}] = {d[(⟨q, h⟩ : Fin n)]}, fold {refAt x q} (width {width x.indices.table})"

/-- `compress` and `toSparseVector` of the tensor of the pseudo-random positions below
`range` (unsorted, with duplicates), stored with the bound `bound`, against the model: the sorted
distinct positions with the sums in stored order from `0.0`, bit for bit. -/
def checkCompress (n cnt range bound seed : Nat) (hr : 0 < range) (hrn : range ≤ n)
    (hnb : n ≤ bound) : IO Unit := do
  let p (k : Nat) : Nat := prng (seed + 29 * k) / 2 ^ 7 % range
  let indices := IndexArray.ofFn (n := cnt) bound (fun k => p k.1)
    (fun _ => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.mod_lt _ hr) hrn) hnb)
  let values : Tensor Float64 (Fin cnt) := Tensor.ofFn fun k => value seed k.1
  let what := s!"compress (n = {n}, cnt = {cnt}, range {range}, bound {bound})"
  check (width indices == expectedWidth bound) s!"{what}: indices width"
  match CooTensor.mk? (I := Fin n) indices values with
  | none => throw (IO.userError "CooTensor test failed: mk? rejects the entries")
  | some x =>
    let pairs := (List.range cnt).map fun k => (p k, value seed k)
    let model := denseModel n pairs
    let kept := (List.range n).filter fun q => pairs.any (·.1 == q)
    let c := CooTensor.compress x
    check (c.nnz == kept.length) s!"{what}: nnz {c.nnz}, expected {kept.length}"
    check (c.indices.table.toList == kept) s!"{what}: sorted distinct positions"
    check (width c.indices.table == expectedWidth n) s!"{what}: width of the compressed positions"
    for h : j in [0:c.nnz] do
      if hj : j < c.nnz then
        check ((c.values[(⟨j, hj⟩ : Fin c.nnz)]).toBits == model[kept[j]!]!.toBits)
          s!"{what}: compressed value {j}"
    let sv := CooTensor.toSparseVector x
    check (sv.nnz == kept.length) s!"{what}: toSparseVector nnz"
    let d := SparseVector.toDense sv
    for q in [0:n] do
      if hq : q < n then
        check ((sv[(⟨q, hq⟩ : Fin n)]).toBits == model[q]!.toBits)
          s!"{what}: toSparseVector[{q}] = {sv[(⟨q, hq⟩ : Fin n)]}, expected {model[q]!}"
        check ((d[(⟨q, hq⟩ : Fin n)]).toBits == model[q]!.toBits) s!"{what}: toDense (toSparseVector)[{q}]"

/-- `ofFn` and `toDense` on `Fin a × Fin b`: the position is `j + b * i`. -/
def checkPairs (a b cnt seed : Nat) (ha : 0 < a) (hb : 0 < b) : IO Unit := do
  let ent (k : Nat) : (Fin a × Fin b) × Float64 :=
    let p := entry (a * b) seed (k / 2)
    (( ⟨p / b, by have := entry_lt (a * b) seed (k / 2) (Nat.mul_pos ha hb)
                  exact (Nat.div_lt_iff_lt_mul hb).2 this⟩,
       ⟨p % b, Nat.mod_lt _ hb⟩), value seed k)
  let x : CooTensor Float64 (Fin a × Fin b) := CooTensor.ofFn (n := cnt) fun k => ent k.1
  let pairs := (List.range cnt).map fun k => (entry (a * b) seed (k / 2), value seed k)
  check (x.indices.table.toList == pairs.map (·.1)) "pairs: the positions are j + b * i"
  let d := CooTensor.toDense x
  let model := denseModel (a * b) pairs
  for i in [0:a] do
    for j in [0:b] do
      if hi : i < a then
        if hj : j < b then
          check ((d[((⟨i, hi⟩, ⟨j, hj⟩) : Fin a × Fin b)]).toBits == model[j + b * i]!.toBits)
            s!"pairs: toDense[{i}, {j}]"
          let r := Fin.foldl x.nnz (fun acc k => if x.indices.table[k] = j + b * i then acc + x.values[k]
            else acc) 0
          check ((d[((⟨i, hi⟩, ⟨j, hj⟩) : Fin a × Fin b)]).toBits == r.toBits)
            s!"pairs: toDense[{i}, {j}] against the fold"

def run : IO Unit := do
  for (n, cnt, range) in [(1, 0, 1), (1, 5, 1), (7, 0, 7), (7, 30, 3), (7, 30, 7), (60, 200, 20),
      (60, 200, 60), (60, 10, 60)] do
    for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
      if hr : 0 < range then
        if hrn : range ≤ n then
          if hnb : n ≤ bound then checkCompress n cnt range bound (n + cnt) hr hrn hnb
          else throw (IO.userError "bound")
        else throw (IO.userError "range")
      else throw (IO.userError "range")
  for (n, cnt, range) in [(1, 30, 1), (7, 100, 3), (7, 100, 7), (300, 1000, 40), (300, 1000, 300)] do
    for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
      if hr : 0 < range then
        if hrn : range ≤ n then
          if hnb : n ≤ bound then checkDup n cnt range bound (n + cnt) hr hrn hnb
          else throw (IO.userError "bound")
        else throw (IO.userError "range")
      else throw (IO.userError "range")
  for n in [1, 2, 7, 300] do
    for cnt in [0, 1, 2, 5, 40] do
      for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
        if hn : 0 < n then
          if hnb : n ≤ bound then checkMk n cnt bound (n + cnt) hn hnb true
          else throw (IO.userError "bound")
        else throw (IO.userError "n")
      if hn : 0 < n then checkAssemble n cnt (n + cnt + 3) hn true
      else throw (IO.userError "n")
  -- no dense tensor: indices spread over `Fin (2 ^ 40)` and `Fin (2 ^ 70)`
  for cnt in [0, 1, 6, 40] do
    checkAssemble (2 ^ 31) cnt (cnt + 1) (by decide) false
    checkAssemble (2 ^ 40) cnt (cnt + 2) (by decide) false
    checkAssemble (2 ^ 70) cnt (cnt + 3) (by decide) false
  for (a, b, cnt) in [(1, 1, 3), (3, 4, 0), (3, 4, 20), (5, 2, 31), (3, 4, 200), (5, 2, 150)] do
    if ha : 0 < a then
      if hb : 0 < b then checkPairs a b cnt (a + b + cnt) ha hb
      else throw (IO.userError "b")
    else throw (IO.userError "a")

end NumLean.Tests.CooTensor
