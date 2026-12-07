/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Sparse.SparseVectorRun

@[expose] public section

/-! Run-time tests of the compiled `CooTensor.compress` (`Internal.compress`: the dispatch of the sort, run
numbering and scatter-add kernel) and of `toSparseVector`, which uses it. The positions are stored in the three storages
(`IndexArray.ofFn` at the bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`), and the width of the input and of the
compressed positions (chosen from `nI`) is checked. The values are `Float64`s with `-0.0`, NaN payloads
and large values, compared bit for bit (`Float.toBits`):

* on small `nI` (`Fin n` and `Fin a × Fin b`) against the formula of `compress` (`Internal.compressFormula`), run here
  as written (`referenceCompress`), and against the model;
* on `nI = 2 ^ 40` and `2 ^ 70` (as `Fin` and as `Fin a × Fin b`), where the formula cannot run (it
  enumerates `Fin nI`), against the model: the sorted distinct positions, each with the sum of its
  entries in stored order from `0.0`.

The patterns: random positions with many duplicates, spread over the whole space, sorted, reversed, all
equal, one entry, and no entry. -/

namespace NumLean.Tests.CooTensorCompress

open NumLean NumLean.Tests.IndexArray NumLean.Tests.SparseVector

/-- `compress` as the formula spells it, `Internal.compressFormula` with the values read from `toDense`:
the compiled `compress` is the kernel, so the test spells the formula out to run it. -/
def referenceCompress {I : Type} {nI : Nat} [IndexType I nI] (x : CooTensor Float64 I) :
    CooTensor Float64 I :=
  ⟨(SparseVector.Internal.keptPositions nI (CooTensor.Internal.hasEntry nI x.indices.table)).length,
    ⟨CooTensor.Internal.compressedIndices nI x.indices.table, SparseVector.Internal.bounded_keptIndices nI _⟩,
    Tensor.ofFn fun j => (CooTensor.toDense x)[(fromFin
      (SparseVector.Internal.keptPositions nI (CooTensor.Internal.hasEntry nI x.indices.table))[j] : I)]⟩

/-- The model of `compress`: the distinct positions in increasing order, each with the sum of its
entries in stored order from `0.0`. -/
def model (pairs : List (Nat × Float64)) : List (Nat × Float64) :=
  -- a stable sort keeps the entries of a position in stored order
  let sorted := pairs.mergeSort fun a b => a.1 ≤ b.1
  (sorted.foldl (fun (acc : Array (Nat × Float64)) (p, v) =>
    match acc.back? with
    | some (q, s) => if q == p then acc.pop.push (q, s + v) else acc.push (p, 0.0 + v)
    | none => acc.push (p, 0.0 + v)) #[]).toList

/-- The stored data of `c` against the model: the number of entries, the positions, their width (the
one `nI` chooses), and the values bit for bit. -/
def checkAgainst {I : Type} {nI : Nat} [IndexType I nI] (c : CooTensor Float64 I)
    (m : List (Nat × Float64)) (what : String) : IO Unit := do
  check (c.nnz == m.length) s!"{what}: nnz {c.nnz}, expected {m.length}"
  check (c.indices.table.toList == m.map (·.1)) s!"{what}: sorted distinct positions"
  check (width c.indices.table == expectedWidth nI) s!"{what}: width {width c.indices.table} of the positions"
  for h : j in [0:c.nnz] do
    if hj : j < c.nnz then
      check ((c.values[(⟨j, hj⟩ : Fin c.nnz)]).toBits == (m[j]!).2.toBits)
        s!"{what}: value {j} = {c.values[(⟨j, hj⟩ : Fin c.nnz)]}, expected {(m[j]!).2}"

/-- `compress x` against the model (and against the formula if `reference`), and `toSparseVector x`
read through `x[i]` at every model position and at the positions next to them. -/
def checkCompress {I : Type} {nI : Nat} [IndexType I nI] (storeBound : Nat) (positions : List Nat)
    (seed : Nat) (reference : Bool) (what : String) : IO Unit := do
  let cnt := positions.length
  let what := s!"{what} (nI = {nI}, cnt = {cnt}, stored for {storeBound})"
  let arr := positions.toArray
  if hp : ∀ k : Fin cnt, arr[k]! < storeBound then
    let indices := IndexArray.ofFn storeBound (fun k : Fin cnt => arr[k]!) hp
    check (width indices == expectedWidth storeBound) s!"{what}: input width"
    let values : Tensor Float64 (Fin cnt) := Tensor.ofFn fun k => value seed k.1
    match CooTensor.mk? (I := I) indices values with
    | none => throw (IO.userError s!"CooTensor compress test failed: {what}: mk? rejects")
    | some x =>
      let pairs := (List.range cnt).map fun k => (arr[k]!, value seed k)
      let m := model pairs
      checkAgainst (CooTensor.compress x) m s!"{what}: compress"
      if reference then
        let r := referenceCompress x
        checkAgainst r m s!"{what}: reference"
        check ((CooTensor.compress x).indices.table.toList == r.indices.table.toList)
          s!"{what}: compress and the reference"
      let sv := CooTensor.toSparseVector x
      check (sv.nnz == m.length) s!"{what}: toSparseVector nnz"
      let ma := m.toArray
      let valueAt (q : Nat) (j : Nat) : Float64 :=
        match ma[j]? with
        | some (q', v) => if q' == q then v else 0.0
        | none => 0.0
      for h : j in [0:ma.size] do
        let q := (ma[j]!).1
        for (q', v') in [(q, valueAt q j), (q + 1, valueAt (q + 1) (j + 1)), (q - 1, valueAt (q - 1) (j - 1))] do
          if hq : q' < nI then
            let i : I := fromFin ⟨q', hq⟩
            check (sv[i].toBits == v'.toBits) s!"{what}: toSparseVector[{q'}] = {sv[i]}, expected {v'}"
  else throw (IO.userError s!"CooTensor compress test: {what}: a position is not below the bound")

/-- The position patterns of `cnt` entries below `range`: random with many duplicates (a pool of
`cnt / 6 + 1` positions spread over the range), random, sorted, reversed, all equal. -/
def patterns (range cnt seed : Nat) : List (String × List Nat) :=
  let spread (k : Nat) : Nat := prng (seed + 29 * k) % range
  [("duplicates", (List.range cnt).map fun k => spread (k % (cnt / 6 + 1))),
   ("random", (List.range cnt).map spread),
   ("sorted", (List.range cnt).map fun k => (k / 3) * (range / (cnt + 1))),
   ("reversed", (List.range cnt).map fun k => ((cnt - k) / 2) * (range / (cnt + 1))),
   ("equal", (List.range cnt).map fun _ => range - 1)]

/-- All patterns of `cnt ∈ {0, 1, 2, …}` entries below `min nI storeBound`, for the three storages. -/
def checkAll {I : Type} {nI : Nat} [IndexType I nI] (counts : List Nat) (reference : Bool)
    (what : String) : IO Unit := do
  for storeBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
    let range := min nI storeBound
    for cnt in counts do
      for (name, ps) in patterns range cnt (cnt + nI % 1000) do
        checkCompress (I := I) storeBound ps (cnt + 3) reference s!"{what}, {name}"

/-- The kernel that `CooTensor.compress` runs, at the output entry type that `nI` chooses, applies to the
store of the indices of `x` (read through `unsafeStorage`, at each of the three storages): it gives `some`, so the
formula is not the branch that ran in the checks above. -/
unsafe def kernelApplies {I : Type} {nI : Nat} [IndexType I nI] (x : CooTensor Float64 I) : Bool :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage x.indices.table fun s h =>
    if hn : x.nnz < USize.size then
      if nI ≤ 2 ^ 31 then
        (CooTensor.Internal.compressKernel (Ks := Buffer Float64) UInt32 nI s h x.values hn).isSome
      else if nI ≤ 2 ^ 63 then
        (CooTensor.Internal.compressKernel (Ks := Buffer Float64) UInt64 nI s h x.values hn).isSome
      else
        (CooTensor.Internal.compressKernel (Ks := Buffer Float64) Nat nI s h x.values hn).isSome
    else false

/-- `kernelApplies` for the three storages of the input and positions spread over the whole range. -/
unsafe def checkKernelApplies {I : Type} {nI : Nat} [IndexType I nI] (cnt : Nat) (what : String) :
    IO Unit := do
  for storeBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
    let range := min nI storeBound
    let arr := ((List.range cnt).map fun k => prng (cnt + 29 * k) % range).toArray
    if hp : ∀ k : Fin cnt, arr[k]! < storeBound then
      let indices := IndexArray.ofFn storeBound (fun k : Fin cnt => arr[k]!) hp
      let values : Tensor Float64 (Fin cnt) := Tensor.ofFn fun k => value 5 k.1
      match CooTensor.mk? (I := I) indices values with
      | none => throw (IO.userError s!"CooTensor compress test failed: {what}: mk? rejects")
      | some x =>
        check (kernelApplies x) s!"{what} (stored for {storeBound}): the kernel of compress does not apply"
    else throw (IO.userError s!"CooTensor compress test: {what}: a position is not below the bound")

/-- The kernel applies at each output entry type, `nI` below `2 ^ 31`, up to `2 ^ 63` and above. -/
unsafe def runKernelApplies : IO Unit := do
  checkKernelApplies (I := Fin 300) 1000 "kernel, Fin 300"
  checkKernelApplies (I := Fin (2 ^ 40)) 1000 "kernel, Fin (2 ^ 40)"
  checkKernelApplies (I := Fin (2 ^ 70)) 1000 "kernel, Fin (2 ^ 70)"
  checkKernelApplies (I := Fin (2 ^ 35) × Fin (2 ^ 35)) 1000 "kernel, Fin (2 ^ 35) × Fin (2 ^ 35)"

def run : IO Unit := do
  -- small `nI`: against the formula and the model
  checkAll (I := Fin 1) [0, 1, 2, 30] true "Fin 1"
  checkAll (I := Fin 7) [0, 1, 2, 100] true "Fin 7"
  checkAll (I := Fin 300) [0, 1, 2, 7, 1000] true "Fin 300"
  checkAll (I := Fin 3 × Fin 4) [0, 1, 20, 200] true "Fin 3 × Fin 4"
  checkAll (I := Fin 20 × Fin 30) [0, 1, 500] true "Fin 20 × Fin 30"
  -- large `nI`: against the model (the sort takes several passes)
  checkAll (I := Fin (2 ^ 31)) [0, 1, 2, 300, 3000] false "Fin (2 ^ 31)"
  checkAll (I := Fin (2 ^ 40)) [0, 1, 2, 300, 3000] false "Fin (2 ^ 40)"
  checkAll (I := Fin (2 ^ 70)) [0, 1, 2, 300, 3000] false "Fin (2 ^ 70)"
  checkAll (I := Fin (2 ^ 20) × Fin (2 ^ 20)) [0, 1, 300, 3000] false "Fin (2 ^ 20) × Fin (2 ^ 20)"
  checkAll (I := Fin (2 ^ 35) × Fin (2 ^ 35)) [0, 1, 300, 3000] false "Fin (2 ^ 35) × Fin (2 ^ 35)"
  -- the empty tensor
  checkAgainst (CooTensor.compress (CooTensor.empty : CooTensor Float64 (Fin (2 ^ 70)))) []
    "compress empty, Fin (2 ^ 70)"
  checkAgainst (CooTensor.compress (CooTensor.empty : CooTensor Float64 (Fin 5))) [] "compress empty, Fin 5"

end NumLean.Tests.CooTensorCompress
