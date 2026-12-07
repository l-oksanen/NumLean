/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of `CompressedPattern` and `CompressedLayout`: `mk?` accepts and rejects the cases of
the invariant (empty segments, `nnz = 0`, `nOuter = 0`, an index decrease across a segment boundary;
non-monotone pointers, a first pointer `≠ 0`, a last pointer `≠ nnz`, an index `≥ nInner`, a duplicate
and a decrease inside a segment), and `find`, `pointers.segmentOf`, `CompressedLayout.get` and `DecidableEq` against a
brute-force model, with pointers and indices in the three storages (bounds `2 ^ 31`, `2 ^ 40`, `2 ^ 70`),
also of different widths for the pointers and the indices. The linear positions (`positions` at the
row-major, the transposed and the segment reading, and `toLinear`), the search of a linear position
and the entry of the sparse vector of the linear pattern are checked against a listing of the stored
entries, on the listed cases and on random valid patterns (with empty segments and `nnz = 0`).
`ofLinear` of random sorted linear positions (rows with no entry, `nInner = 1`, the first and the last
position) is checked against a model of the CSR arrays, with the round trip `toLinear (ofLinear q) = q`
and the entries of `CompressedLayout.ofLinear`, for linear positions in the three storages. -/

namespace NumLean.Tests.CompressedPattern

open NumLean.Tests.IndexArray

/-- The bounds of the storages, of the pointers and of the indices. -/
def bounds : List Nat := [2 ^ 31, 2 ^ 40, 2 ^ 70]

/-- A case: the pointers, the indices as offsets `c ≤ 8` from `nInner - 8` (so that `c = 8` is the first
index that is out of range), and whether the arrays satisfy the invariant. -/
structure Case where
  name : String
  ptrs : List Nat
  offsets : List Nat
  valid : Bool

def cases : List Case := [
  ⟨"nOuter = 0", [0], [], true⟩,
  ⟨"nnz = 0", [0, 0, 0, 0], [], true⟩,
  ⟨"empty segments", [0, 2, 2, 3, 3], [1, 4, 2], true⟩,
  ⟨"decrease across a boundary", [0, 2, 4], [3, 5, 0, 2], true⟩,
  ⟨"equal across a boundary", [0, 1, 2], [3, 3], true⟩,
  ⟨"single entries", [0, 1, 2, 3], [7, 0, 4], true⟩,
  ⟨"one full segment", [0, 0, 8], [0, 1, 2, 3, 4, 5, 6, 7], true⟩,
  ⟨"several segments", [0, 3, 3, 7, 9], [0, 2, 5, 1, 3, 4, 7, 0, 6], true⟩,
  ⟨"non-monotone pointers", [0, 3, 2, 4], [0, 1, 2, 3], false⟩,
  ⟨"first pointer not 0", [1, 2, 3], [0, 1, 2], false⟩,
  ⟨"last pointer below nnz", [0, 1, 2], [0, 1, 2], false⟩,
  ⟨"last pointer above nnz", [0, 2, 5], [0, 1, 2], false⟩,
  ⟨"pointer above nnz in the middle", [0, 5, 3], [0, 1, 2], false⟩,
  ⟨"index = nInner", [0, 2], [1, 8], false⟩,
  ⟨"index = nInner in the second segment", [0, 1, 2], [3, 8], false⟩,
  ⟨"duplicate inside a segment", [0, 3], [1, 1, 2], false⟩,
  ⟨"duplicate in the second segment", [0, 1, 3], [4, 2, 2], false⟩,
  ⟨"decrease inside a segment", [0, 3], [2, 1, 3], false⟩,
  ⟨"decrease in the second segment", [0, 2, 4], [0, 1, 6, 5], false⟩]

/-- A random valid case: up to `5` segments, each a random set of the offsets `0 … 7` (each offset in
with probability `1 / 4`, so that empty segments and `nnz = 0` occur), in increasing order. -/
def randomCase (seed : Nat) : Case :=
  -- the high bits of `prng`: its low bits have short periods
  let rnd (s : Nat) : Nat := prng (prng s) >>> 32
  let nOuter := rnd seed % 6
  let segs := (List.range nOuter).map fun o =>
    let r := rnd (seed + 100 * (o + 1)) &&& rnd (seed + 100 * (o + 1) + 7)
    (List.range 8).filter fun d => (r >>> d) % 2 == 1
  let ptrs := segs.foldl (fun acc seg => acc ++ [acc.getLast! + seg.length]) [0]
  ⟨s!"random {seed}", ptrs, segs.flatten, true⟩

/-- The random cases. -/
def randomCases : List Case := (List.range 40).map fun i => randomCase (1000 * i + 3)

/-- The value stored at the position `k`. -/
def value (k : Nat) : Float64 := k.toFloat + 0.5

/-- The inner indices to look for: the stored ones and the ones around them, and the values around the
thresholds of the storages. -/
def probes (nInner : Nat) (inds : List Nat) : List Nat :=
  (inds.flatMap fun v => [v - 1, v, v + 1]) ++ [0, 1, 2, nInner - 8, nInner - 3, nInner - 1,
    2 ^ 31 - 1, 2 ^ 31, 2 ^ 32, 2 ^ 63]

/-- The first position `start ≤ k < stop` with the index `n`. -/
def modelFind (ptrs inds : List Nat) (o n : Nat) : Option Nat :=
  (List.range (ptrs[o + 1]! - ptrs[o]!)).find? (fun d => inds[ptrs[o]! + d]! == n) |>.map (ptrs[o]! + ·)

/-- The segment with `ptrs[o] ≤ k < ptrs[o + 1]`. -/
def modelOuter (ptrs : List Nat) (k : Nat) : Option Nat :=
  (List.range (ptrs.length - 1)).find? fun o => ptrs[o]! ≤ k && k < ptrs[o + 1]!

/-- `outer k * so + inds[k] * si` for every stored position `k`, by the listing of the segments. -/
def modelPositions (ptrs inds : List Nat) (so si : Nat) : List Nat :=
  (List.range inds.length).map fun k => (modelOuter ptrs k).getD 0 * so + inds[k]! * si

/-- `positions so si bound` against the model, and its storage chosen from `bound`. -/
def checkPositions {nOuter nInner : Nat} (tag : String) (ptrs inds : List Nat)
    (p : CompressedPattern nOuter nInner) (so si bound : Nat) : IO Unit := do
  if h : ∀ k : Fin p.nnz, (p.pointers.segmentOf k).1 * so + p.indices.table[k] * si < bound then
    let x := CompressedPattern.Internal.linearCompiled p so si bound h
    let want := modelPositions ptrs inds so si
    check (x.toList == want) s!"positions {so} {si} ({tag}): {x.toList}, {want}"
    check (width x == expectedWidth bound) s!"positions {so} {si} width ({tag})"
  else
    throw (IO.userError s!"CompressedPattern test failed: positions {so} {si} bound {bound} ({tag})")

/-- The linear positions against the model: `positions` at the row-major, the transposed and the
segment reading, `toLinear`, and the search of the linear position `n + nInner * o` against `find`. -/
def checkLinear (tag : String) (nOuter nInner : Nat) (ptrs inds : List Nat)
    (p : CompressedPattern nOuter nInner) : IO Unit := do
  checkPositions tag ptrs inds p nInner 1 (nOuter * nInner)
  checkPositions tag ptrs inds p 1 nOuter (nOuter * nInner)
  checkPositions tag ptrs inds p 1 0 nOuter
  checkPositions tag ptrs inds p 1 0 (2 ^ 70)
  let lin := p.toLinear
  let want := (List.range inds.length).map fun k => inds[k]! + nInner * (modelOuter ptrs k).getD 0
  check (lin.nnz == inds.length) s!"toLinear nnz ({tag})"
  check (lin.indices.table.toList == want) s!"toLinear ({tag}): {lin.indices.table.toList}, {want}"
  check (width lin.indices.table == expectedWidth (nOuter * nInner)) s!"toLinear width ({tag})"
  for o in List.finRange nOuter do
    for n in probes nInner inds do
      if n < nInner then
        let got := (lin.indices.table.findSorted 0 lin.nnz (n + nInner * o.1)).map (·.1)
        let want := modelFind ptrs inds o.1 n
        check (got == want) s!"findSorted toLinear {o} {n} ({tag}): {got}, {want}"

/-- The model against `p`: sizes, entries, widths, `find`, `pointers.segmentOf`, and the entry of the layout. -/
def checkPattern (c : Case) (pb ib : Nat) (nOuter nInner : Nat) (inds : List Nat)
    (p : CompressedPattern nOuter nInner) : IO Unit := do
  let tag := s!"{c.name}, pointers {pb}, indices {ib}"
  check (p.nnz == inds.length) s!"nnz ({tag})"
  check (width p.pointers.table == expectedWidth pb) s!"pointers width ({tag})"
  check (width p.indices.table == expectedWidth ib) s!"indices width ({tag})"
  check (p.pointers.table.toList == c.ptrs) s!"pointers ({tag})"
  check (p.indices.table.toList == inds) s!"indices ({tag})"
  for o in List.finRange nOuter do
    check (p.pointers.start o == c.ptrs[o.1]!) s!"start {o} ({tag})"
    check (p.pointers.finish o == c.ptrs[o.1 + 1]!) s!"stop {o} ({tag})"
    for n in probes nInner inds do
      let got := (p.find o n).map (·.1)
      let want := modelFind c.ptrs inds o.1 n
      check (got == want) s!"find {o} {n} ({tag}): {got}, {want}"
  for k in List.finRange p.nnz do
    let got := (p.pointers.segmentOf k).1
    let want := modelOuter c.ptrs k.1
    check (some got == want) s!"outer {k} ({tag}): {got}, {want}"
  checkLinear tag nOuter nInner c.ptrs inds p

/-- The layout of the pattern with the values `value k`: `get` against the model, bit for bit. -/
def checkLayout (c : Case) (pb ib : Nat) (nOuter nInner : Nat) (inds : List Nat)
    (L : CompressedLayout Float64 nOuter nInner) : IO Unit := do
  let tag := s!"{c.name}, pointers {pb}, indices {ib}"
  for o in List.finRange nOuter do
    for n in probes nInner inds do
      if h : n < nInner then
        let got := (L.get o ⟨n, h⟩).toBits
        let want := match modelFind c.ptrs inds o.1 n with
          | some k => (value k).toBits
          | none => (0.0 : Float64).toBits
        check (got == want) s!"get {o} {n} ({tag}): {got}, {want}"
        let v : SparseVector Float64 (Fin nOuter × Fin nInner) := ⟨L.pattern.toLinear, L.values⟩
        let gotLinear := v[(o, (⟨n, h⟩ : Fin nInner))].toBits
        check (gotLinear == want) s!"toLinear entry {o} {n} ({tag}): {gotLinear}, {want}"

/-- One case at one pair of storages. -/
def checkCase (c : Case) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) : IO Unit := do
  let nOuter := c.ptrs.length - 1
  let nInner := ib - 1
  let inds := c.offsets.map fun d => nInner - 8 + d
  let ptr : IndexArray (nOuter + 1) := IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb)
    (fun _ => Nat.mod_lt _ hpb)
  let ind : IndexArray c.offsets.length := IndexArray.ofFn ib (fun i => (nInner - 8 + c.offsets[i.1]!) % ib)
    (fun _ => Nat.mod_lt _ hib)
  let tag := s!"{c.name}, pointers {pb}, indices {ib}"
  let values : Tensor Float64 (Fin c.offsets.length) := Tensor.ofFn fun k => value k.1
  match CompressedPattern.mk? (nInner := nInner) ptr ind,
      CompressedLayout.mk? (X := Float64) (nInner := nInner) ptr ind values with
  | some p, some L =>
    check c.valid s!"mk? accepted an invalid pattern ({tag})"
    checkPattern c pb ib nOuter nInner inds p
    check (L.pattern == p) s!"layout pattern ({tag})"
    checkLayout c pb ib nOuter nInner inds L
  | none, none => check (!c.valid) s!"mk? rejected a valid pattern ({tag})"
  | _, _ => throw (IO.userError s!"CompressedPattern test failed: mk? disagree ({tag})")

/-- Equal entries in different storages are equal patterns; different entries are not. `empty` has
no stored entry and every pointer `0`. -/
def checkEq (pb pb' ib ib' : Nat) (hpb : 0 < pb) (hpb' : 0 < pb') (hib : 0 < ib) (hib' : 0 < ib') :
    IO Unit := do
  let mk (c : Case) (pb ib : Nat) (hpb : 0 < pb) (hib : 0 < ib) :
      Option (CompressedPattern (c.ptrs.length - 1) (2 ^ 31 - 1)) :=
    CompressedPattern.mk? (IndexArray.ofFn pb (fun i => c.ptrs[i.1]! % pb) (fun _ => Nat.mod_lt _ hpb))
      (IndexArray.ofFn (n := c.offsets.length) ib (fun i => (2 ^ 31 - 9 + c.offsets[i.1]!) % ib)
        (fun _ => Nat.mod_lt _ hib))
  let tag := s!"pointers {pb}, {pb'}, indices {ib}, {ib'}"
  for c in cases do
    for d in cases do
      if h : c.ptrs.length = d.ptrs.length then
        match mk c pb ib hpb hib, mk d pb' ib' hpb' hib' with
        | some p, some q =>
          let q : CompressedPattern (c.ptrs.length - 1) (2 ^ 31 - 1) := h ▸ q
          check (decide (p = q) == (c.ptrs == d.ptrs && c.offsets == d.offsets))
            s!"DecidableEq {c.name} / {d.name} ({tag})"
        | _, _ => pure ()
  for n in [0, 1, 4] do
    let e : CompressedPattern n (2 ^ 40) := CompressedPattern.empty n (2 ^ 40)
    check (e.nnz == 0) "empty nnz"
    check (e.pointers.table.toList == List.replicate (n + 1) 0) "empty pointers"
    check (e.indices.table.toList == []) "empty indices"
    check (decide (e = CompressedPattern.empty n (2 ^ 40))) "empty = empty"
    for o in List.finRange n do
      check ((e.find o 0).isNone && e.pointers.start o == 0 && e.pointers.finish o == 0) "empty find"
    match CompressedPattern.mk? (nInner := 2 ^ 40) (IndexArray.ofFn (n := n + 1) pb (fun _ => 0)
        (fun _ => hpb)) (IndexArray.ofFn (n := 0) ib (fun i => i.elim0) (fun i => i.elim0)) with
    | some q => check (decide (q = CompressedPattern.empty n (2 ^ 40))) s!"mk? zeros = empty ({tag})"
    | none => throw (IO.userError s!"CompressedPattern test failed: mk? zeros ({tag})")

/-- Random sorted linear positions below `nOuter * nInner`: in every row a random subset of the inner
indices `0, 1, 2, nInner / 2, nInner - 3, nInner - 2, nInner - 1` (each with probability `1 / 2`, a row
empty with probability `1 / 4`); with `ends`, the first and the last position are always in. -/
def randomLinear (nOuter nInner seed : Nat) (ends : Bool) : List Nat :=
  let rnd (s : Nat) : Nat := prng (prng s) >>> 32
  let cands := ([0, 1, 2, nInner / 2, nInner - 3, nInner - 2, nInner - 1].filter (· < nInner)).mergeSort
    |>.eraseDups
  (List.range nOuter).flatMap fun o =>
    let r := rnd (seed + 17 * o)
    let empty := r % 4 == 0
    (cands.zipIdx.filter fun (c, d) =>
      (ends && ((o == 0 && c == 0) || (o + 1 == nOuter && c + 1 == nInner))) ||
        (!empty && (r >>> (d + 2)) % 2 == 1)).map fun (c, _) => c + nInner * o

/-- The CSR arrays of sorted linear positions: the pointers by the prefix sums of the row lengths, the
indices the remainders. -/
def modelCsr (nOuter nInner : Nat) (pos : List Nat) : List Nat × List Nat :=
  let lengths := (List.range nOuter).map fun o => (pos.filter fun v => v / nInner == o).length
  (lengths.foldl (fun acc l => acc ++ [acc.getLast! + l]) [0], pos.map (· % nInner))

/-- `ofLinear` of the positions `pos` stored with the bound `sb` against the model of the CSR arrays,
the round trip, and the entries of `CompressedLayout.ofLinear` against the listing. -/
def checkOfLinear (nOuter nInner sb : Nat) (hsb : 0 < sb) (pos : List Nat) : IO Unit := do
  let tag := s!"ofLinear {nOuter} x {nInner}, storage {sb}, {pos.length} positions"
  let x : IndexArray pos.length := IndexArray.ofFn sb (fun i => pos[i.1]! % sb) (fun _ => Nat.mod_lt _ hsb)
  check (pos.all (· < sb)) s!"positions below the storage bound ({tag})"
  if h : x.Sorted 0 pos.length ∧ x.Bounded (nOuter * nInner) then
    let q : SparseVector.Pattern (nOuter * nInner) := ⟨pos.length, ⟨x, h.2⟩, h.1⟩
    let p := CompressedPattern.ofLinear q
    let (ptrs, inds) := modelCsr nOuter nInner pos
    check (p.nnz == pos.length) s!"nnz ({tag})"
    check (p.pointers.table.toList == ptrs) s!"pointers ({tag}): {p.pointers.table.toList}, {ptrs}"
    check (p.indices.table.toList == inds) s!"indices ({tag}): {p.indices.table.toList}, {inds}"
    check (width p.pointers.table == expectedWidth (pos.length + 1)) s!"pointers width ({tag})"
    check (width p.indices.table == expectedWidth nInner) s!"indices width ({tag})"
    check (p.toLinear.indices.table.toList == pos) s!"toLinear ofLinear entries ({tag})"
    check (decide (p.toLinear = q)) s!"toLinear ofLinear ({tag})"
    let values : Tensor Float64 (Fin q.nnz) := Tensor.ofFn fun k => value k.1
    let L := CompressedLayout.ofLinear q values
    for o in List.finRange nOuter do
      for n in probes nInner inds do
        if hn : n < nInner then
          let got := (L.get o ⟨n, hn⟩).toBits
          let want := match pos.idxOf? (n + nInner * o.1) with
            | some k => (value k).toBits
            | none => (0.0 : Float64).toBits
          check (got == want) s!"get {o} {n} ({tag}): {got}, {want}"
  else
    throw (IO.userError s!"CompressedPattern test failed: positions not a pattern ({tag})")

/-- The shapes: no row, one inner index, small, and `nInner` close to `sb / nOuter` so that the linear
positions reach the storage bound. -/
def ofLinearShapes (sb : Nat) : List (Nat × Nat) :=
  [(0, 5), (1, 1), (5, 1), (3, 7), (4, 3), (1, sb), (3, sb / 3), (6, sb / 6)]

def runOfLinear : IO Unit := do
  for sb in bounds do
    if hsb : 0 < sb then
      for (nOuter, nInner) in ofLinearShapes sb do
        for seed in List.range 6 do
          checkOfLinear nOuter nInner sb hsb (randomLinear nOuter nInner (31 * seed + nOuter) (seed % 2 == 0))
        checkOfLinear nOuter nInner sb hsb []

def run : IO Unit := do
  for pb in bounds do
    for ib in bounds do
      if hpb : 0 < pb then
        if hib : 0 < ib then
          for c in cases ++ randomCases do
            checkCase c pb ib hpb hib
          for pb' in bounds do
            if hpb' : 0 < pb' then
              for ib' in bounds do
                if hib' : 0 < ib' then
                  checkEq pb pb' ib ib' hpb hpb' hib hib'
  runOfLinear

end NumLean.Tests.CompressedPattern
