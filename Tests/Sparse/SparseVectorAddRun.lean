module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import NumLean
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of the merge body of `SparseVector.add` (`x + y`): the nine pairs of input storages
(index arrays built for the bounds `2 ^ 31`, `2 ^ 40` and `2 ^ 70`), patterns that overlap, are
disjoint, identical or nested, or have one or both sides empty, on the index spaces `Fin n` for small
`n` (output storage 32-bit, also checked through `toDense`), `Fin (2 ^ 40)` (64-bit) and `Fin (2 ^ 70)`
(`Nat`). The indices and the values (by `Float.toBits`, with `-0.0` among them) are compared with a
model merge of the stored pairs computed here, and the width of the output with the one that the
bound of the space chooses. The kernel is also called directly, through the test-local `kernelRuns`, to
check that it runs (and not the formula) on every input. -/

namespace NumLean.Tests.SparseVectorAdd

open NumLean.Tests.IndexArray

/-- The values: `-0.0`, `0.0`, ordinary numbers and a large one; no NaN. -/
def value (seed k : Nat) : Float64 :=
  match prng (seed + 37 * k) / 2 ^ 7 % 6 with
  | 0 => -0.0
  | 1 => 0.0
  | 2 => k.toFloat + 0.5
  | 3 => -(k.toFloat) - 0.25
  | 4 => 1e300
  | _ => 3.0

/-- Sorted without duplicates. -/
def normalize (l : List Nat) : List Nat :=
  (l.mergeSort (· ≤ ·)).eraseDups

/-- The positions of the two sides for the kind of pattern, below the limits `lx` and `ly`
(each the smaller of the space size and the bound of the storage), with `m` small positions:
0 overlap, 1 disjoint, 2 identical, 3 nested, 4 `x` empty, 5 `y` empty, 6 both empty. The large
positions near the limits exercise the widths. -/
def positions (kind m lx ly : Nat) : List Nat × List Nat :=
  let l := min lx ly
  let small (f : Nat → Nat) (lim : Nat) := ((List.range m).map f).filter (· < lim)
  match kind with
  | 0 => (normalize (small (2 * ·) lx ++ [lx - 1]), normalize (small (3 * ·) ly ++ [ly - 2, ly - 1]))
  | 1 =>
    let topEven (L : Nat) := if (L - 1) % 2 = 0 then L - 1 else L - 2
    let topOdd (L : Nat) := if (L - 1) % 2 = 1 then L - 1 else L - 2
    (normalize ((small (2 * ·) lx ++ [topEven lx]).filter (· % 2 = 0)),
      normalize ((small (2 * · + 1) ly ++ [topOdd ly]).filter (· % 2 = 1)))
  | 2 => let p := normalize (small (5 * ·) l ++ [l - 1]); (p, p)
  | 3 => (normalize (small id l ++ [l - 1]), normalize (small (2 * ·) l ++ [l - 1]))
  | 4 => ([], normalize (small (3 * ·) ly ++ [ly - 1]))
  | 5 => (normalize (small (3 * ·) lx ++ [lx - 1]), [])
  | _ => ([], [])

/-- The model merge of two sorted lists of stored pairs. -/
def mergeModel (xs ys : List (Nat × Float64)) : List (Nat × Float64) :=
  match xs, ys with
  | [], ys => ys
  | xs, [] => xs
  | (p, v) :: xs', (q, w) :: ys' =>
    if p < q then (p, v) :: mergeModel xs' ((q, w) :: ys')
    else if q < p then (q, w) :: mergeModel ((p, v) :: xs') ys'
    else (p, v + w) :: mergeModel xs' ys'
termination_by xs.length + ys.length

/-- The merge kernel at the output entry type `κ` on the storages of `x` and `y`, through the unchecked
dispatch `unsafeWithStorage` (test only): whether it runs, that is, gives `some`. -/
unsafe def kernelRunsAt (κ : Type) [IndexInteger κ] {n : Nat} (x y : SparseVector Float64 (Fin n)) :
    Bool :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage x.indices fun sa ha =>
    NumLean.Tests.UnsafeStorage.unsafeWithStorage y.indices fun sb hb =>
      (SparseVector.Internal.mergeKernel (X := Float64) κ sa ha sb hb x.values.data x.values.size_data
        y.values.data y.values.size_data).isSome

/-- `kernelRunsAt` at the output entry type that `SparseVector.Internal.add` chooses from `n`. -/
unsafe def kernelRuns {n : Nat} (x y : SparseVector Float64 (Fin n)) : Bool :=
  if n ≤ 2 ^ 31 then kernelRunsAt UInt32 x y
  else if n ≤ 2 ^ 63 then kernelRunsAt UInt64 x y
  else kernelRunsAt Nat x y

/-- The sparse vector on `Fin n` with the stored pairs `pairs`, its indices stored for `bound`. -/
def build (n bound : Nat) (pairs : List (Nat × Float64)) : IO (SparseVector Float64 (Fin n)) := do
  let arr := pairs.toArray
  if hb : 0 < bound then
    let indices := IndexArray.ofFn (n := arr.size) bound (fun k => arr[k].1 % bound)
      (fun _ => Nat.mod_lt _ hb)
    check (width indices == expectedWidth bound) s!"add: input width {width indices}, bound {bound}"
    let values : Tensor Float64 (Fin arr.size) := Tensor.ofFn fun k => arr[k].2
    match SparseVector.mk? (I := Fin n) indices values with
    | some x => return x
    | none => throw (IO.userError s!"SparseVector add test failed: mk? rejects (n = {n}, bound {bound})")
  else throw (IO.userError "bound")

/-- `x + y` against the model, for the kind of pattern, on `Fin n` with the indices of `x` stored for
`bx` and those of `y` for `by'`. -/
def check1 (n bx by' kind seed : Nat) (dense : Bool) : IO Unit := do
  let (px, py) := positions kind 40 (min n bx) (min n by')
  let xs := px.zipIdx.map fun (q, k) => (q, value seed k)
  let ys := py.zipIdx.map fun (q, k) => (q, value (seed + 11) k)
  let x ← build n bx xs
  let y ← build n by' ys
  let what := s!"(n = {n}, widths {width x.indices}/{width y.indices}, kind {kind})"
  let ran := unsafe kernelRuns x y
  check ran s!"add: the merge kernel does not run {what}"
  let model := mergeModel xs ys
  let z := x + y
  check (z.nnz == model.length) s!"add nnz {z.nnz}, expected {model.length} {what}"
  check (width z.indices == expectedWidth n) s!"add output width {width z.indices} {what}"
  for h : k in [0:z.nnz] do
    have hk : k < z.nnz := h.upper
    let (q, v) := model[k]!
    check (z.indices[k] == q) s!"add index {k}: {z.indices[k]}, expected {q} {what}"
    check (z.values[(⟨k, hk⟩ : Fin z.nnz)].toBits == v.toBits)
      s!"add value {k}: {z.values[(⟨k, hk⟩ : Fin z.nnz)]}, expected {v} {what}"
  if dense then
    let d := SparseVector.toDense z
    let dm := model.foldl (fun (a : Array Float64) (q, v) => a.set! q v) (Array.replicate n 0.0)
    for q in [0:n] do
      if h : q < n then
        check (d[(⟨q, h⟩ : Fin n)].toBits == dm[q]!.toBits) s!"toDense (x + y) at {q} {what}"

def run : IO Unit := do
  let bounds := [2 ^ 31, 2 ^ 40, 2 ^ 70]
  for bx in bounds do
    for by' in bounds do
      for kind in [0:7] do
        for n in [1, 2, 7, 300] do
          check1 n bx by' kind (n + kind) true
        check1 (2 ^ 40) bx by' kind kind false
        check1 (2 ^ 70) bx by' kind kind false

end NumLean.Tests.SparseVectorAdd
