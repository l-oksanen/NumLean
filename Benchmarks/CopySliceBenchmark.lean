/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
`TensorType.copySlice` of contiguous and strided slices of `Float^[n]` (`Buffer Float`).

A `copySlice` whose source and destination maps are contiguous is one `memcpy`; the strided case
takes the general element loop.

Rows, for `N ∈ {8, 64, 1024, 65536, 10⁶}` elements (`8N` bytes), source and destination of
`N + 272` elements (the strided source of `2N + 16`):
* `contiguous 1D`: `Layout.contiguous1D` at source offset 3 and destination offset 5, shape `h(N)`;
* `contiguous 2D`: whole rows of the row-major shape `h(N/8, 8)`, the same offsets (a contiguous
  block, but a rank-2 map);
* `strided (src stride 2)`: source `strided1D 3 2`, destination contiguous at 5: the general path,
  which must stay unchanged;
* `contiguous 1D, dst 261` and `contiguous 2D, dst 261`: the same copies with the destination at
  offset 261 instead of 5. They are there because at large `N` the element loop of the offsets 3 → 5
  (source and destination streams `16` bytes apart modulo 4096, both buffers page aligned) runs at
  about 6 ns per element, 4K aliasing between the loads and the in-flight stores, and at 1.1 ns
  per element when the destination is moved by 2 KiB (checked: only the offset changed); the rows
  at the nonzero offsets 3 → 5 are the ones of interest, the `261` rows show the loop without
  that effect;
* reference: core `ByteArray.copySlice` of the same `8N` bytes between two raw byte arrays (the
  `memcpy` floor), at the byte offsets of the row (`24 → 40`, and `24 → 2088` for the `261` rows).

The destination is threaded through the repetitions (`dst := copySlice src srcMap dst dstMap`), so
it stays exclusive and the copy is in place; every row reads two entries of the final destination
into the checksum column. Inputs are built outside the timed region. Each trial times `reps`
repetitions of the row and of the reference alternately (the row first in even trials, the
reference first in odd ones, the `timePair` scheme of `Benchmarks/ForAllBenchmark.lean`), on the
nanosecond clock, and the best of the trials is reported, in ns per element and ns per call;
`reps` is about `4·10⁶ / N` (at least 4).

Run it pinned to an idle odd P-core thread:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/copySliceBenchmark [trials [rows …]]`
(default: 16 trials, `rows = 1 8 128 8192 125000`, i.e. `N = 8 · rows`).
-/

open NumLean NumLean.Tensor

namespace Benchmarks.CopySliceBenchmark

/-! ### Layouts -/

/-- Whole rows of the row-major shape `h(rows, 8)` placed at offset `off` of `M` elements. -/
def block2D (rows off M : Nat) (h : off + rows * 8 ≤ M) : Layout h(rows, 8) h(M) :=
  (FinHTupleMap.contiguous1D (len := rows * 8) (n := M) off h).comp
    ((FinHTupleMap.rowMajorMap h(rows, 8)).cast h(rows, 8) h(rows * 8))

theorem injective_block2D (rows off M : Nat) (h : off + rows * 8 ≤ M) :
    (block2D rows off M h).Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_contiguous1D off h)
    (FinHTupleMap.Lemmas.injective_of_cast _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _))

/-! ### Rows -/

structure Cell where
  name : String
  n : Nat
  reps : Nat
  nsRow : Float
  nsRef : Float
  check : Float

def bestOf (best : Nat) (t : Nat) : Nat := if best == 0 || t < best then t else best

/-- Times `reps` repetitions of `stepA` (on its own output, starting from `a0`) and of `stepB`
alternately, `trials` times each after one untimed repetition each; the best of the trials, in ns
per repetition. -/
@[inline] def timePair {α β : Type} (name : String) (n reps trials : Nat)
    (a0 : α) (stepA : α → α) (chkA : α → Float)
    (b0 : β) (stepB : β → β) (chkB : β → Float) : IO Cell := do
  let mut a := stepA a0
  let mut b := stepB b0
  let mut bestA := 0
  let mut bestB := 0
  for trial in [0:trials] do
    if trial % 2 == 0 then
      let t0 ← IO.monoNanosNow
      for _ in [0:reps] do
        a := stepA a
      let t1 ← IO.monoNanosNow
      for _ in [0:reps] do
        b := stepB b
      let t2 ← IO.monoNanosNow
      bestA := bestOf bestA (t1 - t0)
      bestB := bestOf bestB (t2 - t1)
    else
      let t0 ← IO.monoNanosNow
      for _ in [0:reps] do
        b := stepB b
      let t1 ← IO.monoNanosNow
      for _ in [0:reps] do
        a := stepA a
      let t2 ← IO.monoNanosNow
      bestB := bestOf bestB (t1 - t0)
      bestA := bestOf bestA (t2 - t1)
  let per (ns : Nat) : Float := Float.ofNat ns / Float.ofNat reps
  return { name, n, reps, nsRow := per bestA, nsRef := per bestB, check := chkA a + chkB b }

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

def fmt (x : Float) : String :=
  let t := (x * 100.0).round.toUInt64.toNat
  s!"{t / 100}.{if t % 100 < 10 then "0" else ""}{t % 100}"

def printCell (c : Cell) : IO Unit :=
  let n := Float.ofNat c.n
  IO.println s!"{padRight 24 c.name}{padRight 9 (toString c.n)}{padRight 10 (fmt (c.nsRow / n))}{padRight 12 (fmt c.nsRow)}{padRight 10 (fmt (c.nsRef / n))}{padRight 12 (fmt c.nsRef)}{padRight 8 (fmt (c.nsRow / c.nsRef))}{c.check}"

def mkTensor (m salt : Nat) : Float^[m] :=
  Tensor.ofFn fun i => Float.ofNat ((i.1 * 17 + salt * 31 + 13) % 1024) / 1024.0

/-- Two entries of a tensor, so that the final destination is consumed. -/
def sample {m : Nat} (x : Float^[m]) (i j : Nat) : Float :=
  x.data.getD i 0.0 + x.data.getD j 0.0

def byteSample (b : ByteArray) (i j : Nat) : Float :=
  Float.ofNat (b.get! i).toNat + Float.ofNat (b.get! j).toNat

/-- The rows of one `N = 8 * rows`. -/
def runRows (trials rows : Nat) : IO Unit := do
  let n := rows * 8
  let reps := max 4 (4000000 / n)
  let m := n + 272
  have hm : 3 + n ≤ m := by omega
  have hd : 5 + n ≤ m := by omega
  have hd' : 261 + n ≤ m := by omega
  have hm2 : 3 + rows * 8 ≤ m := by omega
  have hd2 : 5 + rows * 8 ≤ m := by omega
  have hd2' : 261 + rows * 8 ≤ m := by omega
  have hs : 3 + n * 2 ≤ 2 * n + 16 ∧ 2 ≠ 0 := by omega
  let src : Float^[m] := mkTensor m 1
  let dst : Float^[m] := mkTensor m 2
  let src2 : Float^[2 * n + 16] := mkTensor (2 * n + 16) 3
  let bsrc : ByteArray := ByteArray.mk (Array.ofFn (n := 8 * m) fun i => (i.1 * 7 + 3).toUInt8)
  let bdst : ByteArray := ByteArray.mk (Array.ofFn (n := 8 * m) fun i => (i.1 * 5 + 1).toUInt8)
  let srcMap1 : Layout h(n) h(m) := Layout.contiguous1D 3 hm
  let dstMap1 : Layout h(n) h(m) := Layout.contiguous1D 5 hd
  let dstMap1' : Layout h(n) h(m) := Layout.contiguous1D 261 hd'
  let srcMap2 := block2D rows 3 m hm2
  let dstMap2 := block2D rows 5 m hd2
  let dstMap2' := block2D rows 261 m hd2'
  let srcMapS : Layout h(n) h(2 * n + 16) := FinHTupleMap.strided1D 3 2 hs
  -- the same `8N` bytes: element offsets 3 → 5 and 3 → 261
  let refStep := fun (b : ByteArray) => bsrc.copySlice 24 b 40 (8 * n)
  let refStep' := fun (b : ByteArray) => bsrc.copySlice 24 b 2088 (8 * n)
  let refChk := fun (b : ByteArray) => byteSample b 40 (40 + 8 * n - 1)
  let refChk' := fun (b : ByteArray) => byteSample b 2088 (2088 + 8 * n - 1)
  printCell (← timePair "contiguous 1D" n reps trials dst
    (fun d => TensorType.copySlice src srcMap1 d dstMap1 (FinHTupleMap.Lemmas.injective_contiguous1D 5 hd))
    (fun d => sample d 5 (4 + n)) bdst refStep refChk)
  printCell (← timePair "contiguous 2D" n reps trials dst
    (fun d => TensorType.copySlice src srcMap2 d dstMap2 (injective_block2D rows 5 m hd2))
    (fun d => sample d 5 (4 + n)) bdst refStep refChk)
  printCell (← timePair "strided (src stride 2)" n reps trials dst
    (fun d => TensorType.copySlice src2 srcMapS d dstMap1 (FinHTupleMap.Lemmas.injective_contiguous1D 5 hd))
    (fun d => sample d 5 (4 + n)) bdst refStep refChk)
  printCell (← timePair "contiguous 1D, dst 261" n reps trials dst
    (fun d => TensorType.copySlice src srcMap1 d dstMap1' (FinHTupleMap.Lemmas.injective_contiguous1D 261 hd'))
    (fun d => sample d 261 (260 + n)) bdst refStep' refChk')
  printCell (← timePair "contiguous 2D, dst 261" n reps trials dst
    (fun d => TensorType.copySlice src srcMap2 d dstMap2' (injective_block2D rows 261 m hd2'))
    (fun d => sample d 261 (260 + n)) bdst refStep' refChk')

def run (args : List String) : IO Unit := do
  let trials := (args.head?.bind String.toNat?).getD 16
  IO.println s!"TensorType.copySlice on Float^[n] (Buffer Float), best of {trials} trials, reference: ByteArray.copySlice of the same 8N bytes"
  IO.println s!"{padRight 24 "row"}{padRight 9 "N"}{padRight 10 "ns/elem"}{padRight 12 "ns/call"}{padRight 10 "ref ns/el"}{padRight 12 "ref ns/call"}{padRight 8 "ratio"}checksum"
  IO.println (String.ofList (List.replicate 100 '-'))
  let rowCounts := match args.drop 1 |>.filterMap String.toNat? with
    | [] => [1, 8, 128, 8192, 125000]
    | rs => rs
  for rows in rowCounts do
    runRows trials rows

end Benchmarks.CopySliceBenchmark

def main (args : List String) : IO Unit :=
  Benchmarks.CopySliceBenchmark.run args
