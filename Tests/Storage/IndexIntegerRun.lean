/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of the `IndexInteger` loops and of a test-local width dispatch, on the three storages: kernels
written once over `[IndexInteger ι]` against models computed from `toList`, on full ranges and on
subranges. -/

namespace NumLean.Tests.IndexInteger

open NumLean NumLean.IndexInteger NumLean.Tests.IndexArray

/-- The range `start ≤ k < stop` of `s` as `USize` bounds, if `stop` is in `s`. -/
@[inline] def withRange {ι : Type} [IndexInteger ι] {α : Type} (s : Store ι) (start stop : Nat)
    (default : α) (k : (a b : USize) → b.toNat ≤ size s → α) : α :=
  if h : stop.toUSize.toNat ≤ size s then k start.toUSize stop.toUSize h else default

/-- The sum of the entries at `start ≤ k < stop`, exactly. -/
@[specialize] def sumKernel {ι : Type} [IndexInteger ι] (s : Store ι) (start stop : Nat) : Nat :=
  withRange s start stop 0 fun a b h => foldRange s a b h 0 fun acc x => acc + toNat x

/-- All entries at `start ≤ k < stop` are below `m`. -/
@[specialize] def belowKernel {ι : Type} [IndexInteger ι] (s : Store ι) (start stop m : Nat) :
    Bool :=
  withRange s start stop false fun a b h =>
    allRcoNative (a...b) fun k hk =>
      decide (toNat (uget s k (Nat.lt_of_lt_of_le
        (USize.lt_iff_toNat_lt.mp (Std.Rco.mem_iff.mp hk).2) h)) < m)

/-- The entries at `start ≤ k < stop` are strictly increasing, by the comparison of the class. -/
@[specialize] def increasingKernel {ι : Type} [IndexInteger ι] (s : Store ι) (start stop : Nat) :
    Bool :=
  withRange s start stop false fun a b h => allAdjacent s a b h (· < ·)

/-- The entries through `map` into `Nat`, and into 64-bit words (the entries below `2 ^ 63`) and back. -/
@[specialize] def mapKernel {ι : Type} [IndexInteger ι] (s : Store ι) : Array Nat × Array Nat :=
  let viaNat : Store Nat := map s toNat
  let via64 : Store UInt64 := map s fun x => IndexInteger.ofNat (toNat x)
  (viaNat, (map (κ := Nat) via64 toNat : Array Nat))

/-- `wrap` of the `Nat` store `map` builds holds the entries of `x`. -/
@[specialize] def wrapKernel {ι : Type} [IndexInteger ι] {n : Nat} (s : Store ι) (h : size s = n) :
    IndexArray n :=
  Quot.mk _ (wrap (map (κ := Nat) s toNat) ((size_map _ _).trans h))

/-- The dispatch of these tests: one match on the storage, then the kernel at its entry type. -/
@[inline] unsafe def testWithStorage {α : Type} {n : Nat} (x : IndexArray n)
    (k : {ι : Type} → [IndexInteger ι] → (s : Store ι) → size s = n → α) : α :=
  match x.unsafeStorage with
  | .u32 data h => k (ι := UInt32) data h
  | .u64 data h => k (ι := UInt64) data h
  | .nat data h => k (ι := Nat) data h

unsafe def sumImpl {n : Nat} (x : IndexArray n) (start stop : Nat) : Nat :=
  testWithStorage x fun s _ => sumKernel s start stop

unsafe def belowImpl {n : Nat} (x : IndexArray n) (start stop m : Nat) : Bool :=
  testWithStorage x fun s _ => belowKernel s start stop m

unsafe def increasingImpl {n : Nat} (x : IndexArray n) (start stop : Nat) : Bool :=
  testWithStorage x fun s _ => increasingKernel s start stop

unsafe def mapImpl {n : Nat} (x : IndexArray n) : Array Nat × Array Nat :=
  testWithStorage x fun s _ => mapKernel s

unsafe def wrapImpl {n : Nat} (x : IndexArray n) : IndexArray n :=
  testWithStorage x fun s h => wrapKernel s h

/-- `allRcoNative` over `a...b` against the model `List.all` on `List.range' a (b - a)`. -/
def checkAllRcoNative (a b : Nat) (p : Nat → Bool) (expected : Bool) (name : String) : IO Unit := do
  let model := (List.range' a (b - a)).all p
  check (model == expected) s!"{name}: the model on [{a}, {b})"
  check (allRcoNative (a...b) (fun k _ => p k) == expected) s!"{name}: Nat range [{a}, {b})"
  check (allRcoNative (a.toUSize...b.toUSize) (fun k _ => p k.toNat) == expected)
    s!"{name}: USize range [{a}, {b})"

/-- `allRcoNative` over a `Nat` and a `USize` range: all true, a first failure at the start, in the
middle and at the end, several failures, and an empty range (also with `stop < start`). -/
def checkAllRcoNativeRanges : IO Unit := do
  checkAllRcoNative 0 10 (· < 10) true "all true"
  checkAllRcoNative 3 8 (fun _ => true) true "constant true"
  checkAllRcoNative 0 10 (· ≠ 0) false "failure at the start"
  checkAllRcoNative 0 10 (· ≠ 5) false "failure in the middle"
  checkAllRcoNative 0 10 (· ≠ 9) false "failure at the end"
  checkAllRcoNative 0 10 (· < 5) false "failures from the middle on"
  checkAllRcoNative 4 10 (· ≠ 3) true "the failure is below the range"
  checkAllRcoNative 4 10 (· ≠ 10) true "the failure is at the open end"
  checkAllRcoNative 4 4 (fun _ => false) true "empty range"
  checkAllRcoNative 0 0 (fun _ => false) true "empty range at zero"
  checkAllRcoNative 7 3 (fun _ => false) true "stop below start"
  checkAllRcoNative 2000000 2000300 (· ≠ 2000150) false "large positions"

/-- The model of a subrange: the entries at `start ≤ k < stop`. -/
def slice (l : List Nat) (start stop : Nat) : List Nat := (l.take stop).drop start

/-- The loops on `x` against the model `l = x.toList`, on every subrange of a few lengths. -/
unsafe def checkLoops {n : Nat} (x : IndexArray n) (name : String) : IO Unit := do
  let l := x.toList
  let ranges := [(0, n), (0, 0), (1, n), (0, n / 2), (n / 3, n - 1), (n - 1, n), (n, n)]
  for (a, b) in ranges do
    if a ≤ b ∧ b ≤ n then
      let sl := slice l a b
      check (sumImpl x a b == sl.sum) s!"{name}: sum on [{a}, {b})"
      for m in [0, 1, 1000, 2 ^ 31, 2 ^ 40, 2 ^ 70, sl.foldl max 0, sl.foldl max 0 + 1] do
        check (belowImpl x a b m == sl.all (· < m)) s!"{name}: below {m} on [{a}, {b})"
      let incr := (sl.zip sl.tail).all fun (u, v) => u < v
      check (increasingImpl x a b == incr) s!"{name}: increasing on [{a}, {b}): expected {incr}"
  let (viaNat, via64) := mapImpl x
  check (viaNat.toList == l) s!"{name}: map into Nat"
  if l.all (· < 2 ^ 63) then
    check (via64.toList == l) s!"{name}: map into UInt64 and back"
  check ((wrapImpl x).toList == l) s!"{name}: wrap"
  check (width (wrapImpl x) == 0) s!"{name}: wrap of a Nat store has the Nat storage"

/-- Strictly increasing entries `base + step * (i + 1)`, with the entry at `drop` (if any) set to
`base`, below the previous one, and the entry at `same` (if any) set to the previous one. -/
def ramp {n : Nat} (base step drop same : Nat) (i : Fin n) : Nat :=
  if i.1 = drop then base else if i.1 = same then base + step * i.1 else base + step * (i.1 + 1)

unsafe def run : IO Unit := do
  checkAllRcoNativeRanges
  for n in [0, 1, 2, 3, 300] do
    for (bound, w) in [(1000, 32), (2 ^ 40, 64), (2 ^ 70, 0)] do
      if hb : 0 < bound then
        let x := IndexArray.ofFn bound (fun i : Fin n => entry bound (n + bound) i.1)
          (fun i => entry_lt bound (n + bound) i.1 hb)
        check (width x == w) s!"width of the random array (n = {n}, bound = {bound})"
        checkLoops x s!"random n = {n}, bound = {bound}"
    -- strictly increasing, in each storage, then with an entry below its predecessor or equal to it
    -- (in the middle, at the end, at the second position)
    for (base, step, w) in [(0, 3, 32), (2 ^ 33, 5, 64), (2 ^ 65, 7, 0)] do
      for (drop, same) in [(n + 1, n + 1), (n / 2, n + 1), (n - 1, n + 1), (n + 1, 1), (n + 1, n - 1),
          (n + 1, n / 2)] do
        let x := IndexArray.ofFn (n := n) (base + step * (n + 1) + 1) (ramp base step drop same)
          (fun i => by
            have : step * (i.1 + 1) ≤ step * (n + 1) := Nat.mul_le_mul_left step (by omega)
            have : step * i.1 ≤ step * (n + 1) := Nat.mul_le_mul_left step (by omega)
            simp only [ramp]
            split
            · omega
            · split <;> omega)
        check (width x == w) s!"width of the ramp (n = {n}, base = {base})"
        checkLoops x s!"ramp n = {n}, base = {base}, drop = {drop}, same = {same}"

end NumLean.Tests.IndexInteger
