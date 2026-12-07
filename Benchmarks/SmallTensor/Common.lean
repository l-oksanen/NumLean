/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
Shared helpers of the small-tensor benchmarks:

* hand-written `Float` structures `F3` (`x y z`) and `F9` (a 3×3 matrix, row-major `a00 … a22`)
  with `@[inline]` arithmetic, closed-form `det` and `inv`, `transpose` and `matvec`. The
  operations fix the evaluation order; the `Float^[3]`/`Float^[3,3]` versions of the benchmarks use
  the same order, so that the checksums agree bit for bit;
* `HasFlatRepr F3 Ks 3` and `HasFlatRepr F9 Ks 9` for any `ArrayType Ks Float`, with
  `HasDefaultFlatRepr _ (Buffer Float)`, written by hand like SciLeanFMM's `Float3`
  (`SciLeanFMM/Impl/VecOf.lean`), so that a read is a few scalar loads and nothing is boxed;
* timing helpers: alternating timing of several versions within each trial (the `timePair` scheme
  of `Benchmarks/ForAllBenchmark.lean`, rotated over more than two versions), the minimum over the
  trials, and `/proc/loadavg`.
-/

open NumLean

namespace Benchmarks.SmallTensor

/-! ### `F3` -/

/-- Three `Float`s: a point, a gradient. A heap object with unboxed fields (fact 1). -/
structure F3 where
  x : Float
  y : Float
  z : Float

namespace F3

instance : Inhabited F3 := ⟨⟨0, 0, 0⟩⟩

@[inline] def zero : F3 := ⟨0, 0, 0⟩

@[inline] def add (a b : F3) : F3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- `s • a`, each component `s * aᵢ`. -/
@[inline] def smul (s : Float) (a : F3) : F3 := ⟨s * a.x, s * a.y, s * a.z⟩

/-- Component `i` (`0 ↦ x`, `1 ↦ y`, `2 ↦ z`). -/
@[inline] def comp (p : F3) : Nat → Float
  | 0 => p.x
  | 1 => p.y
  | _ => p.z

/-- Component `j`: the block function of `ArrayType.ofFnBlocks`. -/
@[inline] def block (p : F3) (j : Fin 3) : Float := p.comp j.val

end F3

/-! ### `F9` -/

/-- A 3×3 matrix of `Float`s, row-major. -/
structure F9 where
  a00 : Float
  a01 : Float
  a02 : Float
  a10 : Float
  a11 : Float
  a12 : Float
  a20 : Float
  a21 : Float
  a22 : Float

namespace F9

instance : Inhabited F9 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `det A` by cofactor expansion along the first row:
`a00 (a11 a22 - a12 a21) - a01 (a10 a22 - a12 a20) + a02 (a10 a21 - a11 a20)`. -/
@[inline] def det (A : F9) : Float :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) - A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
    A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)

/-- `A⁻¹ = adj A / d` for `d = det A`, each entry `cofactor * (1 / d)`. -/
@[inline] def inv (A : F9) (d : Float) : F9 :=
  let r := 1 / d
  ⟨(A.a11 * A.a22 - A.a12 * A.a21) * r, (A.a02 * A.a21 - A.a01 * A.a22) * r,
   (A.a01 * A.a12 - A.a02 * A.a11) * r,
   (A.a12 * A.a20 - A.a10 * A.a22) * r, (A.a00 * A.a22 - A.a02 * A.a20) * r,
   (A.a02 * A.a10 - A.a00 * A.a12) * r,
   (A.a10 * A.a21 - A.a11 * A.a20) * r, (A.a01 * A.a20 - A.a00 * A.a21) * r,
   (A.a00 * A.a11 - A.a01 * A.a10) * r⟩

@[inline] def transpose (A : F9) : F9 :=
  ⟨A.a00, A.a10, A.a20, A.a01, A.a11, A.a21, A.a02, A.a12, A.a22⟩

/-- `A v`, each row `(aᵢ₀ v₀ + aᵢ₁ v₁) + aᵢ₂ v₂`. -/
@[inline] def matvec (A : F9) (v : F3) : F3 :=
  ⟨A.a00 * v.x + A.a01 * v.y + A.a02 * v.z, A.a10 * v.x + A.a11 * v.y + A.a12 * v.z,
   A.a20 * v.x + A.a21 * v.y + A.a22 * v.z⟩

/-- Component `i` in row-major order. -/
@[inline] def comp (A : F9) : Nat → Float
  | 0 => A.a00
  | 1 => A.a01
  | 2 => A.a02
  | 3 => A.a10
  | 4 => A.a11
  | 5 => A.a12
  | 6 => A.a20
  | 7 => A.a21
  | _ => A.a22

@[inline] def block (A : F9) (j : Fin 9) : Float := A.comp j.val

@[inline] def row0 (A : F9) : F3 := ⟨A.a00, A.a01, A.a02⟩
@[inline] def row1 (A : F9) : F3 := ⟨A.a10, A.a11, A.a12⟩
@[inline] def row2 (A : F9) : F3 := ⟨A.a20, A.a21, A.a22⟩

end F9

/-! ### Flat representations -/

instance : HasDefaultFlatRepr F3 (Buffer Float) where

/-- `F3` as three scalars in any storage of `Float`. -/
instance instHasFlatReprF3 {Ks : Type} [ArrayType Ks Float] : HasFlatRepr F3 Ks 3 where
  toVector p := #v[p.x, p.y, p.z]
  fromVector v := ⟨v[0], v[1], v[2]⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro v
    ext i hi
    interval_cases i <;> rfl
  getComp p i _ := p.comp i
  getComp_spec := by
    intro p i h
    interval_cases i <;> rfl
  setComp p i a _ :=
    match i with
    | 0 => ⟨a, p.y, p.z⟩
    | 1 => ⟨p.x, a, p.z⟩
    | _ => ⟨p.x, p.y, a⟩
  setComp_spec := by
    intro p i a h
    interval_cases i <;> rfl
  get ks off h :=
    ⟨ArrayType.get ks off (by omega), ArrayType.get ks (off + 1) (by omega),
      ArrayType.get ks (off + 2) (by omega)⟩
  getComp_get_eq_array_get := by
    intro ks off i hoff hi
    interval_cases i <;> rfl
  set ks off p h :=
    ArrayType.set
      (ArrayType.set (ArrayType.set ks off p.x (by omega)) (off + 1) p.y (by simp; omega))
      (off + 2) p.z (by simp; omega)
  size_set := by
    intros
    simp
  array_get_set_eq := by
    intro ks off i p hoff hi
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨k, rfl⟩ : ∃ k, i = off + k := ⟨i - off, by omega⟩
    have hk : k < 3 := by omega
    simp only [Nat.add_sub_cancel_left]
    interval_cases k <;> simp [ArrayType.get_set, F3.comp]
  array_get_set_ne := by
    intro ks off i p hoff hi hi'
    have h0 : off ≠ i := by omega
    have h1 : off + 1 ≠ i := by omega
    have h2 : off + 2 ≠ i := by omega
    simp [ArrayType.get_set, *]
  push ks p := ArrayType.push (ArrayType.push (ArrayType.push ks p.x) p.y) p.z
  size_push := by
    intros
    simp
  array_get_push_lt := by
    intro ks p i hi
    have h1 : i < ArrayType.size ks + 1 := by omega
    have h2 : i < ArrayType.size ks + 1 + 1 := by omega
    simp [ArrayType.get_push, hi, h1, h2]
  array_get_push_eq := by
    intro ks p i hi
    interval_cases i <;> simp [ArrayType.get_push, F3.comp]
  replicate n p := ArrayType.ofFnBlocks n 3 (fun _ => p) F3.block
  size_replicate := by
    intros
    simp
  array_get_replicate := by
    intro n p i j hi hj
    exact ArrayType.get_ofFnBlocks (Ks := Ks) n 3 (fun _ => p) F3.block ⟨i, hi⟩ ⟨j, hj⟩ _
  ofFn n f := ArrayType.ofFnBlocks n 3 f F3.block
  size_ofFn := by
    intros
    simp
  array_get_ofFn := by
    intro n f i j hi hj
    exact ArrayType.get_ofFnBlocks (Ks := Ks) n 3 f F3.block ⟨i, hi⟩ ⟨j, hj⟩ _

/-- A read through an `F3` write: the written component inside the block, the old one outside. -/
theorem get_setF3 {Ks : Type} [ArrayType Ks Float] (ks : Ks) (off i : Nat) (p : F3)
    (h : off + 3 ≤ ArrayType.size ks) (hi : i < ArrayType.size (HasFlatRepr.set ks off p h)) :
    ArrayType.get (HasFlatRepr.set ks off p h) i hi =
      if off ≤ i ∧ i < off + 3 then p.comp (i - off)
      else ArrayType.get ks i (by rw [HasFlatRepr.size_set] at hi; exact hi) := by
  split
  · next hr => exact HasFlatRepr.array_get_set_eq ks off i p h hr
  · next hr =>
    rw [HasFlatRepr.size_set] at hi
    exact HasFlatRepr.array_get_set_ne ks off i p h (by omega) hi

/-- A read through an `F3` append: the old component below the old size, the new one above. -/
theorem get_pushF3 {Ks : Type} [ArrayType Ks Float] (ks : Ks) (p : F3) (i : Nat)
    (hi : i < ArrayType.size (HasFlatRepr.push ks p)) :
    ArrayType.get (HasFlatRepr.push ks p) i hi =
      if h : i < ArrayType.size ks then ArrayType.get ks i h else p.comp (i - ArrayType.size ks) := by
  split
  · next h => exact HasFlatRepr.array_get_push_lt ks p i h
  · next h =>
    rw [HasFlatRepr.size_push] at hi
    obtain ⟨k, rfl⟩ : ∃ k, i = ArrayType.size ks + k := ⟨i - ArrayType.size ks, by omega⟩
    rw [HasFlatRepr.array_get_push_eq ks p k (by omega)]
    simp [HasFlatRepr.getComp]

instance : HasDefaultFlatRepr F9 (Buffer Float) where

/-- `F9` as nine scalars, row-major, in any storage of `Float`. -/
instance instHasFlatReprF9 {Ks : Type} [ArrayType Ks Float] : HasFlatRepr F9 Ks 9 where
  toVector A := #v[A.a00, A.a01, A.a02, A.a10, A.a11, A.a12, A.a20, A.a21, A.a22]
  fromVector v := ⟨v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro v
    ext i hi
    interval_cases i <;> rfl
  getComp A i _ := A.comp i
  getComp_spec := by
    intro A i h
    interval_cases i <;> rfl
  setComp A i a _ :=
    match i with
    | 0 => { A with a00 := a }
    | 1 => { A with a01 := a }
    | 2 => { A with a02 := a }
    | 3 => { A with a10 := a }
    | 4 => { A with a11 := a }
    | 5 => { A with a12 := a }
    | 6 => { A with a20 := a }
    | 7 => { A with a21 := a }
    | _ => { A with a22 := a }
  setComp_spec := by
    intro A i a h
    interval_cases i <;> rfl
  get ks off h :=
    ⟨ArrayType.get ks off (by omega), ArrayType.get ks (off + 1) (by omega),
      ArrayType.get ks (off + 2) (by omega), ArrayType.get ks (off + 3) (by omega),
      ArrayType.get ks (off + 4) (by omega), ArrayType.get ks (off + 5) (by omega),
      ArrayType.get ks (off + 6) (by omega), ArrayType.get ks (off + 7) (by omega),
      ArrayType.get ks (off + 8) (by omega)⟩
  getComp_get_eq_array_get := by
    intro ks off i hoff hi
    interval_cases i <;> rfl
  set ks off A h :=
    HasFlatRepr.set (HasFlatRepr.set (HasFlatRepr.set ks off A.row0 (by omega))
      (off + 3) A.row1 (by simp [HasFlatRepr.size_set]; omega))
      (off + 6) A.row2 (by simp [HasFlatRepr.size_set]; omega)
  size_set := by
    intros
    simp [HasFlatRepr.size_set]
  array_get_set_eq := by
    intro ks off i A hoff hi
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨k, rfl⟩ : ∃ k, i = off + k := ⟨i - off, by omega⟩
    have hk : k < 9 := by omega
    simp only [get_setF3, Nat.add_sub_cancel_left]
    interval_cases k <;> simp [F3.comp, F9.comp, F9.row0, F9.row1, F9.row2]
  array_get_set_ne := by
    intro ks off i A hoff hi hi'
    simp only [get_setF3]
    simp [show ¬(off + 6 ≤ i ∧ i < off + 6 + 3) by omega, show ¬(off + 3 ≤ i ∧ i < off + 3 + 3) by omega,
      show ¬(off ≤ i ∧ i < off + 3) by omega]
  push ks A := HasFlatRepr.push (HasFlatRepr.push (HasFlatRepr.push ks A.row0) A.row1) A.row2
  size_push := by
    intros
    simp [HasFlatRepr.size_push]
  array_get_push_lt := by
    intro ks A i hi
    simp [HasFlatRepr.size_push, hi, show i < ArrayType.size ks + 3 by omega,
      show i < ArrayType.size ks + 3 + 3 by omega]
  array_get_push_eq := by
    intro ks A i hi
    simp only [get_pushF3, HasFlatRepr.size_push]
    interval_cases i <;>
      first | (simp [F3.comp, F9.comp, F9.row0, F9.row1, F9.row2]; done) | (simp [F3.comp, F9.comp, F9.row0, F9.row2]; omega)
  replicate n A := ArrayType.ofFnBlocks n 9 (fun _ => A) F9.block
  size_replicate := by
    intros
    simp
  array_get_replicate := by
    intro n A i j hi hj
    exact ArrayType.get_ofFnBlocks (Ks := Ks) n 9 (fun _ => A) F9.block ⟨i, hi⟩ ⟨j, hj⟩ _
  ofFn n f := ArrayType.ofFnBlocks n 9 f F9.block
  size_ofFn := by
    intros
    simp
  array_get_ofFn := by
    intro n f i j hi hj
    exact ArrayType.get_ofFnBlocks (Ks := Ks) n 9 f F9.block ⟨i, hi⟩ ⟨j, hj⟩ _

/-! ### Timing -/

/-- The first field of `/proc/loadavg` lines: the 1, 5 and 15 minute loads and the run queue. -/
def loadavg : IO String := do
  try
    return (← IO.FS.readFile "/proc/loadavg").trimAscii.toString
  catch _ =>
    return "n/a"

def bestOf (best : Nat) (t : Nat) : Nat := if best == 0 || t < best then t else best

/-- Times `reps` repetitions of each version (`steps[k]` on its own output, starting from
`states[k]`), once per trial, alternating: trial `t` starts with version `t % k` and runs the others
after it in order, so that every version runs in every position. One untimed repetition of each
version first. Returns the minimum over the trials in ns per repetition, and the final states. -/
def timeRotating {σ : Type} [Inhabited σ] (reps trials : Nat) (states : Array σ) (steps : Array (σ → σ)) :
    IO (Array Float × Array σ) := do
  let k := steps.size
  let mut st := states
  for v in [0:k] do
    st := st.set! v (steps[v]! st[v]!)
  let mut best : Array Nat := Array.replicate k 0
  for trial in [0:trials] do
    for o in [0:k] do
      let v := (trial + o) % k
      let mut s := st[v]!
      let step := steps[v]!
      let t0 ← IO.monoNanosNow
      for _ in [0:reps] do
        s := step s
      let t1 ← IO.monoNanosNow
      st := st.set! v s
      best := best.set! v (bestOf best[v]! (t1 - t0))
  return (best.map fun ns => Float.ofNat ns / Float.ofNat reps, st)

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

/-- `x` with two decimals. -/
def fmt (x : Float) : String :=
  let t := (x * 100.0).round.toUInt64.toNat
  s!"{t / 100}.{if t % 100 < 10 then "0" else ""}{t % 100}"

end Benchmarks.SmallTensor
