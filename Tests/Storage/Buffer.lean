/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Buffer.Ops
public import NumLean.Storage.Buffer.OpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Buffer
public meta import NumLean.Storage.Buffer
public meta import NumLean.Storage.BufferLemmas
public meta import NumLean.Storage.Buffer.Ops
public meta import NumLean.Storage.Buffer.OpsLemmas
public meta import NumLean.Storage.Internal.BufferOps
public meta import NumLean.Storage.Buffer.Build
public meta import NumLean.Storage.Buffer.BuildLemmas
public meta import NumLean.Storage.Internal.BufferBuild
public meta import NumLean.Storage.Internal.BufferBuildMap
public meta import NumLean.Storage.Internal.BufferBuildBlocks
public meta import NumLean.Interface.Host.Buffer

@[expose] public section

namespace NumLean.Tests.Buffer

open NumLean

variable {K : Type} {n : Nat} [ByteRepr K n] [NeZero n] [Inhabited K]

/-- Element `i` of `b`, or `default` out of range. -/
def at! (b : Buffer K) (i : Nat) : K :=
  if h : i < b.size then b.get i h else default

/-- Element `i` of `b` through `uget`, or `default` out of range. -/
def uat! (b : Buffer K) (i : Nat) : K :=
  if h : i.toUSize.toNat < b.size then b.uget i.toUSize h else default

def setD (b : Buffer K) (i : Nat) (x : K) : Buffer K :=
  if h : i < b.size then b.set i x h else b

def usetD (b : Buffer K) (i : Nat) (x : K) : Buffer K :=
  if h : i.toUSize.toNat < b.size then b.uset i.toUSize x h else b

def swapD (b : Buffer K) (i j : Nat) : Buffer K :=
  if hi : i < b.size then if hj : j < b.size then b.swap i j hi hj else b else b

/-- `b` has exactly the elements `xs`, compared with `eq`. -/
def same (eq : K → K → Bool) (b : Buffer K) (xs : Array K) : Bool :=
  b.size == xs.size && (List.range xs.size).all fun i => eq (at! b i) xs[i]!
    && eq (uat! b i) xs[i]!

/-- All operations on the buffer of `vals` (at least two elements) with an extra value `x`.
The buffer `a` is used after each update, so every update happens on a shared buffer. -/
def checks (eq : K → K → Bool) (vals : Array K) (x : K) : Bool :=
  let a := Buffer.ofArray vals
  let m := vals.size
  let last := m - 1
  -- round trip
  same eq a vals && vals.size == a.toArray.size &&
  (List.range m).all (fun i => eq a.toArray[i]! vals[i]!) &&
  -- push / get
  same eq (a.push x) (vals.push x) && eq (at! (a.push x) m) x &&
  -- set / get, copy-on-write: `a` is unchanged
  same eq (setD a 0 x) (vals.set! 0 x) && same eq (setD a last x) (vals.set! last x) &&
  eq (at! (setD a 1 x) 1) x && same eq a vals &&
  -- uset / uget
  same eq (usetD a 1 x) (vals.set! 1 x) && eq (uat! (usetD a 0 x) 0) x && same eq a vals &&
  -- pop
  same eq a.pop vals.pop && same eq (a.push x).pop vals && same eq a vals &&
  -- append
  same eq (a.append a) (vals ++ vals) && same eq (a.append (Buffer.ofArray #[x])) (vals.push x) &&
  same eq ((Buffer.ofArray #[x]).append a) (#[x] ++ vals) && same eq a vals &&
  -- replicate
  same eq (Buffer.replicate 5 x) (Array.replicate 5 x) &&
  same eq (Buffer.replicate 0 x) #[] &&
  -- swap
  same eq (swapD a 0 last) (vals.swapIfInBounds 0 last) && same eq (swapD a 1 1) vals && same eq a vals &&
  -- sharing between two pushes
  (let b := a.push x
   let c := a.push vals[0]!
   same eq b (vals.push x) && same eq c (vals.push vals[0]!) && same eq a vals)

local instance : Inhabited Complex64 := ⟨⟨0, 0⟩⟩
local instance : Inhabited Complex32 := ⟨⟨0, 0⟩⟩

def eqF64 (a b : Float) : Bool := a.toBits == b.toBits
def eqF32 (a b : Float32) : Bool := a.toBits == b.toBits
def eqC64 (a b : Complex64) : Bool := eqF64 a.re b.re && eqF64 a.im b.im
def eqC32 (a b : Complex32) : Bool := eqF32 a.re b.re && eqF32 a.im b.im

def u8 := checks (K := UInt8) (· == ·) #[0, 1, 255, 7] 42
def u16 := checks (K := UInt16) (· == ·) #[0, 1, 65535, 7] 4242
def u32 := checks (K := UInt32) (· == ·) #[0, 1, 4294967295, 7] 424242
def u64 := checks (K := UInt64) (· == ·) #[0, 1, 18446744073709551615, 7] 42424242
def i8 := checks (K := Int8) (· == ·) #[-128, -1, 0, 127] (-5)
def i16 := checks (K := Int16) (· == ·) #[-32768, -1, 0, 32767] (-500)
def i32 := checks (K := Int32) (· == ·) #[-2147483648, -1, 0, 2147483647] (-50000)
def i64 := checks (K := Int64) (· == ·)
  #[-9223372036854775808, -1, 0, 9223372036854775807] (-5000000000)
def f64 := checks eqF64 #[1.5, -0.0, 0.0, 1.0/0.0, -2.25e300] (-3.75)
def f32 := checks eqF32 #[1.5, -0.0, 0.0, 1.0/0.0, -2.25e30] (-3.75)
def c64 := checks eqC64 #[⟨1.5, -2⟩, ⟨-0.0, 0.0⟩, ⟨1e300, -1e-300⟩] ⟨7, 8⟩
def c32 := checks eqC32 #[⟨1.5, -2⟩, ⟨-0.0, 0.0⟩, ⟨1e30, -1e-30⟩] ⟨7, 8⟩

/-- `Float × Int8` has 16 bytes, three elements have 48. -/
def prodVals : Array (Float × Int8) := #[(1.5, -128), (-0.0, 127), (2.5e100, -1)]
def eqProd (a b : Float × Int8) : Bool := eqF64 a.1 b.1 && a.2 == b.2
unsafe def bytes3Unsafe : Nat := (Buffer.ofArray prodVals).unsafeToByteArray.size
@[implemented_by bytes3Unsafe] opaque bytes3 : Nat

def prodSize : Bool :=
  ByteRepr.byteSize (Float × Int8) == 16 &&
  checks eqProd prodVals (3.25, -7) &&
  bytes3 == 48

/-- `NaN`, `+0` and `-0` are stored and read back exactly. -/
def nanZero : Bool :=
  let b := Buffer.ofArray #[(0.0 / 0.0 : Float), 0.0, -0.0]
  let b := b.push (0.0 / 0.0)
  (at! b 0).isNaN && (at! b 3).isNaN && (at! b 1).toBits == (0.0 : Float).toBits &&
  (at! b 2).toBits == (-0.0 : Float).toBits && (at! b 1).toBits != (at! b 2).toBits &&
  (uat! (usetD b 1 (-0.0)) 1).toBits == (-0.0 : Float).toBits &&
  (at! (setD b 2 (0.0 / 0.0)) 2).isNaN && (at! b 2).toBits == (-0.0 : Float).toBits

def nanZero32 : Bool :=
  let b := Buffer.ofArray #[(0.0 / 0.0 : Float32), 0.0, -0.0]
  let b := b.push (0.0 / 0.0)
  (at! b 0).isNaN && (at! b 3).isNaN && (at! b 1).toBits == (0.0 : Float32).toBits &&
  (at! b 2).toBits == (-0.0 : Float32).toBits && (at! b 1).toBits != (at! b 2).toBits &&
  (uat! (usetD b 1 (-0.0)) 1).toBits == (-0.0 : Float32).toBits &&
  (at! (setD b 2 (0.0 / 0.0)) 2).isNaN && (at! b 2).toBits == (-0.0 : Float32).toBits

/-- Copy-on-write with `let a := ..; let b := a.set 0 v`. -/
def cow : Bool :=
  let a := Buffer.ofArray #[(1 : Int16), 2, 3]
  let b := setD a 0 9
  let c := usetD a 1 8
  let d := a.push 4
  same (· == ·) a #[1, 2, 3] && same (· == ·) b #[9, 2, 3] && same (· == ·) c #[1, 8, 3] &&
  same (· == ·) d #[1, 2, 3, 4]

#guard u8
#guard u16
#guard u32
#guard u64
#guard i8
#guard i16
#guard i32
#guard i64
#guard f64
#guard f32
#guard c64
#guard c32
#guard prodSize
#guard nanZero
#guard nanZero32
#guard cow

-- laws
example (a b : Float) : (Buffer.ofArray #[a, b]).toArray = #[a, b] := by simp
example (xs : Buffer Float) (x : Float) : (xs.push x).size = xs.size + 1 := by simp
example (xs : Buffer UInt8) : xs.pop.size = xs.size - 1 := by simp
example (xs ys : Buffer Int16) : (xs.append ys).size = xs.size + ys.size := by simp
example (m : Nat) (x : Float32) : (Buffer.replicate m x).size = m := by simp
example (xs : Buffer Float) (i : Nat) (x : Float) (h : i < xs.size) :
    (xs.set i x h).size = xs.size := by simp

-- checked reads at a `Nat` index: `getD`, `get!` (the run-time fast paths)
#guard (Buffer.ofArray #[(1.5 : Float), 2.5]).getD 1 0 == 2.5
#guard (Buffer.ofArray #[(1.5 : Float), 2.5]).getD 2 7 == 7
#guard (Buffer.ofArray #[(1.5 : Float), 2.5]).getD (2 ^ 70) 7 == 7
#guard (Buffer.ofArray #[(1 : UInt16), 2, 3]).getD 2 9 == 3
#guard (Buffer.ofArray #[((1.5 : Float), (-3 : Int8)), (2.5, 4)]).getD 1 (0, 0) == (2.5, 4)
#guard (Buffer.ofArray #[(1.5 : Float), 2.5]).get! 0 == 1.5
#guard (Buffer.ofArray #[(1 : UInt64), 2, 3]).get! 2 == 3
example (xs : Buffer Float) (i : Nat) (h : i < xs.size) : xs.getD i 0 = xs.get i h := by simp [h]
example (xs : Buffer Float) (i : Nat) (h : xs.size ≤ i) : xs.get! i = default := by
  simp [Buffer.Lemmas.get!_eq_getD, h]

/-! ### Uninitialised memory and in-place construction -/

def toL {K : Type} {n : Nat} [ByteRepr K n] [NeZero n] (b : Buffer K) : List K := b.toArray.toList

-- `ofFn`, `ofUFn`, `replicate`
#guard toL (Buffer.ofFn 5 fun i : Fin 5 => (i.val.toFloat * 1.5 : Float)) == [0, 1.5, 3, 4.5, 6]
#guard toL (Buffer.ofUFn 4 fun i _ => (i.toUInt32 * 3 : UInt32)) == [0, 3, 6, 9]
#guard toL (Buffer.replicate 3 (2.5 : Float)) == [2.5, 2.5, 2.5]
#guard (Buffer.replicate 0 (1 : UInt8)).size == 0
#guard toL (Buffer.ofFn 3 fun i : Fin 3 => ((i.val.toFloat, i.val.toInt8) : Float × Int8))
  == [(0, 0), (1, 1), (2, 2)]
#guard (toL (Buffer.ofFn 2 fun i : Fin 2 => Complex64.mk i.val.toFloat (-i.val.toFloat))).map
  (fun z => (z.re, z.im)) == [(0, 0), (1, -1)]

-- reuse the memory of a buffer: `toUninit` then fill
def refill (xs : Buffer Float) : Buffer Float :=
  Buffer.ofFnInPlace xs.toUninit (fun i : Fin xs.size => i.val.toFloat) (by simp)
#guard toL (refill (Buffer.ofArray #[7, 7, 7])) == [0, 1, 2]
-- an element type of the same byte size reuses the bytes (Float → UInt64, 8 bytes)
#guard toL (Buffer.replicateInPlace (Buffer.ofArray #[(1 : Float), 2]).toUninit (5 : UInt64)) == [5, 5]
-- a shared buffer is left intact: the fill goes to fresh memory
def sharedRefill : Bool :=
  let xs : Buffer Float := Buffer.ofArray #[1, 2, 3]
  let ys := Buffer.replicateInPlace xs.toUninit (9 : Float)
  toL xs == [1, 2, 3] && toL ys == [9, 9, 9]
#guard sharedRefill
#guard (Buffer.uninit 6 : Buffer (Uninitialized 8)).size == 6

-- in-place maps (same byte size) and allocating maps
#guard toL (Buffer.mapInPlace (fun x : Float => x * x) (Buffer.ofArray #[1, 2, 3])) == [1, 4, 9]
#guard toL (Buffer.mapInPlace (fun x : Float => x.toUInt64) (Buffer.ofArray #[1.5, 2.5])) == [1, 2]
#guard toL (Buffer.mapIdxInPlace (Buffer.ofArray #[(10 : Int32), 20, 30]) fun i x => x + i.val.toInt32)
  == [10, 21, 32]
#guard (toL (Buffer.mapInPlace (fun p : Float × Int8 => Complex64.mk p.1 p.2.toInt64.toFloat)
    (Buffer.ofArray #[((1.5 : Float), (-2 : Int8)), (3, 4)]))).map (fun z => (z.re, z.im))
  == [(1.5, -2), (3, 4)]
def axpyIP (a : Float) (xs ys : Buffer Float) : Buffer Float :=
  if h : ys.size = xs.size then Buffer.zipWithInPlace (fun x y => a * x + y) xs ys h else xs
#guard toL (axpyIP 2 (Buffer.ofArray #[1, 2, 3]) (Buffer.ofArray #[10, 20, 30])) == [12, 24, 36]
-- shared input of an in-place map stays intact
def sharedMap : Bool :=
  let xs : Buffer Float := Buffer.ofArray #[1, 2, 3]
  let ys := Buffer.mapInPlace (fun x : Float => -x) xs
  toL xs == [1, 2, 3] && toL ys == [-1, -2, -3]
#guard sharedMap
#guard toL (Buffer.map (fun x : Float => x.toFloat32) (Buffer.ofArray #[1, 2])) == [1, 2]
#guard toL (Buffer.zipWith (fun (x : UInt8) (y : Float) => y + x.toFloat)
  (Buffer.ofArray #[1, 2, 3]) (Buffer.ofArray #[10, 20])) == [11, 22]

-- `ofFnBlocks`: element `i * w + j` is `g (f i) j`
#guard toL (Buffer.ofFnBlocks 3 1 (fun i => i.val.toFloat) fun x _ => (x + 0.5 : Float))
  == [0.5, 1.5, 2.5]
#guard toL (Buffer.ofFnBlocks 2 3 (fun i => 10 * i.val) fun a j => (a + j.val).toUInt32)
  == [0, 1, 2, 10, 11, 12]
#guard toL (Buffer.ofFnBlocks 3 2 (fun i => (i.val.toFloat, -i.val.toFloat))
  fun p j => if j.val = 0 then p.1 else p.2) == [0, -0, 1, -1, 2, -2]
#guard (Buffer.ofFnBlocks 0 3 (fun _ => ()) fun _ _ => (1 : Float)).size == 0
#guard (Buffer.ofFnBlocks 4 0 (fun _ => ()) fun _ _ => (1 : Float)).size == 0
-- blocks of a composite element type
#guard toL (Buffer.ofFnBlocks 2 2 (fun i => i.val.toFloat)
  fun x j => ((x, j.val.toInt8) : Float × Int8)) == [(0, 0), (0, 1), (1, 0), (1, 1)]
-- in the memory of an exclusive buffer, and into fresh memory when it is shared
def refillBlocks (xs : Buffer Float) : Buffer Float :=
  if h : xs.size = 2 * 2 then
    Buffer.ofFnBlocksInPlace xs.toUninit (fun i : Fin 2 => i.val * 2)
      (fun a (j : Fin 2) => (a + j.val).toFloat) (by simpa using h)
  else xs
#guard toL (refillBlocks (Buffer.ofArray #[7, 7, 7, 7])) == [0, 1, 2, 3]
def sharedRefillBlocks : Bool :=
  let xs : Buffer Float := Buffer.ofArray #[1, 2, 3, 4]
  toL (refillBlocks xs) == [0, 1, 2, 3] && toL xs == [1, 2, 3, 4]
#guard sharedRefillBlocks

-- laws of the in-place operations
example (m : Nat) (f : Fin m → Float) : (Buffer.ofFn m f).toArray = Array.ofFn f :=
  Buffer.Lemmas.toArray_ofFn m f
example (xs : Buffer Float) (f : Float → Float) (i : Nat) (h : i < (Buffer.mapInPlace f xs).size) :
    (Buffer.mapInPlace f xs).get i h = f (xs.get i (by simpa using h)) := by simp
example (xs : Buffer (Uninitialized 8)) (x : Float) :
    Buffer.replicateInPlace xs x = Buffer.replicate xs.size x :=
  Buffer.Lemmas.replicateInPlace_eq xs x
example (xs ys : Buffer (Uninitialized 4)) (h : xs.size = ys.size) : xs = ys := Buffer.Lemmas.uninit_ext h
example (m w : Nat) (f : Fin m → Nat) (g : Nat → Fin w → Float) :
    (Buffer.ofFnBlocks m w f g).size = m * w := by
  simp
example (m w : Nat) (f : Fin m → Nat) (g : Nat → Fin w → Float) (i : Fin m) (j : Fin w)
    (h : i.val * w + j.val < (Buffer.ofFnBlocks m w f g).size) :
    (Buffer.ofFnBlocks m w f g).get (i.val * w + j.val) h = g (f i) j := by simp
example (m w : Nat) (f : Fin m → Nat) (g : Nat → Fin w → Float) :
    (Buffer.ofFnBlocks m w f g).toArray = Array.ofFn (ArrayType.flatten f g) :=
  Buffer.Lemmas.toArray_ofFnBlocks m w f g

-- `Buffer.reserve`: the elements are unchanged, the original of a shared buffer too
#guard toL ((Buffer.ofArray #[(1 : UInt64), 2, 3]).reserve 100) == [1, 2, 3]
#guard toL ((Buffer.ofArray #[(1 : UInt64), 2, 3]).reserve 0) == [1, 2, 3]
#guard toL ((Buffer.ofArray #[(1.5 : Float), 2.5]).reserve 7) == [1.5, 2.5]
#guard toL ((Buffer.ofArray #[((1 : Float), (2 : Int8))]).reserve 7) == [(1, 2)]
#guard ((Buffer.emptyWithCapacity 0 : Buffer UInt64).reserve 10).size == 0
def sharedReserve : Bool :=
  let xs : Buffer UInt64 := Buffer.ofArray #[1, 2, 3]
  let ys := (xs.reserve 100).push 4
  toL xs == [1, 2, 3] && toL ys == [1, 2, 3, 4]
#guard sharedReserve
def reservedPushes : Bool :=
  let xs : Buffer UInt64 := (Buffer.ofArray #[1, 2, 3]).reserve 10
  toL ((xs.push 4).push 5) == [1, 2, 3, 4, 5]
#guard reservedPushes
example (xs : Buffer Float) (m : Nat) : xs.reserve m = xs := Buffer.Lemmas.reserve_eq xs m
example (xs : Buffer Float) (m : Nat) : (xs.reserve m).toArray = xs.toArray :=
  Buffer.Lemmas.toArray_reserve xs m

-- `Buffer.set!`: in bounds, out of bounds (unchanged, no panic), on a shared buffer
#guard toL ((Buffer.ofArray #[(1 : UInt64), 2, 3]).set! 1 9) == [1, 9, 3]
#guard toL ((Buffer.ofArray #[(1 : UInt64), 2, 3]).set! 3 9) == [1, 2, 3]
#guard toL ((Buffer.ofArray #[(1 : UInt64), 2, 3]).set! 1000000000000000000000 9) == [1, 2, 3]
#guard toL ((Buffer.ofArray (#[] : Array UInt64)).set! 0 9) == []
#guard toL ((Buffer.ofArray #[(1.5 : Float), 2.5]).set! 0 (-4)) == [-4, 2.5]
#guard toL ((Buffer.ofArray #[(1.5 : Float), 2.5]).set! 2 (-4)) == [1.5, 2.5]
#guard toL ((Buffer.ofArray #[((1 : Float), (2 : Int8))]).set! 0 (3, -4)) == [(3, -4)]
def sharedSet! : Bool :=
  let xs : Buffer UInt64 := Buffer.ofArray #[1, 2, 3]
  let ys := xs.set! 1 9
  let zs := xs.set! 7 9
  toL xs == [1, 2, 3] && toL ys == [1, 9, 3] && toL zs == [1, 2, 3]
#guard sharedSet!
def sharedSetFloat! : Bool :=
  let xs : Buffer Float := Buffer.ofArray #[1, 2, 3]
  let ys := xs.set! 0 9
  toL xs == [1, 2, 3] && toL ys == [9, 2, 3]
#guard sharedSetFloat!
/-- A loop of in-place updates of an exclusive buffer: the reversed permutation. -/
def setLoop (m : Nat) : Buffer UInt64 := Id.run do
  let mut xs : Buffer UInt64 := Buffer.replicate m 0
  for i in [0:m] do
    xs := xs.set! i (m - i).toUInt64
  return xs
#guard toL (setLoop 4) == [4, 3, 2, 1]

example (xs : Buffer Float) (i : Nat) (x : Float) (h : i < xs.size) :
    xs.set! i x = xs.set i x h := Buffer.Lemmas.set!_eq_set xs i x h
example (xs : Buffer Float) (i : Nat) (x : Float) (h : xs.size ≤ i) : xs.set! i x = xs :=
  Buffer.Lemmas.set!_of_le xs i x h
example (xs : Buffer Float) (i : Nat) (x : Float) : (xs.set! i x).size = xs.size := by simp
example (xs : Buffer Float) (i : Nat) (x : Float) :
    (xs.set! i x).toArray = xs.toArray.setIfInBounds i x := Buffer.Lemmas.toArray_set! xs i x

/-! ### `Buffer.copyRange` -/

/-- `src.copyRange srcOff dst dstOff len` when the ranges fit, `dst` otherwise. -/
def copyD (src : Buffer K) (srcOff : Nat) (dst : Buffer K) (dstOff len : Nat) : Buffer K :=
  if h : srcOff + len ≤ src.size ∧ dstOff + len ≤ dst.size then
    src.copyRange srcOff dst dstOff len h.1 h.2
  else dst

/-- The spec of `copyRange` on arrays. -/
def copySpec (src : Array K) (srcOff : Nat) (dst : Array K) (dstOff len : Nat) : Array K :=
  dst.extract 0 dstOff ++ src.extract srcOff (srcOff + len) ++ dst.extract (dstOff + len) dst.size

/-- Every copy that fits, from `src` into `dst`, compared through `toArray`, with `dst` shared
(it is used after each copy, so every copy goes to a fresh array and `dst` stays unchanged). -/
def copyChecks (eq : K → K → Bool) (src dst : Array K) : Bool :=
  let s := Buffer.ofArray src
  let d := Buffer.ofArray dst
  (List.range (src.size + 1)).all fun srcOff =>
    (List.range (dst.size + 1)).all fun dstOff =>
      (List.range (min (src.size - srcOff) (dst.size - dstOff) + 1)).all fun len =>
        same eq (copyD s srcOff d dstOff len) (copySpec src srcOff dst dstOff len) &&
        same eq d dst && same eq s src

def copyF64 := copyChecks eqF64 #[1.5, -0.0, 1.0/0.0, 2.25e300, -7] #[10, 20, 30, 40, 50, 60]
def copyU64 := copyChecks (K := UInt64) (· == ·) #[1, 2, 18446744073709551615, 4] #[7, 8, 9, 10, 11]
def copyI32 := copyChecks (K := Int32) (· == ·) #[-2147483648, -1, 0, 2147483647, 5]
  #[10, 20, 30, 40, 50, 60, 70]
def copyC64 := copyChecks eqC64 #[⟨1.5, -2⟩, ⟨-0.0, 0.0⟩, ⟨1e300, -1e-300⟩] #[⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 3⟩, ⟨4, 4⟩]
#guard copyF64
#guard copyU64
#guard copyI32
#guard copyC64

-- nonzero offsets, `len = 0`, a whole-buffer copy
#guard toL (copyD (Buffer.ofArray #[(1 : Float), 2, 3, 4]) 1 (Buffer.ofArray #[10, 20, 30, 40, 50]) 2 2)
  == [10, 20, 2, 3, 50]
#guard toL (copyD (Buffer.ofArray #[(1 : UInt64), 2, 3]) 2 (Buffer.ofArray #[7, 8]) 1 0) == [7, 8]
#guard toL (copyD (Buffer.ofArray #[(1 : Int32), 2, 3]) 0 (Buffer.ofArray #[7, 8, 9]) 0 3) == [1, 2, 3]
#guard (toL (copyD (Buffer.ofArray #[Complex64.mk 1 2, ⟨3, 4⟩]) 1 (Buffer.ofArray #[⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]) 2 1)).map
  (fun z => (z.re, z.im)) == [(0, 0), (0, 0), (3, 4)]
-- a shared `dst` stays unchanged
def sharedCopy : Bool :=
  let d : Buffer Float := Buffer.ofArray #[10, 20, 30, 40]
  let s : Buffer Float := Buffer.ofArray #[1, 2]
  let r := copyD s 0 d 1 2
  toL d == [10, 20, 30, 40] && toL r == [10, 1, 2, 40] && toL s == [1, 2]
#guard sharedCopy
-- an exclusive `dst` is updated in place, in a loop
def copyLoop (m : Nat) : Buffer UInt64 := Id.run do
  let s : Buffer UInt64 := Buffer.ofArray #[1, 2]
  let mut d : Buffer UInt64 := Buffer.replicate (2 * m) 0
  for i in [0:m] do
    d := copyD s 0 d (2 * i) 2
  return d
#guard toL (copyLoop 3) == [1, 2, 1, 2, 1, 2]
-- source and destination are the same buffer (overlapping ranges)
def selfCopy : Bool :=
  let d : Buffer Float := Buffer.ofArray #[1, 2, 3, 4, 5]
  let r := copyD d 0 d 1 3
  toL r == [1, 1, 2, 3, 5] && toL d == [1, 2, 3, 4, 5]
#guard selfCopy

/-- The `Buffer Float` call checked in the generated C: one inline `memcpy` block. -/
@[noinline] def copyFloat (src dst : Buffer Float) (srcOff dstOff len : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdst : dstOff + len ≤ dst.size) : Buffer Float :=
  src.copyRange srcOff dst dstOff len hsrc hdst
#guard toL (copyD (Buffer.ofArray #[(1 : Float), 2]) 0 (Buffer.ofArray #[0, 0, 0]) 1 2) == [0, 1, 2]
#guard (let s : Buffer Float := Buffer.ofArray #[1, 2]
        let d : Buffer Float := Buffer.ofArray #[0, 0, 0]
        if h : 0 + 2 ≤ s.size ∧ 1 + 2 ≤ d.size then toL (copyFloat s d 0 1 2 h.1 h.2) == [0, 1, 2]
        else false)

example (src dst : Buffer Float) (a b l : Nat) (hs : a + l ≤ src.size) (hd : b + l ≤ dst.size) :
    (src.copyRange a dst b l hs hd).size = dst.size := by simp
example (src dst : Buffer Float) (a b l : Nat) (hs : a + l ≤ src.size) (hd : b + l ≤ dst.size) :
    (src.copyRange a dst b l hs hd).toArray =
      dst.toArray.extract 0 b ++ src.toArray.extract a (a + l) ++ dst.toArray.extract (b + l) dst.size :=
  Buffer.Lemmas.toArray_copyRange src a dst b l hs hd

-- Reading a literal buffer by `simp`
example : (Buffer.ofArray #[1, 0, 1, 2, 1] : Buffer UInt64).size = 5 := by simp
example : (Buffer.ofArray #[1, 0, 1, 2, 1] : Buffer UInt64).get! 3 = 2 := by simp
example : (Buffer.ofArray #[1, 0, 1, 2, 1] : Buffer UInt64).get! 5 = 0 := by simp; rfl
example : (Buffer.ofArray #[1, 0, 1, 2, 1] : Buffer UInt64).getD 1 7 = 0 := by simp
example : (Buffer.ofArray #[1, 0, 1, 2, 1] : Buffer UInt64).getD 9 7 = 7 := by simp
example : ((Buffer.ofArray #[1, 0, 1, 2, 1] : Buffer UInt64).get! 4).toNat = 1 := by simp

/-! ### `extract`

`Buffer.extract` is one byte copy. Its array is `Array.extract` of the array, bit for bit at
`Float64` (the sample has `-0` and `NaN`), also at `UInt64`: an inner range, `stop` past the size,
`start ≥ stop`, and the whole range. -/

def extractRanges : List (Nat × Nat) := [(1, 3), (0, 4), (2, 99), (3, 3), (4, 2), (7, 9), (0, 0), (0, 5)]

def extractOk (eq : K → K → Bool) (vals : Array K) : Bool :=
  extractRanges.all fun (s, e) =>
    let r := (Buffer.ofArray vals).extract s e
    r.size == (vals.extract s e).size &&
      (r.toArray.size == (vals.extract s e).size) &&
      (List.range r.toArray.size).all fun i => eq r.toArray[i]! (vals.extract s e)[i]!

#guard extractOk (fun a b => a.toBits == b.toBits)
  #[(0.5 : Float), -0.0, 0.0 / 0.0, 3.25, -7.0]
#guard extractOk (· == ·) #[(10 : UInt64), 20, 30, 40, 50]
#guard extractOk (· == ·) (#[] : Array UInt64)
#guard ((Buffer.ofArray #[(10 : UInt64), 20, 30, 40, 50]).extract 1 3).toArray == #[20, 30]
#guard ((Buffer.ofArray #[(10 : UInt64), 20, 30, 40, 50]).extract 2 99).toArray == #[30, 40, 50]
#guard ((Buffer.ofArray #[(10 : UInt64), 20, 30, 40, 50]).extract 3 3).toArray == #[]
#guard ((Buffer.ofArray #[(10 : UInt64), 20, 30, 40, 50]).extract 4 2).toArray == #[]
#guard ((Buffer.ofArray #[(10 : UInt64), 20, 30, 40, 50]).extract 0 5).toArray == #[10, 20, 30, 40, 50]

example (xs : Buffer Float) (s e : Nat) : (xs.extract s e).size = min e xs.size - s := by simp
example (xs : Buffer Float) (s e : Nat) :
    (xs.extract s e).toArray = xs.toArray.extract s e := Buffer.Lemmas.toArray_extract xs s e

def all : List (String × Bool) :=
  [("UInt8", u8), ("UInt16", u16), ("UInt32", u32), ("UInt64", u64), ("Int8", i8),
   ("Int16", i16), ("Int32", i32), ("Int64", i64), ("Float", f64), ("Float32", f32),
   ("Complex64", c64), ("Complex32", c32), ("Float × Int8 (16 bytes, 48 bytes)", prodSize),
   ("NaN and ±0", nanZero), ("NaN and ±0 (Float32)", nanZero32), ("copy-on-write", cow),
   ("copyRange Float", copyF64), ("copyRange UInt64", copyU64), ("copyRange Int32", copyI32),
   ("copyRange Complex64", copyC64), ("copyRange shared dst", sharedCopy),
   ("copyRange loop", toL (copyLoop 3) == [1, 2, 1, 2, 1, 2]),
   ("copyRange self", selfCopy),
   ("extract Float", extractOk (fun a b => a.toBits == b.toBits)
      #[(0.5 : Float), -0.0, 0.0 / 0.0, 3.25, -7.0]),
   ("extract UInt64", extractOk (· == ·) #[(10 : UInt64), 20, 30, 40, 50])]

def run : IO Unit := do
  for (name, ok) in all do
    unless ok do throw (IO.userError s!"Buffer test failed: {name}")
  IO.println "Buffer tests passed"

end NumLean.Tests.Buffer
