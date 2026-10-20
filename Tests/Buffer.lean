module

public import NumLean.Data.Buffer
public meta import NumLean.Data.Buffer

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

def all : List (String × Bool) :=
  [("UInt8", u8), ("UInt16", u16), ("UInt32", u32), ("UInt64", u64), ("Int8", i8),
   ("Int16", i16), ("Int32", i32), ("Int64", i64), ("Float", f64), ("Float32", f32),
   ("Complex64", c64), ("Complex32", c32), ("Float × Int8 (16 bytes, 48 bytes)", prodSize),
   ("NaN and ±0", nanZero), ("NaN and ±0 (Float32)", nanZero32), ("copy-on-write", cow)]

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

def run : IO Unit := do
  for (name, ok) in all do
    unless ok do throw (IO.userError s!"Buffer test failed: {name}")
  IO.println "Buffer tests passed"

-- laws
example (a b : Float) : (Buffer.ofArray #[a, b]).toArray = #[a, b] := by simp
example (xs : Buffer Float) (x : Float) : (xs.push x).size = xs.size + 1 := by simp
example (xs : Buffer UInt8) : xs.pop.size = xs.size - 1 := by simp
example (xs ys : Buffer Int16) : (xs.append ys).size = xs.size + ys.size := by simp
example (m : Nat) (x : Float32) : (Buffer.replicate m x).size = m := by simp
example (xs : Buffer Float) (i : Nat) (x : Float) (h : i < xs.size) :
    (xs.set i x h).size = xs.size := by simp

end NumLean.Tests.Buffer
