/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Array
public meta import NumLean.Interface.ArrayType
public meta import NumLean.Interface.ArrayTypeLemmas
public meta import NumLean.Interface.Host.Array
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

/-!
Checks of `ArrayType` (`NumLean/Interface/ArrayType.lean`): the generic lemmas apply at an
arbitrary storage, and the `Array K` and `Buffer K` (`NumLean/Interface/Host/Internal/Buffer.lean`)
instances compute.
-/

namespace NumLean.Tests.ArrayType

open NumLean ArrayType

section Generic

variable {Ks K : Type} [ArrayType Ks K]

example (xs : Ks) (i : Nat) (x : K) (h : i < size xs) (h' : i < size (set xs i x h)) :
    get (set xs i x h) i h' = x := by simp

example (xs : Ks) (i : USize) (x : K) (h : i.toNat < size xs) :
    size (uset xs i x h) = size xs := by simp

example (xs : Ks) (x : K) : size (push xs x) = size xs + 1 := by simp

example (xs : Ks) (x : K) (h : size xs < size (push xs x)) : get (push xs x) (size xs) h = x := by
  simp

example (m : Nat) (x : K) (i : Nat) (h : i < size (replicate (Ks := Ks) m x)) :
    get (replicate (Ks := Ks) m x) i h = x := by simp

example (m : Nat) (f : Fin m → K) (i : Fin m) (h : i.val < size (ofFn (Ks := Ks) m f)) :
    get (ofFn (Ks := Ks) m f) i.val h = f i := by simp

example (n w : Nat) (f : Fin n → Nat) (g : Nat → Fin w → K) (i : Fin n) (j : Fin w)
    (h : i.val * w + j.val < size (ofFnBlocks (Ks := Ks) n w f g)) :
    get (ofFnBlocks (Ks := Ks) n w f g) (i.val * w + j.val) h = g (f i) j := get_ofFnBlocks ..

example (n w : Nat) (f : Fin n → Nat) (g : Nat → Fin w → K) :
    size (ofFnBlocks (Ks := Ks) n w f g) = n * w := by
  simp

example (xs : Ks) : ofArray (toArray xs) = xs := by simp

example (xs ys : Ks) (h : toArray xs = toArray ys) : xs = ys := ext_toArray h

example (xs ys : Ks) (hs : size xs = size ys)
    (h : ∀ i (hi : i < size xs), get xs i hi = get ys i (hs ▸ hi)) : xs = ys := ArrayType.ext hs h

example (xs ys : Ks) (i : Nat) (hi : i < size xs) (h : i < size (append xs ys)) :
    get (append xs ys) i h = get xs i hi := get_append_left xs ys hi h

example (xs : Ks) (i j : Nat) (hi : i < size xs) (hj : j < size xs)
    (hk : i < size (swap xs i j hi hj)) : get (swap xs i j hi hj) i hk = get xs j hj := by simp

example (xs : Ks) (m : Nat) : size (reserve xs m) = size xs := by simp

example (xs : Ks) (m : Nat) : toArray (reserve xs m) = toArray xs := toArray_reserve xs m

example (xs : Ks) (m i : Nat) (h : i < size (reserve xs m)) :
    get (reserve xs m) i h = get xs i (by simpa using h) := by simp

end Generic

section Array

/-- Everything through the class, at the specification storage. -/
def sample : Array Nat :=
  let xs : Array Nat := ArrayType.ofFn 5 fun i => i.val * i.val
  let xs := ArrayType.push xs 100
  if h : 2 < ArrayType.size xs then ArrayType.set xs 2 7 h else xs

#guard sample == #[0, 1, 7, 9, 16, 100]
#guard (ArrayType.ofFnBlocks (Ks := Array Nat) 3 4 (fun i => 10 * i.val) fun a j => a + j.val)
  == #[0, 1, 2, 3, 10, 11, 12, 13, 20, 21, 22, 23]
#guard ArrayType.toArray (ArrayType.pop sample) == #[0, 1, 7, 9, 16]
#guard ArrayType.toArray (ArrayType.append sample sample) == sample ++ sample
#guard ArrayType.size (ArrayType.emptyWithCapacity (Ks := Array Nat) 8) == 0
#guard ArrayType.toArray (ArrayType.replicate (Ks := Array Nat) 3 4) == #[4, 4, 4]
#guard (if h : (3 : USize).toNat < ArrayType.size sample then
          ArrayType.uget sample 3 h else 0) == 9
#guard (if h : (3 : USize).toNat < ArrayType.size sample then
          ArrayType.toArray (ArrayType.uset sample 3 0 h) else #[]) == #[0, 1, 7, 0, 16, 100]
#guard (if h : 1 < ArrayType.size sample then
          if h' : 4 < ArrayType.size sample then ArrayType.toArray (ArrayType.swap sample 1 4 h h')
          else #[] else #[]) == #[0, 16, 7, 9, 1, 100]

example : size (#[1, 2, 3] : Array Nat) = 3 := rfl
example (a : Array Nat) : toArray (ofArray (Ks := Array Nat) a) = a := toArray_ofArray a

end Array

section Buffer

/-- Every operation of the class on `ofArray #[a, b, c]`, each result as the list of elements. The
whole check goes through `ArrayType.*` only; it is instantiated at `Buffer K` below. -/
def trace {Ks K : Type} [ArrayType Ks K] (a b c : K) : List (Array K) :=
  let xs : Ks := ArrayType.ofArray #[a, b, c]
  let vals := #[a, b, c, a]
  [ ArrayType.toArray xs,
    ArrayType.toArray (ArrayType.push xs a),
    ArrayType.toArray (ArrayType.pop xs),
    ArrayType.toArray (ArrayType.append xs xs),
    ArrayType.toArray (if h : 1 < ArrayType.size xs then ArrayType.set xs 1 a h else xs),
    ArrayType.toArray (if h : (2 : USize).toNat < ArrayType.size xs then ArrayType.uset xs 2 a h
      else xs),
    ArrayType.toArray (if h : 0 < ArrayType.size xs then
      if h' : 2 < ArrayType.size xs then ArrayType.swap xs 0 2 h h' else xs else xs),
    ArrayType.toArray (ArrayType.replicate (Ks := Ks) 3 b),
    ArrayType.toArray (ArrayType.emptyWithCapacity (Ks := Ks) 8),
    ArrayType.toArray (ArrayType.ofFn (Ks := Ks) 4 fun i => vals.getD i.val a),
    ArrayType.toArray (ArrayType.ofFnBlocks (Ks := Ks) 2 2 (fun i => i.val)
      fun v j => vals.getD (v * 2 + j.val) a),
    #[if h : 1 < ArrayType.size xs then ArrayType.get xs 1 h else a,
      if h : (2 : USize).toNat < ArrayType.size xs then ArrayType.uget xs 2 h else a] ]

/-- Expected result of `trace a b c`. -/
def expected {K : Type} (a b c : K) : List (Array K) :=
  [ #[a, b, c], #[a, b, c, a], #[a, b], #[a, b, c, a, b, c], #[a, a, c], #[a, b, a], #[c, b, a],
    #[b, b, b], #[], #[a, b, c, a], #[a, b, c, a], #[b, c] ]

-- `Buffer Float`
#guard trace (Ks := Buffer Float) 1.5 (-2.25) 1e300 == expected 1.5 (-2.25) 1e300
-- `Buffer Int8`
#guard trace (Ks := Buffer Int8) (-128) 0 127 == expected (-128) 0 127
-- `Buffer (Float × Int8)`, a 16-byte element with padding
#guard trace (Ks := Buffer (Float × Int8)) (1.5, -128) (-0.5, 0) (2.5e100, 127)
  == expected (1.5, -128) (-0.5, 0) (2.5e100, 127)

#guard ArrayType.size (ArrayType.ofArray (Ks := Buffer Float) #[1, 2, 3]) == 3
#guard ArrayType.size (ArrayType.emptyWithCapacity (Ks := Buffer Int8) 8) == 0
#guard ArrayType.size (ArrayType.ofFnBlocks (Ks := Buffer (Float × Int8)) 3 5 (fun i => i.val)
  fun _ _ => (0, 0)) == 15

/-- A sum through `ArrayType.uget` at a `USize` index, as the tensor kernels will do it. -/
def usum {Ks : Type} [ArrayType Ks Float] (xs : Ks) : Float :=
  go xs 0 0
where
  go (xs : Ks) (i : Nat) (acc : Float) : Float :=
    if h : i.toUSize.toNat < ArrayType.size xs then
      if i < ArrayType.size xs then go xs (i + 1) (acc + ArrayType.uget xs i.toUSize h) else acc
    else acc
  termination_by ArrayType.size xs - i
  decreasing_by omega

#guard usum (ArrayType.ofFn (Ks := Buffer Float) 100 fun i => i.val.toFloat) == 4950
#guard usum (ArrayType.ofArray (Ks := Array Float) #[0.5, 0.25, 0.25]) == 1

-- Updating through the class: the shared original is unchanged.
#guard
  let xs : Buffer Float := ArrayType.ofFn 3 fun i => i.val.toFloat
  let ys := if h : (1 : USize).toNat < ArrayType.size xs then ArrayType.uset xs 1 9 h else xs
  ArrayType.toArray xs == #[0, 1, 2] && ArrayType.toArray ys == #[0, 9, 2]

/-- `reserve`, then pushes: the elements are those pushed, whatever the capacity asked for. -/
def pushAfterReserve {Ks K : Type} [ArrayType Ks K] (a : Array K) (x y : K) (m : Nat) :
    Array K :=
  let xs : Ks := ArrayType.reserve (ArrayType.ofArray a) m
  toArray (ArrayType.push (ArrayType.push xs x) y)

#guard pushAfterReserve (Ks := Array Nat) #[1, 2, 3] 4 5 0 == #[1, 2, 3, 4, 5]
#guard pushAfterReserve (Ks := Array Nat) #[1, 2, 3] 4 5 100 == #[1, 2, 3, 4, 5]
#guard pushAfterReserve (Ks := Buffer UInt64) #[1, 2, 3] 4 5 0 == #[1, 2, 3, 4, 5]
#guard pushAfterReserve (Ks := Buffer UInt64) #[1, 2, 3] 4 5 1000 == #[1, 2, 3, 4, 5]

/-- Reserving a shared array leaves the original unchanged (the copy path), reserving an exclusive
one keeps its elements (the in-place and the growing path). -/
def reserveShared {Ks K : Type} [ArrayType Ks K] (a : Array K) (x : K) (m : Nat) :
    Array K × Array K :=
  let xs : Ks := ArrayType.ofArray a
  let ys := ArrayType.push (ArrayType.reserve xs m) x
  (toArray xs, toArray ys)

#guard reserveShared (Ks := Array Nat) #[1, 2, 3] 9 50 == (#[1, 2, 3], #[1, 2, 3, 9])
#guard reserveShared (Ks := Buffer UInt64) #[1, 2, 3] 9 50 == (#[1, 2, 3], #[1, 2, 3, 9])
#guard reserveShared (Ks := Buffer UInt64) #[1, 2, 3] 9 0 == (#[1, 2, 3], #[1, 2, 3, 9])
#guard reserveShared (Ks := Buffer Float) #[1.5, 2.5] 9 50 == (#[1.5, 2.5], #[1.5, 2.5, 9])

/-- Reserve for `m` elements, then push `m` of them: the elements are those pushed. -/
def reserveThenFill (m : Nat) : Array UInt64 :=
  let xs : Buffer UInt64 := ArrayType.reserve (ArrayType.emptyWithCapacity 0) m
  toArray (Id.run do
    let mut xs := xs
    for i in [0:m] do
      xs := ArrayType.push xs i.toUInt64
    return xs)

#guard reserveThenFill 1000 == Array.ofFn (n := 1000) fun i => i.val.toUInt64

end Buffer

/-! ### `copyRange` -/

section CopyRange

variable {Ks K : Type} [ArrayType Ks K]

example (src dst : Ks) (srcOff dstOff len : Nat) (hsrc : srcOff + len ≤ size src)
    (hdst : dstOff + len ≤ size dst) : size (copyRange src srcOff dst dstOff len hsrc hdst) = size dst := by
  simp

example (src dst : Ks) (srcOff dstOff len : Nat) (hsrc : srcOff + len ≤ size src)
    (hdst : dstOff + len ≤ size dst) (i : Nat) (hi : dstOff ≤ i) (hi' : i < dstOff + len)
    (h : i < size (copyRange src srcOff dst dstOff len hsrc hdst)) :
    get (copyRange src srcOff dst dstOff len hsrc hdst) i h =
      get src (i - dstOff + srcOff) (by omega) := by
  simp [get_copyRange, hi, hi']

example (src dst : Ks) (srcOff dstOff len : Nat) (hsrc : srcOff + len ≤ size src)
    (hdst : dstOff + len ≤ size dst) (i : Nat) (hi : i < dstOff)
    (h : i < size (copyRange src srcOff dst dstOff len hsrc hdst)) :
    get (copyRange src srcOff dst dstOff len hsrc hdst) i h = get dst i (by simpa using h) := by
  have : ¬(dstOff ≤ i ∧ i < dstOff + len) := by omega
  simp [get_copyRange, this]

end CopyRange

/-- `copyRange` of the arrays `s` at `srcOff` into `d` at `dstOff`, `len` elements, through the
storage `Ks`; the bounds are checked at run time and `none` is returned if they fail. -/
def copyRangeOf (Ks : Type) {K : Type} [ArrayType Ks K] (s : Array K) (srcOff : Nat)
    (d : Array K) (dstOff len : Nat) : Option (Array K) :=
  let src : Ks := ofArray s
  let dst : Ks := ofArray d
  if h : srcOff + len ≤ size src ∧ dstOff + len ≤ size dst then
    some (toArray (copyRange src srcOff dst dstOff len h.1 h.2))
  else none

/-- The specification of `copyRange`: three `extract`s. -/
def copyRangeSpec {K : Type} (s : Array K) (srcOff : Nat) (d : Array K) (dstOff len : Nat) :
    Array K :=
  d.extract 0 dstOff ++ s.extract srcOff (srcOff + len) ++ d.extract (dstOff + len) d.size

section Array

#guard copyRangeOf (Array Nat) #[10, 11, 12, 13] 1 #[0, 1, 2, 3, 4, 5] 2 3 ==
  some #[0, 1, 11, 12, 13, 5]
#guard copyRangeOf (Array Nat) #[10, 11, 12, 13] 0 #[0, 1, 2] 0 0 == some #[0, 1, 2]
#guard copyRangeOf (Array Nat) #[10, 11, 12] 0 #[0, 1, 2] 0 3 == some #[10, 11, 12]
#guard copyRangeOf (Array Nat) #[10, 11, 12] 1 #[0, 1, 2] 1 3 == none
#guard copyRangeOf (Array Nat) #[10, 11, 12] 0 #[0, 1, 2] 2 2 == none

end Array

section Buffer

#guard copyRangeOf (Buffer UInt64) #[10, 11, 12, 13] 1 #[0, 1, 2, 3, 4, 5] 2 3 ==
  some #[0, 1, 11, 12, 13, 5]
#guard copyRangeOf (Buffer UInt64) #[10, 11, 12, 13] 0 #[0, 1, 2] 0 0 == some #[0, 1, 2]
#guard copyRangeOf (Buffer UInt64) #[10, 11, 12] 0 #[0, 1, 2] 0 3 == some #[10, 11, 12]
#guard copyRangeOf (Buffer UInt64) #[10, 11, 12] 1 #[0, 1, 2] 1 3 == none
#guard copyRangeOf (Buffer UInt64) #[10, 11, 12] 0 #[0, 1, 2] 2 2 == none

/-- Both storages agree with the specification on every `(srcOff, dstOff, len)` that fits. -/
def copyRangeAll (Ks : Type) {K : Type} [BEq K] [ArrayType Ks K] (s d : Array K) : Bool := Id.run do
  let mut ok := true
  for srcOff in [0:s.size + 1] do
    for dstOff in [0:d.size + 1] do
      for len in [0:min (s.size - srcOff) (d.size - dstOff) + 1] do
        ok := ok && copyRangeOf Ks s srcOff d dstOff len == some (copyRangeSpec s srcOff d dstOff len)
  return ok

#guard copyRangeAll (Array Nat) #[1, 2, 3, 4] #[5, 6, 7, 8, 9]
#guard copyRangeAll (Buffer UInt64) #[1, 2, 3, 4] #[5, 6, 7, 8, 9]
#guard copyRangeAll (Buffer Float) #[1.5, 2.5, 3.5] #[0.5, -1, 4, 8]

/-- The destination is used after the copy, so it is shared: the copy is made first and the
original is unchanged. -/
def copyRangeShared (Ks : Type) {K : Type} [ArrayType Ks K] (s d : Array K) (srcOff dstOff len : Nat) :
    Option (Array K × Array K) :=
  let src : Ks := ofArray s
  let dst : Ks := ofArray d
  if h : srcOff + len ≤ size src ∧ dstOff + len ≤ size dst then
    some (toArray dst, toArray (copyRange src srcOff dst dstOff len h.1 h.2))
  else none

#guard copyRangeShared (Array Nat) #[10, 11, 12] #[0, 1, 2, 3] 0 1 2 ==
  some (#[0, 1, 2, 3], #[0, 10, 11, 3])
#guard copyRangeShared (Buffer UInt64) #[10, 11, 12] #[0, 1, 2, 3] 0 1 2 ==
  some (#[0, 1, 2, 3], #[0, 10, 11, 3])

/-- A small run into a large exclusive destination, repeatedly: each step writes into the same
destination (in place for `Buffer`, and for `Array` an `O(len)` loop). -/
def copyRangeThreaded (Ks : Type) {K : Type} [ArrayType Ks K] (s d : Array K) (reps : Nat)
    (h : 2 ≤ s.size) : Array K := Id.run do
  have hs : 0 + 2 ≤ size (ofArray s : Ks) := by rw [size_ofArray]; omega
  let mut dst : Ks := ofArray d
  for _ in [0:reps] do
    dst := if h' : 1 + 2 ≤ size dst then copyRange (ofArray s : Ks) 0 dst 1 2 hs h' else dst
  return toArray dst

#guard copyRangeThreaded (Array Nat) #[7, 8, 9] #[0, 1, 2, 3, 4] 5 (by decide) == #[0, 7, 8, 3, 4]
#guard copyRangeThreaded (Buffer UInt64) #[7, 8, 9] #[0, 1, 2, 3, 4] 5 (by decide) ==
  #[0, 7, 8, 3, 4]
#guard copyRangeThreaded (Buffer UInt64) #[7, 8, 9] #[0, 1] 5 (by decide) == #[0, 1]

end Buffer

end NumLean.Tests.ArrayType
