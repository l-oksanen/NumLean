/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse

@[expose] public section

/-! Run-time tests of `IndexArray`: the chosen storage, the entries and `set` with re-packing, for the
three storages. The width is observed through the unsafe representative, in test code only. -/

namespace NumLean.Tests.IndexArray

unsafe def widthImpl {n : Nat} (x : IndexArray n) : Nat := x.unsafeStorage.width

/-- The width of the storage of `x`: 32, 64 or 0 (`Nat`). Test code only. -/
@[implemented_by widthImpl] opaque width {n : Nat} (x : IndexArray n) : Nat

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"IndexArray test failed: {msg}")

/-- The width that `ofFn` chooses for a bound. -/
def expectedWidth (bound : Nat) : Nat :=
  if bound ≤ 2 ^ 31 then 32 else if bound ≤ 2 ^ 63 then 64 else 0

/-- 32 < 64 < `Nat` in the order of the storages. -/
def widthRank (w : Nat) : Nat := if w = 32 then 0 else if w = 64 then 1 else 2

/-- Deterministic pseudo-random numbers. -/
def prng (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- The entries below `bound` (`0 < bound`): pseudo-random, the first one is `bound - 1`. -/
def entry (bound seed : Nat) (i : Nat) : Nat :=
  if i = 0 then bound - 1 else (prng (seed + 7919 * i) / 2 ^ 11 * 2 ^ 11 + prng (seed + i)) % bound

theorem entry_lt (bound seed i : Nat) (hb : 0 < bound) : entry bound seed i < bound := by
  unfold entry
  split_ifs
  · omega
  · exact Nat.mod_lt _ hb

/-- The entries and the list of `x` are the model. -/
def agrees {n : Nat} (x : IndexArray n) (model : Array Nat) : Bool :=
  x.toList == model.toList && (List.finRange n).all fun i => x[i] == model[i.1]!

/-- `ofFn` at a bound: the width, the entries and `toList`. -/
def checkOfFn (n bound seed : Nat) (hb : 0 < bound) : IO Unit := do
  let f : Fin n → Nat := fun i => entry bound seed i.1
  let x := IndexArray.ofFn bound f (fun i => entry_lt bound seed i.1 hb)
  let model := Array.ofFn f
  check (agrees x model) s!"ofFn entries (n = {n}, bound = {bound})"
  check (width x == expectedWidth bound) s!"ofFn width (n = {n}, bound = {bound}): {width x}"

/-- `ofArray`: the smallest width for the data and the entries. -/
def checkOfArray (a : Array Nat) (w : Nat) : IO Unit := do
  let x := IndexArray.ofArray a
  check (agrees x a) s!"ofArray entries {a}"
  check (width x == w) s!"ofArray width {a}: {width x}, expected {w}"

/-- Apply `set`s to `x` and its model. After each one the entries equal the model and the width is the
expected one. -/
def checkSets {n : Nat} (x : IndexArray n) (model : Array Nat) (ops : List (Nat × Nat))
    (widths : List Nat) : IO Unit := do
  let mut x := x
  let mut model := model
  for (op, w) in ops.zip widths do
    let (i, v) := op
    if h : i < n then
      x := x.set ⟨i, h⟩ v
      model := model.set! i v
    check (agrees x model) s!"set {i} {v}: entries"
    check (width x == w) s!"set {i} {v}: width {width x}, expected {w}"

/-- Many random `set`s: the entries equal the model and the storage never gets narrower. -/
def checkRandomSets (n bound seed steps : Nat) (hb : 0 < bound) : IO Unit := do
  let f : Fin n → Nat := fun i => entry bound seed i.1
  let mut x := IndexArray.ofFn bound f (fun i => entry_lt bound seed i.1 hb)
  let mut model := Array.ofFn f
  let mut s := seed
  let mut rank := widthRank (width x)
  for _ in [0:steps] do
    s := prng s
    let i := s / 2 ^ 20 % n
    s := prng s
    let v := match s / 2 ^ 8 % 8 with
      | 0 => 2 ^ 31 | 1 => 2 ^ 31 - 1 | 2 => 2 ^ 63 | 3 => 2 ^ 63 - 1 | 4 => 2 ^ 64 + s
      | _ => s / 2 ^ 40
    if h : i < n then
      x := x.set ⟨i, h⟩ v
      model := model.set! i v
    check (agrees x model) s!"random set at {i} to {v}: entries"
    let r := widthRank (width x)
    check (rank ≤ r) "random set: the storage got narrower"
    rank := r

unsafe def addr32Impl {n : Nat} (x : IndexArray n) : USize :=
  match x.unsafeStorage with
  | .u32 data _ => ptrAddrUnsafe data
  | _ => 0

unsafe def addr64Impl {n : Nat} (x : IndexArray n) : USize :=
  match x.unsafeStorage with
  | .u64 data _ => ptrAddrUnsafe data
  | _ => 0

unsafe def addrImpl {α : Type} (a : α) : USize := ptrAddrUnsafe a

/-- The address of the stored 32-bit buffer of `x` (`0` if it has another width). Test code only. -/
@[implemented_by addr32Impl] opaque addr32 {n : Nat} (x : IndexArray n) : USize

/-- The address of the stored 64-bit buffer of `x` (`0` if it has another width). Test code only. -/
@[implemented_by addr64Impl] opaque addr64 {n : Nat} (x : IndexArray n) : USize

/-- The address of the object `a`. Test code only. -/
@[implemented_by addrImpl] opaque addr {α : Type} (a : α) : USize

/-- `toBuffer UInt32`/`toBuffer UInt64` of an array with entries below `small`, stored with the bound `bound`:
the values, the round trips, and no copy when the width fits. -/
def checkRaw (n bound small seed : Nat) (hb : 0 < small) (h31 : small ≤ 2 ^ 31)
    (hbound : small ≤ bound) : IO Unit := do
  let f : Fin n → Nat := fun i => entry small seed i.1
  let x := IndexArray.ofFn bound f (fun i => Nat.lt_of_lt_of_le (entry_lt small seed i.1 hb) hbound)
  have hx : ∀ i : Fin n, x[i] < small := fun i => by
    simp only [x, IndexArray.Lemmas.getElem_ofFn]; exact entry_lt small seed i.1 hb
  let b32 := x.toBuffer UInt32 (fun i => Nat.lt_of_lt_of_le (hx i) h31)
  let b64 := x.toBuffer UInt64 (fun i => Nat.lt_of_lt_of_le (hx i)
    (Nat.le_trans h31 (by decide)))
  have e32 : b32.size = n := IndexArray.Lemmas.size_toBuffer x _
  have e64 : b64.size = n := IndexArray.Lemmas.size_toBuffer x _
  let w := width x
  check ((List.finRange n).all fun i => (b32.get i (by have := i.2; omega)).toNat == f i)
    s!"toBuffer UInt32 values (width {w})"
  check ((List.finRange n).all fun i => (b64.get i (by have := i.2; omega)).toNat == f i)
    s!"toBuffer UInt64 values (width {w})"
  check (b32.size == n && b64.size == n) s!"toBuffer sizes (width {w})"
  check (agrees (IndexArray.ofBuffer b32 e32) (Array.ofFn f)) s!"ofBuffer (toBuffer UInt32 x) (width {w})"
  check (agrees (IndexArray.ofBuffer b64 e64) (Array.ofFn f)) s!"ofBuffer (toBuffer UInt64 x) (width {w})"
  if w == 32 then
    check (addr b32 == addr32 x) "toBuffer UInt32 of a 32-bit array copies"
    check (addr b64 != addr32 x) "toBuffer UInt64 of a 32-bit array does not widen"
  if w == 64 then
    check (addr b64 == addr64 x) "toBuffer UInt64 of a 64-bit array copies"

/-- `ofBuffer` of a 32-bit and of a 64-bit buffer keeps the buffer and the width; the entries are the words. -/
def checkWrap (n seed : Nat) : IO Unit := do
  let f32 : Fin n → UInt32 := fun i => (prng (seed + i.1)).toUInt32
  let f64 : Fin n → UInt64 := fun i => (prng (seed + i.1)).toUInt64
  let b32 := Buffer.ofFn n f32
  let b64 := Buffer.ofFn n f64
  let x := IndexArray.ofBuffer b32 (Buffer.Lemmas.size_ofFn ..)
  let y := IndexArray.ofBuffer b64 (Buffer.Lemmas.size_ofFn ..)
  check (width x == 32 && width y == 64) "ofBuffer width"
  check (addr32 x == addr b32 && addr64 y == addr b64) "ofBuffer copies"
  check (agrees x (Array.ofFn fun i => (f32 i).toNat)) "ofBuffer entries (32-bit)"
  check (agrees y (Array.ofFn fun i => (f64 i).toNat)) "ofBuffer entries (64-bit)"

/-- The width that a stored value needs: 32, 64 or 0 (`Nat`). -/
def neededWidth (v : Nat) : Nat := if v < 2 ^ 31 then 32 else if v < 2 ^ 63 then 64 else 0

/-- The width after storing a value of width `w'` into an array of width `w` (the wider one). -/
def widerWidth (w w' : Nat) : Nat := if widthRank w ≤ widthRank w' then w' else w

/-- `push` of the values, one after the other: after each one the entries equal the model and the
width is the wider of the one before and the one the value needs. -/
def checkPushes {n : Nat} (x : IndexArray n) (model : Array Nat) (vs : List Nat) : IO Unit := do
  match vs with
  | [] => pure ()
  | v :: vs =>
    let y := x.push v
    let model := model.push v
    check (agrees y model) s!"push {v}: entries (size {n})"
    check (width y == widerWidth (width x) (neededWidth v))
      s!"push {v}: width {width y} after {width x}"
    checkPushes y model vs

/-- The array of `n` entries below `bound` and its model. -/
def sample (n bound seed : Nat) (hb : 0 < bound) : IndexArray n × Array Nat :=
  let f : Fin n → Nat := fun i => entry bound seed i.1
  (IndexArray.ofFn bound f (fun i => entry_lt bound seed i.1 hb), Array.ofFn f)

/-- `append`: the entries are the concatenation of the models and the width is the wider one. -/
def checkAppend {n k : Nat} (x : IndexArray n) (xm : Array Nat) (y : IndexArray k) (ym : Array Nat) :
    IO Unit := do
  let z := x.append y
  check (agrees z (xm ++ ym)) s!"append entries (sizes {n}, {k}, widths {width x}, {width y})"
  check (width z == widerWidth (width x) (width y))
    s!"append width {width z} of widths {width x} and {width y}"
  check (z.toList == x.toList ++ y.toList) "append toList"

/-- `push` of the values on the samples of the three storages, then `append` of every pair of them. -/
def checkPushAppend (n : Nat) : IO Unit := do
  let bounds := [2 ^ 31, 2 ^ 40, 2 ^ 70]
  let vals := [0, 5, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 7, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 + 1, 3]
  for bound in bounds do
    if hb : 0 < bound then
      let (x, xm) := sample n bound (n + bound) hb
      check (width x == expectedWidth bound) s!"sample width (bound {bound})"
      checkPushes x xm vals
      checkPushes x xm [3, 4, 5]
      checkPushes x xm [2 ^ 31]
      checkPushes x xm [2 ^ 63]
    else throw (IO.userError "bound")
  for b1 in bounds do
    for b2 in bounds do
      for m in [0, 1, n + 2] do
        if hb1 : 0 < b1 then
          if hb2 : 0 < b2 then
            let (x, xm) := sample n b1 (n + b1 + 1) hb1
            let (y, ym) := sample m b2 (m + b2 + 2) hb2
            checkAppend x xm y ym
            checkAppend y ym x xm
            -- appending twice and onto a pushed array
            let z := x.append y
            checkAppend z (xm ++ ym) (x.push 9) (xm.push 9)
          else throw (IO.userError "bound")
        else throw (IO.userError "bound")

/-- The width cases of `push` and `append` that the statement of the step names. -/
def checkWidths : IO Unit := do
  let small : IndexArray 3 := IndexArray.ofArray #[1, 2, 3]
  let mid : IndexArray 3 := IndexArray.ofFn (2 ^ 40) (fun i => 2 ^ 33 + i.1)
    (fun i => by have := i.2; omega)
  let big : IndexArray 3 := IndexArray.ofFn (2 ^ 70) (fun i => 2 ^ 65 + i.1)
    (fun i => by have := i.2; omega)
  check (width small == 32 && width mid == 64 && width big == 0) "sample widths"
  check (width (small.push 7) == 32) "push small onto 32"
  check (width (small.push (2 ^ 31 - 1)) == 32) "push 2^31-1 onto 32"
  check (width (small.push (2 ^ 31)) == 64) "push 2^31 onto 32"
  check (width (small.push (2 ^ 63 - 1)) == 64) "push 2^63-1 onto 32"
  check (width (small.push (2 ^ 63)) == 0) "push 2^63 onto 32"
  check (width (mid.push 7) == 64) "push small onto 64"
  check (width (mid.push (2 ^ 63 - 1)) == 64) "push 2^63-1 onto 64"
  check (width (mid.push (2 ^ 63)) == 0) "push 2^63 onto 64"
  check (width (big.push 7) == 0) "push small onto Nat"
  check (width ((small.push 4).push 5) == 32) "push twice onto 32"
  check (width ((small.push (2 ^ 31)).push 5) == 64) "push after re-packing"
  check (width (small.append small) == 32) "32 + 32"
  check (width (small.append mid) == 64) "32 + 64"
  check (width (mid.append small) == 64) "64 + 32"
  check (width (mid.append mid) == 64) "64 + 64"
  check (width (small.append big) == 0 && width (big.append small) == 0) "32 + Nat"
  check (width (mid.append big) == 0 && width (big.append mid) == 0) "64 + Nat"
  check (width (big.append big) == 0) "Nat + Nat"
  let empty32 : IndexArray 0 := IndexArray.ofFn 1 (fun i => i.elim0) (fun i => i.elim0)
  let empty64 : IndexArray 0 := IndexArray.ofFn (2 ^ 40) (fun i => i.elim0) (fun i => i.elim0)
  let emptyNat : IndexArray 0 := IndexArray.ofFn (2 ^ 70) (fun i => i.elim0) (fun i => i.elim0)
  check (width empty32 == 32 && width empty64 == 64 && width emptyNat == 0) "empty widths"
  check (width (empty32.append empty32) == 32 && width (empty32.append empty64) == 64
    && width (empty64.append empty32) == 64 && width (empty32.append emptyNat) == 0) "empty append widths"
  check (width (empty32.push (2 ^ 31)) == 64 && width (empty32.push 3) == 32
    && width (empty64.push (2 ^ 63)) == 0) "push onto empty"
  check ((empty32.append big).toList == big.toList && (big.append empty64).toList == big.toList)
    "append of an empty array"

/-- `extract`: the entries are the model's range, the width is that of the array (no re-packing, also
where the range is empty or holds only small entries of a wide array), and the array is unchanged. -/
def checkExtract (n bound seed : Nat) (hb : 0 < bound) : IO Unit := do
  let (x, xm) := sample n bound seed hb
  let w := width x
  for start in [0, 1, n / 2, n - 1, n] do
    for len in [0, 1, 2, n / 3, n] do
      if h : start + len ≤ n then
        let y := x.extract start len h
        let model := (xm.extract start (start + len))
        check (agrees y model) s!"extract {start} {len}: entries (size {n}, bound {bound})"
        check (y.toList == (x.toList.drop start).take len) s!"extract {start} {len}: toList"
        check (width y == w) s!"extract {start} {len}: width {width y}, expected {w}"
        check (agrees x xm) "extract leaves the array unchanged"

/-- The checked forms `ofFn?` and `map?`: `some` with the entries when the bound holds, `none` when it does not. -/
def checkChecked : IO Unit := do
  match IndexArray.ofFn? (n := 3) 10 (fun j => 2 * j.1 + 1) with
  | some x => check (x.toList == [1, 3, 5]) "ofFn? some: entries"
  | none => throw (IO.userError "IndexArray test failed: ofFn? returned none")
  check (IndexArray.ofFn? (n := 3) 5 (fun j => 2 * j.1 + 1)).isNone "ofFn? none"
  let x := IndexArray.ofArray #[1, 2, 3]
  match x.map? 10 (· * 3) with
  | some y => check (y.toList == [3, 6, 9]) "map? some: entries"
  | none => throw (IO.userError "IndexArray test failed: map? returned none")
  check (x.map? 9 (· * 3)).isNone "map? none"

def run : IO Unit := do
  for n in [0, 1, 2, 7, 300] do
    for bound in [1, 1000, 2 ^ 31, 2 ^ 40, 2 ^ 63, 2 ^ 70] do
      if hb : 0 < bound then checkExtract n bound (n + bound) hb else throw (IO.userError "bound")
  for n in [0, 1, 2, 300] do
    for bound in [1, 2, 1000, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 70] do
      if hb : 0 < bound then checkOfFn n bound (n + 3) hb else throw (IO.userError "bound")
  checkOfArray #[] 32
  checkOfArray #[0, 5, 3] 32
  checkOfArray #[2 ^ 31 - 1, 4] 32
  checkOfArray #[1, 2 ^ 31] 64
  checkOfArray #[2 ^ 63 - 1] 64
  checkOfArray #[7, 2 ^ 63, 2] 0
  -- no re-packing
  checkSets (IndexArray.ofArray #[1, 2, 3, 4, 5]) #[1, 2, 3, 4, 5]
    [(0, 9), (4, 2 ^ 31 - 1), (2, 0), (7, 1)] [32, 32, 32, 32]
  -- u32 → u64, a small value into the wide storage, then u64 → nat, then a small value
  checkSets (IndexArray.ofArray #[1, 2, 3, 4, 5]) #[1, 2, 3, 4, 5]
    [(1, 2 ^ 31), (3, 6), (0, 2 ^ 63 - 1), (2, 2 ^ 63), (4, 1), (2, 3)] [64, 64, 64, 0, 0, 0]
  -- u32 → nat
  checkSets (IndexArray.ofArray #[1, 2, 3, 4, 5]) #[1, 2, 3, 4, 5]
    [(2, 2 ^ 63), (2, 2 ^ 64 + 1)] [0, 0]
  -- u64 → nat, from `ofFn`
  checkSets (IndexArray.ofFn (n := 4) (2 ^ 40) (fun i => 2 ^ 33 + i.1)
      (fun i => by have := i.2; omega))
    #[2 ^ 33, 2 ^ 33 + 1, 2 ^ 33 + 2, 2 ^ 33 + 3]
    [(0, 5), (1, 2 ^ 63 - 1), (3, 2 ^ 63)] [64, 64, 0]
  -- nat
  checkSets (IndexArray.ofFn (n := 3) (2 ^ 70) (fun i => 2 ^ 65 + i.1)
      (fun i => by have := i.2; omega))
    #[2 ^ 65, 2 ^ 65 + 1, 2 ^ 65 + 2] [(1, 3), (2, 2 ^ 80)] [0, 0]
  for n in [0, 1, 300] do
    for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
      if hbound : 1000 ≤ bound then checkRaw n bound 1000 (n + 1) (by omega) (by omega) hbound
        else throw (IO.userError "bound")
      if hbound : 2 ≤ bound then checkRaw n bound 2 (n + 5) (by omega) (by omega) hbound
        else throw (IO.userError "bound")
    checkWrap n (n + 11)
  for (n, bound) in [(1, 5), (300, 2 ^ 31 - 1), (300, 2 ^ 31), (300, 2 ^ 63 - 1), (300, 2 ^ 63 + 1)] do
    if hb : 0 < bound then checkRandomSets n bound (n + bound) 600 hb else throw (IO.userError "bound")
  checkWidths
  checkChecked
  for n in [0, 1, 2, 7, 100] do
    checkPushAppend n

end NumLean.Tests.IndexArray
