module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Mathlib.Data.Nat.All

/-!
# `IndexArray.Storage`: the three representations of an array of indices

An array of `n` natural numbers is stored in 32-bit words, in 64-bit words or as `Nat`s. This file is
the representation; `NumLean/Sparse/IndexArray.lean` is the quotient of it by equal entries, which is
the type that statements and kernels use.
-/

@[expose] public section

namespace NumLean

namespace IndexArray

/-- The representation of an `IndexArray n`: `n` entries in packed 32-bit words, in packed 64-bit
words, or as an array of `Nat`. -/
inductive Storage (n : Nat) : Type where
  | u32 (data : Buffer UInt32) (size_eq : data.size = n)
  | u64 (data : Buffer UInt64) (size_eq : data.size = n)
  | nat (data : Array Nat) (size_eq : data.size = n)

namespace Storage

-- The width thresholds `2 ^ 31`, `2 ^ 63` stay powers in goals: with `Nat.reducePow` simp turns them into
-- numerals in the goal but not in the hypotheses `v < 2 ^ 63` passed to it.
attribute [-simp] Nat.reducePow

variable {n : Nat}

/-- Entry `i` as a `Nat`. -/
@[inline] def get (a : Storage n) (i : Fin n) : Nat :=
  match a with
  | .u32 data h => (data.get i (h ▸ i.2)).toNat
  | .u64 data h => (data.get i (h ▸ i.2)).toNat
  | .nat data h => data[i.1]'(h ▸ i.2)

/-- Two storages hold the same entries. -/
def Equiv (a b : Storage n) : Prop := ∀ i, a.get i = b.get i

set_option linter.unusedVariables false in
/-- The storage of the entries `f i`, all below `bound`: 32-bit words if `bound ≤ 2 ^ 31`, 64-bit
words if `bound ≤ 2 ^ 63`, `Nat`s otherwise. The hypothesis `h` is only used by `get_ofFn`. -/
@[inline] def ofFn (n bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) : Storage n :=
  if _ : bound ≤ 2 ^ 31 then .u32 (Buffer.ofFn n fun i => (f i).toUInt32) (Buffer.size_ofFn ..)
  else if _ : bound ≤ 2 ^ 63 then .u64 (Buffer.ofFn n fun i => (f i).toUInt64) (Buffer.size_ofFn ..)
  else .nat (Array.ofFn f) (Array.size_ofFn)

theorem get_ofFn (n bound : Nat) (f : Fin n → Nat) (h : ∀ i, f i < bound) (i : Fin n) :
    (ofFn n bound f h).get i = f i := by
  unfold ofFn
  have hi := h i
  split_ifs with h32 h64
  · have : f i < 4294967296 := by omega  -- `UInt32.size`, as simp shows it
    simp [get, Buffer.get_ofFn, Nat.toUInt32, this]
  · have : f i < 18446744073709551616 := by omega  -- `UInt64.size`, as simp shows it
    simp [get, Buffer.get_ofFn, Nat.toUInt64, this]
  · simp [get]

/-- The width of the words: 32, 64, or 0 for the unbounded `Nat` storage. -/
def width (a : Storage n) : Nat :=
  match a with
  | .u32 .. => 32
  | .u64 .. => 64
  | .nat .. => 0

/-- `Nat` entries of 32-bit words. -/
@[inline] def natsOfU32 (data : Buffer UInt32) : Array Nat := data.toArray.map UInt32.toNat

/-- `Nat` entries of 64-bit words. -/
@[inline] def natsOfU64 (data : Buffer UInt64) : Array Nat := data.toArray.map UInt64.toNat

/-- Set entry `i` of a `Nat` storage. -/
@[inline] def setNat (data : Array Nat) (size_eq : data.size = n) (i : Fin n) (v : Nat) :
    Storage n :=
  .nat (data.set i.1 v (size_eq ▸ i.2)) (by simp [size_eq])

/-- Set entry `i` of a 64-bit storage: in place if `v < 2 ^ 63`, otherwise after re-packing to `Nat`s. -/
@[inline] def set64 (data : Buffer UInt64) (size_eq : data.size = n) (i : Fin n) (v : Nat) :
    Storage n :=
  if v < 2 ^ 63 then
    .u64 (data.set i.1 v.toUInt64 (size_eq ▸ i.2)) (by simp [size_eq])
  else
    setNat (natsOfU64 data) (by simp [natsOfU64, size_eq]) i v

/-- Set entry `i` of a 32-bit storage: in place if `v < 2 ^ 31`, otherwise after re-packing to 64-bit
words if `v < 2 ^ 63` and to `Nat`s if not. -/
@[inline] def set32 (data : Buffer UInt32) (size_eq : data.size = n) (i : Fin n) (v : Nat) :
    Storage n :=
  if v < 2 ^ 31 then
    .u32 (data.set i.1 v.toUInt32 (size_eq ▸ i.2)) (by simp [size_eq])
  else if v < 2 ^ 63 then
    set64 (data.map UInt32.toUInt64) (by simp [size_eq]) i v
  else
    setNat (natsOfU32 data) (by simp [natsOfU32, size_eq]) i v

/-- Replace entry `i` by `v`. A value that does not fit the words of the storage re-packs the array to
64-bit words or to `Nat`s first; the storage never re-packs down. -/
@[inline] def set (a : Storage n) (i : Fin n) (v : Nat) : Storage n :=
  match a with
  | .u32 data h => set32 data h i v
  | .u64 data h => set64 data h i v
  | .nat data h => setNat data h i v

theorem get_setNat (data : Array Nat) (h : data.size = n) (i j : Fin n) (v : Nat) :
    (setNat data h i v).get j = if j = i then v else (Storage.nat data h).get j := by
  by_cases hji : j = i
  · subst hji; simp [setNat, get]
  · simp [setNat, get, Array.getElem_set, hji, Ne.symm (Fin.val_ne_of_ne hji)]

theorem get_nat_natsOfU64 (data : Buffer UInt64) (h : data.size = n) (h' : (natsOfU64 data).size = n)
    (j : Fin n) : (Storage.nat (natsOfU64 data) h').get j = (Storage.u64 data h).get j := by
  simp [get, natsOfU64]

theorem get_nat_natsOfU32 (data : Buffer UInt32) (h : data.size = n) (h' : (natsOfU32 data).size = n)
    (j : Fin n) : (Storage.nat (natsOfU32 data) h').get j = (Storage.u32 data h).get j := by
  simp [get, natsOfU32]

theorem get_u64_map (data : Buffer UInt32) (h : data.size = n)
    (h' : (data.map UInt32.toUInt64).size = n) (j : Fin n) :
    (Storage.u64 (data.map UInt32.toUInt64) h').get j = (Storage.u32 data h).get j := by
  simp [get]

theorem get_set64 (data : Buffer UInt64) (h : data.size = n) (i j : Fin n) (v : Nat) :
    (set64 data h i v).get j = if j = i then v else (Storage.u64 data h).get j := by
  by_cases hv : v < 2 ^ 63
  · by_cases hji : j = i
    · subst hji
      have : v < 18446744073709551616 := by omega  -- `UInt64.size`, as simp shows it
      simp [set64, hv, get, Nat.toUInt64, this]
    · simp [set64, hv, hji, get, Buffer.get_set_ne _ _ _ _ _ (Fin.val_ne_of_ne hji)]
  · by_cases hji : j = i
    · subst hji; simp [set64, hv, get_setNat]
    · simp [set64, hv, hji, get_setNat]; exact get_nat_natsOfU64 ..

theorem get_set32 (data : Buffer UInt32) (h : data.size = n) (i j : Fin n) (v : Nat) :
    (set32 data h i v).get j = if j = i then v else (Storage.u32 data h).get j := by
  by_cases hv : v < 2 ^ 31
  · by_cases hji : j = i
    · subst hji
      have : v < 4294967296 := by omega  -- `UInt32.size`, as simp shows it
      simp [set32, hv, get, Nat.toUInt32, this]
    · simp [set32, hv, hji, get, Buffer.get_set_ne _ _ _ _ _ (Fin.val_ne_of_ne hji)]
  · by_cases hv' : v < 2 ^ 63
    · by_cases hji : j = i
      · subst hji; simp [set32, hv, hv', get_set64]
      · simp [set32, hv, hv', hji, get_set64]; exact get_u64_map ..
    · by_cases hji : j = i
      · subst hji; simp [set32, hv, hv', get_setNat]
      · simp [set32, hv, hv', hji, get_setNat]; exact get_nat_natsOfU32 ..

theorem get_set (a : Storage n) (i j : Fin n) (v : Nat) :
    (a.set i v).get j = if j = i then v else a.get j := by
  cases a with
  | u32 data h => exact get_set32 data h i j v
  | u64 data h => exact get_set64 data h i j v
  | nat data h => exact get_setNat data h i j v

/-- Append `v` to a `Nat` storage. -/
@[inline] def pushNat (data : Array Nat) (size_eq : data.size = n) (v : Nat) : Storage (n + 1) :=
  .nat (data.push v) (by simp [size_eq])

/-- Append `v` to a 64-bit storage: in place if `v < 2 ^ 63`, otherwise after re-packing to `Nat`s. -/
@[inline] def push64 (data : Buffer UInt64) (size_eq : data.size = n) (v : Nat) : Storage (n + 1) :=
  if v < 2 ^ 63 then
    .u64 (data.push v.toUInt64) (by simp [size_eq])
  else
    pushNat (natsOfU64 data) (by simp [natsOfU64, size_eq]) v

/-- Append `v` to a 32-bit storage: in place if `v < 2 ^ 31`, otherwise after re-packing to 64-bit
words if `v < 2 ^ 63` and to `Nat`s if not. -/
@[inline] def push32 (data : Buffer UInt32) (size_eq : data.size = n) (v : Nat) : Storage (n + 1) :=
  if v < 2 ^ 31 then
    .u32 (data.push v.toUInt32) (by simp [size_eq])
  else if v < 2 ^ 63 then
    push64 (data.map UInt32.toUInt64) (by simp [size_eq]) v
  else
    pushNat (natsOfU32 data) (by simp [natsOfU32, size_eq]) v

/-- Append `v` to the entries. A value that does not fit the words of the storage re-packs the array
to wider words first; the storage never re-packs down. -/
@[inline] def push (a : Storage n) (v : Nat) : Storage (n + 1) :=
  match a with
  | .u32 data h => push32 data h v
  | .u64 data h => push64 data h v
  | .nat data h => pushNat data h v

theorem get_pushNat (data : Array Nat) (h : data.size = n) (v : Nat) (i : Fin (n + 1)) :
    (pushNat data h v).get i =
      if hi : i.1 < n then (Storage.nat data h).get ⟨i.1, hi⟩ else v := by
  subst h
  by_cases hi : i.1 < data.size
  · simp only [hi, ↓reduceDIte]
    simp [pushNat, get, Array.getElem_push, hi]
  · simp only [hi, ↓reduceDIte]
    have : i.1 = data.size := by have := i.2; omega
    simp [pushNat, get, this]

theorem get_push64 (data : Buffer UInt64) (h : data.size = n) (v : Nat) (i : Fin (n + 1)) :
    (push64 data h v).get i =
      if hi : i.1 < n then (Storage.u64 data h).get ⟨i.1, hi⟩ else v := by
  subst h
  by_cases hv : v < 2 ^ 63
  · have hv' : v < 18446744073709551616 := by omega  -- `UInt64.size`, as simp shows it
    by_cases hi : i.1 < data.size
    · simp only [hi, ↓reduceDIte]
      simp only [push64, hv, ite_true, get]
      exact congrArg UInt64.toNat (Buffer.get_push_lt _ _ hi _)
    · simp only [hi, ↓reduceDIte]
      have : i.1 = data.size := by have := i.2; omega
      simp [push64, hv, get, this, Nat.toUInt64, hv']
  · by_cases hi : i.1 < data.size
    · simp only [hi, ↓reduceDIte]
      simp only [push64, hv, ite_false, get_pushNat, hi, ↓reduceDIte]
      exact get_nat_natsOfU64 ..
    · simp only [hi, ↓reduceDIte]
      simp [push64, hv, get_pushNat, hi]

theorem get_push32 (data : Buffer UInt32) (h : data.size = n) (v : Nat) (i : Fin (n + 1)) :
    (push32 data h v).get i =
      if hi : i.1 < n then (Storage.u32 data h).get ⟨i.1, hi⟩ else v := by
  subst h
  by_cases hv : v < 2 ^ 31
  · have hv' : v < 4294967296 := by omega  -- `UInt32.size`, as simp shows it
    by_cases hi : i.1 < data.size
    · simp only [hi, ↓reduceDIte]
      simp only [push32, hv, ite_true, get]
      exact congrArg UInt32.toNat (Buffer.get_push_lt _ _ hi _)
    · simp only [hi, ↓reduceDIte]
      have : i.1 = data.size := by have := i.2; omega
      simp [push32, hv, get, this, Nat.toUInt32, hv']
  · by_cases hv' : v < 2 ^ 63
    · by_cases hi : i.1 < data.size
      · simp only [hi, ↓reduceDIte]
        simp only [push32, hv, hv', ite_true, ite_false, get_push64, hi, ↓reduceDIte]
        exact get_u64_map ..
      · simp only [hi, ↓reduceDIte]
        simp [push32, hv, hv', get_push64, hi]
    · by_cases hi : i.1 < data.size
      · simp only [hi, ↓reduceDIte]
        simp only [push32, hv, hv', ite_false, get_pushNat, hi, ↓reduceDIte]
        exact get_nat_natsOfU32 ..
      · simp only [hi, ↓reduceDIte]
        simp [push32, hv, hv', get_pushNat, hi]

theorem get_push (a : Storage n) (v : Nat) (i : Fin (n + 1)) :
    (a.push v).get i = if hi : i.1 < n then a.get ⟨i.1, hi⟩ else v := by
  cases a with
  | u32 data h => exact get_push32 data h v i
  | u64 data h => exact get_push64 data h v i
  | nat data h => exact get_pushNat data h v i

variable {m : Nat}

/-- Concatenate two storages: equal widths append with one copy; with different widths the result has
the wider of the two, the narrower operand widened first. -/
@[inline] def append (a : Storage n) (b : Storage m) : Storage (n + m) :=
  match a, b with
  | .u32 x hx, .u32 y hy => .u32 (x.append y) (by simp [hx, hy])
  | .u32 x hx, .u64 y hy => .u64 ((x.map UInt32.toUInt64).append y) (by simp [hx, hy])
  | .u32 x hx, .nat y hy => .nat (natsOfU32 x ++ y) (by simp [natsOfU32, hx, hy])
  | .u64 x hx, .u32 y hy => .u64 (x.append (y.map UInt32.toUInt64)) (by simp [hx, hy])
  | .u64 x hx, .u64 y hy => .u64 (x.append y) (by simp [hx, hy])
  | .u64 x hx, .nat y hy => .nat (natsOfU64 x ++ y) (by simp [natsOfU64, hx, hy])
  | .nat x hx, .u32 y hy => .nat (x ++ natsOfU32 y) (by simp [natsOfU32, hx, hy])
  | .nat x hx, .u64 y hy => .nat (x ++ natsOfU64 y) (by simp [natsOfU64, hx, hy])
  | .nat x hx, .nat y hy => .nat (x ++ y) (by simp [hx, hy])

theorem get_append (a : Storage n) (b : Storage m) (i : Fin (n + m)) :
    (a.append b).get i =
      if hi : i.1 < n then a.get ⟨i.1, hi⟩ else b.get ⟨i.1 - n, by omega⟩ := by
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases b with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      subst hx hy <;>
      simp [append, get, natsOfU32, natsOfU64, Buffer.get_append_left, hi]
  · simp only [hi, ↓reduceDIte]
    have hle : n ≤ i.1 := Nat.le_of_not_lt hi
    rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases b with ⟨y, hy⟩ | ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      subst hx hy <;>
      simp [append, get, natsOfU32, natsOfU64, Buffer.get_append_right, hle]

/-- The `len` entries from the position `start` on, in the storage of `a`: one copy of the words, no
re-packing (`Buffer.extract`, `Array.extract`). -/
@[inline] def extract (a : Storage n) (start len : Nat) (h : start + len ≤ n) : Storage len :=
  match a with
  | .u32 data hd => .u32 (data.extract start (start + len)) (by simp [hd]; omega)
  | .u64 data hd => .u64 (data.extract start (start + len)) (by simp [hd]; omega)
  | .nat data hd => .nat (data.extract start (start + len)) (by simp [hd]; omega)

theorem get_extract (a : Storage n) (start len : Nat) (h : start + len ≤ n) (i : Fin len) :
    (a.extract start len h).get i = a.get ⟨start + i.1, by omega⟩ := by
  rcases a with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩ <;> subst hx <;>
    simp [extract, get, Buffer.get_extract, Array.getElem_extract]

end Storage

/-- One plus the largest entry of `a` (`0` for the empty array), in one pass. -/
@[inline] def succMax (a : Array Nat) : Nat := a.foldl (fun m x => max m (x + 1)) 0

theorem lt_foldl_succMax (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x < l.foldl (fun m y => max m (y + 1)) init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have : ∀ (l : List Nat) (init : Nat), init ≤ l.foldl (fun m y => max m (y + 1)) init := by
        intro l
        induction l with
        | nil => intro init; exact Nat.le_refl _
        | cons y l ih => intro init; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))
        (this l _)
    · exact ih _ hx

theorem getElem_lt_succMax (a : Array Nat) (i : Nat) (hi : i < a.size) : a[i] < succMax a := by
  unfold succMax
  rw [← Array.foldl_toList]
  exact lt_foldl_succMax _ _ _ (by simp)

end IndexArray

end NumLean
