/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Tensor.Internal.Flat

/-!
# The inputs of a launch: tensors as buffers

`AnyBuf R τ` is an input buffer with elements of type `τ`: a NumLean tensor of reals or of small tensors over its
flat index (no copy), or a buffer of integers with its storage and a proved range of its elements, together with
the extents of the axes of the tensor it came from. Index data that NumLean holds in an `IndexArray` is a buffer of
integers by `AnyBuf.ofIndexArray?` (no copy). `Ins R Γ` is one input per buffer of a signature, a nested
tuple `(↑x, ↑y, ())`; `Ins.views` are the views the semantics reads.

**A buffer of integers is its storage** (`IntStore`): the elements that the semantics reads (`IntStore.get`) and
their number (`IntStore.size`) are functions of the storage that compiled code reads, so no value says it has
other elements or another length than what is stored. The storage is on the host (`HostInts`: a `Buffer` of 32-bit
or 64-bit integers, or `elems`, integers that no compiled code reads), or a backend's buffer (`IntStore.dev`)
whose handle has the type `DevInts c`, indexed by the integers `c` it holds: safe Lean has no value of that type,
and a backend makes one by its own trusted code.

The theorems are in `Run/BuffersLemmas.lean`. Proof obligations kept here: `Lemmas.natAll_apply`, which
`AnyBuf.ofInt32In?` needs, and the ranges of the stored integers (`IntStore.Lemmas.get_i32_mem`, …,
`get_i32_tensor`, `get_of_size_le`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The same storage, indexed by the flat position (no copy): `Tensor.reindex` to `Fin nI`. -/
@[inline] def flatT {X : Type} {I : Type} {Ks K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] (x : Tensor X I) : Tensor X (Fin nI) :=
  x.reindex rfl

/-- **Integers on the host**: a buffer of 32-bit or 64-bit, signed or unsigned machine integers, which the
compiled code of a kernel reads, or `elems n get`, `n` integers that no compiled code reads (a launch that reads
them runs the semantics). -/
inductive HostInts where
  | i32 (b : Buffer Int32)
  | i64 (b : Buffer Int64)
  | u32 (b : Buffer UInt32)
  | u64 (b : Buffer UInt64)
  | elems (n : Nat) (get : Nat → Int)

/-- The number of integers. -/
def HostInts.size : HostInts → Nat
  | .i32 b => b.size
  | .i64 b => b.size
  | .u32 b => b.size
  | .u64 b => b.size
  | .elems n _ => n

/-- The integer at the position `j`, zero beyond the last. -/
def HostInts.get : HostInts → Nat → Int
  | .i32 b, j => if h : j < b.size then (b.get j h).toInt else 0
  | .i64 b, j => if h : j < b.size then (b.get j h).toInt else 0
  | .u32 b, j => if h : j < b.size then ((b.get j h).toNat : Int) else 0
  | .u64 b, j => if h : j < b.size then ((b.get j h).toNat : Int) else 0
  | .elems n g, j => if j < n then g j else 0

/-- The width in bytes and the signedness of the stored integers; `(0, true)` for `elems`, which no compiled code
reads. -/
def HostInts.kind : HostInts → Nat × Bool
  | .i32 _ => (4, true)
  | .i64 _ => (8, true)
  | .u32 _ => (4, false)
  | .u64 _ => (8, false)
  | .elems _ _ => (0, true)

/-- **A backend's buffer that holds the integers `c`**, already where the backend computes (a device buffer): an
opaque handle. The type has no constructor and no function of NumLean returns one: a value exists only where a
backend makes it, by its own trusted code (an `@[extern]`, `@[implemented_by]` or `unsafe` declaration), and the
belief that it holds `c` is that backend's. The index `c` is what ties the handle to its contents: a handle made for
`c` is no handle for other integers. -/
opaque DevIntsPointed : HostInts → NonemptyType

/-- A backend's buffer that holds the integers `c` (see `DevIntsPointed`). -/
def DevInts (c : HostInts) : Type := (DevIntsPointed c).type
instance (c : HostInts) : Nonempty (DevInts c) := (DevIntsPointed c).property

/-- **The storage of a buffer of integers**: integers on the host, or a backend's buffer `h` of the integers `c`
(computed only when the semantics reads them: `c` is a `Thunk`), with their width, signedness and number, known
without computing `c`. Every field that compiled code reads is tied to the integers that the semantics reads: the
storage is the elements (`IntStore.get`, `IntStore.size`), so no buffer of integers says it has other elements or
another length than what is stored. -/
inductive IntStore where
  | host (c : HostInts)
  | dev (c : Thunk HostInts) (kind : Nat × Bool) (size : Nat) (hkind : c.get.kind = kind)
    (hsize : c.get.size = size) (h : DevInts c.get)

/-- The integers. -/
def IntStore.contents : IntStore → HostInts
  | .host c => c
  | .dev c .. => c.get

/-- The width in bytes and the signedness of the stored integers. -/
def IntStore.kind : IntStore → Nat × Bool
  | .host c => c.kind
  | .dev _ k .. => k

/-- The number of integers. -/
def IntStore.size : IntStore → Nat
  | .host c => c.size
  | .dev _ _ n .. => n

/-- The integer at the position `j`, zero beyond the last. -/
def IntStore.get (st : IntStore) (j : Nat) : Int := st.contents.get j

/-- The integers of a storage beyond the last are zero. (Proof obligation of `AnyBuf.ofRanged`.) -/
theorem IntStore.Lemmas.get_of_size_le (st : IntStore) {j : Nat} (h : st.size ≤ j) : st.get j = 0 := by
  have hc : st.contents.size = st.size := by
    cases st with
    | host c => rfl
    | dev c k n hk hn d => exact hn
  show st.contents.get j = 0
  rw [← hc] at h
  revert h
  cases st.contents with
  | i32 b => intro h; have h' : ¬ j < b.size := Nat.not_lt.mpr h; show (if h : j < b.size then _ else _) = _; simp only [h', ↓reduceDIte]
  | i64 b => intro h; have h' : ¬ j < b.size := Nat.not_lt.mpr h; show (if h : j < b.size then _ else _) = _; simp only [h', ↓reduceDIte]
  | u32 b => intro h; have h' : ¬ j < b.size := Nat.not_lt.mpr h; show (if h : j < b.size then _ else _) = _; simp only [h', ↓reduceDIte]
  | u64 b => intro h; have h' : ¬ j < b.size := Nat.not_lt.mpr h; show (if h : j < b.size then _ else _) = _; simp only [h', ↓reduceDIte]
  | elems n g => intro h; have h' : ¬ j < n := Nat.not_lt.mpr h; show (if j < n then _ else _) = _; simp only [h', ↓reduceIte]

/-- An input buffer with elements of type `τ`: a tensor of reals or of small arrays over its flat index, and the
extents of the axes of the tensor it came from; or a buffer of integers, **whose elements and number are those of
its storage** (`IntStore`): what the semantics reads is what the compiled code reads. -/
inductive AnyBuf (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : Ty → Type where
  | scalar {m : Nat} (dims : List Nat) (x : Tensor R (Fin m)) : AnyBuf R .real
  | array {m : Nat} {r : Rank} {s : Shape r} (dims : List Nat) (x : Tensor (SmallTensor R s) (Fin m)) :
    AnyBuf R (.arr s)
  /-- The integers of `store`, and a range that holds every element and zero (what a read outside the buffer
  gives). The integer analysis of a launch works with this range: by default it is the range of the storage type,
  and `AnyBuf.withRange` gives a narrower one that the caller proves. -/
  | ints (store : IntStore) (dims : List Nat) (range : Range.Itv)
    (mem : ∀ j, range.lo ≤ store.get j ∧ store.get j ≤ range.hi) (zero : range.lo ≤ 0 ∧ 0 ≤ range.hi) :
    AnyBuf R .int
  /-- The unsigned 32-bit integers of `store`. -/
  | u32s (store : IntStore) (dims : List Nat) (hkind : store.kind = (4, false)) : AnyBuf R (.uint false)
  /-- The unsigned 64-bit integers of `store`. -/
  | u64s (store : IntStore) (dims : List Nat) (hkind : store.kind = (8, false)) : AnyBuf R (.uint true)

/-- Proof obligation of `AnyBuf.ofInt32`: the stored integers lie in the range of `Int32`. -/
theorem IntStore.Lemmas.get_i32_mem (b : Buffer Int32) (j : Nat) :
    -2147483648 ≤ (IntStore.host (.i32 b)).get j ∧ (IntStore.host (.i32 b)).get j ≤ 2147483647 := by
  show -2147483648 ≤ (if h : j < b.size then (b.get j h).toInt else 0) ∧
    (if h : j < b.size then (b.get j h).toInt else 0) ≤ 2147483647
  split
  · rename_i h
    have h1 := Int32.le_toInt (b.get j h)
    have h2 := Int32.toInt_lt (b.get j h)
    constructor <;> omega
  · constructor <;> decide

/-- Proof obligation of `AnyBuf.ofInt64`: the stored integers lie in the range of `Int64`. -/
theorem IntStore.Lemmas.get_i64_mem (b : Buffer Int64) (j : Nat) :
    -9223372036854775808 ≤ (IntStore.host (.i64 b)).get j ∧ (IntStore.host (.i64 b)).get j ≤ 9223372036854775807 := by
  show -9223372036854775808 ≤ (if h : j < b.size then (b.get j h).toInt else 0) ∧
    (if h : j < b.size then (b.get j h).toInt else 0) ≤ 9223372036854775807
  split
  · rename_i h
    have h1 := Int64.le_toInt (b.get j h)
    have h2 := Int64.toInt_lt (b.get j h)
    constructor <;> omega
  · constructor <;> decide

/-- A tensor of reals over any index type as an input buffer (no copy). -/
@[inline] def AnyBuf.ofTensor {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor R I) : AnyBuf R .real :=
  .scalar sh.toList (flatT x)

/-- A tensor of small arrays over any index type as an input buffer (no copy). -/
@[inline] def AnyBuf.ofTensorArr {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    {r : Rank} {s : Shape r} (x : Tensor (SmallTensor R s) I) : AnyBuf R (.arr s) :=
  .array sh.toList (flatT x)

instance {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh] :
    CoeHead (Tensor R I) (AnyBuf R .real) := ⟨AnyBuf.ofTensor⟩

instance {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    {r : Rank} {s : Shape r} : CoeHead (Tensor (SmallTensor R s) I) (AnyBuf R (.arr s)) := ⟨AnyBuf.ofTensorArr⟩

/-- A host tensor of 32-bit integers as a buffer of integers (no copy). Integer buffers are passed explicitly,
`(AnyBuf.ofInt32 conn, …)`: a tensor of integers does not determine the scalar of the kernel. -/
def AnyBuf.ofInt32 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int32 I) : AnyBuf R .int :=
  .ints (.host (.i32 x.data)) sh.toList ⟨-2147483648, 2147483647⟩ (IntStore.Lemmas.get_i32_mem x.data)
    (by constructor <;> decide)

/-- A host tensor of 64-bit integers as a buffer of integers (no copy). -/
def AnyBuf.ofInt64 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int64 I) : AnyBuf R .int :=
  .ints (.host (.i64 x.data)) sh.toList ⟨-9223372036854775808, 9223372036854775807⟩
    (IntStore.Lemmas.get_i64_mem x.data) (by constructor <;> decide)

/-- A host tensor of unsigned 32-bit integers as a buffer of `u32` (no copy). -/
def AnyBuf.ofUInt32 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor UInt32 I) : AnyBuf R (.uint false) :=
  .u32s (.host (.u32 x.data)) sh.toList rfl

/-- A host tensor of unsigned 64-bit integers as a buffer of `u64` (no copy). -/
def AnyBuf.ofUInt64 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor UInt64 I) : AnyBuf R (.uint true) :=
  .u64s (.host (.u64 x.data)) sh.toList rfl

/-- Proof obligation of `AnyBuf.ofIndexArray?`: the 32-bit words of an index array whose entries are below
`2 ^ 31` are below `2 ^ 31`. -/
theorem IntStore.Lemmas.get_toBuffer32_mem {n : Nat} (x : IndexArray n) (h : x.Bounded (2 ^ 31)) (j : Nat) :
    0 ≤ (IntStore.host (.u32 (x.toBuffer UInt32 h))).get j ∧
      (IntStore.host (.u32 (x.toBuffer UInt32 h))).get j ≤ 2 ^ 31 - 1 := by
  show 0 ≤ (if hj : j < (x.toBuffer UInt32 h).size then (((x.toBuffer UInt32 h).get j hj).toNat : Int) else 0) ∧
    (if hj : j < (x.toBuffer UInt32 h).size then (((x.toBuffer UInt32 h).get j hj).toNat : Int) else 0) ≤ 2 ^ 31 - 1
  split
  · rename_i hj
    have hs := IndexArray.Lemmas.size_toBuffer (W := UInt32) x h
    have e : ((x.toBuffer UInt32 h).get j hj).toNat = x[(⟨j, hs ▸ hj⟩ : Fin n)] :=
      IndexArray.Lemmas.get_toBuffer (W := UInt32) x h ⟨j, hs ▸ hj⟩
    have := h ⟨j, hs ▸ hj⟩
    constructor <;> omega
  · constructor <;> decide

/-- Proof obligation of `AnyBuf.ofIndexArray?`: the 64-bit words of an index array whose entries are below
`2 ^ 63` are below `2 ^ 63`. -/
theorem IntStore.Lemmas.get_toBuffer64_mem {n : Nat} (x : IndexArray n) (h : x.Bounded (2 ^ 63)) (j : Nat) :
    0 ≤ (IntStore.host (.u64 (x.toBuffer UInt64 h))).get j ∧
      (IntStore.host (.u64 (x.toBuffer UInt64 h))).get j ≤ 2 ^ 63 - 1 := by
  show 0 ≤ (if hj : j < (x.toBuffer UInt64 h).size then (((x.toBuffer UInt64 h).get j hj).toNat : Int) else 0) ∧
    (if hj : j < (x.toBuffer UInt64 h).size then (((x.toBuffer UInt64 h).get j hj).toNat : Int) else 0) ≤ 2 ^ 63 - 1
  split
  · rename_i hj
    have hs := IndexArray.Lemmas.size_toBuffer (W := UInt64) x h
    have e : ((x.toBuffer UInt64 h).get j hj).toNat = x[(⟨j, hs ▸ hj⟩ : Fin n)] :=
      IndexArray.Lemmas.get_toBuffer (W := UInt64) x h ⟨j, hs ▸ hj⟩
    have := h ⟨j, hs ▸ hj⟩
    constructor <;> omega
  · constructor <;> decide

/-- **An index array as a buffer of integers**, its entries unchanged and the extents `[n]`: unsigned 32-bit
words when every entry is below `2 ^ 31`, else unsigned 64-bit words when every entry is below `2 ^ 63`, and
`none` otherwise (no machine word of a backend holds the entry). No copy when the storage of the array has words
of that width (`IndexArray.toBuffer`); the range of the buffer is `0 … 2 ^ 31 - 1` or `0 … 2 ^ 63 - 1`. -/
def AnyBuf.ofIndexArray? {n : Nat} (x : IndexArray n) : Option (AnyBuf R .int) :=
  if h32 : x.Bounded (2 ^ 31) then
    some (.ints (.host (.u32 (x.toBuffer UInt32 h32))) [n] ⟨0, 2 ^ 31 - 1⟩
      (IntStore.Lemmas.get_toBuffer32_mem x h32) (by constructor <;> decide))
  else if h64 : x.Bounded (2 ^ 63) then
    some (.ints (.host (.u64 (x.toBuffer UInt64 h64))) [n] ⟨0, 2 ^ 63 - 1⟩
      (IntStore.Lemmas.get_toBuffer64_mem x h64) (by constructor <;> decide))
  else none

namespace AnyBuf

/-- The number of elements. -/
def size : {τ : Ty} → AnyBuf R τ → Nat
  | _, @scalar _ _ _ _ _ _ m _ _ => m
  | _, @array _ _ _ _ _ _ m _ _ _ _ => m
  | _, .ints st _ _ _ _ => st.size
  | _, .u32s st _ _ => st.size
  | _, .u64s st _ _ => st.size

/-- The extents of the axes. -/
def dims : {τ : Ty} → AnyBuf R τ → List Nat
  | _, .scalar d _ => d
  | _, .array d _ => d
  | _, .ints _ d _ _ _ => d
  | _, .u32s _ d _ => d
  | _, .u64s _ d _ => d

/-- For a buffer of integers: the storage of its elements. -/
def store? : {τ : Ty} → AnyBuf R τ → Option IntStore
  | _, .scalar _ _ => none
  | _, .array _ _ => none
  | _, .ints st _ _ _ _ => some st
  | _, .u32s st _ _ => some st
  | _, .u64s st _ _ => some st

/-- For a buffer of `int`: a range that holds every element. -/
def erange : {τ : Ty} → AnyBuf R τ → Option Range.Itv
  | _, .ints _ _ r _ _ => some r
  | _, _ => none

/-- The storage of a buffer of reals or of small arrays, for a backend. -/
def data? : {τ : Ty} → AnyBuf R τ → Option Rs
  | _, .scalar _ x => some x.data
  | _, .array _ x => some x.data
  | _, _ => none

/-- The view: the elements, and nothing beyond the length. -/
def view : {τ : Ty} → AnyBuf R τ → BufView R τ
  | _, @scalar _ _ _ _ _ _ m d x =>
    { size := m, get := fun j => if h : j < m then x[(⟨j, h⟩ : Fin m)] else 0, dims := (d) }
  | _, @array _ _ _ _ _ _ m _ _ d x =>
    { size := m, get := fun j => if h : j < m then x[(⟨j, h⟩ : Fin m)] else 0, dims := (d) }
  | _, .ints st d _ _ _ => { size := st.size, get := st.get, dims := (d) }
  | _, .u32s st d _ => { size := st.size, get := fun j => UInt32.ofNat (st.get j).toNat, dims := (d) }
  | _, .u64s st d _ => { size := st.size, get := fun j => UInt64.ofNat (st.get j).toNat, dims := (d) }

/-- The entry at the position `p` of a buffer of integers, zero beyond its length: what a kernel reads at `p`.
The specification side of a kernel that reads index arrays (`Rel.table`) takes its arrays in this form. -/
def entry (b : AnyBuf R .int) (p : Nat) : Int := b.view.read (p : Int)

/-- The same buffer of integers with the range `[lo, hi]` for its elements, which the caller proves (and zero,
what a read outside the buffer gives). The integer analysis of a launch then works with this range instead of the
range of the storage type: with `rowptr` known to lie in `[0, nnz]`, a loop over `rowptr[gid] : rowptr[gid + 1]`
fits 32-bit integers. The proof is given once, where the data is made; nothing is checked at a launch. -/
def withRange (b : AnyBuf R .int) (lo hi : Int) (h : ∀ j, lo ≤ b.view.get j ∧ b.view.get j ≤ hi) : AnyBuf R .int :=
  match b, h with
  | .ints st d _ _ _, h =>
    .ints st d ⟨min lo 0, max hi 0⟩ (fun j => ⟨by have : lo ≤ st.get j := (h j).1; dsimp only; omega,
      by have : st.get j ≤ hi := (h j).2; dsimp only; omega⟩) ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- What `Nat.all` checks. -/
theorem _root_.NumLean.KernelLang.Lemmas.natAll_apply : ∀ {n : Nat} {f : (i : Nat) → i < n → Bool}, Nat.all n f = true →
    ∀ (j : Nat) (hj : j < n), f j hj = true
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, f, h, j, hj => by
    rw [Nat.all_succ, Bool.and_eq_true] at h
    by_cases e : j = n
    · subst e; exact h.2
    · exact Lemmas.natAll_apply h.1 j (by omega)

/-- Proof obligation of `AnyBuf.ofInt32In?`: the integers stored by a host tensor of 32-bit integers are its
entries. -/
theorem IntStore.Lemmas.get_i32_tensor {I : Type} {nI : Nat} [IndexType I nI] (x : Tensor Int32 I) (j : Nat) :
    (IntStore.host (.i32 x.data)).get j = if hj : j < nI then ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt else 0 := by
  show (if h : j < x.data.size then (x.data.get j h).toInt else 0) = _
  have hs : x.data.size = nI * 1 := x.size_data
  by_cases hj : j < nI
  · have hj' : j < x.data.size := by omega
    simp only [hj, hj', ↓reduceDIte]
    rw [Tensor.Lemmas.getElem_eq_get_data (flatT x) ⟨j, hj⟩ hj']
    rfl
  · have hj' : ¬ j < x.data.size := by omega
    simp only [hj, hj', ↓reduceDIte]

/-- A host tensor of 32-bit integers as a buffer of integers whose elements are **checked** to lie in `[lo, hi]`:
one pass over the data, where it is made. `none` if an element is outside. The launches then work with that range
(see `withRange`), with no further check. -/
def ofInt32In? {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int32 I) (lo hi : Int) : Option (AnyBuf R .int) :=
  if h : Nat.all nI (fun j hj => decide (lo ≤ ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt
      ∧ ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt ≤ hi)) = true then
    some ((AnyBuf.ofInt32 (R := R) x).withRange (min lo 0) (max hi 0) (fun j => by
      show min lo 0 ≤ (IntStore.host (.i32 x.data)).get j ∧ (IntStore.host (.i32 x.data)).get j ≤ max hi 0
      rw [IntStore.Lemmas.get_i32_tensor]
      split
      · rename_i hj
        have := of_decide_eq_true (Lemmas.natAll_apply h j hj)
        omega
      · omega))
  else none

end AnyBuf

/-- The tensor of a buffer of reals, over its flat index. -/
def AnyBuf.tensor : (b : AnyBuf R .real) → Tensor R (Fin b.size)
  | .scalar _ x => x

/-- The tensor of a buffer of small arrays, over its flat index. -/
def AnyBuf.arrTensor {r : Rank} {s : Shape r} : (b : AnyBuf R (.arr s)) → Tensor (SmallTensor R s) (Fin b.size)
  | .array _ x => x

/-- **The flat storage of a buffer of small arrays**, as a tensor of scalars (no copy): the element `i` is the
scalars `s.numel * i, …, s.numel * i + s.numel - 1`. What a launch that stores into the buffer starts from. -/
def AnyBuf.flat {r : Rank} {s : Shape r} (b : AnyBuf R (.arr s)) : Tensor R (Fin (b.size * s.numel)) :=
  b.arrTensor.flat

/-- One input per buffer of a signature: a nested tuple, `(↑x, ↑y, ())`. -/
@[reducible] def Ins (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : List Ty → Type
  | [] => Unit
  | τ :: Γ => AnyBuf R τ × Ins R Γ

namespace Ins

/-- The input of a buffer of the signature. -/
def get : {Γ : List Ty} → {τ : Ty} → Var Γ τ → Ins R Γ → AnyBuf R τ
  | _ :: _, _, .here, ins => ins.1
  | _ :: _, _, .there v, ins => get v ins.2

/-- The views of the inputs. -/
def views : (Γ : List Ty) → Ins R Γ → Bufs R Γ
  | [], _ => ()
  | _ :: Γ, ins => (ins.1.view, views Γ ins.2)

/-- The numbers of elements of the inputs. -/
def sizes : (Γ : List Ty) → Ins R Γ → List Nat
  | [], _ => []
  | _ :: Γ, ins => ins.1.size :: sizes Γ ins.2

/-- The extents of the axes of the inputs. -/
def dimss : (Γ : List Ty) → Ins R Γ → List (List Nat)
  | [], _ => []
  | _ :: Γ, ins => ins.1.dims :: dimss Γ ins.2

/-- For every buffer of `int`: a range that holds every element. -/
def eranges : (Γ : List Ty) → Ins R Γ → List (Option Range.Itv)
  | [], _ => []
  | _ :: Γ, ins => ins.1.erange :: eranges Γ ins.2

/-- For every buffer of integers: the width in bytes and the signedness of its storage (`(4, true)` for the
others, which is not used). -/
def istore : (Γ : List Ty) → Ins R Γ → List (Nat × Bool)
  | [], _ => []
  | _ :: Γ, ins => ((ins.1.store?.map IntStore.kind).getD (4, true)) :: istore Γ ins.2

end Ins

end NumLean.KernelLang
