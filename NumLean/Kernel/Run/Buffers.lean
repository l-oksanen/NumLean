module

public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Storage.IndexArray

/-!
# The inputs of a launch: tensors as buffers

`AnyBuf R τ` is an input buffer with elements of type `τ`: a NumLean tensor of reals or of small tensors over its
flat index (no copy), or a buffer of integers with its storage and a proved range of its elements, together with
the extents of the axes of the tensor it came from. Index data that NumLean holds in an `IndexArray` is a buffer of
integers by `AnyBuf.ofIndexArray?` (no copy). `Ins R Γ` is one input per buffer of a signature, a nested
tuple `(↑x, ↑y, ())`; `Ins.views` are the views the semantics reads.

The theorems are in `Run/BuffersLemmas.lean`. Proof obligation kept here: `Lemmas.natAll_apply`, which
`AnyBuf.ofInt32In?` needs.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The same storage, indexed by the flat position (no copy): `Tensor.reindex` to `Fin nI`. -/
def flatT {X : Type} {I : Type} {Ks K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
    [HasFlatRepr X Ks nX] [IndexType I nI] (x : Tensor X I) : Tensor X (Fin nI) :=
  x.reindex rfl

/-- A backend's buffer of machine integers that is already where the backend computes (a device buffer): an
opaque handle. The core never looks inside. -/
opaque KHandlePointed : NonemptyType
def KHandle : Type := KHandlePointed.type
instance : Nonempty KHandle := KHandlePointed.property

/-- The storage of a buffer of integers: a host buffer of 32-bit or 64-bit signed or unsigned integers, or a
backend's buffer of `bytes`-wide integers. The storage type bounds every element, which is what the integer
analysis needs to know about a buffer (`IntStore.range`). -/
inductive IntStore where
  | i32 (b : Buffer Int32)
  | i64 (b : Buffer Int64)
  | u32 (b : Buffer UInt32)
  | u64 (b : Buffer UInt64)
  | dev (bytes : Nat) (signed : Bool) (h : KHandle)

/-- The width in bytes and the signedness of the stored integers. -/
def IntStore.kind : IntStore → Nat × Bool
  | .i32 _ => (4, true)
  | .i64 _ => (8, true)
  | .u32 _ => (4, false)
  | .u64 _ => (8, false)
  | .dev bytes signed _ => (bytes, signed)

/-- The range of the stored integers. -/
def IntStore.range (st : IntStore) : Range.Itv :=
  match st.kind with
  | (4, true) => ⟨-2147483648, 2147483647⟩
  | (4, false) => ⟨0, 4294967295⟩
  | (_, true) => ⟨-9223372036854775808, 9223372036854775807⟩
  | (_, false) => ⟨0, 18446744073709551615⟩

/-- An input buffer with elements of type `τ`: a tensor of reals or of small arrays over its flat index, and the
extents of the axes of the tensor it came from. -/
inductive AnyBuf (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : Ty → Type where
  | scalar {m : Nat} (dims : List Nat) (x : Tensor R (Fin m)) : AnyBuf R .real
  | array {m : Nat} {r : Rank} {s : Shape r} (dims : List Nat) (x : Tensor (SmallTensor R s) (Fin m)) :
    AnyBuf R (.arr s)
  /-- A buffer of `m` integers: its elements, where they are stored, and a range that holds every element and
  zero (what a read outside the buffer gives). The integer analysis of a launch works with this range: by default
  it is the range of the storage type, and `AnyBuf.withRange` gives a narrower one that the caller proves. -/
  | ints (m : Nat) (dims : List Nat) (get : Nat → Int) (store : IntStore) (range : Range.Itv)
    (mem : ∀ j, range.lo ≤ get j ∧ get j ≤ range.hi) (zero : range.lo ≤ 0 ∧ 0 ≤ range.hi) : AnyBuf R .int
  /-- A buffer of `m` unsigned 32-bit integers. -/
  | u32s (m : Nat) (dims : List Nat) (get : Nat → UInt32) (store : IntStore) : AnyBuf R (.uint false)
  /-- A buffer of `m` unsigned 64-bit integers. -/
  | u64s (m : Nat) (dims : List Nat) (get : Nat → UInt64) (store : IntStore) : AnyBuf R (.uint true)

/-- A tensor of reals over any index type as an input buffer (no copy). -/
def AnyBuf.ofTensor {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor R I) : AnyBuf R .real :=
  .scalar sh.toList (flatT x)

/-- A tensor of small arrays over any index type as an input buffer (no copy). -/
def AnyBuf.ofTensorArr {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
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
  .ints nI sh.toList (fun j => if h : j < nI then ((flatT x)[(⟨j, h⟩ : Fin nI)]).toInt else 0) (.i32 x.data)
    ⟨-2147483648, 2147483647⟩
    (fun j => by
      split
      · rename_i h
        have h1 := Int32.le_toInt ((flatT x)[(⟨j, h⟩ : Fin nI)])
        have h2 := Int32.toInt_lt ((flatT x)[(⟨j, h⟩ : Fin nI)])
        constructor <;> dsimp only <;> omega
      · constructor <;> decide)
    (by constructor <;> decide)

/-- A host tensor of 64-bit integers as a buffer of integers (no copy). -/
def AnyBuf.ofInt64 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int64 I) : AnyBuf R .int :=
  .ints nI sh.toList (fun j => if h : j < nI then ((flatT x)[(⟨j, h⟩ : Fin nI)]).toInt else 0) (.i64 x.data)
    ⟨-9223372036854775808, 9223372036854775807⟩
    (fun j => by
      split
      · rename_i h
        have h1 := Int64.le_toInt ((flatT x)[(⟨j, h⟩ : Fin nI)])
        have h2 := Int64.toInt_lt ((flatT x)[(⟨j, h⟩ : Fin nI)])
        constructor <;> dsimp only <;> omega
      · constructor <;> decide)
    (by constructor <;> decide)

/-- A host tensor of unsigned 32-bit integers as a buffer of `u32`. -/
def AnyBuf.ofUInt32 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor UInt32 I) : AnyBuf R (.uint false) :=
  .u32s nI sh.toList (fun j => if h : j < nI then (flatT x)[(⟨j, h⟩ : Fin nI)] else 0) (.u32 x.data)

/-- A host tensor of unsigned 64-bit integers as a buffer of `u64`. -/
def AnyBuf.ofUInt64 {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor UInt64 I) : AnyBuf R (.uint true) :=
  .u64s nI sh.toList (fun j => if h : j < nI then (flatT x)[(⟨j, h⟩ : Fin nI)] else 0) (.u64 x.data)

/-- **An index array as a buffer of integers**, its entries unchanged and the extents `[n]`: unsigned 32-bit
words when every entry is below `2 ^ 31`, else unsigned 64-bit words when every entry is below `2 ^ 63`, and
`none` otherwise (no machine word of a backend holds the entry). No copy when the storage of the array has words
of that width (`IndexArray.toBuffer`); the range of the buffer is `0 … 2 ^ 31 - 1` or `0 … 2 ^ 63 - 1`. -/
def AnyBuf.ofIndexArray? {n : Nat} (x : IndexArray n) : Option (AnyBuf R .int) :=
  let get (j : Nat) : Int := if h : j < n then ((x[(⟨j, h⟩ : Fin n)] : Nat) : Int) else 0
  if h32 : x.Bounded (2 ^ 31) then
    some (.ints n [n] get (.u32 (x.toBuffer UInt32 h32)) ⟨0, 2 ^ 31 - 1⟩
      (fun j => by
        show 0 ≤ get j ∧ get j ≤ 2 ^ 31 - 1
        simp only [get]
        split
        · rename_i h; have := h32 ⟨j, h⟩; omega
        · omega)
      (by constructor <;> decide))
  else if h64 : x.Bounded (2 ^ 63) then
    some (.ints n [n] get (.u64 (x.toBuffer UInt64 h64)) ⟨0, 2 ^ 63 - 1⟩
      (fun j => by
        show 0 ≤ get j ∧ get j ≤ 2 ^ 63 - 1
        simp only [get]
        split
        · rename_i h; have := h64 ⟨j, h⟩; omega
        · omega)
      (by constructor <;> decide))
  else none

namespace AnyBuf

/-- The number of elements. -/
def size : {τ : Ty} → AnyBuf R τ → Nat
  | _, @scalar _ _ _ _ _ _ m _ _ => m
  | _, @array _ _ _ _ _ _ m _ _ _ _ => m
  | _, .ints m _ _ _ _ _ _ => m
  | _, .u32s m _ _ _ => m
  | _, .u64s m _ _ _ => m

/-- The extents of the axes. -/
def dims : {τ : Ty} → AnyBuf R τ → List Nat
  | _, .scalar d _ => d
  | _, .array d _ => d
  | _, .ints _ d _ _ _ _ _ => d
  | _, .u32s _ d _ _ => d
  | _, .u64s _ d _ _ => d

/-- For a buffer of integers: the storage of its elements. -/
def store? : {τ : Ty} → AnyBuf R τ → Option IntStore
  | _, .scalar _ _ => none
  | _, .array _ _ => none
  | _, .ints _ _ _ st _ _ _ => some st
  | _, .u32s _ _ _ st => some st
  | _, .u64s _ _ _ st => some st

/-- For a buffer of `int`: a range that holds every element. -/
def erange : {τ : Ty} → AnyBuf R τ → Option Range.Itv
  | _, .ints _ _ _ _ r _ _ => some r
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
  | _, .ints m d g _ _ _ _ => { size := m, get := g, dims := (d) }
  | _, .u32s m d g _ => { size := m, get := g, dims := (d) }
  | _, .u64s m d g _ => { size := m, get := g, dims := (d) }

/-- The entry at the position `p` of a buffer of integers, zero beyond its length: what a kernel reads at `p`.
The specification side of a kernel that reads index arrays (`Rel.table`) takes its arrays in this form. -/
def entry (b : AnyBuf R .int) (p : Nat) : Int := b.view.read (p : Int)

/-- The same buffer of integers with the range `[lo, hi]` for its elements, which the caller proves (and zero,
what a read outside the buffer gives). The integer analysis of a launch then works with this range instead of the
range of the storage type: with `rowptr` known to lie in `[0, nnz]`, a loop over `rowptr[gid] : rowptr[gid + 1]`
fits 32-bit integers. The proof is given once, where the data is made; nothing is checked at a launch. -/
def withRange (b : AnyBuf R .int) (lo hi : Int) (h : ∀ j, lo ≤ b.view.get j ∧ b.view.get j ≤ hi) : AnyBuf R .int :=
  match b, h with
  | .ints m d g st _ _ _, h =>
    .ints m d g st ⟨min lo 0, max hi 0⟩ (fun j => ⟨by have : lo ≤ g j := (h j).1; dsimp only; omega,
      by have : g j ≤ hi := (h j).2; dsimp only; omega⟩) ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- What `Nat.all` checks. -/
theorem _root_.NumLean.KernelLang.Lemmas.natAll_apply : ∀ {n : Nat} {f : (i : Nat) → i < n → Bool}, Nat.all n f = true →
    ∀ (j : Nat) (hj : j < n), f j hj = true
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, f, h, j, hj => by
    rw [Nat.all_succ, Bool.and_eq_true] at h
    by_cases e : j = n
    · subst e; exact h.2
    · exact Lemmas.natAll_apply h.1 j (by omega)

/-- A host tensor of 32-bit integers as a buffer of integers whose elements are **checked** to lie in `[lo, hi]`:
one pass over the data, where it is made. `none` if an element is outside. The launches then work with that range
(see `withRange`), with no further check. -/
def ofInt32In? {I : Type} {nI : Nat} {q : Rank} {sh : Shape q} [IndexType I nI] [TensorIndexType I nI q sh]
    (x : Tensor Int32 I) (lo hi : Int) : Option (AnyBuf R .int) :=
  if h : Nat.all nI (fun j hj => decide (lo ≤ ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt
      ∧ ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt ≤ hi)) = true then
    some ((AnyBuf.ofInt32 (R := R) x).withRange (min lo 0) (max hi 0) (fun j => by
      show min lo 0 ≤ (if hj : j < nI then ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt else 0)
        ∧ (if hj : j < nI then ((flatT x)[(⟨j, hj⟩ : Fin nI)]).toInt else 0) ≤ max hi 0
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
