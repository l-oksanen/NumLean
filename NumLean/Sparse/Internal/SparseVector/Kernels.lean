module

public import NumLean.Mathlib.Data.UInt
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
public import NumLean.Sparse.Internal.IndexArray.IndexInteger
public import NumLean.Sparse.Internal.IndexArray.Storage

/-!
# `SparseVector.toDense`: the scatter kernel

The kernel of `SparseVector.toDense` (`NumLean/Sparse/SparseVector.lean`), on the store of the indices
and the flat data of the values, so that it does not mention `SparseVector`. It starts from
`Tensor.replicate 0` and writes the `nX` components of the entry `k` at the offset `indices[k] * nX`
with `ArrayType.uset`: in place, a write and not an addition into zeros, so the result is the
formula's for every `X`, floats included.

The accesses are unchecked. The size test is made once, before the loops: every size and product the
loops form as `USize`s fits (`scatterKernel` runs the formula otherwise). The entries being
positions (`hb`) is the one fact about the stored indices, and it is a hypothesis of the kernel: the
caller has it from the `Bounded` field of the pattern.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger

universe u v

theorem size_uset {Ks : Type u} {K : Type v} [ArrayType Ks K] (xs : Ks) (i : USize) (x : K)
    (h : i.toNat < ArrayType.size xs) : ArrayType.size (ArrayType.uset xs i x h) = ArrayType.size xs := by
  rw [ArrayType.uset_eq, ArrayType.size_eq, ArrayType.toArray_set, Array.size_set,
    ← ArrayType.size_eq]

/-- `copyBlock` from the component `j` on: `out[dst + j'] := vals[src + j']` for `j ≤ j' < w`. -/
@[specialize] def copyBlock.loop {Ks : Type u} {K : Type v} [ArrayType Ks K] (vals : Ks)
    (src dst w : USize) (m : Nat) (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals)
    (hv : ArrayType.size vals < USize.size) (hdst : dst.toNat + w.toNat ≤ m)
    (hm : m < USize.size) (j : USize) (out : Ks) (hout : ArrayType.size out = m) :
    { o : Ks // ArrayType.size o = m } :=
  if hj : j < w then
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have e1 : (src + j).toNat = src.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + j).toNat = dst.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + j).toNat < ArrayType.size out := by omega
    have hs : (src + j).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hj
    copyBlock.loop vals src dst w m hsrc hv hdst hm (j + 1)
      (ArrayType.uset out (dst + j) (ArrayType.uget vals (src + j) hs) hd)
      (by rw [size_uset]; exact hout)
  else ⟨out, hout⟩
termination_by w.toNat - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `out` with the `w` elements at `dst` replaced by the `w` elements of `vals` at `src`, in place. -/
@[inline] def copyBlock {Ks : Type u} {K : Type v} [ArrayType Ks K] (vals : Ks) (src dst w : USize)
    (m : Nat) (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals)
    (hv : ArrayType.size vals < USize.size) (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size)
    (out : Ks) (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  copyBlock.loop vals src dst w m hsrc hv hdst hm 0 out hout

/-- `axpyBlock` from the component `j` on: `out[dst + j'] := a * vals[src + j'] + out[dst + j']` for
`j ≤ j' < w`, each component read and written once. -/
@[specialize] def axpyBlock.loop {Ks : Type u} {K : Type v} [ArrayType Ks K] [Mul K] [Add K] (a : K)
    (vals : Ks) (src dst w : USize) (m : Nat) (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals)
    (hv : ArrayType.size vals < USize.size) (hdst : dst.toNat + w.toNat ≤ m)
    (hm : m < USize.size) (j : USize) (out : Ks) (hout : ArrayType.size out = m) :
    { o : Ks // ArrayType.size o = m } :=
  if hj : j < w then
    have hj' := USize.lt_iff_toNat_lt.mp hj
    have e1 : (src + j).toNat = src.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have e2 : (dst + j).toNat = dst.toNat + j.toNat := USize.toNat_add_of_lt_size (by omega)
    have hd : (dst + j).toNat < ArrayType.size out := by omega
    have hs : (src + j).toNat < ArrayType.size vals := by omega
    have := USize.toNat_add_one_of_lt hj
    axpyBlock.loop a vals src dst w m hsrc hv hdst hm (j + 1)
      (ArrayType.uset out (dst + j)
        (a * ArrayType.uget vals (src + j) hs + ArrayType.uget out (dst + j) hd) hd)
      (by rw [size_uset]; exact hout)
  else ⟨out, hout⟩
termination_by w.toNat - j.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hj
  have := USize.lt_iff_toNat_lt.mp hj
  omega

/-- `out` with the `w` elements at `dst` replaced by `a` times the `w` elements of `vals` at `src` plus
themselves, in place. -/
@[inline] def axpyBlock {Ks : Type u} {K : Type v} [ArrayType Ks K] [Mul K] [Add K] (a : K)
    (vals : Ks) (src dst w : USize) (m : Nat) (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals)
    (hv : ArrayType.size vals < USize.size) (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size)
    (out : Ks) (hout : ArrayType.size out = m) : { o : Ks // ArrayType.size o = m } :=
  axpyBlock.loop a vals src dst w m hsrc hv hdst hm 0 out hout

/-- The operations on a block of `w` components that the scatter loop applies at each stored entry:
`copyBlock` (a write) and `axpyBlock a` (an add). -/
abbrev BlockOp (Ks : Type u) {K : Type v} [ArrayType Ks K] : Type u :=
  (vals : Ks) → (src dst w : USize) → (m : Nat) → src.toNat + w.toNat ≤ ArrayType.size vals →
    ArrayType.size vals < USize.size → dst.toNat + w.toNat ≤ m → m < USize.size → (out : Ks) →
    ArrayType.size out = m → { o : Ks // ArrayType.size o = m }

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]

/-- The entries `k` from `k` on: apply `blk` to the `nX` components of `vals` at `k * nX` and to the
block at the offset `indices[k] * nX` of `out`. -/
@[specialize] def scatterLoop (s : Store ι) (vals : Ks) (nX nI nnz : Nat) (hs : size s = nnz)
    (hvals : ArrayType.size vals = nnz * nX)
    (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI)
    (hnX : nX < USize.size) (hnI : nI < USize.size) (hI : nI * nX < USize.size)
    (hN : nnz * nX < USize.size) (hn : nnz < USize.size) (blk : BlockOp Ks) (k : USize) (out : Ks)
    (hout : ArrayType.size out = nI * nX) :
    { o : Ks // ArrayType.size o = nI * nX } :=
  if hk' : k < nnz.toUSize then
    have hk : k.toNat < nnz := by
      have := USize.lt_iff_toNat_lt.mp hk'
      rwa [USize.toNat_toUSize_of_lt nnz hn] at this
    have hks : k.toNat < size s := hs ▸ hk
    have he := hb k hks
    have e1 : (toUSize (uget s k hks)).toNat = toNat (uget s k hks) :=
      toNat_toUSize _ (by omega)
    have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hnX
    have hmul1 : k.toNat * nX < USize.size := by
      have := Nat.mul_le_mul_right nX (Nat.le_of_lt hk); omega
    have hmul2 : toNat (uget s k hks) * nX < USize.size := by
      have := Nat.mul_le_mul_right nX (Nat.le_of_lt he); omega
    have e2 : (toUSize (uget s k hks) * nX.toUSize).toNat = toNat (uget s k hks) * nX := by
      rw [USize.toNat_mul_of_lt _ _ (by rw [e1, hw]; exact hmul2), e1, hw]
    have e3 : (k * nX.toUSize).toNat = k.toNat * nX := by
      rw [USize.toNat_mul_of_lt _ _ (by rw [hw]; exact hmul1), hw]
    have h1 : (k * nX.toUSize).toNat + nX.toUSize.toNat ≤ ArrayType.size vals := by
      rw [e3, hw, hvals]; exact Nat.mul_add_le_mul_of_lt _ hk
    have h2 : (toUSize (uget s k hks) * nX.toUSize).toNat + nX.toUSize.toNat ≤ nI * nX := by
      rw [e2, hw]; exact Nat.mul_add_le_mul_of_lt _ he
    have hk1 : (k + 1).toNat = k.toNat + 1 := USize.toNat_succ_of_lt k (by omega)
    let r := blk vals (k * nX.toUSize) (toUSize (uget s k hks) * nX.toUSize) nX.toUSize
      (nI * nX) h1 (by omega) h2 hI out hout
    scatterLoop s vals nX nI nnz hs hvals hb hnX hnI hI hN hn blk (k + 1) r.1 r.2
  else ⟨out, hout⟩
termination_by nnz - k.toNat
decreasing_by
  have := USize.toNat_succ_of_lt k (by omega)
  omega

variable {nnz : Nat} {X : Type*} {I : Type*} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X]

/-- The dense tensor with the stored values `vals` written at the positions `s`: `replicate 0`, then
`scatterLoop`; `none` when a size or a product does not fit a `USize` (the caller then runs the
formula). `hb`: every entry of `s` is a position below `nI`. -/
@[specialize] def scatterKernel (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) :
    Option (Tensor X I) :=
  if h : nX < USize.size ∧ nI < USize.size ∧ nI * nX < USize.size ∧ nnz * nX < USize.size ∧
      nnz < USize.size then
    let out := Tensor.replicate (X := X) (I := I) (0 : X)
    let r := scatterLoop s vals.data nX nI nnz hs vals.size_data hb h.1 h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2 copyBlock 0 out.data out.size_data
    some ⟨r.1, r.2⟩
  else none

/-! ### The scatter-add into a dense tensor -/

/-- Every size and product that the scatter loop forms as a `USize` fits. -/
def Fits (nX nI nnz : Nat) : Prop :=
  nX < USize.size ∧ nI < USize.size ∧ nI * nX < USize.size ∧ nnz * nX < USize.size ∧
    nnz < USize.size

instance (nX nI nnz : Nat) : Decidable (Fits nX nI nnz) := by unfold Fits; infer_instance

omit [Zero X] in
/-- `y` with `a * vals[k] + y[indices[k]]` written at the position `indices[k]`, for every entry `k`:
the flat scatter-add, in place when `y` is exclusive. `hfit`: the sizes fit; `hb`: every entry of `s`
is a position below `nI`. -/
@[specialize] def scatterAddKernel [Mul K] [Add K] (a : K) (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI)
    (hfit : Fits nX nI nnz) (y : Tensor X I) : Tensor X I :=
  let r := scatterLoop s vals.data nX nI nnz hs vals.size_data hb hfit.1 hfit.2.1 hfit.2.2.1
    hfit.2.2.2.1 hfit.2.2.2.2 (axpyBlock a) 0 y.data y.size_data
  ⟨r.1, r.2⟩

/-! ### The compaction of a dense tensor -/

/-- The result of the compaction: `nnz` positions in a storage and `nnz` values, flat. -/
structure Compacted (Ks : Type u) {K : Type v} [ArrayType Ks K] (nX : Nat) where
  /-- The number of kept entries. -/
  nnz : Nat
  /-- The kept positions. -/
  indices : IndexArray.Storage nnz
  /-- The kept values, `nX` components each. -/
  values : Ks
  size_values : ArrayType.size values = nnz * nX

section Compact

variable {X : Type*} {I : Type*} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X] [BEq X]

/-- From the position `k` on: push the position and the entry of every position whose entry is not
`0` (`X`'s own `== 0`, on the entry read with `HasFlatRepr.get`). -/
@[specialize] def compactLoop {κ : Type} [IndexInteger κ] (data : Ks) (hdata : ArrayType.size data = nI * nX)
    (k : Nat) (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX) :
    { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX } :=
  if hk : k < nI then
    have hoff : k * nX + nX ≤ ArrayType.size data := by
      rw [hdata]; exact Nat.mul_add_le_mul_of_lt _ hk
    let e : X := HasFlatRepr.get data (k * nX) hoff
    if e == 0 then compactLoop data hdata (k + 1) idx vals hv
    else
      compactLoop data hdata (k + 1) (push idx (IndexInteger.ofNat k)) (HasFlatRepr.push vals e)
        (by rw [size_push, HasFlatRepr.size_push, hv, Nat.add_mul, Nat.one_mul])
  else ⟨(idx, vals), hv⟩
termination_by nI - k

/-- The compaction of the dense tensor `x` with the positions stored in the entry type `κ`: one pass,
each kept position and entry pushed once. The positions are exact when `nI` fits `κ`. -/
@[specialize] def compactKernel (κ : Type) [IndexInteger κ] (x : Tensor X I) : Compacted Ks nX :=
  let r := compactLoop (X := X) (κ := κ) x.data x.size_data 0 (emptyWithCapacity 0)
    (ArrayType.emptyWithCapacity 0)
    (by rw [size_emptyWithCapacity, ArrayType.size_eq, ArrayType.toArray_emptyWithCapacity]; simp)
  ⟨size r.1.1, wrap r.1.1 rfl, r.1.2, r.2⟩

/-- `compactKernel` in the entry type that `nI` chooses, as `IndexArray.Storage.ofFn` does: `UInt32` if
`nI ≤ 2 ^ 31`, `UInt64` if `nI ≤ 2 ^ 63`, `Nat` otherwise. -/
@[inline] def compactStorage (x : Tensor X I) : Compacted Ks nX :=
  if nI ≤ 2 ^ 31 then compactKernel UInt32 x
  else if nI ≤ 2 ^ 63 then compactKernel UInt64 x
  else compactKernel Nat x

end Compact

end SparseVector.Internal

end NumLean
