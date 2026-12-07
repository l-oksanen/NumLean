/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.ScatterLemmas
public import NumLean.Tensor.Basic
public import NumLean.Tensor.BasicLemmas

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

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {ι : Type} [IndexInteger ι]

variable {nnz : Nat} {X : Type*} {I : Type*} {nX nI : Nat} [HasDefaultFlatRepr X Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [Zero X]

/-- The dense tensor with the stored values `vals` written at the positions `s`: `replicate 0`, then
`ArrayType.scatterBlocks`; `none` when a size or a product does not fit a `USize` (the caller then runs the
formula). `hb`: every entry of `s` is a position below `nI`. -/
@[specialize] def scatterKernel (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI) :
    Option (Tensor X I) :=
  if h : nX < USize.size ∧ nI < USize.size ∧ nI * nX < USize.size ∧ nnz * nX < USize.size ∧
      nnz < USize.size then
    let out := Tensor.replicate (X := X) (I := I) (0 : X)
    let r := ArrayType.scatterBlocks vals.data nnz nX s hs vals.size_data out.data
      (fun k hk => by rw [out.size_data]; exact Nat.mul_add_le_mul_of_lt _ (hb k hk))
      ⟨h.1, by rw [out.size_data]; exact h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    some ⟨r, (ArrayType.size_scatterBlocks vals.data nnz nX s hs vals.size_data out.data
      (fun k hk => by rw [out.size_data]; exact Nat.mul_add_le_mul_of_lt _ (hb k hk))
      ⟨h.1, by rw [out.size_data]; exact h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩).trans out.size_data⟩
  else none

/-! ### The scatter-add into a dense tensor -/

/-- Every size and product that the scatter loop forms as a `USize` fits. -/
def ScatterFit (nX nI nnz : Nat) : Prop :=
  nX < USize.size ∧ nI < USize.size ∧ nI * nX < USize.size ∧ nnz * nX < USize.size ∧
    nnz < USize.size

instance (nX nI nnz : Nat) : Decidable (ScatterFit nX nI nnz) := by unfold ScatterFit; infer_instance

omit [Zero X] in
/-- `y` with `a * vals[k] + y[indices[k]]` written at the position `indices[k]`, for every entry `k`:
the flat scatter-add, in place when `y` is exclusive. `hfit`: the sizes fit; `hb`: every entry of `s`
is a position below `nI`. -/
@[specialize] def scatterAddKernel [Mul K] [Add K] (a : K) (s : Store ι) (hs : size s = nnz)
    (vals : Tensor X (Fin nnz)) (hb : ∀ (k : USize) (hk : k.toNat < size s), toNat (uget s k hk) < nI)
    (hfit : ScatterFit nX nI nnz) (y : Tensor X I) : Tensor X I :=
  ⟨ArrayType.scatterAddBlocks a vals.data nnz nX s hs vals.size_data y.data
      (fun k hk => by rw [y.size_data]; exact Nat.mul_add_le_mul_of_lt _ (hb k hk))
      ⟨hfit.1, by rw [y.size_data]; exact hfit.2.2.1, hfit.2.2.2.1, hfit.2.2.2.2⟩,
    (ArrayType.size_scatterAddBlocks vals.data nnz nX s hs vals.size_data y.data
      (fun k hk => by rw [y.size_data]; exact Nat.mul_add_le_mul_of_lt _ (hb k hk))
      ⟨hfit.1, by rw [y.size_data]; exact hfit.2.2.1, hfit.2.2.2.1, hfit.2.2.2.2⟩ a).trans y.size_data⟩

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

/-- The sizes that the compaction forms as `USize`s fit: the positions (`nI`), the width of an entry (`nX`) and
the offsets of the entries (`nI * nX`). -/
def CompactFit (nI nX : Nat) : Prop := nI < USize.size ∧ nX < USize.size ∧ nI * nX < USize.size

instance (nI nX : Nat) : Decidable (CompactFit nI nX) := by unfold CompactFit; infer_instance

/-- From the position `k` on, below `n = nI` (`hn`): push the position and the entry of every position whose entry
is not `0` (`X`'s own `== 0`, on the entry read with `HasFlatRepr.uget` at the `USize` offset `k * w`, `w = nX`
(`hw`) computed once by the caller). The position is written with `ofNatUSize`, from the `USize` counter. The
sizes fit (`hfit`), so the counter and the offset are exact and the read is in range. -/
@[specialize] def compactLoop {κ : Type} [IndexInteger κ] (data : Ks) (hdata : ArrayType.size data = nI * nX)
    (n : USize) (hn : n.toNat = nI) (w : USize) (hw : w.toNat = nX) (hfit : CompactFit nI nX) (k : USize)
    (idx : Store κ) (vals : Ks)
    (hv : ArrayType.size vals = size idx * nX) :
    { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX } :=
  if hk : k < n then
    have hk' : k.toNat < nI := hn ▸ USize.lt_iff_toNat_lt.mp hk
    have hoff : (k * w).toNat + nX ≤ ArrayType.size data := by
      have := (USize.toNat_mul_block k w nI hk' (by rw [hw]; exact hfit.2.2)).2
      rw [hdata, ← hw]; exact this
    let e : X := HasFlatRepr.uget data (k * w) hoff
    if e == 0 then compactLoop data hdata n hn w hw hfit (k + 1) idx vals hv
    else
      compactLoop data hdata n hn w hw hfit (k + 1) (push idx (ofNatUSize k.toNat k)) (HasFlatRepr.push vals e)
        (by rw [size_push, HasFlatRepr.size_push, hv, Nat.add_mul, Nat.one_mul])
  else ⟨(idx, vals), hv⟩
termination_by nI - k.toNat
decreasing_by
  all_goals
    have := USize.toNat_add_one_of_lt hk
    have := USize.lt_iff_toNat_lt.mp hk
    omega

/-- The compaction of the dense tensor `x` with the positions stored in the entry type `κ`: one pass,
each kept position and entry pushed once, where the sizes fit (`hfit`, the size test of the caller). The
positions are exact when `nI` fits `κ`. -/
@[specialize] def compactKernel (κ : Type) [IndexInteger κ] (x : Tensor X I) (hfit : CompactFit nI nX) :
    Compacted Ks nX :=
  let r := compactLoop (X := X) (κ := κ) x.data x.size_data nI.toUSize (USize.toNat_toUSize_of_lt _ hfit.1)
    nX.toUSize (USize.toNat_toUSize_of_lt _ hfit.2.1) hfit 0 (emptyWithCapacity 0) (ArrayType.emptyWithCapacity 0)
    (by rw [size_emptyWithCapacity, ArrayType.size_eq, ArrayType.toArray_emptyWithCapacity]; simp)
  ⟨size r.1.1, wrap r.1.1 rfl, r.1.2, r.2⟩

/-- `compactKernel` in the entry type that `nI` chooses, as `IndexArray.Storage.ofFn` does: `UInt32` if
`nI ≤ 2 ^ 31`, `UInt64` if `nI ≤ 2 ^ 63`, `Nat` otherwise. -/
@[inline] def compactStorage (x : Tensor X I) (hfit : CompactFit nI nX) : Compacted Ks nX :=
  if nI ≤ 2 ^ 31 then compactKernel UInt32 x hfit
  else if nI ≤ 2 ^ 63 then compactKernel UInt64 x hfit
  else compactKernel Nat x hfit

end Compact

end SparseVector.Internal

end NumLean
