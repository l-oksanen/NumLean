/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Basic
public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Index.HTuple.Range
public import NumLean.Index.HTuple.RangeLemmas
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Index.Internal.RowMajor
public import NumLean.Interface.ArrayType
public import NumLean.Interface.ArrayTypeLemmas
public import NumLean.Interface.Host.Array

/-!
# `SmallTensor.Packed`: a packed buffer of fixed size

The fallback representation of the shapes outside the covered set: `n` scalars of type `R` in a
storage `Ks` (any `ArrayType Ks R`), the size in the type. It exists only so that the family is
total; it has no special kernels. The size is a proof in the structure, so the type is the same
for every shape of `n` components and a component read is one load.

`Packed` has no `HasFlatRepr` instance: the flat representation is declared once on `SmallTensor R s`.

`SmallTensor.packedOps Ks` is the generic `SmallTensorOps` family on `Packed Ks`, built from the `Packed` laws
(row-major reads and builds). It is a `def`, not an instance: a scalar type picks its storage by declaring an
instance that unfolds it. The file serves `Basic.lean`, whose `SmallTensorOps` instances at `ℚ` and
`AdaptiveFloat F` and whose fallback shapes use it.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace SmallTensor

/-- `n` scalars of type `R` in the storage `Ks`. -/
structure Packed (Ks : Type) {R : Type} [ArrayType Ks R] (n : Nat) where
  data : Ks
  size_data : ArrayType.size data = n

namespace Packed

variable {Ks : Type} {R : Type} [ArrayType Ks R] {n : Nat}

/-- Entry `i`, through the `Nat`-indexed `ArrayType.get`: the specification accessor. -/
@[inline] def get (x : Packed Ks n) (i : Fin n) : R :=
  ArrayType.get x.data i.val (by rw [x.size_data]; exact i.2)

/-- Entry `i`, through `ArrayType.uget`; needs `n` to fit a `USize`. -/
@[inline] def uget (hn : n < USize.size) (x : Packed Ks n) (i : Fin n) : R :=
  ArrayType.uget x.data i.val.toUSize (by
    rw [x.size_data, USize.toNat_ofNat_of_lt' (lt_trans i.2 hn)]; exact i.2)

/-- Entry `i`, the read of the shape dispatch: `uget` when `n < USize.size`, `get` otherwise. -/
@[inline] def read (x : Packed Ks n) (i : Fin n) : R :=
  if hn : n < USize.size then x.uget hn i else x.get i

/-- The packed tensor with entries `f i`, built without a fill. -/
@[inline] def ofFn (f : Fin n → R) : Packed Ks n :=
  ⟨ArrayType.ofFn n f, ArrayType.size_ofFn n f⟩

@[simp] theorem get_ofFn (f : Fin n → R) (i : Fin n) : (ofFn (Ks := Ks) f).get i = f i := by
  simp [get, ofFn]

theorem ofFn_get (x : Packed Ks n) : ofFn x.get = x := by
  obtain ⟨d, hd⟩ := x
  simp only [ofFn, mk.injEq]
  refine ArrayType.ext (by simp [hd]) fun i hi => ?_
  simp [get]

theorem uget_eq_get (hn : n < USize.size) (x : Packed Ks n) (i : Fin n) :
    x.uget hn i = x.get i := by
  simp [uget, get, ArrayType.uget_eq, USize.toNat_ofNat_of_lt' (lt_trans i.2 hn)]

@[simp] theorem read_eq_get (x : Packed Ks n) (i : Fin n) : x.read i = x.get i := by
  unfold read
  split
  · exact uget_eq_get _ x i
  · rfl

/-- Two packed tensors with the same entries are equal. -/
@[ext] theorem ext {x y : Packed Ks n} (h : ∀ i, x.get i = y.get i) : x = y := by
  rw [← ofFn_get x, ← ofFn_get y]
  congr 1
  funext i
  exact h i

/-! ### Row-major laws

The fallback branches of the generated `get`/`ofFn` read the packed data at `rowMajorIndex` and
build it at `rowMajorUnflatten`; these are their laws. -/

variable {r : Rank}

/-- Building in row-major order, then reading at the row-major offset of `i`, gives `f i`. -/
theorem read_rowMajorIndex_ofFn (s : Shape r) (f : FinHTuple s → R) (i : FinHTuple s) :
    (Packed.ofFn (Ks := Ks) fun k =>
        f ⟨HTuple.rowMajorUnflatten s k, HTuple.Lemmas.rowMajorUnflatten_lt s k.2⟩).read
      ⟨i.val.rowMajorIndex s, HTuple.Lemmas.rowMajorIndex_lt_numel i.isLt⟩ = f i := by
  simp only [read_eq_get, get_ofFn]
  congr 1
  ext
  exact HTuple.Lemmas.rowMajorUnflatten_rowMajorIndex s i.val i.isLt

/-- Reading at the row-major offset of every multi-index, then building in row-major order, gives
the packed tensor back. -/
theorem ofFn_read_rowMajorIndex (s : Shape r) (x : Packed Ks s.numel) :
    Packed.ofFn (fun k => x.read ⟨(HTuple.rowMajorUnflatten s k).rowMajorIndex s,
      HTuple.Lemmas.rowMajorIndex_lt_numel (HTuple.Lemmas.rowMajorUnflatten_lt s k.2)⟩) = x := by
  ext k
  simp [HTuple.Lemmas.rowMajorIndex_rowMajorUnflatten s k.2]

end Packed

/-- The family of small tensors of scalars `R` stored in a packed `Ks`: the component at `i` is the
entry at the row-major offset of `i`, and `ofFn` fills the storage in row-major order. -/
@[instance_reducible] def packedOps (Ks : Type) {R : Type} [ArrayType Ks R] :
    SmallTensorOps R (fun s => SmallTensor.Packed Ks s.numel) where
  get x i := Packed.read x ⟨i.val.rowMajorIndex _, HTuple.Lemmas.rowMajorIndex_lt_numel i.isLt⟩
  ofFn {_ s} f := Packed.ofFn fun k => f ⟨HTuple.rowMajorUnflatten s k, HTuple.Lemmas.rowMajorUnflatten_lt s k.2⟩
  const c := Packed.ofFn fun _ => c
  get_ofFn {_ s} f i := Packed.read_rowMajorIndex_ofFn s f i
  ofFn_get {_ s} x := Packed.ofFn_read_rowMajorIndex s x
  get_const c i := by simp

end SmallTensor

end NumLean
