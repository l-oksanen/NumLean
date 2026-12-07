/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.PairStorage
public import NumLean.Kernel.Complex.Pair
public import NumLean.Scalar.Complex32.Storage
public import NumLean.Scalar.Complex64.Storage
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64.Storage
public import NumLean.Scalar.Real.Storage
public import NumLean.SmallTensor.Operations
public import NumLean.Storage.ByteRepr.Instances
public import NumLean.Tensor.Basic

/-!
# Complex tensors as tensors of `real[2]`

A tensor of `n` complex scalars and the tensor of the `n` pairs `real[2]` of their parts hold the same `2 n`
reals in the same order. `Cx.toPairs` and `Cx.ofPairs` pass between the two; on packed host storage they **share
the bytes** (no copy).

* `PairStorage R K Rs Ks`: the storage `Ks` of the complex scalar `K` can be read as the storage `Rs` of its
  parts: two maps `toPairs : Ks → Rs` and `ofPairs : Rs → Ks`, each equal to its specification
  (`Internal.copyToPairs`: the storage of `re z₀, im z₀, re z₁, …`; `Internal.copyOfPairs`: the storage of
  `make d₀ d₁, make d₂ d₃, …`). The class says what the maps compute, in every instance; whether they copy is a
  matter of the instance:
  * `instPairStorageBuffer`, `Buffer K` and `Buffer R` under `PairByteRepr R K` (an element of `K` is encoded as
    its real part followed by its imaginary part, `Complex/Pair.lean`): the same bytes, by
    `Internal.bufferToPairs` and `Internal.bufferOfPairs` (`Complex/Internal/PairStorage.lean`, where the one
    run-time test of the size is explained). This is the case of `Complex64` over `Float64` and of `Complex32`
    over `Float32`, whose instances of `PairByteRepr` are here;
  * `instPairStorageArray`, `Array K` and `Array R` (the model `ℂ` over `ℝ`, and any scalar on the specification
    storage): a copy.
* `Cx.toPairs x : Tensor (SmallTensor R h(2)) I` for `x : Tensor K I`, and `Cx.ofPairs`: the tensors on these
  storages. Their entries are `Cx.toPair x[i]` and `Cx.ofPair p[i]`.
* `Cx.flatPairs y : Tensor R (Fin (m * 2))` and `Cx.ofFlatPairs`: the flat storage of the parts, which a launch
  that updates a complex tensor in place stores into (the same storage again, through `Cx.flatOfPairs` and
  `Cx.pairsOfFlat`, which only change the type).

Nothing here is trusted: there is no cast. The reinterpretation of a `Buffer` is a function on the quotient that
`Buffer` is, proved to respect it.

The theorems are in `Complex/ReprLemmas.lean`, in the namespace `Cx.Lemmas` (`getElem_toPairs`,
`getElem_ofPairs`, …). Proof obligations kept here: `Cx.Lemmas.size_toPairs`, `Cx.Lemmas.size_ofPairs` (the size
fields of the two tensors).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The storage `Ks` of the complex scalar `K` read as the storage `Rs` of the real scalar `R`, in pairs.
`toPairs d` holds the parts `re d₀, im d₀, re d₁, …` and `ofPairs d` holds `make d₀ d₁, make d₂ d₃, …`: each is
equal to its copying specification, and an instance may compute it without a copy. -/
class PairStorage (R K Rs Ks : Type) [FieldOps R] [RCOps R K] [ArrayType Rs R] [ArrayType Ks K] where
  /-- The storage of the parts. -/
  toPairs : Ks → Rs
  /-- The storage of the complex scalars of the pairs. -/
  ofPairs : Rs → Ks
  toPairs_eq : ∀ d : Ks, toPairs d = Internal.copyToPairs d
  ofPairs_eq : ∀ d : Rs, ofPairs d = Internal.copyOfPairs d

/-- A `Complex64` is encoded as its real part followed by its imaginary part, each a `Float64`. -/
instance : PairByteRepr Float64 Complex64 where
  size_eq := rfl
  re_read _ _ _ _ := rfl
  im_read _ _ _ _ := rfl

/-- A `Complex32` is encoded as its real part followed by its imaginary part, each a `Float32`. -/
instance : PairByteRepr Float32 Complex32 where
  size_eq := rfl
  re_read _ _ _ _ := rfl
  im_read _ _ _ _ := rfl

/-- Packed buffers share their bytes: a `Buffer K` is the `Buffer R` of its parts when an element of `K` is
encoded as its two parts (`PairByteRepr`). The instance of `Complex64` over `Float64` and of `Complex32` over
`Float32`. -/
instance instPairStorageBuffer {R K : Type} {n nK : Nat} [FieldOps R] [RCOps R K] [ByteRepr R n] [NeZero n]
    [ByteRepr K nK] [NeZero nK] [PairByteRepr R K] : PairStorage R K (Buffer R) (Buffer K) where
  toPairs := Internal.bufferToPairs
  ofPairs := Internal.bufferOfPairs
  toPairs_eq := Internal.bufferToPairs_eq
  ofPairs_eq := Internal.bufferOfPairs_eq

/-- The specification storage `Array`: the two maps copy. The instance of the model `ℂ` over `ℝ`. -/
instance instPairStorageArray {R K : Type} [FieldOps R] [RCOps R K] : PairStorage R K (Array R) (Array K) where
  toPairs := Internal.copyToPairs
  ofPairs := Internal.copyOfPairs
  toPairs_eq _ := rfl
  ofPairs_eq _ := rfl

namespace Cx

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  {I : Type} {nI : Nat} [IndexType I nI]

/-! ### Proof obligations: the sizes of the two storages -/

omit [HasDefaultFlatRepr R Rs] in
/-- The parts of a tensor of `nI` complex scalars are `nI` pairs. (For `Cx.toPairs`.) -/
theorem Lemmas.size_toPairs (x : Tensor K I) :
    ArrayType.size (PairStorage.toPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) x.data) = nI * (h(2) : Shape .leaf).numel := by
  rw [PairStorage.toPairs_eq, Internal.size_copyToPairs, x.size_data, Nat.mul_one]
  rfl

omit [HasDefaultFlatRepr K Ks] in
/-- The complex scalars of a tensor of `nI` pairs are `nI`. (For `Cx.ofPairs`.) -/
theorem Lemmas.size_ofPairs (p : Tensor (SmallTensor R h(2)) I) :
    ArrayType.size (PairStorage.ofPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) p.data) = nI * 1 := by
  rw [PairStorage.ofPairs_eq, Internal.size_copyOfPairs, p.size_data, Nat.mul_one]
  exact Nat.mul_div_cancel nI (by decide)

/-- A complex tensor as the tensor of the pairs of its entries, on the storage of the reals: the same bytes
on packed buffers (`PairStorage`). The entry `i` is `Cx.toPair x[i]`. -/
@[inline] def toPairs (x : Tensor K I) : Tensor (SmallTensor R h(2)) I :=
  { data := PairStorage.toPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) x.data, size_data := Lemmas.size_toPairs x }

/-- A tensor of pairs as the complex tensor of its entries, on the storage of the complex scalars: the same
bytes on packed buffers (`PairStorage`). The entry `i` is `Cx.ofPair p[i]`. -/
@[inline] def ofPairs (p : Tensor (SmallTensor R h(2)) I) : Tensor K I :=
  { data := PairStorage.ofPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) p.data, size_data := Lemmas.size_ofPairs p }

/-- A flat tensor of `m * 2` reals grouped in `m` pairs: the same storage. -/
@[inline] def pairsOfFlat {m : Nat} (f : Tensor R (Fin (m * 2))) : Tensor (SmallTensor R h(2)) (Fin m) :=
  { data := f.data, size_data := by rw [f.size_data, Nat.mul_one]; rfl }

/-- The flat tensor of the `m * 2` reals of `m` pairs: the same storage. -/
@[inline] def flatOfPairs {m : Nat} (p : Tensor (SmallTensor R h(2)) (Fin m)) : Tensor R (Fin (m * 2)) :=
  { data := p.data, size_data := by rw [p.size_data, Nat.mul_one]; rfl }

/-- The parts of a complex tensor over `Fin m` as a flat tensor of `m * 2` reals: the storage of `Cx.toPairs`,
which a launch stores into. -/
@[inline] def flatPairs {m : Nat} (y : Tensor K (Fin m)) : Tensor R (Fin (m * 2)) :=
  flatOfPairs (toPairs y)

/-- The complex tensor whose parts are a flat tensor of `m * 2` reals (the same storage). -/
@[inline] def ofFlatPairs {m : Nat} (f : Tensor R (Fin (m * 2))) : Tensor K (Fin m) :=
  ofPairs (pairsOfFlat f)

end Cx

end NumLean.KernelLang
