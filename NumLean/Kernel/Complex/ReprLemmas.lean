/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.PairLemmas
public import NumLean.Kernel.Complex.Repr
public import NumLean.SmallTensor.ConvertLemmas
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Internal.Flat

/-!
# Complex tensors as tensors of `real[2]`: the theorems

In the namespace `Cx.Lemmas`, about `Cx.toPairs`, `Cx.ofPairs`, `Cx.flatPairs` and `Cx.ofFlatPairs`
(`Complex/Repr.lean`):

* `getElem_toPairs`: **`(toPairs x)[i] = toPair x[i]`**, the pair `(re x[i], im x[i])`;
* `getElem_ofPairs`: **`(ofPairs p)[i] = ofPair p[i]`**, the scalar `make p[i]₀ p[i]₁`;
* `ofPairs_toPairs`, `toPairs_ofPairs`: the two maps are inverse to each other (the second for a scalar whose
  imaginary part is what `make` was given, `ComplexPairArith`);
* `getElem_flatPairs_re`, `getElem_flatPairs_im`: the flat storage holds `re x[j]` at `2 j` and `im x[j]` at
  `2 j + 1`;
* `flatPairs_pair`: the pair read at `2 j`, `2 j + 1` of the flat storage is the pair of the entry `j`;
* `getElem_ofFlatPairs`: the entry `j` of the complex tensor of a flat storage is `make f[2 j] f[2 j + 1]`;
* `getElem_pairsOfFlat`: the entry `j` of a flat storage grouped in pairs is the pair `(f[2 j], f[2 j + 1])`;
* `re_getElem`, `im_getElem`, `getElem_eq_get`: an entry of a tensor of pairs, and of a tensor of scalars, read
  from the storage.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx.Lemmas

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  {I : Type} {nI : Nat} [IndexType I nI]

omit [ROps R] in
/-- The real part of an entry of a tensor of pairs is the scalar at `2 i` of its storage. -/
theorem re_getElem (p : Tensor (SmallTensor R h(2)) I) (i : I)
    (h : (IndexType.toFin i).val * 2 < ArrayType.size p.data) :
    re p[i] = ArrayType.get p.data ((IndexType.toFin i).val * 2) h :=
  SmallTensor.Lemmas.get_getElem_eq_array_get p i ⟨0, by decide⟩

omit [ROps R] in
/-- The imaginary part of an entry of a tensor of pairs is the scalar at `2 i + 1` of its storage. -/
theorem im_getElem (p : Tensor (SmallTensor R h(2)) I) (i : I)
    (h : (IndexType.toFin i).val * 2 + 1 < ArrayType.size p.data) :
    im p[i] = ArrayType.get p.data ((IndexType.toFin i).val * 2 + 1) h :=
  SmallTensor.Lemmas.get_getElem_eq_array_get p i ⟨1, by decide⟩

/-- An entry of a tensor of scalars is the scalar at its position in the storage. -/
theorem getElem_eq_get (x : Tensor K I) (i : I) (h : (IndexType.toFin i).val < ArrayType.size x.data) :
    x[i] = ArrayType.get x.data (IndexType.toFin i).val h := by
  rw [Tensor.Lemmas.getElem_eq_getElem_flat, Tensor.Lemmas.get_data_eq_getElem_flat]

/-- **The entries of the tensor of pairs of a complex tensor**: the pairs of its entries. -/
theorem getElem_toPairs (x : Tensor K I) (i : I) : (toPairs x)[i] = (toPair x[i] : SmallTensor R h(2)) := by
  have hi := (IndexType.toFin i).isLt
  have hx : (IndexType.toFin i).val < ArrayType.size x.data := by rw [x.size_data]; omega
  have hs : ArrayType.size (toPairs (R := R) x).data = nI * 2 := (toPairs (R := R) x).size_data
  refine ext ?_ ?_
  · rw [re_toPair, re_getElem _ _ (by omega), getElem_eq_get x i hx]
    show ArrayType.get (PairStorage.toPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) x.data) _ _ = _
    have e := PairStorage.toPairs_eq (R := R) (K := K) (Rs := Rs) (Ks := Ks) x.data
    refine (ArrayType.get_of_eq e _ _ (by rw [Internal.size_copyToPairs]; omega)).trans ?_
    exact Internal.get_copyToPairs_re _ _ hx _
  · rw [im_toPair, im_getElem _ _ (by omega), getElem_eq_get x i hx]
    show ArrayType.get (PairStorage.toPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) x.data) _ _ = _
    have e := PairStorage.toPairs_eq (R := R) (K := K) (Rs := Rs) (Ks := Ks) x.data
    refine (ArrayType.get_of_eq e _ _ (by rw [Internal.size_copyToPairs]; omega)).trans ?_
    exact Internal.get_copyToPairs_im _ _ hx _

/-- **The entries of the complex tensor of a tensor of pairs**: the scalars of its entries. -/
theorem getElem_ofPairs (p : Tensor (SmallTensor R h(2)) I) (i : I) : (ofPairs p : Tensor K I)[i] = ofPair p[i] := by
  have hi := (IndexType.toFin i).isLt
  have hp : ArrayType.size p.data = nI * 2 := p.size_data
  have hs : ArrayType.size (ofPairs (K := K) p).data = nI * 1 := (ofPairs (K := K) p).size_data
  rw [getElem_eq_get _ i (by omega)]
  show ArrayType.get (PairStorage.ofPairs (R := R) (K := K) (Rs := Rs) (Ks := Ks) p.data) _ _
    = RCOps.make (re p[i]) (im p[i])
  have e := PairStorage.ofPairs_eq (R := R) (K := K) (Rs := Rs) (Ks := Ks) p.data
  refine (ArrayType.get_of_eq e _ _ (by rw [Internal.size_copyOfPairs]; omega)).trans ?_
  rw [Internal.get_copyOfPairs _ _ (by omega), re_getElem _ _ (by omega), im_getElem _ _ (by omega)]

/-- The complex tensor of the pairs of a complex tensor is the tensor. -/
@[simp] theorem ofPairs_toPairs (x : Tensor K I) : ofPairs (toPairs (R := R) x) = x :=
  Tensor.Lemmas.ext fun i => by rw [getElem_ofPairs, getElem_toPairs, ofPair_toPair]

/-- The pairs of the complex tensor of a tensor of pairs are the tensor. -/
@[simp] theorem toPairs_ofPairs [ComplexPairArith R K] (p : Tensor (SmallTensor R h(2)) I) :
    toPairs (ofPairs (K := K) p) = p :=
  Tensor.Lemmas.ext fun i => by rw [getElem_toPairs, getElem_ofPairs, toPair_ofPair]

section Flat

variable {m : Nat}

omit [ROps R] in
/-- **The entry `j` of a flat storage grouped in pairs**: the pair `(f[2 j], f[2 j + 1])`. -/
theorem getElem_pairsOfFlat (f : Tensor R (Fin (m * 2))) (j : Fin m) :
    (pairsOfFlat f)[j] = mk f[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (m * 2))]
      f[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (m * 2))] := by
  have hj := j.isLt
  have hs : ArrayType.size f.data = m * 2 := by rw [f.size_data, Nat.mul_one]
  refine ext ?_ ?_
  · rw [re_mk, re_getElem _ _ (by show j.val * 2 < ArrayType.size f.data; omega),
      Tensor.Lemmas.getElem_eq_get_data f ⟨2 * j.val, by omega⟩ (by show 2 * j.val < _; omega)]
    exact ArrayType.get_congr _ (Nat.mul_comm _ _) _ _
  · rw [im_mk, im_getElem _ _ (by show j.val * 2 + 1 < ArrayType.size f.data; omega),
      Tensor.Lemmas.getElem_eq_get_data f ⟨2 * j.val + 1, by omega⟩ (by show 2 * j.val + 1 < _; omega)]
    exact ArrayType.get_congr _ (by show j.val * 2 + 1 = 2 * j.val + 1; omega) _ _

omit [ROps R] in
/-- Grouping the flat storage of a tensor of pairs gives the tensor back. -/
@[simp] theorem pairsOfFlat_flatOfPairs (p : Tensor (SmallTensor R h(2)) (Fin m)) :
    pairsOfFlat (flatOfPairs p) = p := rfl

omit [ROps R] in
/-- The flat storage of a grouped flat tensor is the flat tensor. -/
@[simp] theorem flatOfPairs_pairsOfFlat (f : Tensor R (Fin (m * 2))) : flatOfPairs (pairsOfFlat f) = f := rfl

/-- **The flat storage of a complex tensor, grouped in pairs, at `j`**: the pair of the entry `j`. -/
theorem flatPairs_pair (y : Tensor K (Fin m)) (j : Fin m) :
    mk (flatPairs (R := R) y)[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (m * 2))]
      (flatPairs (R := R) y)[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (m * 2))] = toPair y[j] := by
  rw [← getElem_pairsOfFlat, flatPairs, pairsOfFlat_flatOfPairs, getElem_toPairs]

/-- **The flat storage of a complex tensor holds the real part of the entry `j` at `2 j`.** -/
theorem getElem_flatPairs_re (y : Tensor K (Fin m)) (j : Fin m) :
    (flatPairs (R := R) y)[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (m * 2))] = RCOps.re y[j] := by
  have := congrArg re (flatPairs_pair (R := R) y j)
  rwa [re_toPair, re_mk] at this

/-- **The flat storage of a complex tensor holds the imaginary part of the entry `j` at `2 j + 1`.** -/
theorem getElem_flatPairs_im (y : Tensor K (Fin m)) (j : Fin m) :
    (flatPairs (R := R) y)[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (m * 2))] = RCOps.im y[j] := by
  have := congrArg im (flatPairs_pair (R := R) y j)
  rwa [im_toPair, im_mk] at this

/-- **The entry `j` of the complex tensor of a flat storage**: the scalar of the pair `(f[2 j], f[2 j + 1])`. -/
theorem getElem_ofFlatPairs (f : Tensor R (Fin (m * 2))) (j : Fin m) :
    (ofFlatPairs f : Tensor K (Fin m))[j]
      = ofPair (mk f[(⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (m * 2))]
          f[(⟨2 * j.val + 1, by have := j.isLt; omega⟩ : Fin (m * 2))]) := by
  unfold ofFlatPairs
  rw [getElem_ofPairs, getElem_pairsOfFlat]

/-- The complex tensor of the flat storage of a complex tensor is the tensor. -/
@[simp] theorem ofFlatPairs_flatPairs (y : Tensor K (Fin m)) : ofFlatPairs (flatPairs (R := R) y) = y :=
  ofPairs_toPairs y

end Flat

end NumLean.KernelLang.Cx.Lemmas
