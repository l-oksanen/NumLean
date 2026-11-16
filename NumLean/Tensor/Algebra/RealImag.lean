module

public import NumLean.Scalar.Model

/-! # Real embedding, real and imaginary parts of scalar tensors

`Tensor.ofReal : Tensor R I → Tensor K I`, `Tensor.re` and `Tensor.im : Tensor K I → Tensor R I`
for a complex model `ComplexModelOps R K Ks`: the storage conversions `ofRealData`, `reData`,
`imData` of the model on the data of the tensor (one pass over the storage, no boxing, no fill), with
their laws at `getElem` level (`getElem_ofReal`, `getElem_re`, `getElem_im`). -/

@[expose] public section

namespace NumLean.Tensor

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]
  {I : Type v} {nI : Nat} [IndexType I nI]

/-- The real embedding: element `i` is `make x[i] 0` (imaginary part zero). -/
@[inline] def ofReal (x : Tensor R I) : Tensor K I :=
  { data := ComplexModelOps.ofRealData K x.data
    size_data := (ComplexModelOps.size_ofRealData (K := K) x.data).trans x.size_data }

/-- The real parts: element `i` is `re z[i]`. -/
@[inline] def re (z : Tensor K I) : Tensor R I :=
  { data := ComplexModelOps.reData K z.data
    size_data := (ComplexModelOps.size_reData z.data).trans z.size_data }

/-- The imaginary parts: element `i` is `im z[i]`. -/
@[inline] def im (z : Tensor K I) : Tensor R I :=
  { data := ComplexModelOps.imData K z.data
    size_data := (ComplexModelOps.size_imData z.data).trans z.size_data }

@[simp] theorem getElem_ofReal (x : Tensor R I) (i : I) :
    (ofReal (K := K) x)[i] = RCOps.make x[i] 0 := by
  simp [getElem_eq_get, get, ofReal, offset, HasFlatRepr.get]

@[simp] theorem getElem_re (z : Tensor K I) (i : I) : (re z)[i] = RCOps.re z[i] := by
  simp [getElem_eq_get, get, re, offset, HasFlatRepr.get]

@[simp] theorem getElem_im (z : Tensor K I) (i : I) : (im z)[i] = RCOps.im z[i] := by
  simp [getElem_eq_get, get, im, offset, HasFlatRepr.get]

end NumLean.Tensor
