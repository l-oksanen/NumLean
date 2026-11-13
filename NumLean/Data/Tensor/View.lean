module

public import NumLean.Data.ArrayType.StridedTensorType
public import NumLean.Data.Tensor.Reshape
public import NumLean.Interfaces.Algebra.MatrixOps
public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.TensorType

@[expose] public section

namespace NumLean.Tensor

/-- `J` shaped view into `Tensor X I`.

Unlike in many other languages, this view is *owning*. When you create a view, for example
by slicing, you should give up the original tensor. Once you are done working with
the view/slice you can recover the whole tensor using the `View.data` function.

Note that mutating the data is only possible through an `InjectiveView`; a plain `View` does not
allow it.

Example usage:
```
  let mut row := A[3, :]   -- initialize a view on a row of a matrix `A`
  row += u                -- add `u` to that row
  let A := row.data       -- recover the whole matrix with modified row under "new" name (Lean shadows the original `A`)
```
First, we create a view on a row of the matrix `A`. After this point it is crucial that we do not
refer to `A` ever again. If we do so, then `row` knows that it is the only owner of the data of `A`
and can mutate the data in place. This is what we do on the second line. Lastly, we recover the
whole matrix on the last line. A common practice it Lean is to shadow variables, the `let A := ...`
introduces brand new identifier `A` which shadows the original `A`. This has two benefits, it looks
like that we mutated `A` and we are unable to access the original `A` which would prevent all
operations on `row` to mutate the data of the matrix in place.

An inline version of the above would be:
```
  let A := (A[3, :] + u).data
```
-/
structure View (X : Type u) (J : Type v) (I : Type w)
    {Ks K nX} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape] where
  data : Tensor X I
  layout : Layout jshape ishape

/-- Injective `J` shaped view into `Tensor X I`.

InjectiveView is required when we want to mutate the underlying data. Injectivity
of the view map `J → I` guarantees us that the every `j : J` corresponds to only a single `data[i]`
thus avoiding any ambiguity if that wasn't the case. -/
structure InjectiveView (X : Type u) (J : Type v) (I : Type w)
    {Ks K nX} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
  extends View X J I where
  injective : layout.Injective

structure BijectiveView (X : Type u) (J : Type v) (I : Type w)
    {Ks K nX} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
  extends InjectiveView X J I where
  bijective : layout.Bijective


attribute [coe] InjectiveView.toView BijectiveView.toInjectiveView
attribute [grind ←] InjectiveView.injective BijectiveView.bijective

open Interfaces.Algebra

section BasicOperations

variable
    {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [RingOps R] [Star R]
    [TensorRingOps Rs R]
    {X : Type*} {nX} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

instance : Coe (InjectiveView X J I) (View X J I) := ⟨fun x => x.toView⟩
instance : Coe (BijectiveView X J I) (InjectiveView X J I) := ⟨fun x => x.toInjectiveView⟩
instance : Coe (BijectiveView X J I) (View X J I) := ⟨fun x => x.toView⟩

namespace View

/-- The layout of the flat components of `x.extract` (and of `x` as an operand of the kernels)
into the flat components of `x.data`: the linearised layout of the view, extended by the
components of one element. -/
@[inline] def flatLayout (x : View X J I) : Layout (jshape.prod h(nX)) h(nI * nX) :=
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  ((x.layout.pair (.id h(nX))).linearizeRowMajor).cast _ _ rfl (by simp [← hi])

omit [HasDefaultFlatRepr R Rs] [RingOps R] [Star R] [TensorRingOps Rs R] in
/-- The flat layout of an injective view is injective; `grind` uses it for the disjointness side
conditions of the kernels. -/
@[grind ←]
theorem _root_.NumLean.Tensor.InjectiveView.injective_flatLayout (x : InjectiveView X J I) :
    x.toView.flatLayout.Injective := by
  unfold flatLayout
  grind

variable [TensorType Rs]

/-- `View.extract` at run time: the components of the result are gathered by
`ArrayType.layoutGatherImpl`, which walks the index space of `flatLayout` with `Tensor.walk1` and
pushes each row (a run of the last axis of `J`) onto a result allocated once with its final
capacity; a contiguous view is one `copyRange`. Each element is an `ArrayType.uget` at a `USize`
offset; there is no `Nat` arithmetic per element.
Sound because the layout `flatLayout` is in bounds by its type and arrays have fewer than
`USize.size` elements; the result has the `nJ * nX` elements of the walk (`tensorOfData`). -/
@[inline] unsafe def extractImpl (x : View X J I) : Tensor X J :=
  Tensor.ofFlat (ArrayType.layoutGatherImpl x.data.flat x.flatLayout)

/-- The values of the view as a fresh tensor: one `Tensor.ofFn` over the flat components, each
read through the linearised layout at the multi-index of its flat position. This is the logical
definition; at run time it is `extractImpl`, a `USize`-stride gather by rows of the layout. -/
@[implemented_by extractImpl]
def extract (x : View X J I) : Tensor X J :=
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank:= jrank)
  let srcMap := x.flatLayout
  Tensor.ofFlat (Tensor.ofFn (I := Fin (nJ * nX)) fun k =>
    let idx : FinHTuple (jshape.prod h(nX)) :=
      fromFin (I := FinHTuple (jshape.prod h(nX))) (Fin.cast (by simp [← hj]) k)
    have hlt : (srcMap idx : Nat) < nI * nX := by
      simpa using srcMap.eval_toScalar_lt idx.val idx.isLt
    x.data.flat.get (⟨(srcMap idx : Nat), hlt⟩ : Fin (nI * nX)))

end View

namespace InjectiveView

variable [TensorType Rs]

open TensorType in
def set (dst : InjectiveView X J I) (src : View X J L) : InjectiveView X J I :=
  let data := copySlice
    src.data.flat src.flatLayout dst.data.flat dst.toView.flatLayout (by grind)
  { data := Tensor.ofFlat data, layout := dst.layout, injective := dst.injective }

open TensorType in
def fill (dst : InjectiveView X J I) (x : X) : InjectiveView X J I :=
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank:= jrank)
  let srcData := (Tensor.replicate (I := J) x).flat
  let srcMap := (Layout.id (jshape.prod h(nX))).linearizeRowMajor
  let data := copySlice
    srcData (srcMap.cast _ _ rfl (by simp [← hj]))
    dst.data.flat dst.toView.flatLayout (by grind)
  { data := Tensor.ofFlat data, layout := dst.layout, injective := dst.injective }

def toBijective (x : InjectiveView X J I) (h : x.layout.Bijective) : BijectiveView X J I where
  data := x.data
  layout := x.layout
  injective := x.injective
  bijective := h

end InjectiveView

namespace View

def toInjective (x : View X J I) (h : x.layout.Injective)  : InjectiveView X J I where
  data := x.data
  layout := x.layout
  injective := h

def toBijective (x : View X J I) (h : x.layout.Bijective)  : BijectiveView X J I where
  data := x.data
  layout := x.layout
  injective := h.1
  bijective := h

end View

def _root_.NumLean.Tensor.toView (x : Tensor X I) : BijectiveView X I I where
  data := x
  layout := .id ishape
  injective := by grind
  bijective := by grind

/-- The identity view of a tensor as a plain `View`, for an argument whose expected type is a `View`
with metavariables, where the coercion from `BijectiveView` does not fire
(`InjectiveView.set dst t.toView` fails; `t.asView` works). It is an `abbrev`, so the lemmas stated
with `.toView.toView` apply unchanged. -/
abbrev _root_.NumLean.Tensor.asView (x : Tensor X I) : View X I I := x.toView.toView

def _root_.NumLean.Tensor.mkView (x : Tensor X I)
    {r} {shape : Shape r} (layout : Layout shape ishape)
    {J} [IndexType J nJ] [IndexTypeOfShape shape J] [TensorIndexType J nJ r shape] :
    View X J I where
  data := x
  layout := layout


open TensorRingOps


instance : HAdd (InjectiveView X J I) (View X J L) (InjectiveView X J I) where
  hAdd x y :=
    let data := tensorAxpy (1 : R)
      y.data.flat y.flatLayout x.data.flat x.toView.flatLayout (by grind)
    { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }

instance : HAdd (InjectiveView X J I) (InjectiveView X J L) (InjectiveView X J I) where
  hAdd x y := HAdd.hAdd x (y.toView : View X J L)

instance : HAdd (InjectiveView X J I) (Tensor X J) (InjectiveView X J I) where
  hAdd x y := HAdd.hAdd x (y.toView.toView : View X J J)

@[simp]
theorem InjectiveView.add_toView (x : InjectiveView X J I) (y : InjectiveView X J L) :
  x + y = x + y.toView := rfl

@[simp]
theorem InjectiveView.add_tensor_toView (x : InjectiveView X J I) (y : Tensor X J) :
  x + y = x + y.toView.toView := rfl


instance : HSub (InjectiveView X J I) (View X J L) (InjectiveView X J I) where
  hSub x y :=
    let data := tensorAxpy (- 1 : R) (shape := jshape.prod h(nX))
      y.data.flat y.flatLayout x.data.flat x.toView.flatLayout (by grind)
    { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }

instance : HSub (InjectiveView X J I) (InjectiveView X J L) (InjectiveView X J I) where
  hSub x y := x - y.toView

instance : HSub (InjectiveView X J I) (Tensor X J) (InjectiveView X J I) where
  hSub x y := x - y.toView.toView

@[simp]
theorem InjectiveView.sub_toView (x : InjectiveView X J I) (y : InjectiveView X J L) :
  x - y = x - y.toView := rfl

@[simp]
theorem InjectiveView.sub_tensor_toView (x : InjectiveView X J I) (y : Tensor X J) :
  x - y = x - y.toView.toView := rfl


instance : Neg (InjectiveView X J I) where
  neg x :=
    let data := tensorScal (-1 : R) x.data.flat x.toView.flatLayout (by grind)
    { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }


instance : SMul R (InjectiveView X J I) where
  smul a x :=
    let data := tensorScal a x.data.flat x.toView.flatLayout (by grind)
    { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }


namespace View

def dot (x : View X J I) (y : View X J L) : R :=
  TensorRingOps.tensorDot x.data.flat x.flatLayout y.data.flat y.flatLayout

def sum (x : View X J I) : X :=
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  HasFlatRepr.fromVector (Ks := Rs) <| Vector.ofFn fun c : Fin nX =>
    let cmap : Layout jshape h(nX) := FinHTupleMap.const jshape h(nX) h(c.1) (by simp [c.2])
    let xmap := (x.layout.prod cmap).linearizeRowMajor
    TensorRingOps.tensorSum x.data.flat (xmap.cast _ _ rfl (by simp [← hi]))

end View

end BasicOperations


section Entries

/-! ### Entries of a view

`View.index v j` is the index of `v.data` that entry `j` of the view reads, and
`View.getElem_extract` says that entry `j` of the copy `v.extract` is `v.data[v.index j]`. Writing
`src` into an injective view `dst` puts `src.data[src.index j]` at `dst.toView.index j`
(`InjectiveView.getElem_set`) and leaves every index that `dst` does not read unchanged
(`InjectiveView.getElem_set_ne`). The lemmas need the index types to be flat-indexed row-major
(`TensorIndexType.RowMajor`), because `View.flatLayout` linearizes the view row-major while `toFin`
follows the index type's own layout.
-/

variable
    {R : Type} {Rs : Type} [ArrayType Rs R]
    {X : Type*} {nX} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]

namespace View

/-- The index of `v.data` that entry `j` of the view `v` reads: the tuple of `j` mapped by the
layout of `v`. -/
def index (v : View X J I) (j : J) : I :=
  TensorIndexType.fromFinHTuple (v.layout.evalFin (TensorIndexType.toFinHTuple j))

/-- The data of the identity view of `x` is `x`. -/
@[simp]
theorem data_toView (x : Tensor X I) : x.toView.toView.data = x := rfl

/-- The data of a view made by `Tensor.mkView` is the tensor it was made from. -/
@[simp]
theorem data_mkView (x : Tensor X I) {r} {shape : Shape r} (layout : Layout shape ishape)
    {J} [IndexType J nJ] [IndexTypeOfShape shape J] [TensorIndexType J nJ r shape] :
    (x.mkView layout (J := J)).data = x := rfl

/-- The identity view of a tensor reads entry `i` at index `i`. -/
@[simp]
theorem index_toView (x : Tensor X I) (i : I) : x.toView.toView.index i = i := by
  simp only [index, Tensor.toView, FinHTupleMap.evalFin, FinHTupleMap.id_eval]
  exact TensorIndexType.fromFinHTuple_toFinHTuple i

/-- The tuple of `jshape.prod h(nX)` at the flat position of component `c` of entry `j` is the
tuple of `j` followed by `c`, when `J` is flat-indexed row-major. -/
private theorem val_fromFin_flatPosition [TensorIndexType.RowMajor J nJ jrank jshape] (j : J)
    (c : ℕ) (hc : c < nX) (k : Fin (jshape.prod h(nX)).numel) (hk : k.val = (toFin j).1 * nX + c) :
    (fromFin k : FinHTuple (jshape.prod h(nX))).val
      = .prod (TensorIndexType.toFinHTuple j).val h(c) := by
  let t : FinHTuple (jshape.prod h(nX)) :=
    ⟨.prod (TensorIndexType.toFinHTuple j).val h(c), ⟨(TensorIndexType.toFinHTuple j).2, hc⟩⟩
  have hkt : k = toFin t := by
    ext
    change k.val = HTuple.rowMajorIndex _ _
    simp [t, HTuple.rowMajorIndex, hk, TensorIndexType.RowMajor.toFin_eq_rowMajorIndex j,
      TensorIndexType.toFinHTuple]
    ring
  rw [hkt, IndexType.fromFin_toFin]

/-- The flat layout of a view maps component `c` of entry `j` to the flat position of component `c`
of the entry `v.index j` of `v.data`, when `I` is flat-indexed row-major. -/
private theorem flatLayout_eval_prod [TensorIndexType.RowMajor I nI irank ishape] (v : View X J I)
    (j : J) (c : ℕ) :
    (v.flatLayout (.prod (TensorIndexType.toFinHTuple j).val h(c)) : Nat)
      = (toFin (v.index j)).1 * nX + c := by
  simp only [flatLayout, FinHTupleMap.eval_cast, FinHTupleMap.linearizeRowMajor,
    FinHTupleMap.eval_comp, FinHTupleMap.eval_pair, FinHTupleMap.id_eval,
    FinHTupleMap.eval_rowMajorMap]
  simp [HTuple.rowMajorIndex, index, TensorIndexType.RowMajor.toFin_eq_rowMajorIndex (I := I),
    TensorIndexType.fromFinHTuple, FinHTupleMap.evalFin_val]
  ring

/-- Entry `j` of the copy `v.extract` of a view is the entry of `v.data` at `v.index j`. Both index
types must be flat-indexed row-major (`TensorIndexType.RowMajor`: `Unit`, `Fin n`, `FinHTuple`
and their products). -/
@[simp]
theorem getElem_extract [HasDefaultFlatRepr R Rs] [TensorIndexType.RowMajor J nJ jrank jshape]
    [TensorIndexType.RowMajor I nI irank ishape] (v : View X J I) (j : J) :
    v.extract[j] = v.data[v.index j] := by
  apply HasFlatRepr.ext (Ks := Rs)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get, get_data_eq_getElem_flat,
    get_data_eq_getElem_flat]
  simp only [extract, flat_ofFlat]
  rw [getElem_nat_eq_getElem_toVector, getElem_toVector, getElem_ofFn, ← getElem_eq_get,
    getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  dsimp only
  rw [val_fromFin_flatPosition j c hc _ (by simp; rfl), flatLayout_eval_prod]

end View

namespace InjectiveView

/-- Writing `src` into the injective view `dst` puts entry `j` of `src` at the index of `dst.data`
that entry `j` of `dst` reads. `I` and `L` must be flat-indexed row-major
(`TensorIndexType.RowMajor`). -/
@[simp]
theorem getElem_set [HasDefaultFlatRepr R Rs] [TensorType Rs]
    [TensorIndexType.RowMajor I nI irank ishape] [TensorIndexType.RowMajor L nL lrank lshape]
    (dst : InjectiveView X J I) (src : View X J L) (j : J) :
    (dst.set src).data[dst.toView.index j] = src.data[src.index j] := by
  apply HasFlatRepr.ext (Ks := Rs)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get, get_data_eq_getElem_flat,
    get_data_eq_getElem_flat]
  let t : FinHTuple (jshape.prod h(nX)) :=
    ⟨.prod (TensorIndexType.toFinHTuple j).val h(c), ⟨(TensorIndexType.toFinHTuple j).2, hc⟩⟩
  have hdst := View.flatLayout_eval_prod dst.toView j c
  have hsrc := View.flatLayout_eval_prod src j c
  simp only [set, flat_ofFlat]
  have hmem := FinHTupleMap.mem_rangeNat_of_eval_eq _ t hdst
  simp only [TensorType.getElem_copySlice, hmem, ↓reduceDIte,
    FinHTupleMap.rangeNatInv_eq_of_eval_eq _ dst.injective_flatLayout t hdst]
  exact getElem_nat_congr _ hsrc _ _

/-- Writing into the injective view `dst` leaves every index of `dst.data` that no entry of `dst`
reads unchanged. `I` must be flat-indexed row-major (`TensorIndexType.RowMajor`). -/
@[simp]
theorem getElem_set_ne [HasDefaultFlatRepr R Rs] [TensorType Rs]
    [TensorIndexType.RowMajor I nI irank ishape]
    (dst : InjectiveView X J I) (src : View X J L) (i : I)
    (hi : ∀ j : J, dst.toView.index j ≠ i) :
    (dst.set src).data[i] = dst.data[i] := by
  apply HasFlatRepr.ext (Ks := Rs)
  intro c hc
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get, get_data_eq_getElem_flat,
    get_data_eq_getElem_flat]
  simp only [set, flat_ofFlat]
  have hmem : (toFin i).1 * nX + c ∉ dst.toView.flatLayout.rangeNat := by
    rintro ⟨⟨t, ht⟩, heq⟩
    cases t with | prod a b => cases b with | leaf b =>
    let j : J := TensorIndexType.fromFinHTuple ⟨a, ht.1⟩
    have hj : (TensorIndexType.toFinHTuple j).val = a := by simp [j]
    have hpos := View.flatLayout_eval_prod dst.toView j b
    rw [hj] at hpos
    have hb : b < nX := ht.2
    have heq' : (toFin (dst.toView.index j)).1 * nX + b = (toFin i).1 * nX + c :=
      hpos.symm.trans heq
    have hnX : 0 < nX := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
    have hblock := congrArg (· / nX) heq'
    simp only [Nat.mul_comm _ nX, Nat.mul_add_div hnX, Nat.div_eq_of_lt hb,
      Nat.div_eq_of_lt hc, Nat.add_zero] at hblock
    exact hi j ((IndexType.equivFin (I := I)).injective (Fin.ext hblock))
  simp only [TensorType.getElem_copySlice, hmem, ↓reduceDIte]

end InjectiveView

end Entries


section MatrixOperations

variable
    {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [RingOps R] [Star R]
    [TensorRingOps Rs R] [TensorType Rs]

section VecMatMul

variable
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {IX : Type*} {nIX ixrank ixshape} [IndexType IX nIX] [TensorIndexType IX nIX ixrank ixshape]
    {IA : Type*} {nIA iarank iashape} [IndexType IA nIA] [TensorIndexType IA nIA iarank iashape]
    {IY : Type*} {nIY iyrank iyshape} [IndexType IY nIY] [TensorIndexType IY nIY iyrank iyshape]

namespace InjectiveView

-- x *ᵥ A + y
def vecMatMulAdd (x : View R I IX) (A : View R (I × J) IA) (y : InjectiveView R J IY) :
    InjectiveView R J IY :=
  let xmap := x.layout.linearizeRowMajor
  let swap : Layout (jshape.prod ishape) (ishape.prod jshape) :=
    (FinHTupleMap.sndMap jshape ishape).prod (FinHTupleMap.fstMap jshape ishape)
  let amap := (A.layout.comp swap).linearizeRowMajor
  let ymap := y.layout.linearizeRowMajor
  have hix := TensorIndexTypeOfRank.card_eq_numel (I := IX) (rank:= ixrank)
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hiy := TensorIndexTypeOfRank.card_eq_numel (I := IY) (rank:= iyrank)
  let data := TensorRingOps.tensorGemv false (1 : R) (some 1)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia]))
    x.data.flat (xmap.cast _ _ rfl (by simp [← hix]))
    y.data.flat (ymap.cast _ _ rfl (by simp [← hiy])) (by grind)
  { data := Tensor.ofFlat data, layout := y.layout, injective := y.injective }

end InjectiveView

namespace View

/-- `x *ᵥ A` into a fresh dense tensor: `tensorGemvNew` at `α = 1` on the layouts of the operands
(those of `InjectiveView.vecMatMulAdd`), with no destination to fill first. -/
def vecMatMul (x : View R I IX) (A : View R (I × J) IA) : Tensor R J :=
  let xmap := x.layout.linearizeRowMajor
  let swap : Layout (jshape.prod ishape) (ishape.prod jshape) :=
    (FinHTupleMap.sndMap jshape ishape).prod (FinHTupleMap.fstMap jshape ishape)
  let amap := (A.layout.comp swap).linearizeRowMajor
  have hix := TensorIndexTypeOfRank.card_eq_numel (I := IX) (rank:= ixrank)
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hj := TensorIndexTypeOfRank.card_eq_numel (I := J) (rank:= jrank)
  let data := TensorRingOps.tensorGemvNew false (1 : R)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia]))
    x.data.flat (xmap.cast _ _ rfl (by simp [← hix]))
  Tensor.ofFlat (data.reindex (J := Fin (nJ * 1)) (hj.symm.trans (Nat.mul_one nJ).symm))

-- View / View: vector matrix product
instance : VMul (View R I IX) (View R (I × J) IA) (Tensor R J) where
  vmul x A := vecMatMul x A

-- Tensor / View: vector matrix product
instance : VMul (Tensor R I) (View R (I × J) IA) (Tensor R J) where
  vmul x A := vecMatMul x.toView.toView A

-- View / Tensor: vector matrix product
instance : VMul (View R I IX) (Tensor R (I × J)) (Tensor R J) where
  vmul x A := vecMatMul x A.toView.toView

end View

end VecMatMul

section MatVecMul

variable
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {IA : Type*} {nIA iarank iashape} [IndexType IA nIA] [TensorIndexType IA nIA iarank iashape]
    {IY : Type*} {nIY iyrank iyshape} [IndexType IY nIY] [TensorIndexType IY nIY iyrank iyshape]
    {IX : Type*} {nIX ixrank ixshape} [IndexType IX nIX] [TensorIndexType IX nIX ixrank ixshape]

namespace InjectiveView

-- A *ᵥ y + x
def matVecMulAdd (A : View R (I × J) IA) (y : View R J IY) (x : InjectiveView R I IX) :
    InjectiveView R I IX :=
  let amap := A.layout.linearizeRowMajor
  let ymap := y.layout.linearizeRowMajor
  let xmap := x.layout.linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hiy := TensorIndexTypeOfRank.card_eq_numel (I := IY) (rank:= iyrank)
  have hix := TensorIndexTypeOfRank.card_eq_numel (I := IX) (rank:= ixrank)
  let data := TensorRingOps.tensorGemv false (1 : R) (some 1)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia]))
    y.data.flat (ymap.cast _ _ rfl (by simp [← hiy]))
    x.data.flat (xmap.cast _ _ rfl (by simp [← hix])) (by grind)
  { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }

end InjectiveView

namespace View

/-- `A *ᵥ y` into a fresh dense tensor: `tensorGemvNew` at `α = 1` on the layouts of the operands
(those of `InjectiveView.matVecMulAdd`), with no destination to fill first. -/
def matVecMul (A : View R (I × J) IA) (y : View R J IY) : Tensor R I :=
  let amap := A.layout.linearizeRowMajor
  let ymap := y.layout.linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hiy := TensorIndexTypeOfRank.card_eq_numel (I := IY) (rank:= iyrank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  let data := TensorRingOps.tensorGemvNew false (1 : R)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia]))
    y.data.flat (ymap.cast _ _ rfl (by simp [← hiy]))
  Tensor.ofFlat (data.reindex (J := Fin (nI * 1)) (hi.symm.trans (Nat.mul_one nI).symm))

-- View / View: matrix vector product
instance : VMul (View R (I × J) IA) (View R J IY) (Tensor R I) where
  vmul A y := matVecMul A y

-- View / Tensor: matrix vector product
instance : VMul (View R (I × J) IA) (Tensor R J) (Tensor R I) where
  vmul A y := matVecMul A y.toView.toView

-- Tensor / View: matrix vector product
instance : VMul (Tensor R (I × J)) (View R J IY) (Tensor R I) where
  vmul A y := matVecMul A.toView.toView y

end View

end MatVecMul

section MatMul

variable
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]
    {L : Type*} {nL lrank lshape} [IndexType L nL] [TensorIndexType L nL lrank lshape]
    {IA : Type*} {nIA iarank iashape} [IndexType IA nIA] [TensorIndexType IA nIA iarank iashape]
    {IB : Type*} {nIB ibrank ibshape} [IndexType IB nIB] [TensorIndexType IB nIB ibrank ibshape]
    {IC : Type*} {nIC icrank icshape} [IndexType IC nIC] [TensorIndexType IC nIC icrank icshape]

namespace InjectiveView

-- A *ᵥ B + C
def matMulAdd (A : View R (I × J) IA) (B : View R (J × L) IB) (C : InjectiveView R (I × L) IC) :
    InjectiveView R (I × L) IC :=
  let amap := A.layout.linearizeRowMajor
  let bmap := B.layout.linearizeRowMajor
  let cmap := C.layout.linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hib := TensorIndexTypeOfRank.card_eq_numel (I := IB) (rank:= ibrank)
  have hic := TensorIndexTypeOfRank.card_eq_numel (I := IC) (rank:= icrank)
  let data := TensorRingOps.tensorGemm false false (1 : R) (some 1)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia])).unitBatch
    B.data.flat (bmap.cast _ _ rfl (by simp [← hib])).unitBatch
    C.data.flat (cmap.cast _ _ rfl (by simp [← hic])).unitBatch (by grind)
  { data := Tensor.ofFlat data, layout := C.layout, injective := C.injective }

end InjectiveView

namespace View

/-- `A *ᵥ B` into a fresh dense tensor: `tensorGemmNew` at `α = 1` on the layouts of the operands
(those of `InjectiveView.matMulAdd`, behind the rank-0 batch axis), with no destination to fill
first. -/
def matMul (A : View R (I × J) IA) (B : View R (J × L) IB) : Tensor R (I × L) :=
  let amap := A.layout.linearizeRowMajor
  let bmap := B.layout.linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hib := TensorIndexTypeOfRank.card_eq_numel (I := IB) (rank:= ibrank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew false false (1 : R)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia])).unitBatch
    B.data.flat (bmap.cast _ _ rfl (by simp [← hib])).unitBatch
  Tensor.ofFlat (data.reindex (J := Fin (nI * nL * 1)) (by simp [HTuple.numel, ← hi, ← hl]))

/-- `Aᴴ B` of views into a fresh dense tensor: entry `(i, l)` is `∑ j, star A[j, i] * B[j, l]`.
One `tensorGemmNew` with the conjugation flag on `A`, whose layout is read through the swap of its
two axes, as `View.vecMatMul` reads its matrix. -/
def conjTransposeMatMul (A : View R (J × I) IA) (B : View R (J × L) IB) : Tensor R (I × L) :=
  let swap : Layout (ishape.prod jshape) (jshape.prod ishape) :=
    (FinHTupleMap.sndMap ishape jshape).prod (FinHTupleMap.fstMap ishape jshape)
  let amap := (A.layout.comp swap).linearizeRowMajor
  let bmap := B.layout.linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hib := TensorIndexTypeOfRank.card_eq_numel (I := IB) (rank:= ibrank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew true false (1 : R)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia])).unitBatch
    B.data.flat (bmap.cast _ _ rfl (by simp [← hib])).unitBatch
  Tensor.ofFlat (data.reindex (J := Fin (nI * nL * 1)) (by simp [HTuple.numel, ← hi, ← hl]))

/-- `A Bᴴ` of views into a fresh dense tensor: entry `(i, l)` is `∑ j, A[i, j] * star B[l, j]`.
One `tensorGemmNew` with the conjugation flag on `B`, whose layout is read through the swap of its
two axes. -/
def matMulConjTranspose (A : View R (I × J) IA) (B : View R (L × J) IB) : Tensor R (I × L) :=
  let swap : Layout (jshape.prod lshape) (lshape.prod jshape) :=
    (FinHTupleMap.sndMap jshape lshape).prod (FinHTupleMap.fstMap jshape lshape)
  let amap := A.layout.linearizeRowMajor
  let bmap := (B.layout.comp swap).linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hib := TensorIndexTypeOfRank.card_eq_numel (I := IB) (rank:= ibrank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew false true (1 : R)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia])).unitBatch
    B.data.flat (bmap.cast _ _ rfl (by simp [← hib])).unitBatch
  Tensor.ofFlat (data.reindex (J := Fin (nI * nL * 1)) (by simp [HTuple.numel, ← hi, ← hl]))

/-- The batched product of views into a fresh dense tensor: slice `s` is `A[s] *ᵥ B[s]`. A shared
operand is a view whose layout ignores the batch coordinate. One `tensorGemmNew` on the linearized
layouts of the operands, whose source `sshape.prod (ishape.prod jshape)` is already the batched
source (batch, rows, inner) of the kernel. -/
def batchMatMul {S : Type*} {nS srank sshape} [IndexType S nS] [TensorIndexType S nS srank sshape]
    (A : View R (S × I × J) IA) (B : View R (S × J × L) IB) : Tensor R (S × I × L) :=
  let amap := A.layout.linearizeRowMajor
  let bmap := B.layout.linearizeRowMajor
  have hia := TensorIndexTypeOfRank.card_eq_numel (I := IA) (rank:= iarank)
  have hib := TensorIndexTypeOfRank.card_eq_numel (I := IB) (rank:= ibrank)
  have hs := TensorIndexTypeOfRank.card_eq_numel (I := S) (rank:= srank)
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  have hl := TensorIndexTypeOfRank.card_eq_numel (I := L) (rank:= lrank)
  let data := TensorRingOps.tensorGemmNew false false (1 : R)
    A.data.flat (amap.cast _ _ rfl (by simp [← hia]))
    B.data.flat (bmap.cast _ _ rfl (by simp [← hib]))
  Tensor.ofFlat
    (data.reindex (J := Fin (nS * (nI * nL) * 1)) (by simp [HTuple.numel, ← hs, ← hi, ← hl]))

-- View / View: matrix matrix product
instance : VMul (View R (I × J) IA) (View R (J × L) IB) (Tensor R (I × L)) where
  vmul A B := matMul A B

-- Tensor / View: matrix matrix product
instance : VMul (Tensor R (I × J)) (View R (J × L) IB) (Tensor R (I × L)) where
  vmul A B := matMul A.toView.toView B

-- View / Tensor: matrix matrix product
instance : VMul (View R (I × J) IA) (Tensor R (J × L)) (Tensor R (I × L)) where
  vmul A B := matMul A B.toView.toView

end View

end MatMul

end MatrixOperations
