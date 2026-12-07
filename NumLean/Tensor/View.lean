/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Tensor.Internal.Flat
public import NumLean.Algebra.VMul
public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.TensorType

/-!
# Views of tensors

`View X J I` is a `J`-shaped window into a `Tensor X I`, given by a layout from the index tuples of
`J` into those of `I`. It owns the tensor (`View.data`), so a view can be mutated in place when it is
unique. `InjectiveView` (no two entries of the view read the same entry of the data) is what writing
needs, `BijectiveView` is a reordering of the whole tensor.

* `View`, `InjectiveView`, `BijectiveView` and the coercions between them; `Tensor.toView`,
  `Tensor.asView` (the identity view) and `Tensor.mkView` (a view by a layout);
* `View.index` (the index of the data that an entry of the view reads), `View.extract` (the
  entries as a fresh tensor), `InjectiveView.set` (write a view into a view),
  `InjectiveView.fill`;
* `View.flatLayout`, `View.linearLayout`: the layouts of the flat components, which the kernels
  take as operands;
* `+`, `-`, unary `-` and `•` of an injective view with a view, in place on its data;
  `View.dot` and `View.sum`.

The theorems (`View.getElem_extract`, `InjectiveView.getElem_set`, …) are in `Tensor/ViewLemmas.lean`,
in the namespace `Tensor.Lemmas`; the matrix products of views (`View.matMul`, …) are in
`Tensor/LinAlg.lean`, the scatter-add of views in `Tensor/Indirect.lean`. The two `@[grind ←]` lemmas
`Lemmas.InjectiveView.injective_flatLayout` and `injective_linearLayout` stay here: the kernels
below need them for their disjointness side conditions.

`View.extractImpl` is declared directly before `View.extract`, which it implements (`implemented_by`):
it takes a `View`, which this file declares, so it cannot be in `Internal/`.
-/

@[expose] public section

namespace NumLean.Tensor

open NumLean.Tensor.Lemmas

/-- A `J`-shaped view into `Tensor X I`.

The view owns the data: slicing gives up the original tensor, and `View.data` gets it back. Writing
needs an `InjectiveView`. If the view is the only owner, an update mutates in place:
```
  let row := A[3, :]&     -- a view on row 3 of the matrix `A`; do not use `A` again
  let A := (row + u).data -- add `u` to the row, recover the matrix under the name `A`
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

section Index

variable
    {R : Type} {Rs : Type} [ArrayType Rs R]
    {X : Type*} {nX} [HasDefaultFlatRepr X Rs] [HasFlatRepr X Rs nX]
    {I : Type*} {nI irank ishape} [IndexType I nI] [TensorIndexType I nI irank ishape]
    {J : Type*} {nJ jrank jshape} [IndexType J nJ] [TensorIndexType J nJ jrank jshape]

/-- The index of `v.data` that entry `j` of the view `v` reads: the tuple of `j` mapped by the
layout of `v`. -/
def View.index (v : View X J I) (j : J) : I :=
  TensorIndexType.fromFinHTuple (v.layout.evalFin (TensorIndexType.toFinHTuple j))

end Index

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

/-- The position of each entry of the view `x` in the storage of `x.data`: the row-major
linearisation of `x.layout`, as a layout into the `nI * 1` components of the data of a scalar view.
It is the operand layout of the kernels `tensorGemv` and `tensorGemm` (`flatLayout` is the helper
for the `nX` components of an element). -/
@[inline] def linearLayout (x : View X J I) : Layout jshape h(nI * 1) :=
  have hi := TensorIndexTypeOfRank.card_eq_numel (I := I) (rank:= irank)
  x.layout.linearizeRowMajor.cast _ _ rfl (by simp [← hi])

omit [HasDefaultFlatRepr R Rs] [RingOps R] [Star R] [TensorRingOps Rs R] in
/-- The flat layout of an injective view is injective; `grind` uses it for the disjointness side
conditions of the kernels. -/
@[grind ←]
theorem _root_.NumLean.Tensor.Lemmas.InjectiveView.injective_flatLayout (x : InjectiveView X J I) :
    x.toView.flatLayout.Injective := by
  unfold flatLayout
  grind

omit [HasDefaultFlatRepr R Rs] [RingOps R] [Star R] [TensorRingOps Rs R] in
/-- The linear layout of an injective view is injective; `grind` uses it for the disjointness side
conditions of the kernels. -/
@[grind ←]
theorem _root_.NumLean.Tensor.Lemmas.InjectiveView.injective_linearLayout (x : InjectiveView X J I) :
    x.toView.linearLayout.Injective := by
  unfold linearLayout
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
      simpa using (NumLean.FinHTupleMap.Lemmas.eval_toScalar_lt srcMap) idx.val idx.isLt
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
(`InjectiveView.set dst t.toView` fails; `t.asView` works). It is an `abbrev`, so compiled code is the
same as for `x.toView.toView`; it is the one spelling of the identity view in lemmas and uses. -/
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
  hAdd x y := HAdd.hAdd x (y.asView : View X J J)


instance : HSub (InjectiveView X J I) (View X J L) (InjectiveView X J I) where
  hSub x y :=
    let data := tensorAxpy (- 1 : R) (shape := jshape.prod h(nX))
      y.data.flat y.flatLayout x.data.flat x.toView.flatLayout (by grind)
    { data := Tensor.ofFlat data, layout := x.layout, injective := x.injective }

instance : HSub (InjectiveView X J I) (InjectiveView X J L) (InjectiveView X J I) where
  hSub x y := x - y.toView

instance : HSub (InjectiveView X J I) (Tensor X J) (InjectiveView X J I) where
  hSub x y := x - y.asView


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

end NumLean.Tensor
