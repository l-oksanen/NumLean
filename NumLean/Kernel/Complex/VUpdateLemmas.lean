module

public import NumLean.Kernel.Complex.Internal.VUpdate

/-!
# Kernels that update one small array per work item: what they compute

The theorems about `VUpdate` (`Complex/VUpdate.lean`), in the namespace `VUpdate.Lemmas`; they are proved in
`Complex/Internal/VUpdate.lean`.

* `independent_toKernel`: **the launch is independent** when different work items have different destinations;
* `inPlace_toKernel`: **the launch may store into its input buffer `j`** (`Kernel.InPlace`) when the destination,
  the operand and the new element are computed without a load from that buffer, and the old element loads it
  only at the scalars of the destination;
* `getElem_runInPlace_dest`: the scalar `c` of the element at the destination of the work item `g` is the scalar
  `c` of `valAt g`;
* `getElem_runInPlace_other`: a scalar that is at no destination keeps its contents;
* `outStores_toKernel`: the stores of scalars of a launch.
-/

@[expose] public section

namespace NumLean.KernelLang.VUpdate.Lemmas

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {r : Rank} {s : Shape r}
  (k : VUpdate s) (params : Env R k.params) (bufs : Bufs R k.bufs) (gdims : List Nat)

/-- The launch stores the scalars of the elements of its work items, in order: the scalar `c` of the element of
the work item `g` at `s.numel * destAt g + c`. -/
theorem outStores_toKernel :
    k.toKernel.outStores params bufs gdims 0
      = (List.range (axesSize gdims)).flatMap fun g => (List.finRange s.numel).map fun c =>
          ((s.numel : Int) * k.destAt params bufs gdims g + (c.val : Int),
            SmallTensor.getFlat (k.valAt params bufs gdims g) c) :=
  Internal.outStores_toKernel k params bufs gdims

/-- **The launch is independent** when different work items have different destinations. -/
theorem independent_toKernel (m : Nat)
    (hinj : ∀ g g', g < axesSize gdims → g' < axesSize gdims →
      k.destAt params bufs gdims g = k.destAt params bufs gdims g' → g = g') :
    k.toKernel.Independent params bufs gdims m :=
  Internal.independent_toKernel k params bufs gdims m hinj

/-- **The launch may store into its input buffer `j`** when a work item loads that buffer only for the old
element, at the scalars of its own destination. -/
theorem inPlace_toKernel (j m : Nat)
    (hdest : ∀ g, g < axesSize gdims →
      k.dest.Loads (fun {_} b _ => b.idx ≠ j) (k.ctx params bufs gdims g) ())
    (hx : ∀ g, g < axesSize gdims →
      k.x.Loads (fun {_} b _ => b.idx ≠ j) (k.ctx params bufs gdims g) (k.destAt params bufs gdims g, ()))
    (hy : ∀ g, g < axesSize gdims →
      k.y.Loads (fun {_} b p => b.idx = j →
          ∃ c : Fin s.numel, p = (s.numel : Int) * k.destAt params bufs gdims g + (c.val : Int))
        (k.ctx params bufs gdims g) (k.xAt params bufs gdims g, k.destAt params bufs gdims g, ()))
    (hval : ∀ g, g < axesSize gdims →
      k.val.Loads (fun {_} b _ => b.idx ≠ j) (k.ctx params bufs gdims g)
        (k.yAt params bufs gdims g, k.xAt params bufs gdims g, k.destAt params bufs gdims g, ())) :
    k.toKernel.InPlace params bufs gdims j m :=
  Internal.inPlace_toKernel k params bufs gdims j m hdest hx hy hval

section Run

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]
  (ins : Ins R k.bufs) (j : Var k.bufs .real)
  (h : k.toKernel.Independent params (Ins.views k.bufs ins) gdims (ins.get j).size)
  (hs : k.toKernel.InPlace params (Ins.views k.bufs ins) gdims j.idx (ins.get j).size)

/-- **The scalar `c` of the element at the destination of the work item `g`** is the scalar `c` of the element it
stores, in every model and on every backend. -/
theorem getElem_runInPlace_dest (g : Nat) (hg : g < axesSize gdims) (c : Fin s.numel) (i : Fin (ins.get j).size)
    (hi : (i.val : Int) = (s.numel : Int) * k.destAt params (Ins.views k.bufs ins) gdims g + (c.val : Int)) :
    (k.toKernel.runInPlace params ins gdims j h hs)[i]
      = SmallTensor.getFlat (k.valAt params (Ins.views k.bufs ins) gdims g) c :=
  Internal.getElem_runInPlace_dest k params gdims ins j h hs g hg c i hi

/-- **A scalar that is at no destination keeps its contents.** -/
theorem getElem_runInPlace_other (i : Fin (ins.get j).size)
    (hno : ∀ g, g < axesSize gdims → ∀ c : Fin s.numel,
      (s.numel : Int) * k.destAt params (Ins.views k.bufs ins) gdims g + (c.val : Int) ≠ (i.val : Int)) :
    (k.toKernel.runInPlace params ins gdims j h hs)[i] = (ins.get j).tensor[i] :=
  Internal.getElem_runInPlace_other k params gdims ins j h hs i hno

end Run

end NumLean.KernelLang.VUpdate.Lemmas
