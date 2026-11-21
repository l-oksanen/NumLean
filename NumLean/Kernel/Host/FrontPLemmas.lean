module

public import NumLean.Kernel.Host.FamilyLemmas
public import NumLean.Kernel.Host.FrontP

/-!
# Compiled launches of store kernels with a prelude: they are the launches

`StoreKernelP.Lemmas.runHost_eq`, `runInPlaceHost_eq`: a launch of `Host/FrontP.lean` is the launch it is named
after, through any instance of `KernelOps R`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The compiled launch of a store kernel with a prelude is its launch.** -/
theorem StoreKernelP.Lemmas.runHost_eq (k : StoreKernelP) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) :
    k.runHost c params ins n init h = k.run params ins n init h :=
  Host.Code.Lemmas.run_eq_run c params ins n.dims init _

/-- **The compiled update in place of a store kernel with a prelude is its update in place.** -/
theorem StoreKernelP.Lemmas.runInPlaceHost_eq (k : StoreKernelP) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    k.runInPlaceHost c params ins n j h hs = k.runInPlace params ins n j h hs :=
  Host.Code.Lemmas.runInPlace_eq_runInPlace c params ins n.dims j _ _

end NumLean.KernelLang
