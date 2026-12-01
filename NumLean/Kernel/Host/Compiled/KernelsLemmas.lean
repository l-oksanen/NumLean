module

public import NumLean.Kernel.Host.Compiled.CodeLemmas
public import NumLean.Kernel.Host.Compiled.FreshLemmas
public import NumLean.Kernel.Host.Compiled.Kernels

/-!
# Compiled launches of store kernels and of per-element kernels: they are the launches

Every launch of `Host/Compiled/Kernels.lean` is the launch it is named after, through any instance of `KernelOps R`:

* `StoreKernel.Lemmas.runHost_eq`, `runInPlaceHost_eq`; `ElemKernel.Lemmas.runFlatHost_eq`, `runHost_eq`,
  `runArrHost_eq`;
* `Host.Family.Lemmas.runStoreKernel_eq`, `runInPlaceStoreKernel_eq`, `runFlatElemKernel_eq`, `runElemKernel_eq`, `runArrElemKernel_eq`.

So a function written with the launches of `KernelOps` and its copy with the compiled launches are equal, and
every theorem about the first holds for the second.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The compiled launch of a store kernel is its launch.** -/
theorem StoreKernel.Lemmas.runHost_eq {out : Ty} {P : Option Ty} (k : StoreKernel out P)
    (c : Host.Code k.toKernel R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) {team : Nat} :
    k.runHost c params ins n init h team = k.run params ins n init h :=
  Host.Code.Lemmas.run_eq_run c params ins n.dims init _

/-- **The compiled update in place of a store kernel is its update in place.** -/
theorem StoreKernel.Lemmas.runInPlaceHost_eq {out : Ty} {P : Option Ty} (k : StoreKernel out P)
    (c : Host.Code k.toKernel R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid)
    (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) {team : Nat} :
    k.runInPlaceHost c params ins n j h hs team = k.runInPlace params ins n j h hs :=
  Host.Code.Lemmas.runInPlace_eq_runInPlace c params ins n.dims j _ _

/-- **The compiled launch of a per-element kernel is its launch** (the flat storage). -/
theorem ElemKernel.Lemmas.runFlatHost_eq {out : Ty} (k : ElemKernel out) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {team : Nat} :
    k.runFlatHost c params ins gdims team = k.runFlat params ins gdims := by
  rw [ElemKernel.runFlatHost, Host.Code.Lemmas.runNew_eq, ElemKernel.Lemmas.runFlat_eq_new]
  rfl

/-- **The compiled launch of a per-element kernel of reals over an index type is its launch.** -/
theorem ElemKernel.Lemmas.runHost_eq (k : ElemKernel .real) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] {team : Nat} : k.runHost c params ins J team = k.run params ins J := by
  unfold ElemKernel.runHost ElemKernel.run
  rw [ElemKernel.Lemmas.runFlatHost_eq]

/-- **The compiled launch of a per-element kernel of small arrays over an index type is its launch.** -/
theorem ElemKernel.Lemmas.runArrHost_eq {r : Rank} {s : Shape r} (k : ElemKernel (.arr s))
    (c : Host.Code k.toKernel R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat}
    [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] {team : Nat} :
    k.runArrHost c params ins J team = k.runArr params ins J := by
  unfold ElemKernel.runArrHost ElemKernel.runArr
  rw [ElemKernel.Lemmas.runFlatHost_eq]

namespace Host.Family

/-- **The launch of a member of a family of store kernels is its launch**, compiled or not. -/
theorem Lemmas.runStoreKernel_eq {out : Ty} {P : Option Ty} {fam : Nat → StoreKernel out P} (F : Family (fun r => (fam r).toKernel) R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (n : Grid) {m : Nat}
    (init : Tensor R (Fin m)) (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) n m) {team : Nat} :
    F.runStoreKernel r params ins n init h team = (fam r).run params ins n init h :=
  Lemmas.run_eq_run F r params ins n.dims init _

/-- **The update in place of a member of a family of store kernels is its update in place**, compiled or not. -/
theorem Lemmas.runInPlaceStoreKernel_eq {out : Ty} {P : Option Ty} {fam : Nat → StoreKernel out P} (F : Family (fun r => (fam r).toKernel) R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (n : Grid)
    (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) n (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) n (ins.get j).size j.idx) {team : Nat} :
    F.runInPlaceStoreKernel r params ins n j h hs team = (fam r).runInPlace params ins n j h hs :=
  Lemmas.runInPlace_eq_runInPlace F r params ins n.dims j _ _

/-- **The update in place by compiled code or by the backend is the update in place of the backend**, whatever the
table has. -/
theorem Lemmas.runInPlaceStoreKernelOr_eq {out : Ty} {P : Option Ty} {fam : Nat → StoreKernel out P}
    (F : Family (fun r => (fam r).toKernel) R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (n : Grid) (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) n (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) n (ins.get j).size j.idx) {team : Nat}
    {K : Kernel} {hK : K = (fam r).toKernel} :
    F.runInPlaceStoreKernelOr r params ins n j h hs team K hK = (fam r).runInPlace params ins n j h hs K hK := by
  subst hK
  unfold runInPlaceStoreKernelOr
  split
  · exact Lemmas.runInPlaceStoreKernel_eq F r params ins n j h hs
  · rfl

/-- **The launch of a member of a family of per-element kernels is its launch** (the flat storage), compiled or
not. -/
theorem Lemmas.runFlatElemKernel_eq {out : Ty} {fam : Nat → ElemKernel out} (F : Family (fun r => (fam r).toKernel) R)
    (r : Nat) (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {team : Nat} :
    F.runFlatElemKernel r params ins gdims team = (fam r).runFlat params ins gdims := by
  rw [runFlatElemKernel, Lemmas.runNew_eq, ElemKernel.Lemmas.runFlat_eq_new]
  rfl

/-- **The launch of a member of a family of per-element kernels of reals over an index type is its launch**,
compiled or not. -/
theorem Lemmas.runElemKernel_eq {fam : Nat → ElemKernel .real} (F : Family (fun r => (fam r).toKernel) R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ]
    {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] {team : Nat} :
    F.runElemKernel r params ins J team = (fam r).run params ins J := by
  unfold runElemKernel ElemKernel.run
  rw [Lemmas.runFlatElemKernel_eq]

end Host.Family

/-- **The launch of a member of a family of per-element kernels of small arrays over an index type is its
launch**, compiled or not. -/
theorem Host.Family.Lemmas.runArrElemKernel_eq {r : Rank} {s : Shape r}
    {fam : Nat → ElemKernel (.arr s)} (F : Family (fun i => (fam i).toKernel) R) (i : Nat)
    (params : Env R (fam i).sig.params) (ins : Ins R (fam i).sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ]
    {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] :
    F.runArrElemKernel i params ins J = (fam i).runArr params ins J := by
  unfold Host.Family.runArrElemKernel ElemKernel.runArr
  rw [Host.Family.Lemmas.runFlatElemKernel_eq]

end NumLean.KernelLang
