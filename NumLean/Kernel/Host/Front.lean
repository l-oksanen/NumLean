module

public import NumLean.Kernel.Host.Family
public import NumLean.Kernel.Run.ElemKernel
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.StoreKernelP.Run

/-!
# Compiled launches of store kernels and of per-element kernels

A store kernel and a per-element kernel run through their kernel (`StoreKernel.toKernel`, `ElemKernel.toKernel`),
and `@[kernel_extern]` on a constant of these types compiles that kernel. Here are their launches with compiled
code, with the arguments of the launches of `Run/StoreKernel/Run.lean` and `Run/ElemKernel.lean`:

| the launch through `KernelOps` | with the compiled code `c` of its kernel | for the member `r` of a family `F` |
|---|---|---|
| `StoreKernel.run k …` | `k.runHost c …` | `F.runS r …` |
| `StoreKernel.runInPlace k …` | `k.runInPlaceHost c …` | `F.runInPlaceS r …` |
| `ElemKernel.runFlat k …` | `k.runFlatHost c …` | `F.runFlatE r …` |
| `ElemKernel.run k … J` | `k.runHost c … J` | `F.runE r … J` |
| `ElemKernel.runArr k … J` | `k.runArrHost c … J` | `F.runArrE r … J` |
| `StoreKernelP.run k …` | `k.runHost c …` | |
| `StoreKernelP.runInPlace k …` | `k.runInPlaceHost c …` | |

The output of a per-element launch starts as a tensor of zeros, as in `ElemKernel.runFlat`.

The theorems (each is the launch of the first column, through any instance of `KernelOps`) are in
`Host/FrontLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The store kernel on tensors, compiled**: `StoreKernel.run` with the compiled code of its kernel. -/
@[inline] def StoreKernel.runHost (k : StoreKernel) (c : Host.Code k.toKernel R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  c.run params ins n.dims init (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place of a store kernel, compiled**: `StoreKernel.runInPlace` with the compiled code of its
kernel. -/
@[inline] def StoreKernel.runInPlaceHost (k : StoreKernel) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  c.runInPlace params ins n.dims j
    (StoreKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernel.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

/-- **The launch of a per-element kernel, compiled**, the flat storage of its output: `ElemKernel.runFlat` with
the compiled code of its kernel. -/
@[inline] def ElemKernel.runFlatHost {out : Ty} (k : ElemKernel out) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) :
    Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  c.run params ins gdims Host.Compiled.zeroT
    (ElemKernel.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) gdims _)

/-- **The launch of a per-element kernel of reals over an index type, compiled**: `ElemKernel.run` with the
compiled code of its kernel. -/
@[inline] def ElemKernel.runHost (k : ElemKernel .real) (c : Host.Code k.toKernel R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : Tensor R J :=
  (k.runFlatHost c params ins sh.toList).reindex (J := J) (by
    show axesSize sh.toList * 1 = nJ
    rw [Nat.mul_one, Lemmas.axesSize_shape J])

/-- **The launch of a per-element kernel of small arrays over an index type, compiled**: `ElemKernel.runArr` with
the compiled code of its kernel. -/
@[inline] def ElemKernel.runArrHost {r : Rank} {s : Shape r} (k : ElemKernel (.arr s)) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor (SmallTensor R s) J :=
  Tensor.ofFlat ((k.runFlatHost c params ins sh.toList).reindex (J := Fin (nJ * s.numel)) (by
    show axesSize sh.toList * s.numel = nJ * s.numel
    rw [Lemmas.axesSize_shape J]))

namespace Host.Family

/-- **The launch of the member `r` of a family of store kernels**: `StoreKernel.run (fam r)`, compiled if the
table has the member. -/
@[inline] def runS {fam : Nat → StoreKernel} (F : Family (fun r => (fam r).toKernel) R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (n : Grid) {m : Nat}
    (init : Tensor R (Fin m)) (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) n m) :
    Tensor R (Fin m) :=
  F.run r params ins n.dims init
    (StoreKernel.Lemmas.independent_toKernel (fam r) params (Ins.views (fam r).sig.bufs ins) n m h)

/-- **The update in place of the member `r` of a family of store kernels**: `StoreKernel.runInPlace (fam r)`,
compiled if the table has the member. -/
@[inline] def runInPlaceS {fam : Nat → StoreKernel} (F : Family (fun r => (fam r).toKernel) R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (n : Grid)
    (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) n (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  F.runInPlace r params ins n.dims j
    (StoreKernel.Lemmas.independent_toKernel (fam r) params (Ins.views (fam r).sig.bufs ins) n _ h)
    (StoreKernel.Lemmas.inPlace_toKernel (fam r) params (Ins.views (fam r).sig.bufs ins) n _ _ h hs)

/-- **The launch of the member `r` of a family of per-element kernels**, the flat storage of its output:
`ElemKernel.runFlat (fam r)`, compiled if the table has the member. -/
@[inline] def runFlatE {out : Ty} {fam : Nat → ElemKernel out} (F : Family (fun r => (fam r).toKernel) R)
    (r : Nat) (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) :
    Tensor R (Fin (axesSize gdims * out.outWidth)) :=
  F.run r params ins gdims Host.Compiled.zeroT
    (ElemKernel.Lemmas.independent_toKernel (fam r) params (Ins.views (fam r).sig.bufs ins) gdims _)

/-- **The launch of the member `r` of a family of per-element kernels of reals over an index type**:
`ElemKernel.run (fam r)`, compiled if the table has the member. -/
@[inline] def runE {fam : Nat → ElemKernel .real} (F : Family (fun r => (fam r).toKernel) R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ]
    {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] : Tensor R J :=
  (F.runFlatE r params ins sh.toList).reindex (J := J) (by
    show axesSize sh.toList * 1 = nJ
    rw [Nat.mul_one, Lemmas.axesSize_shape J])

/-- **The launch of the member `i` of a family of per-element kernels of small arrays over an index type**:
`ElemKernel.runArr (fam i)`, compiled if the table has the member. -/
@[inline] def runArrE {r : Rank} {s : Shape r} {fam : Nat → ElemKernel (.arr s)}
    (F : Family (fun i => (fam i).toKernel) R) (i : Nat) (params : Env R (fam i).sig.params)
    (ins : Ins R (fam i).sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : Tensor (SmallTensor R s) J :=
  Tensor.ofFlat ((F.runFlatE i params ins sh.toList).reindex (J := Fin (nJ * s.numel)) (by
    show axesSize sh.toList * s.numel = nJ * s.numel
    rw [Lemmas.axesSize_shape J]))

end Host.Family

/-! ### Store kernels with a prelude

A store kernel with a prelude (`StoreKernelP`, `Run/StoreKernelP.lean`) runs through its kernel
(`StoreKernelP.toKernel`); `@[kernel_extern]` is given on a constant that is that kernel
(`def gerRowsK : Kernel := gerRows.toKernel`). -/

/-- **The store kernel with a prelude on tensors, compiled**: `StoreKernelP.run` with the compiled code of its
kernel. -/
@[inline] def StoreKernelP.runHost (k : StoreKernelP) (c : Host.Code k.toKernel R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (n : Grid) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) n m) : Tensor R (Fin m) :=
  c.run params ins n.dims init (StoreKernelP.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n m h)

/-- **An update in place of a store kernel with a prelude, compiled**: `StoreKernelP.runInPlace` with the compiled
code of its kernel. -/
@[inline] def StoreKernelP.runInPlaceHost (k : StoreKernelP) (c : Host.Code k.toKernel R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    Tensor R (Fin (ins.get j).size) :=
  c.runInPlace params ins n.dims j
    (StoreKernelP.Lemmas.independent_toKernel k params (Ins.views k.sig.bufs ins) n _ h)
    (StoreKernelP.Lemmas.inPlace_toKernel k params (Ins.views k.sig.bufs ins) n _ _ h hs)

end NumLean.KernelLang
