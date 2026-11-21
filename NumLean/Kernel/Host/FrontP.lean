module

public import NumLean.Kernel.Host.Family
public import NumLean.Kernel.Run.StoreKernelP.Run

/-!
# Compiled launches of store kernels with a prelude

A store kernel with a prelude (`StoreKernelP`, `Run/StoreKernelP.lean`) runs through its kernel
(`StoreKernelP.toKernel`). `@[kernel_extern]` is given on a constant that is that kernel
(`def gerRowsK : Kernel := gerRows.toKernel`), and declares its compiled code `Host.Code k.toKernel R`. Here are
the launches with that code, with the arguments of the launches of `Run/StoreKernelP/Run.lean`:

| the launch through `KernelOps` | with the compiled code `c` of its kernel |
|---|---|
| `StoreKernelP.run k …` | `k.runHost c …` |
| `StoreKernelP.runInPlace k …` | `k.runInPlaceHost c …` |

The theorems (each is the launch of the first column, through any instance of `KernelOps`) are in
`Host/FrontPLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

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
