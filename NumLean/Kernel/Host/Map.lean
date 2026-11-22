module

public import NumLean.Kernel.Host.Family
public import NumLean.Kernel.Ops.Map

/-!
# Element-wise maps by the compiled kernel of their tree

`Host.mapK t params c xs`, `Host.zipK t params c xs ys`: `Ops.mapK`, `Ops.zipK` (`Ops/Map.lean`) with the compiled
code `c` of the kernel of the tree `t` (`MapExpr.elemKernel t`). A tree is data of the call, so its compiled code
exists only where the tree is a constant that `@[kernel_extern]` compiled:

```
def t : MapExpr Float64 1 0 := .add (.mul (.var 0) (.lit 2.5)) (.lit 1.0)
@[kernel_extern] def tK : ElemKernel .real := t.elemKernel
… Host.mapK t ![] tK.host64 xs …
```

Then the result is `xs.toVector.map f` for any `f` the tree computes (`Host.Lemmas.toVector_mapK`,
`Host/MapLemmas.lean`): the law of `TensorKernelOps.tensorMap` on a tensor read whole. On the host this is 5 to 13
times NumLean's loop for arithmetic maps of 10^4 to 10^6 entries, the same for maps bound by `exp`
(`ai/notes/kernel_host_benchmarks.md`). The instance `TensorKernelOps` cannot run it by itself: its methods receive
the tree as a value, for which no compiled code exists.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **`xs[g] := t(xs[g])` for every entry**, by the compiled code `c` of the kernel of the tree `t`, in place. -/
@[inline] def mapK {nparam n : Nat} (t : MapExpr R 1 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs : R^[n]) : R^[n] :=
  c.runInPlace (t.kernelParams params) (AnyBuf.ofTensor xs, ()) [n] .here
    (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

/-- **`xs[g] := t(xs[g], ys[g])` for every entry**, by the compiled code `c` of the kernel of the tree `t`, in place
in `xs`. -/
@[inline] def zipK {nparam n : Nat} (t : MapExpr R 2 nparam) (params : Fin nparam → R)
    (c : Code t.elemKernel.toKernel R) (xs ys : R^[n]) : R^[n] :=
  c.runInPlace (t.kernelParams params) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [n] .here
    (ElemKernel.Lemmas.independent_toKernel _ _ _ _ _) (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

end NumLean.KernelLang.Host
