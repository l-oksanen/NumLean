module

public import NumLean.Kernel.Lib.MapLemmas
public import NumLean.Kernel.Run.ElemKernel

/-!
# Element-wise maps of tensors by the kernel of their tree

`mapK k params xs`: the entries of `xs` replaced by the tree `k` (`MapExpr K 1 nparam`) at them, **one launch in
place** of `k.elemKernel` (`Lib/Map.lean`): the work item `g` reads `xs[g]` and stores the tree at it into the same
entry. `zipK k params xs ys`: the same for a tree of two inputs, `xs[g]` and `ys[g]` (the second operand read, the
first one updated), as `TensorKernelOps.tensorZip`.

The theorems are in `Ops/MapLemmas.lean`, proved in `Ops/Internal/Map.lean`: every entry is `k.eval` of the entries,
so **`f` of them when `IsMap₁ k params f`** (`IsMap₂`): the result `TensorKernelOps` promises, in every model
(`Ops.Lemmas.toVector_mapK`, `toVector_zipK`).

No theorem is kept here: the proof the launches take is `MapExpr.Lemmas.elemKernel_inPlace`
(`Lib/MapLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **`xs[g] := k(xs[g])` for every entry**, one launch in place of the kernel of the tree `k`. -/
def mapK {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n]) : R^[n] :=
  k.elemKernel.runInPlace (k.kernelParams params) (AnyBuf.ofTensor xs, ()) .here
    (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

/-- **`xs[g] := k(xs[g], ys[g])` for every entry**, one launch in place of the kernel of the tree `k`. -/
def zipK {nparam n : Nat} (k : MapExpr R 2 nparam) (params : Fin nparam → R) (xs ys : R^[n]) : R^[n] :=
  k.elemKernel.runInPlace (k.kernelParams params) (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) .here
    (MapExpr.Lemmas.elemKernel_inPlace _ _ _ _ _ _)

end NumLean.KernelLang.Ops
