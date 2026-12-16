/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.UpdateImpl
public import NumLean.Kernel.Complex.LibLemmas
public import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.Launch

/-!
# Complex operations through NumLean's layouts of any rank: updates in place

The complex counterparts of `Ops.axpy`, `Ops.mul` and `Ops.scal` (`Ops/Update.lean`), on tensors of a complex
scalar `K` over its real scalar `R` (`[RCOps R K]`), through the correspondence of `Complex/Repr.lean`: the tensor
is handed to the kernel as a buffer of `real[2]` on the same storage (`PairStorage`), and the result is the same
storage read as complex scalars again. Each is **one launch of `cupdN op`** (`Complex/Lib.lean`).

* `cupdFlat op a P xmap ys ymap hy`: `ys[ymap t] := op(a, ys[ymap t], P[xmap t])` on the flat storage `ys` of `m`
  complex entries, in place; `P` is a buffer of `real[2]`. The launch is of the kernel object `cupdN.built`, over
  the normalised axes of the shape for the two layouts (those of the real `Ops.axpy`: `Layout.grid2`,
  `Layout.ints2`);
* `cupd op a P xmap ys ymap hy`: the same on a complex tensor `ys : K^[m]`;
* `caxpy a xs xmap ys ymap hy`: `ys[ymap t] := ys[ymap t] + a * xs[xmap t]`, the arguments of NumLean's
  `tensorAxpy`;
* `cmul xs xmap ys ymap hy`: `ys[ymap t] := ys[ymap t] * xs[xmap t]`, the arguments of `tensorMul`;
* `cscal a xs xmap hx`: `xs[xmap t] := a * xs[xmap t]`, the arguments of `tensorScal`.

The theorems are in `Complex/OpsLemmas.lean`, proved in `Complex/Internal/Ops.lean`: every entry of the results
in every model, and the equalities with NumLean's `TensorRingOps` methods for every complex scalar that computes
on pairs (`ComplexPairArith`: `Complex64`, `Complex32`, `ℂ`).

Proof obligation kept here: the `@[csimp]` equation `Ops.Lemmas.cupdFlat_eq_cupdImpl` (in compiled code the axes are normalised
once, `Complex/Internal/UpdateImpl.lean`). The proofs the launches take are `Cx.Lemmas.cupdN_independent`, `Cx.Lemmas.cupdN_inPlace`
(`Complex/LibLemmas.lean`) and `Layout.Lemmas.posN_ints2_y_inj` (`Lib/Update/LayoutLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}

section Flat

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `ys[ymap t] := op(a, ys[ymap t], P[xmap t])` on complex entries, in place: one launch of `cupdN op` over
the normalised axes of the shape for the two layouts. `ys` is the flat storage of `m` complex entries, `P` a
buffer of `real[2]` (of any length: an entry outside it reads as zero; `scal` does not read it). -/
@[jit_unfold]
def cupdFlat (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2)) (P : Tensor (SmallTensor R h(2)) (Fin k))
    (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2))) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    Tensor R (Fin (m * 2)) :=
  (cupdN op (Layout.grid2 xmap ymap).dims.length).runInPlace (K := cupdN.built op (Layout.grid2 xmap ymap).dims.length)
    (a, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) (Layout.grid2 xmap ymap) .here
    (Cx.Lemmas.cupdN_independent op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2) (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (Cx.Lemmas.cupdN_inPlace op _ a _ _ _ (Layout.grid2 xmap ymap) (m * 2))

/-- The compiled code of `cupdFlat` is `Internal.cupdImpl`: the same launch, the axes normalised once. -/
@[csimp] theorem Lemmas.cupdFlat_eq_cupdImpl : @cupdFlat = @Internal.cupdImpl := by
  funext q shape R Rs _ Rt _ _ _ _ op n m k a P xmap ys ymap hymap
  exact (Internal.cupdImpl_eq op a P xmap ys ymap hymap).symm

end Flat

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- `ys[ymap t] := op(a, ys[ymap t], P[xmap t])` on a complex tensor, in place: the storage of `ys` is read
as pairs, updated by one launch (`cupdFlat`), and read as complex scalars again. -/
@[jit_unfold]
def cupd (op : Cx.Op) {n m k : Nat} (a : K) (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  Cx.ofFlatPairs (cupdFlat op (Cx.toPair a) P xmap (Cx.flatPairs ys) ymap hymap)

/-- `y := y + a x` on complex tensors through two layouts of any shape, in place: what NumLean's
`tensorAxpy` takes. One launch. -/
@[jit_unfold]
def caxpy {n m : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupd .axpy a (Cx.toPairs xs) xmap ys ymap hymap

/-- `ys[ymap t] := ys[ymap t] * xs[xmap t]` on complex tensors, in place: what NumLean's `tensorMul` takes.
One launch. -/
@[jit_unfold]
def cmul {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : Tensor K (Fin m) :=
  cupd .mul (RCOps.make 0 0) (Cx.toPairs xs) xmap ys ymap hymap

/-- `xs[xmap t] := a * xs[xmap t]` on a complex tensor, in place: what NumLean's `tensorScal` takes. One
launch; the operand of the kernel is a placeholder that is not read. -/
@[jit_unfold]
def cscal {n : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hxmap : xmap.Injective) :
    Tensor K (Fin n) :=
  cupd .scal a (Tensor.replicate 0 : Tensor (SmallTensor R h(2)) (Fin 1)) xmap xs xmap hxmap

end NumLean.KernelLang.Ops
