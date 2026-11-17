module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Storage.IndexArray
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.Gather.Spec

/-!
# `Tensor.Internal.gatherAt`: the dispatch of the gather kernel

`gatherAt xs idx h` is the tensor of the entries `xs[idx[k]]`. Its meaning is the cold formula
`gatherAtFormula` (`Tensor.ofFn` of the entries), and its code is the template of `Dispatch.lean`:

* one `withStorage` on the storage of the indices, whose function is one call of `gatherAtArray`, at the
  entry type of the storage: `UInt32`, `UInt64` and `Nat` all run the one generic kernel
  `Gather.Internal.gatherKernel`, built like NumLean's `copyGatherImpl` (one `ArrayType.ofFnBlocks`, the block
  `k` starting at `idx[k] * nX`, its components read with `uget`);
* `gatherAtArray` runs the kernel and falls back to the formula where it gives `none` (a size or a product
  that does not fit a `USize`): `match gatherKernel … with | some t => t | none => gatherAtFormula …`. The
  bound of the entries that the kernel needs comes from `h` through the link of the store to `idx`, so no
  proof by assumption is used. On the store of `idx` its `some` result is the formula (`getElem_gatherKernel`), so
  `gatherAtArray_eq`, and by `withStorage_eq` `gatherAt_eq`.

NumLean's `Tensor.gather` is not used for the 64-bit storage: it takes a `LookupMap` (a `Buffer UInt64`), and its
body `copyGatherImpl` is itself an `implemented_by` with an assumed bound inside NumLean, so it cannot be the code
of a definition whose meaning is a theorem here.
-/

@[expose] public section

namespace NumLean

namespace Tensor

namespace Internal

open IndexInteger IndexArray.Internal

variable {X : Type} {Ks : Type} {K : Type} {nX n m : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

/-- The meaning of `gatherAt`: the entries `xs[idx[k]]`. The cold branch of the size rule and the fallback of
the kernel. -/
@[noinline] def gatherAtFormula (xs : Tensor X (Fin n)) (idx : IndexArray m) (h : idx.Bounded n) :
    Tensor X (Fin m) :=
  Tensor.ofFn fun k : Fin m => xs[(⟨idx[k], h k⟩ : Fin n)]

variable {ι : Type} [IndexInteger ι]

/-- The gather kernel on the store `s` of `idx`, as a tensor; the formula where the kernel gives `none`. -/
@[specialize] def gatherAtArray (xs : Tensor X (Fin n)) (idx : IndexArray m) (h : idx.Bounded n)
    (s : Store ι) (hs : size s = m) (hlx : Quot.mk _ (wrap s hs) = idx) : Tensor X (Fin m) :=
  match Gather.Internal.gatherKernel s hs xs (toNat_uget_lt_of_entry_lt hlx h) with
  | some t => t
  | none => gatherAtFormula xs idx h

/-- On the store of `idx`, `gatherAtArray` is the formula. -/
theorem gatherAtArray_eq (xs : Tensor X (Fin n)) (idx : IndexArray m) (h : idx.Bounded n)
    (s : Store ι) (hs : size s = m) (hlx : Quot.mk _ (wrap s hs) = idx) :
    gatherAtArray xs idx h s hs hlx = gatherAtFormula xs idx h := by
  unfold gatherAtArray
  split
  · rename_i t ht
    have hm := (Gather.Internal.fit_of_gatherKernel_eq_some s hs xs _ ht).2.2.1
    apply Tensor.ext
    intro k
    rw [Gather.Internal.getElem_gatherKernel s hs xs _ ht k, gatherAtFormula, Tensor.getElem_ofFn]
    congr 1
    apply Fin.ext
    exact (entry_eq_toNat_uget hlx (hs ▸ hm) k).symm
  · rfl

/-- The tensor of the entries `xs[idx[k]]`: the size rule and one match on the storage of `idx`, whose branch
runs `gatherAtArray`. The function passed to `withStorage` is one call. `Tensor.gatherAt` is this
definition. -/
@[inline] def gatherAt (xs : Tensor X (Fin n)) (idx : IndexArray m) (h : idx.Bounded n) :
    Tensor X (Fin m) :=
  withStorage idx (fun _ => gatherAtFormula xs idx h)
    (fun s hs _ hlx => gatherAtArray xs idx h s hs hlx)
    (fun s hs _ hlx => gatherAtArray_eq xs idx h s hs hlx)

/-- `gatherAt` is its formula. -/
theorem gatherAt_eq (xs : Tensor X (Fin n)) (idx : IndexArray m) (h : idx.Bounded n) :
    gatherAt xs idx h = gatherAtFormula xs idx h :=
  withStorage_eq _ _ _ _

/-- Entry `k` of `gatherAt` is `xs[idx[k]]`. -/
theorem getElem_gatherAt (xs : Tensor X (Fin n)) (idx : IndexArray m) (h : idx.Bounded n) (k : Fin m) :
    (gatherAt xs idx h)[k] = xs[(⟨idx[k], h k⟩ : Fin n)] := by
  rw [gatherAt_eq, gatherAtFormula]
  exact Tensor.getElem_ofFn _ _

end Internal

end Tensor

end NumLean
