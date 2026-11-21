module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Index.HTuple.RangeLemmas

/-!
# The width of an element type

The number of scalars of an element in the flat storage of an output (`Ty.outWidth`, `IR/ElemKernel.lean`), by
type, in the namespace `Ty.Lemmas`:

* `outWidth_vec` (`@[simp]`): a vector `real[n]` takes `n` scalars. With it and `HTuple.Lemmas.numel_leaf`
  (`@[simp]`: `(h(n)).numel = n`, `Index/HTuple/RangeLemmas.lean`, which this file imports), `simp` turns the
  sizes `axesSize gdims * (Ty.vec n).outWidth` and `(h(n)).numel` of the storage of a launch of small vectors
  (`ElemKernel.runFlat`) into `axesSize gdims * n` and `n`;
* `outWidth_real`, `outWidth_arr`: a real takes one scalar, a small array `s.numel` (not `@[simp]`: proofs unfold
  `Ty.outWidth`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- A real takes one scalar. -/
theorem Ty.Lemmas.outWidth_real : Ty.outWidth .real = 1 := rfl

/-- A small array of reals takes as many scalars as it has components. -/
theorem Ty.Lemmas.outWidth_arr {r : Rank} (s : Shape r) : Ty.outWidth (.arr s) = s.numel := rfl

/-- **A vector `real[n]` takes `n` scalars.** -/
@[simp] theorem Ty.Lemmas.outWidth_vec (n : Nat) : Ty.outWidth (.vec n) = n := rfl

end NumLean.KernelLang
