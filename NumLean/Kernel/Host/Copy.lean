module

public import NumLean.Interface.Host.TensorType
public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Host.Lib.Copy
public import NumLean.Kernel.Ops.CopyLemmas

/-!
# `TensorType` of the host: `copySlice` by the compiled launch

`TensorType` (`NumLean/Interface/TensorType.lean`) moves data, so its laws are exact and every implementation has
the same result. Here:

* `Host.Ops.copySliceWith F src srcMap dst dstMap hdst g hg l hl`: `Ops.copySliceR` (`Ops/Copy.lean`, one launch in
  place of `copyN`) with the compiled members `F` (`copyN.host32`, `copyN.host64`), on the grid `g` and the list `l`
  of the integers of the launch, computed once;
* `Host.Ops.copySliceC F`: the same, the axes normalised once;
* `Host.copySliceAuto F thr`: **the dispatch of `copySlice`**: NumLean's loop (`ArrayType.copySlice`: one `memcpy`
  when both layouts are contiguous, a strided walk otherwise) under the interpreter of Lean, below `thr` entries
  and when the normalised axes of the two layouts are one axis (NumLean's `memcpy` or strided loop is as fast or
  faster); the compiled launch otherwise;

The structures `TensorType (Buffer R)` that use it are in `Host/CopyAuto.lean`; the theorems (the launch is
`Ops.copySliceR`, the dispatch is NumLean's loop) are in `Host/CopyLemmas.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor KernelLang.Ops

variable {q : Rank} {shape : Shape q}

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The launch of `copySliceR` on the grid `g` and the integers `l` of the two layouts. -/
@[specialize] def Ops.copySliceWith (F : Family (fun r => (copyN r).toKernel) R) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) (g : Grid)
    (hg : g = axpyGrid srcMap dstMap) (l : List Int) (hl : (fun j => l.getD j 0) = axpyInts srcMap dstMap) : R^[m] :=
  F.runInPlaceS g.dims.length (Env.intsL l _) (AnyBuf.ofTensor dst, (AnyBuf.ofTensor src, ())) g .here
    (by
      subst hg
      rw [Ops.Lemmas.intsL_eq, hl]
      exact Update.Lemmas.copyN_independent _ _ _ _ _ m (KernelLang.Ops.Lemmas.axpy_posY_inj srcMap dstMap hdst))
    (by
      subst hg
      rw [Ops.Lemmas.intsL_eq, hl]
      exact Update.Lemmas.copyN_inPlace _ _ _ _ _ m)

/-- **`copySliceR` compiled**: the axes of the two layouts normalised once. -/
@[specialize] def Ops.copySliceC (F : Family (fun r => (copyN r).toKernel) R) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) : R^[m] :=
  let ax := axpyAxes srcMap dstMap
  Ops.copySliceWith F src srcMap dst dstMap hdst (gridOf shape.numel ax (axpyGrid srcMap dstMap).n_eq) rfl
    ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) rfl

/-- **The `copySlice` of the host**: NumLean's loop under the interpreter of Lean, below `thr` entries and when the
normalised axes of the two layouts are one axis (two contiguous layouts: one `memcpy`; a strided vector: NumLean's
strided loop is as fast); the compiled launch otherwise (a transpose, a block of a matrix: 2 to 8 times NumLean's
loop, `ai/notes/kernel_host_benchmarks.md`). Equal to NumLean's loop (`Host.Lemmas.copySliceAuto_eq`). -/
@[inline] def copySliceAuto (F : Family (fun r => (copyN r).toKernel) R) (thr : Nat) {n m : Nat} (src : R^[n])
    (srcMap : Layout shape h(n)) (dst : R^[m]) (dstMap : Layout shape h(m)) (hdst : dstMap.Injective) : R^[m] :=
  if !nativeCode || shape.numel < thr then ArrayType.copySlice src srcMap dst dstMap hdst
  else
    let ax := axpyAxes srcMap dstMap
    if ax.length < 2 then ArrayType.copySlice src srcMap dst dstMap hdst
    else
      Ops.copySliceWith F src srcMap dst dstMap hdst (Ops.gridOf shape.numel ax (axpyGrid srcMap dstMap).n_eq) rfl
        ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) rfl

end NumLean.KernelLang.Host
