module

public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.AxpySelf

/-!
# `tensorAxpySelf` as one compiled launch in place

`Host.Ops.axpySelfD F a data srcMap dstMap hd h` is `Ops.axpySelfD` (`Ops/AxpySelf.lean`) with the compiled
launch: `data[dst t] := a * data[src t] + data[dst t]` by **one launch in place** of the family `axpySelfN`,
whose compiled members are `F` (`axpySelfN.host32`, `axpySelfN.host64` of `Host/Lib/AxpySelf.lean`). Nothing is
gathered, and when nothing else holds `data` nothing is copied.

As in `Host.Ops.axpyR`, the numbers of the launch are computed once (`axpySelfWith` takes the grid and the list
of the integers, `Env.intsL`), and for a shape of one axis of an extent other than `1` they are taken from the
layouts without normalising (`leafStride`, `Lemmas.grid2_leaf`, `Lemmas.ints2_leaf` of `Host/Ops.lean`).

The theorems are in `Host/AxpySelfLemmas.lean`: `Host.Ops.Lemmas.axpySelfD_eq`, the compiled form is
`Ops.axpySelfR` (and `Ops.axpySelfD`) through any instance of `KernelOps R`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-- The launch of `axpySelfD` on the grid `g` and the integers `l` of the two layouts. -/
@[specialize] def axpySelfWith (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range)
    (g : Grid) (hg : g = axpyGrid srcMap dstMap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts srcMap dstMap) : R^[n] :=
  F.runInPlaceS g.dims.length (a, Env.intsL l _) (AnyBuf.ofTensor data, ()) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.axpySelfN_independent _ a _ _ _ n (Ops.Lemmas.axpy_posY_inj srcMap dstMap hd))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.axpySelfN_inPlace _ a _ _ _ n (Ops.Lemmas.axpySelf_disj srcMap dstMap h))

/-- `Ops.axpySelfD` with the compiled launch: **`data[dst t] := a * data[src t] + data[dst t]` through two
disjoint layouts of any shape**, one launch in place, nothing gathered. The axes are normalised once, and not at
all for a shape of one axis. It is `Ops.axpySelfR` (`Lemmas.axpySelfD_eq`). -/
@[specialize] def axpySelfD (F : Family (fun r => (axpySelfN r).toKernel) R) {n : Nat} (a : R) (data : R^[n])
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) :
    R^[n] :=
  match q, shape, srcMap, dstMap, hd, h with
  | _, .leaf e, srcMap, dstMap, hd, h =>
    if he : e = 1 then
      axpySelfWith F a data srcMap dstMap hd h (axpyGrid srcMap dstMap) rfl
        ((Layout.offZ srcMap :: Axes.strides (axpyAxes srcMap dstMap) 0) ++
          (Layout.offZ dstMap :: Axes.strides (axpyAxes srcMap dstMap) 1)) rfl
    else
      axpySelfWith F a data srcMap dstMap hd h ⟨e, [e], rfl⟩ (Lemmas.grid2_leaf srcMap dstMap he)
        [Layout.offZ srcMap, leafStride srcMap, Layout.offZ dstMap, leafStride dstMap]
        (Lemmas.ints2_leaf srcMap dstMap he)
  | _, shape, srcMap, dstMap, hd, h =>
    let ax := axpyAxes srcMap dstMap
    axpySelfWith F a data srcMap dstMap hd h (gridOf shape.numel ax (axpyGrid srcMap dstMap).n_eq) rfl
      ((Layout.offZ srcMap :: Axes.strides ax 0) ++ (Layout.offZ dstMap :: Axes.strides ax 1)) rfl

end NumLean.KernelLang.Host.Ops
