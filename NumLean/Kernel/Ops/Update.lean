module

public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.ScatterNLemmas
public import NumLean.Kernel.Lib.ScatterOpNLemmas
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# `tensorScal`, `tensorMul` and `tensorAxpySelf` through NumLean's layouts of any rank

`scatterOp op c P C cmap hc`: one launch of `scatterOpN op` over the normalised axes of the injective layout
`cmap : Layout shape h(cn)`, in place: the entry of `C` at the position of the index `t` becomes
`op.eval c C[cmap t] P[t]`, where `P` is a row-major operand.

* `scalR a xs xmap hx` (`tensorScal`): `xs[xmap t] := a * xs[xmap t]`;
* `mulR xs xmap ys ymap hy` (`tensorMul`): `ys[ymap t] := ys[ymap t] * xs[xmap t]`, the operand read through its
  layout;
* `axpySelfR a data src dst hd` (`tensorAxpySelf`): `data[dst t] := a * data[src t] + data[dst t]`, the source
  gathered first, so the update reads the old contents whatever the two layouts.

The theorems are in `Ops/UpdateLemmas.lean`, proved in `Ops/Internal/Update.lean`: every entry of `scatterOp` and of
`mulR` in every model (`Lemmas.getElem_scatterOp`, `Lemmas.getElem_mulR`), and over `ℝ` the three operations are
NumLean's (`Lemmas.scalR_eq_tensorScal`, `Lemmas.mulR_eq_tensorMul`, `Lemmas.axpySelfR_eq_tensorAxpySelf`).

No theorem is kept here: the proofs the launches take are `Layout.Lemmas.posN_ints0_inj`
(`Lib/ScatterNLemmas.lean`) and `Lemmas.axpy_posY_inj` (`Ops/Axpy.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor


variable {q : Rank} {shape : Shape q}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An update of the entries of a destination layout from a row-major operand**, in place. -/
def scatterOp {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  (scatterOpK op (Layout.grid1 cmap).dims.length).runInPlaceWith (scatterOpK.built op _) rfl (c, Env.ints (Layout.ints0 cmap) _)
    (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) (Layout.grid1 cmap) .here
    (Update.Lemmas.scatterOpN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterOpN_inPlace op _ c _ _ _ _ cn)

/-- **`xs[xmap t] := a * xs[xmap t]`**: what NumLean's `tensorScal` takes. -/
def scalR {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  scatterOp .scal a (Tensor.ofFn (fun _ => 0) : R^[1]) xs xmap hx

/-- **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**: what NumLean's `tensorMul` takes. One launch of `scatterOp2N .mul`
over the normalised axes of the shape for both layouts (those of `axpyR`): the operand is read through its
layout. -/
def mulR {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : R^[m] :=
  (mulK (axpyGrid xmap ymap).dims.length).runInPlaceWith (mulK.built _) rfl ((0 : R), Env.ints (axpyInts xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hy))
    (Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- **`data[dst t] := a * data[src t] + data[dst t]`**: what NumLean's `tensorAxpySelf` takes. The source is
gathered first: the update reads the old contents (the disjointness of the layouts is not used). -/
def axpySelfR {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) : R^[n] :=
  scatterOp .axpy a (Layout.gather data srcMap) data dstMap hd

end

end NumLean.KernelLang.Ops
