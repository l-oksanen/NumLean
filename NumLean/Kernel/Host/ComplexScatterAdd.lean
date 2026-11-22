module

public import NumLean.Kernel.Complex.Repr
public import NumLean.Kernel.Host.ScatterAdd

/-!
# The ordered scatter-add of complex scalars, by the real one on their parts

A tensor of `n` complex scalars is stored as the `2 n` reals of their parts (`Cx.flatPairs`, the same bytes on
`Buffer`, `Kernel/Complex/Repr.lean`). The complex scatter-add adds parts to parts, so it is two real scatter-adds
on that storage:

* `Cx.partMap n k`: the positions `k, k + 2, …` of the `2 n` reals (`k = 0`: the real parts, `k = 1`: the imaginary
  parts); `Cx.partLayout l k`: a layout of complex entries read on the reals of the part `k`;
* `Cx.scatterAddVia scat src srcMap dst dstMap`: the real scatter-add `scat` of the real parts, then of the
  imaginary parts, on the flat storages. With a `scat` that is `Vector.tensorScatterAdd` on the `Vector`s, it is
  the complex `Vector.tensorScatterAdd` (`Cx.Lemmas.toVector_scatterAddVia`, `Host/ComplexScatterAddLemmas.lean`):
  every destination receives the parts of its contributions in the order of the indices, and complex addition
  adds parts (`ComplexPairArith`);
* `Host.Cx.tensorScatterAddOpsAuto32`, `tensorScatterAddOpsAuto64`: the structures for `Complex32`, `Complex64`:
  `scatterAddVia` of the real dispatch `Host.scatterAddAuto` of `Float32`, `Float64` (the compiled ordered
  scatter-add where it serves, NumLean's loop otherwise). They are the code of the instances
  `instTensorScatterAddOpsBufferComplex32`, `…Complex64` (`Host/ScatterAddCode.lean`).

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx

/-- The positions `k + 2 j` of `2 n` reals, for `j < n` and `k < 2`: the part `k` of `n` complex scalars. -/
def partMap (n k : Nat) (hk : k < 2) : FinHTupleMap h(n) h(n * 2) where
  toHTupleMap := ⟨h(k), h(h(2))⟩
  inBounds := by
    intro i hi
    cases i with | leaf i =>
    simp only [HTuple.Lemmas.elementwiseLT_leaf] at hi ⊢
    simp [HTupleMap.eval, HTuple.dot, HTuple.dotWith]
    omega

/-- A layout of complex entries read on the reals of the part `k` of their storage. -/
def partLayout {q : Rank} {shape : Shape q} {n : Nat} (l : Layout shape h(n)) (k : Nat) (hk : k < 2) :
    Layout shape h(n * 2) :=
  (partMap n k hk).comp l

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  {q : Rank} {shape : Shape q}

/-- **The complex scatter-add by a real one**: `scat` of the real parts, then `scat` of the imaginary parts, on the
flat storages of the parts. -/
@[inline] def scatterAddVia
    (scat : {m n : Nat} → R^[n] → Layout shape h(n) → R^[m] → Layout shape h(m) → R^[m]) {m n : Nat}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m)) :
    Tensor K (Fin m) :=
  let s := flatPairs (R := R) src
  let d0 := scat s (partLayout srcMap 0 (by decide)) (flatPairs (R := R) dst) (partLayout dstMap 0 (by decide))
  ofFlatPairs (scat s (partLayout srcMap 1 (by decide)) d0 (partLayout dstMap 1 (by decide)))

end Cx

namespace Host.Cx

/-- **The ordered scatter-add of `Complex32` on `Buffer Complex32`**: the real dispatch of `Float32` on the parts.
The code of the instance `instTensorScatterAddOpsBufferComplex32` (`Host/ScatterAddCode.lean`). -/
@[instance_reducible] def tensorScatterAddOpsAuto32 : TensorScatterAddOps (Buffer Complex32) Complex32 where
  tensorScatterAdd src srcMap dst dstMap :=
    KernelLang.Cx.scatterAddVia (R := Float32) (Rs := Buffer Float32)
      (fun s sm d dm => scatterAddAuto scatterRedN.host32 scatterAddThreshold32 s sm d dm) src srcMap dst dstMap

/-- **The ordered scatter-add of `Complex64` on `Buffer Complex64`**: the real dispatch of `Float64` on the parts.
The code of the instance `instTensorScatterAddOpsBufferComplex64` (`Host/ScatterAddCode.lean`). -/
@[instance_reducible] def tensorScatterAddOpsAuto64 : TensorScatterAddOps (Buffer Complex64) Complex64 where
  tensorScatterAdd src srcMap dst dstMap :=
    KernelLang.Cx.scatterAddVia (R := Float64) (Rs := Buffer Float64)
      (fun s sm d dm => scatterAddAuto scatterRedN.host64 scatterAddThreshold64 s sm d dm) src srcMap dst dstMap

end Host.Cx

end NumLean.KernelLang
