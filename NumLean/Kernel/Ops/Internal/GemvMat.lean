module

public import NumLean.Kernel.Lib.GatherLemmas
public import NumLean.Kernel.Ops.GemvMat
public import NumLean.Kernel.Ops.Internal.ReduceChunk

/-!
# The matrix-vector product of a matrix through any layout: the proofs

The proofs of the theorems of `Ops/GemvMatLemmas.lean` that are long.

* `Layout.Internal.mat_pos`, `vec_pos`: the entry a layout of a matrix (of a vector) sends an index to, by its
  offset and strides;
* `Ops.Internal.getElem_gemvRowsMat`: the row `i` of `gemvRowsMat`, in every model: the halving tree over the
  lanes `Reduce.matLane`;
* `Ops.Internal.gemvRowsMat_eq`: `gemvRowsMat` is `gemvRowsC`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The entry of the layout of a matrix**: the index `(i, k)` is at `offset + i * matAR + k * matAC`. -/
theorem Layout.Internal.mat_pos {I K m : Nat} (l : Layout (.prod (.leaf I) (.leaf K)) h(m)) (i k : Nat) :
    (((l.eval (.prod (.leaf i) (.leaf k))).toScalar : Nat) : Int)
      = Layout.offZ l + (i : Int) * Layout.matAR l + (k : Int) * Layout.matAC l := by
  obtain ⟨⟨off, str⟩, hb⟩ := l
  cases off with | leaf o =>
  cases str with | prod sr sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  cases sr with | leaf sr =>
  cases sc with | leaf sc =>
  show ((o + (i * sr + k * sc) : Nat) : Int) = (o : Int) + (i : Int) * (sr : Int) + (k : Int) * (sc : Int)
  push_cast
  ring

/-- **The entry of the layout of a vector**: the index `k` is at `offset + k * vecS`. -/
theorem Layout.Internal.vec_pos {K m : Nat} (l : Layout (.leaf K) h(m)) (k : Nat) :
    (((l.eval (.leaf k)).toScalar : Nat) : Int) = Layout.offZ l + (k : Int) * Layout.vecS l := by
  obtain ⟨⟨off, str⟩, hb⟩ := l
  cases off with | leaf o =>
  cases str with | leaf s =>
  cases s with | leaf s =>
  show ((o + k * s : Nat) : Int) = (o : Int) + (k : Int) * (s : Int)
  push_cast
  rfl

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The rows of `gemvRowsMat`, in every model**: the halving tree over the `16` lanes of the row
(`Reduce.matLane`); the lane `v` adds the products of the columns `v, v + 16, …`, each by one fused multiply-add,
from `0`. -/
theorem Internal.getElem_gemvRowsMat {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I])
    (i : Fin I) :
    (gemvRowsMat A amap x xmap zero)[i]
      = Reduce.tree 4 (fun v => Reduce.matLane (AnyBuf.ofTensor A).view (AnyBuf.ofTensor x).view (K : Int) (2 ^ 4)
          (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap) (Layout.vecS xmap)
          (i.val : Int) (v : Int)) 4 0 := by
  refine Kernel.Lemmas.getElem_run_of_store (gemvMatChunk 4) _ _ _ _ _ i.val _ i.isLt ?_
  show _ ∈ (gemvMatChunk 4).outStores _ ((AnyBuf.ofTensor A).view, ((AnyBuf.ofTensor x).view, ())) [I] 0
  rw [Reduce.Lemmas.outStores_gemvMatChunk]
  exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩

/-- **For a matrix, `gemvRowsMat` is `gemvRowsC`**: the same tensor, in every model. A lane reads the entries
that the lane of `gemvChunkN4` reads: the entry of `A` at the position of the layout, and the entry of `x` that
the gather puts at the row-major position. -/
theorem Internal.gemvRowsMat_eq {I K an xn : Nat} (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    gemvRowsMat A amap x xmap zero
      = gemvRowsC (rows := .leaf I) (cols := .leaf K) A amap x xmap zero := by
  refine Tensor.Lemmas.ext fun i => ?_
  rw [Internal.getElem_gemvRowsMat]
  refine (Lemmas.getElem_gemvRowsC (rows := .leaf I) (cols := .leaf K) A amap x xmap zero i).symm ▸ ?_
  refine congrArg (fun lane => Reduce.tree 4 lane 4 0) (funext fun v => ?_)
  have hL : (((2 ^ 4 : Nat)) : Int) = (2 : Int) ^ 4 := by norm_num
  rw [← hL]
  refine Reduce.Lemmas.matLane_eq_rowLane _ _ _ _ _ K (2 ^ 4) (by norm_num) _ _ _ _ _ _ v (fun e he => ?_)
    (fun e he => ?_)
  · -- the entry of `A`
    let ti : FinHTuple (HTuple.leaf I) := ⟨.leaf i.val, i.isLt⟩
    let tk : FinHTuple (HTuple.leaf K) := ⟨.leaf e, he⟩
    have hlt := (IndexType.toFin (ti.prod tk)).isLt
    have pa : (i.val : Int) * (K : Int) + (e : Int) = (((IndexType.toFin (ti.prod tk)).val : Nat) : Int) := by
      rw [Axes.Lemmas.toFin_prod]
      show _ = ((e + K * i.val : Nat) : Int)
      push_cast; ring
    rw [pa, Axes.Lemmas.posZ_ints1 amap _ hlt]
    have hft : IndexType.fromFin (I := FinHTuple (HTuple.prod (HTuple.leaf I) (HTuple.leaf K)))
        ⟨(IndexType.toFin (ti.prod tk)).val, hlt⟩ = ti.prod tk := IndexType.fromFin_toFin _
    rw [hft]
    exact congrArg _ (Layout.Internal.mat_pos amap i.val e).symm
  · -- the entry of `x`
    let tk : FinHTuple (HTuple.leaf K) := ⟨.leaf e, he⟩
    have h0 := Layout.Lemmas.read_gather x xmap tk
    have hk : ((IndexType.toFin tk).val : Nat) = e := rfl
    rw [hk] at h0
    rw [h0, ← Layout.Internal.vec_pos xmap e]
    exact AnyBuf.Lemmas.read_ofTensor x ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ tk.isLt⟩

end Ops

end NumLean.KernelLang
