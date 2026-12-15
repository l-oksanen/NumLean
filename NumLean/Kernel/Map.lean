/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.OfFn
public import NumLean.Kernel.OfFnLemmas

/-!
# Element-wise maps and their reductions, each as one launch

`Tensor.map f x`, `x.zipWith f y`: `f` at every entry, written into the storage of `x`. `x.mapSum f`, `x.mapMax f`: the sum and
the maximum of `f` over the entries, in the order of the Lean fold. They are for every element that a kernel computes
(`KernelElem`): a scalar, a complex scalar, a small tensor.

Each is **a Lean loop and a launch of equal value**, and `KernelOps.loopOr` (`Kernel/Run/Launch.lean`) chooses: the loop of
`f` for a small tensor and where the backend has no compiled code, else one launch of the per-element kernel that
`compile_map` translates from `f` when the term is elaborated (the translator of `Tensor.ofFnK`). The laws
(`Kernel/MapLemmas.lean`) are about `f` only.

* `MapKernel R f x`: an `OfFnKernel R f` and, when the kernel loads the storage of `x` at its own element only, that input
  buffer (`OfFnKernel.OwnBuf`): the launch then stores into it, in place when nothing else holds `x`. A map that does not
  read `x`, or reads it elsewhere too (`f` captures `x`), is launched into a fresh tensor;
* `ReduceKernel R v`: a per-element kernel whose one work item computes the number `v`, a fold;
* `Tensor.updateLoop`: the Lean loop of the two maps.

The entries are in the flat order of the storage, so a map needs no shape.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `compile_map`: the default argument of `Tensor.map`, `Tensor.zipWith` (`MapKernel R f x`), `Tensor.mapSum` and
`Tensor.mapMax` (`ReduceKernel R v`). The elaborator is in `Kernel/Map/Compile.lean`. -/
syntax (name := compileMap) "compile_map" : tactic

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [ke : KernelElem X R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh]

/-- **An input buffer that the kernel `c` may store its result into**: it has the size of the result, and the kernel loads it
at its own element only. -/
structure OfFnKernel.OwnBuf {f : J → X} (c : OfFnKernel R f) : Type 2 where
  /-- The buffer. -/
  buf : Var c.kernel.sig.bufs ke.bufTy
  /-- It is loaded at the own element only. -/
  own : c.kernel.body.ownLoads buf.idx ke.out.outWidth = true
  /-- It has the size of the result. -/
  size : (c.ins.get buf).size = ke.bufSize nJ

/-- **A per-element kernel that computes `f`**, with the buffer it may store into, if there is one. `x` is the tensor whose
storage that buffer is meant to be: it says which buffer `compile_map` looks for, and no law mentions it. -/
structure MapKernel (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks]
    [ArrayType Ks K] [HasFlatRepr X Ks nX] [ke : KernelElem X R] {J : Type} {nJ : Nat} [IndexType J nJ] {q : Rank}
    {sh : Shape q} [TensorIndexType J nJ q sh] (f : J → X) (x : Tensor X J) : Type 2 where
  /-- The kernel, its parameters and its input buffers. -/
  toOfFn : OfFnKernel R f
  /-- The buffer it stores into. -/
  buf : Option toOfFn.OwnBuf

/-- **The launch**: into the buffer, or into a fresh tensor when there is none. -/
@[inline, jit_unfold] def MapKernel.run [KernelOps R] {f : J → X} {x : Tensor X J} (c : MapKernel R f x) : Tensor X J :=
  match c.buf with
  | some b => ke.runOn c.toOfFn.kernel c.toOfFn.params c.toOfFn.ins b.buf b.own J b.size
  | none => ke.run c.toOfFn.kernel c.toOfFn.params c.toOfFn.ins J

/-- An entry of the launch. -/
theorem MapKernel.Lemmas.getElem_run [KernelOps R] {f : J → X} {x : Tensor X J} (c : MapKernel R f x) (j : J) :
    c.run[j] = f j := by
  unfold MapKernel.run
  split
  · rw [ke.getElem_runOn]; exact c.toOfFn.evalAt_eq j
  · rw [ke.getElem_run]; exact c.toOfFn.evalAt_eq j

/-- **A per-element kernel whose one work item computes `v`**: a reduction in the order of its fold. -/
structure ReduceKernel (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (v : R) : Type 2 where
  /-- The kernel, its parameters and its input buffers. -/
  toOfFn : OfFnKernel R (fun _ : Fin 1 => v)

/-- The launch of one work item, and its element. -/
@[inline, jit_unfold] def ReduceKernel.run [KernelOps R] {v : R} (c : ReduceKernel R v) : R :=
  (Tensor.ofFnK (fun _ : Fin 1 => v) c.toOfFn)[(0 : Fin 1)]

/-- The element is the number. -/
theorem ReduceKernel.Lemmas.run_eq [KernelOps R] {v : R} (c : ReduceKernel R v) : c.run = v := by
  unfold ReduceKernel.run
  rw [Tensor.Lemmas.getElem_ofFnK]

end

end NumLean.KernelLang

namespace NumLean.Tensor

open NumLean.KernelLang

section Loop

variable {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] {n : Nat}

/-- **The Lean loop of a map**: every entry `x[i]` replaced by `g i x[i]`, in order, in place when nothing else holds
`x`. -/
@[specialize] def updateLoop (g : Fin n → X → X) (x : Tensor X (Fin n)) : Tensor X (Fin n) :=
  Fin.foldl n (fun y i => y.set i (g i y[i])) x

/-- The entries of the first `m` steps of the loop. -/
private theorem getElem_updateSteps (g : Fin n → X → X) (x : Tensor X (Fin n)) :
    ∀ (m : Nat) (hm : m ≤ n) (j : Fin n),
      (Fin.foldl m (fun (y : Tensor X (Fin n)) i => y.set (i.castLE hm) (g (i.castLE hm) y[i.castLE hm])) x)[j]
        = if j.val < m then g j x[j] else x[j]
  | 0, _, j => by simp
  | m + 1, hm, j => by
    have ih := getElem_updateSteps g x m (Nat.le_of_succ_le hm)
    rw [Fin.foldl_succ_last]
    have e : ∀ (y : Tensor X (Fin n)) (i : Fin n) (v : X), (y.set i v)[j] = if i = j then v else y[j] := by
      intro y i v
      split
      · rename_i h; subst h; exact Tensor.Lemmas.getElem_set_eq y i v trivial
      · rename_i h; exact Tensor.Lemmas.getElem_set_ne y i j v trivial trivial h
    rw [e]
    have hl : (Fin.last m).castLE hm = (⟨m, hm⟩ : Fin n) := rfl
    have hc : ∀ i : Fin m, i.castSucc.castLE hm = i.castLE (Nat.le_of_succ_le hm) := fun _ => rfl
    simp only [hl, hc]
    rw [ih, ih]
    by_cases hj : j.val = m
    · have : (⟨m, hm⟩ : Fin n) = j := Fin.ext hj.symm
      subst this
      simp
    · have h1 : (⟨m, hm⟩ : Fin n) ≠ j := fun h => hj (by rw [← h])
      have h2 : (j.val < m + 1) ↔ (j.val < m) := by omega
      simp only [h1, ite_false, h2]

/-- An entry of the Lean loop of a map. -/
@[simp] theorem Lemmas.getElem_updateLoop (g : Fin n → X → X) (x : Tensor X (Fin n)) (j : Fin n) :
    (updateLoop g x)[j] = g j x[j] := by
  have h := getElem_updateSteps g x n (Nat.le_refl n) j
  rw [ite_eq_left j.isLt] at h
  exact h

end Loop

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {X : Type} {Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [ke : KernelElem X R] {I : Type} {nI : Nat} [IndexType I nI]

/-- **`f` applied to every entry of `x`**, written into the storage of `x` (in place when nothing else holds `x`). Use it
instead of `Tensor.ofFn fun i => f x[i]`. The kernel `c` is translated from `f` by `compile_map`; what `f` may use is listed at
`compile_ofFn` (`Kernel/OfFn/Compile.lean`). -/
@[inline, jit_unfold] def map' (f : X → X) (x : Tensor X I)
    (c : MapKernel R (fun i : Fin nI => f (flatT x)[i]) (flatT x) := by compile_map) : Tensor X I :=
  (KernelOps.loopOr R nI c.toOfFn.kernel.toKernel (fun _ => updateLoop (fun _ v => f v) (flatT x)) (fun _ => c.run)
    (Lemmas.ext fun i => by rw [Lemmas.getElem_updateLoop, MapKernel.Lemmas.getElem_run])).reindex rfl

/-- **`f x[i] y[i]` for every entry `i`**, written into the storage of `x` (in place when nothing else holds `x`). Use it
instead of `Tensor.ofFn fun i => f x[i] y[i]`. The kernel as for `Tensor.map`. -/
@[inline, jit_unfold] def zipWith' (f : X → X → X) (x y : Tensor X I)
    (c : MapKernel R (fun i : Fin nI => f (flatT x)[i] (flatT y)[i]) (flatT x) := by compile_map) : Tensor X I :=
  (KernelOps.loopOr R nI c.toOfFn.kernel.toKernel (fun _ => updateLoop (fun i v => f v (flatT y)[i]) (flatT x))
    (fun _ => c.run) (Lemmas.ext fun i => by rw [Lemmas.getElem_updateLoop, MapKernel.Lemmas.getElem_run])).reindex rfl

/-- **The sum of `f x[i]`**, from `0`, in the order of the entries (`Lemmas.mapSum_eq_foldl`). No mapped tensor is built. The
kernel `c` is one work item that runs the fold. -/
@[inline, jit_unfold] def mapSum' (f : X → R) (x : Tensor X I)
    (c : ReduceKernel R (Fin.foldl nI (fun s i => s + f (flatT x)[i]) 0) := by compile_map) : R :=
  KernelOps.loopOr R nI c.toOfFn.kernel.toKernel (fun _ => Fin.foldl nI (fun s i => s + f (flatT x)[i]) 0)
    (fun _ => c.run) (ReduceKernel.Lemmas.run_eq c).symm

/-- **The maximum of `f x[i]`** over the entries of a nonempty `x`: the left fold of `ROps.max` from `f x[0]`
(`Lemmas.mapMax_eq_foldl`), `NaN`-propagating as `ROps.max` is. No mapped tensor is built. The kernel as for
`Tensor.mapSum`. -/
@[inline, jit_unfold] def mapMax' (f : X → R) {n : Nat} (x : Tensor X (Fin (n + 1)))
    (c : ReduceKernel R (Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[(0 : Fin (n + 1))])) := by compile_map) :
    R :=
  KernelOps.loopOr R n c.toOfFn.kernel.toKernel
    (fun _ => Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[(0 : Fin (n + 1))]))
    (fun _ => c.run) (ReduceKernel.Lemmas.run_eq c).symm

end NumLean.Tensor
