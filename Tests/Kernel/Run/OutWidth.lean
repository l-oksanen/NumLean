/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# The storage of a launch of small vectors has `G * n` reals

A launch of a per-element kernel of vectors `real[n]` over `G` work items fills a flat storage of
`axesSize [G] * (Ty.vec n).outWidth` reals (`ElemKernel.runFlat`). `simp` turns that size, and the size
`(h(n)).numel` of a small vector, into `G * n` and `n` (`Ty.Lemmas.outWidth_vec`, `HTuple.Lemmas.numel_leaf`):

* the three `example`s;
* `slotBuffer`: the storage as a tensor `R^[G * n]` (the slot buffer of a pullback), with the size proved by
  `simp`; `getElem_slotBuffer`: its entry `n * g + c` is the component `c` of the element of the work item `g`;
* `run`: on host tensors against a plain loop.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.OutWidth

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

example (n : Nat) : Ty.outWidth (.vec n) = n := by simp

example (G n : Nat) : axesSize [G] * (Ty.vec n).outWidth = G * n := by simp [axesSize]

example (n : Nat) (i : Fin (h(n) : Shape _).numel) : i.val < n := by simpa using i.isLt

/-- The vector `w` scaled by `x[gid]`: `n` values per work item. -/
def scaledK (n : Nat) : ElemKernel (.vec n) := kernel% (w : real[n]) [x] : real[n] =>
  return w * x[gid]

section Theorems

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The storage of a launch of `G` vectors of length `n`, as a tensor of `G * n` reals.** -/
def slotBuffer {n : Nat} (k : ElemKernel (.vec n)) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (G : Nat) : R^[G * n] :=
  (k.runFlat params ins [G]).reindex (J := Fin (G * n)) (by simp [axesSize])

/-- **The entry `n * g + c` of the storage is the component `c` of the element of the work item `g`.** -/
theorem getElem_slotBuffer {n : Nat} (k : ElemKernel (.vec n)) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (G g c : Nat) (hg : g < G) (hc : c < n) :
    (slotBuffer k params ins G)[n * g + c]'(ElemKernel.Lemmas.scalar_lt hg hc)
      = Ty.scalar (.vec n) (k.evalAt params (Ins.views k.sig.bufs ins) g [G]) c := by
  have h := ElemKernel.Lemmas.getElem_runFlat k params ins [G] (hK := rfl) g c hg (by simpa using hc)
  rw [Tensor.Lemmas.getElem_fin_eq_getElem_nat] at h
  simp only [Ty.Lemmas.outWidth_vec] at h
  unfold slotBuffer
  rw [Tensor.Lemmas.getElem_nat_reindex]
  exact h

end Theorems

def run : IO Unit := do
  let n := 3
  let G := 7
  let w : SmallTensor Float64 h(n) := SmallTensor.ofFn1 fun c => 0.5 + Float.ofNat c.val
  let x : Float64^[G] := Tensor.ofFn fun g => Util.g64 4 g.val
  let xa := x.data.toArray
  let a : Float64^[G * n] := slotBuffer (scaledK n) (w, ()) (AnyBuf.ofTensor x, ()) G
  let aa := a.data.toArray
  check (aa.size == G * n) s!"OutWidth: the storage has {aa.size} reals"
  for g in [0 : G] do
    for c in [0 : n] do
      let ref := (0.5 + Float.ofNat c) * xa[g]!
      check (aa[n * g + c]!.toBits == ref.toBits) s!"OutWidth: slotBuffer at {g}, {c}: {aa[n * g + c]!} and {ref}"

#eval run

end NumLean.Tests.KernelLang.OutWidth
