/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.ComplexMap
public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Ops.ComplexMapLemmas
public import NumLean.Kernel.Host.Compiled.CodeLemmas

/-!
# Complex element-wise maps by the compiled kernel of their tree: the theorems

* `Host.Lemmas.toVector_cmapRunFn₁`, `toVector_czipRunFn₂`: **the run is `Vector.tensorMap f`
  (`Vector.tensorZip f`)**, compiled or not, for a complex scalar that computes on pairs.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] [ComplexPairMapArith R K] {Rt : {r : Rank} → Shape r → Type}
  [SmallTensorOps R Rt] [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks]
  [PairStorage R K Rs Ks] [ComplexTensorKernelOps Ks K] [LawfulComplexTensorKernelOps Ks K]

variable {q : Rank} {shape : Shape q}

/-- **The complex map through a layout is `Vector.tensorMap f`**, compiled or not. -/
theorem Lemmas.toVector_cmapRunFn₁ {nrparam ncparam : Nat} (t : ComplexMapExpr R K 1 nrparam ncparam)
    (F : Family (ComplexMapExpr.cmapFam t) R) (floor : Nat) (f : K → K) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexMap₁ t rparams cparams f) {n : Nat} (xs : K^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    (cmapRunFn₁ t F floor f rparams cparams hk xs xmap hx).toVector = Vector.tensorMap f xs.toVector xmap hx := by
  unfold cmapRunFn₁
  split
  · exact LawfulComplexTensorKernelOps.toVector_tensorMap f t rparams cparams hk xs xmap hx
  · split
    · next c _ =>
      let _ : KernelOps R := instKernelOpsDefault
      exact (congrArg (fun z => (Cx.ofFlatPairs (K := K) z).toVector)
        (StoreKernel.Lemmas.runInPlaceHost_eq (t.cmapN _) c _ _ _ _ _ _)).trans
        (Ops.Lemmas.toVector_cmap t rparams cparams f hk xs xmap hx)
    · exact LawfulComplexTensorKernelOps.toVector_tensorMap f t rparams cparams hk xs xmap hx

/-- **The complex zip through two layouts is `Vector.tensorZip f`**, compiled or not. -/
theorem Lemmas.toVector_czipRunFn₂ {nrparam ncparam : Nat} (t : ComplexMapExpr R K 2 nrparam ncparam)
    (F : Family (ComplexMapExpr.cmapFam t) R) (floor : Nat) (f : K → K → K) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) (hk : IsComplexMap₂ t rparams cparams f) {m n : Nat} (xs : K^[n])
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : K^[m]) (ymap : Layout shape h(m)) :
    (czipRunFn₂ t F floor f rparams cparams hk xs xmap hx ys ymap).toVector
      = Vector.tensorZip f xs.toVector xmap hx ys.toVector ymap := by
  unfold czipRunFn₂
  split
  · exact LawfulComplexTensorKernelOps.toVector_tensorZip f t rparams cparams hk xs xmap hx ys ymap
  · split
    · next c _ =>
      let _ : KernelOps R := instKernelOpsDefault
      exact (congrArg (fun z => (Cx.ofFlatPairs (K := K) z).toVector)
        (StoreKernel.Lemmas.runInPlaceHost_eq (t.cmapN _) c _ _ _ _ _ _)).trans
        (Ops.Lemmas.toVector_czip t rparams cparams f hk xs xmap hx ys ymap)
    · exact LawfulComplexTensorKernelOps.toVector_tensorZip f t rparams cparams hk xs xmap hx ys ymap

end NumLean.KernelLang.Host
