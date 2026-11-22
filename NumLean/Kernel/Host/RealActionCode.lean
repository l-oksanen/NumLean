module

public import NumLean.Kernel.Host.Lib.RealActionLemmas
public import NumLean.Tensor.Algebra.Ops

/-!
# The code of the real action on `Complex64` tensors

`Complex64.realScal`, `realAxpy` and the instances `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64`
(`Interface/Host/Internal/Complex64/RealAction.lean`, `Tensor/Algebra/Ops.lean`) are, for the logic, NumLean's
loops `Tensor.Internal.realScal`, `realAxpy`; **the code that runs** for them in this module and in every module
that imports it is the dispatch `Complex64.realScalCode`, `realAxpyCode` (`Host/Lib/RealAction.lean`: NumLean's loop
for few elements, the compiled kernels `scalFlatS`, `axpyFlatS` on the flat storage otherwise), by the four
`@[csimp]` theorems below. The two are equal (`Complex64.Lemmas.realScalCode_eq`, `realAxpyCode_eq`), so no bit of a
result depends on the replacement. `Scalar/Model/Float.lean` imports this file, so every program that imports
`NumLean` runs the dispatch. (`Complex64.realInner` needs no replacement: NumLean's four-lane loop is as fast as
the C it replaced.)

Proof obligations kept here, the four `@[csimp]`: `Complex64.Lemmas.realScal_eq_code`, `realAxpy_eq_code`,
`Tensor.Lemmas.instSMulRealComplex64_eq_code`, `instAxpyRealComplex64_eq_code`.
-/

@[expose] public section

namespace NumLean

/-- **The code of `Complex64.realScal` is the dispatch** `Complex64.realScalCode`; the two are equal
(`Complex64.Lemmas.realScalCode_eq`). -/
@[csimp] theorem Complex64.Lemmas.realScal_eq_code : @Complex64.realScal = @Complex64.realScalCode := by
  funext X I nX nI _ _ _ a x
  exact (realScalCode_eq a x).symm

/-- **The code of `Complex64.realAxpy` is the dispatch** `Complex64.realAxpyCode`; the two are equal
(`Complex64.Lemmas.realAxpyCode_eq`). -/
@[csimp] theorem Complex64.Lemmas.realAxpy_eq_code : @Complex64.realAxpy = @Complex64.realAxpyCode := by
  funext X I nX nI _ _ _ a x y
  exact (realAxpyCode_eq a x y).symm

/-- **The code of the instance `Tensor.instSMulRealComplex64` is** `Complex64.smulRealCode`, whose method is the
dispatch `Complex64.realScalCode`. -/
@[csimp] theorem Tensor.Lemmas.instSMulRealComplex64_eq_code :
    @Tensor.instSMulRealComplex64 = @Complex64.smulRealCode := by
  funext X I nX nI _ _ _
  exact congrArg SMul.mk (funext fun a => funext fun x => (Complex64.Lemmas.realScalCode_eq a x).symm)

/-- **The code of the instance `Tensor.instAxpyRealComplex64` is** `Complex64.axpyRealCode`, whose method is the
dispatch `Complex64.realAxpyCode`. -/
@[csimp] theorem Tensor.Lemmas.instAxpyRealComplex64_eq_code :
    @Tensor.instAxpyRealComplex64 = @Complex64.axpyRealCode := by
  funext X I nX nI _ _ _
  exact congrArg Axpy.mk (funext fun a => funext fun x => funext fun y =>
    (Complex64.Lemmas.realAxpyCode_eq a x y).symm)

end NumLean
