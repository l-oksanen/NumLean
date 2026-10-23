module

public import NumLean
public meta import NumLean.Interfaces.CopyInto
public meta import NumLean.Data.Scalars.FastLiterals
public meta import NumLean.Data.Scalars.Float64.Algebra
public meta import NumLean.Data.Scalars.Float32.Algebra
public meta import NumLean.Data.Scalars.Complex64.Algebra
public meta import NumLean.Data.Scalars.Complex32.Algebra

@[expose] public section

/-!
Tests for `CopyInto` (`NumLean/Interfaces/CopyInto.lean`).
-/

namespace NumLean.Tests.CopyIntoTests

#guard CopyInto.copyInto (1.5 : Float) (0.0 / 0.0) == 1.5
#guard (CopyInto.copyInto (0.5 : Complex64) ⟨0.0 / 0.0, 7.0⟩).re == 0.5
#guard (CopyInto.copyInto (0.5 : Complex64) ⟨0.0 / 0.0, 7.0⟩).im == 0
#guard CopyInto.copyInto ((1.5 : Float), (2.5 : Float32)) (0.0 / 0.0, 0.0 / 0.0) == (1.5, 2.5)

noncomputable example : CopyInto ℝ := inferInstance
noncomputable example {R Rs : Type} [RealModelOps R Rs] : CopyInto R := inferInstance

end NumLean.Tests.CopyIntoTests
