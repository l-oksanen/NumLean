module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

@[expose] public section

namespace NumLean.Tests.SmallTensorExit

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor NumLean.CodegenCheck

/-! The Phase 1 exit test of the small-tensor v2 plan in `ai/notes/`, through the public API only: shape-generic
code that needs nothing but `SmallTensorOps` and the scalar operations it uses, and the compiled code of
`get` and `ofFn` at `Float`, `h(2)`, `h(3)`, `h(2, 2)` and `h(3, 3)`. -/

/-! ### Generic code at a variable shape -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

def axpy [Add R] [Mul R] (a : R) (x y : SmallTensor R s) : SmallTensor R s := x + a • y

def comp (x : SmallTensor R s) (i : FinHTuple s) : R := x[i]

example [Add R] [Mul R] (a : R) (x y : SmallTensor R s) (i : FinHTuple s) :
    (axpy a x y)[i] = x[i] + a * y[i] := by simp [axpy]

example {Ks : Type} [ArrayType Ks R] : HasFlatRepr (SmallTensor R s) Ks s.numel := inferInstance

example {Ks : Type} [ArrayType Ks R] := (inferInstance : HasFlatRepr (SmallTensor R s) Ks _)

example {Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {I : Type} {nI : Nat}
    [IndexType I nI] : Type := Tensor (SmallTensor R s) I

end Generic

/-! ### Compiled code at `Float`

`x[k]` and `x[i, j]` at numerals, and `get` at a literal index, are one field read; `ofFn` and `⊞`
are one constructor. -/

@[noinline] def numV2 (x : SmallTensor Float h(2)) : Float := x[1]
@[noinline] def numV3 (x : SmallTensor Float h(3)) : Float := x[2]
@[noinline] def numM22 (x : SmallTensor Float h(2, 2)) : Float := x[1, 1]
@[noinline] def numM33 (x : SmallTensor Float h(3, 3)) : Float := x[1, 2]

@[noinline] def getV2 (x : SmallTensor Float h(2)) : Float := x.get (ix1 ⟨1, by decide⟩)
@[noinline] def getV3 (x : SmallTensor Float h(3)) : Float := x.get (ix1 ⟨2, by decide⟩)
@[noinline] def getM22 (x : SmallTensor Float h(2, 2)) : Float :=
  x.get (ix2 ⟨1, by decide⟩ ⟨1, by decide⟩)
@[noinline] def getM33 (x : SmallTensor Float h(3, 3)) : Float :=
  x.get (ix2 ⟨1, by decide⟩ ⟨2, by decide⟩)

@[noinline] def ofFnV2 (a : Float) (x : SmallTensor Float h(2)) : SmallTensor Float h(2) :=
  SmallTensor.ofFn fun i => a * x[i]
@[noinline] def ofFnV3 (a : Float) (x : SmallTensor Float h(3)) : SmallTensor Float h(3) :=
  SmallTensor.ofFn fun i => a * x[i]
@[noinline] def ofFnM22 (a : Float) (x : SmallTensor Float h(2, 2)) : SmallTensor Float h(2, 2) :=
  SmallTensor.ofFn fun i => a * x[i]
@[noinline] def ofFnM33 (a : Float) (x : SmallTensor Float h(3, 3)) : SmallTensor Float h(3, 3) :=
  SmallTensor.ofFn fun i => a * x[i]

@[noinline] def bldV2 (a : Float) (x : SmallTensor Float h(2)) : SmallTensor Float h(2) :=
  ⊞ i => a * x[i]
@[noinline] def bldV3 (a : Float) (x : SmallTensor Float h(3)) : SmallTensor Float h(3) :=
  ⊞ i => a * x[i]
@[noinline] def bldM22 (a : Float) (x : SmallTensor Float h(2, 2)) : SmallTensor Float h(2, 2) :=
  ⊞ i j => a * x[i, j]
@[noinline] def bldM33 (a : Float) (x : SmallTensor Float h(3, 3)) : SmallTensor Float h(3, 3) :=
  ⊞ i j => a * x[i, j]

run_meta do
  -- offsets: `h(2)` index 1 is `x1` (8), `h(3)` index 2 is `x2` (16), `h(2, 2)` index (1, 1) is
  -- `a11` (3 * 8), `h(3, 3)` index (1, 2) is `a12` (5 * 8)
  let noWork := ["case", "_closed", "Nat.", "HTuple", "box", "app ", "pap "]
  for (d, off) in [(``numV2, 8), (``numV3, 16), (``numM22, 24), (``numM33, 40),
      (``getV2, 8), (``getV3, 16), (``getM22, 24), (``getM33, 40)] do
    assertIRHas d [s!"sproj[0, {off}] x_1"]
    let ir ← irOf d
    unless (ir.splitOn "sproj").length == 2 do throwError "{d}: not one `sproj`:\n{ir}"
    assertIRLacks d noWork (family := true) (boxed := false)
  for d in [``ofFnV2, ``ofFnV3, ``ofFnM22, ``ofFnM33, ``bldV2, ``bldV3, ``bldM22, ``bldM33] do
    let ir ← irOfFamily d (boxed := false)
    unless (ir.splitOn "ctor_").length == 2 do throwError "{d}: not one `ctor_`:\n{ir}"
    assertIRLacks d ["_lam_"] (family := true) (boxed := false)

-- the values
#guard
  let x : SmallTensor Float h(3, 3) := ⊞ i j => i.val.toFloat * 10.0 + j.val.toFloat
  numM33 x == 12.0 && getM33 x == 12.0 && (bldM33 2.0 x)[2, 1] == 42.0 && (ofFnM33 2.0 x)[0, 2] == 4.0

end NumLean.Tests.SmallTensorExit
