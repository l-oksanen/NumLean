module

public import NumLean.Data.STensor
public import Mathlib.Basic.Real.Basic
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import NumLean.Data.STensor

@[expose] public section

/-!
Checks of the componentwise instances of `STensor` (`NumLean/Data/STensor/GetElem.lean`,
`NumLean/Data/STensor/Ops.lean`): generic code elaborates with only `[STensorOps R Rs]` and the
scalar operations it uses, the component laws are `simp` lemmas (in the `x[i]` form), and at `Float`
and literal indices the generic code compiles to straight-line code.
-/

namespace NumLean.Tests.STensorOps

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.CodegenCheck

/-! ### Generic code -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

@[inline] def axpy [Add R] [Mul R] (a : R) (x y : STensor R s) : STensor R s := x + a • y

example [Add R] [Mul R] (x : STensor R s) (i : FinHTuple s) : R := x[i]

example [Add R] [Mul R] (a : R) (x y : STensor R s) (i : FinHTuple s) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example [Add R] [Mul R] (a : R) (x y : STensor R s) (i : FinHTuple s) :
    (axpy a x y)[i] = x[i] + a * y[i] := by simp [axpy]

example [Add R] [Zero R] [Neg R] [Sub R] (x y : STensor R s) (i : FinHTuple s) :
    (-(x - y) + 0)[i] = -(x[i] - y[i]) + 0 := by simp

example [Add R] [Mul R] {n : Nat} (a : R) (x y : STensor R h(n)) (i : Fin n) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example [Add R] [Mul R] {m n : Nat} (a : R) (x y : STensor R h(m, n)) (i : Fin m) (j : Fin n) :
    (x + a • y)[i, j] = x[i, j] + a * y[i, j] := by simp

example [Zero R] (c : R) (i : FinHTuple s) : (STensor.const c : STensor R s)[i] = c := by simp

example [Zero R] (i : FinHTuple s) : (0 : STensor R s)[i] = 0 := by simp

end Generic

/-! ### `Float` -/

def sample33 : STensor Float h(3,3) := STensor.ofFn fun i => (i.val.rowMajorIndex h(3,3)).toFloat

#guard sample33[1, 2] == 5.0
#guard sample33[(⟨1, by decide⟩ : Fin 3), (⟨2, by decide⟩ : Fin 3)] == 5.0
#guard sample33[(ix2 ⟨2, by decide⟩ ⟨1, by decide⟩ : FinHTuple h(3,3))] == 7.0
#guard (sample33 + (2.0 : Float) • sample33)[2, 2] == 24.0
#guard (-sample33)[0, 1] == -1.0
#guard (0 : STensor Float h(5,5))[1, 1] == 0.0

@[noinline] def getNat (x : STensor Float h(3,3)) : Float := x[1, 2]
@[noinline] def getFin (x : STensor Float h(3,3)) : Float :=
  x[(⟨1, by decide⟩ : Fin 3), (⟨2, by decide⟩ : Fin 3)]
@[noinline] def axpy3 (a : Float) (x y : STensor Float h(3)) : STensor Float h(3) := axpy a x y

run_meta do
  for d in [``getNat, ``getFin] do
    assertIRHas d ["sproj[0, 40] x_1"]
    let ir ← irOf d
    unless (ir.splitOn "sproj").length == 2 do throwError "{d}: not one `sproj`:\n{ir}"
    assertIRLacks d ["case", "_closed", "Nat.", "HTuple.", "box", "app ", "pap "] (family := true)
      (boxed := false)
  let ir ← irOfFamily ``axpy3 (boxed := false)
  unless (ir.splitOn "ctor_").length ≤ 2 do throwError "axpy3: more than one `ctor_`:\n{ir}"
  assertIRLacks ``axpy3 ["_lam_", "_closed", "HTuple", "box", "app ", "pap "] (family := true)
    (boxed := false)

/-! ### `0` and `const c`: one constructor, no component function

`ofFn fun _ => c` does not compile at a covered shape (the `inline` marker of the generated
`T….ofFn`); `const` is the supported way to build a constant, and `0 = const 0`. -/

#guard (STensor.const (2.5 : Float) : STensor Float h(3,3))[2, 1] == 2.5
#guard (STensor.const (2.5 : Float) : STensor Float h(5,5))[4, 4] == 2.5
#guard (STensor.const (2.5 : Float32) : STensor Float32 h(3))[2] == 2.5
#guard (0 : STensor Float h(2,2))[1, 0] == 0.0
#guard (0 : STensor Float32 h(3))[1] == 0.0

@[noinline] def zeroVF2 : STensor Float h(2) := 0
@[noinline] def zeroVF3 : STensor Float h(3) := 0
@[noinline] def zeroMF22 : STensor Float h(2,2) := 0
@[noinline] def zeroMF33 : STensor Float h(3,3) := 0
@[noinline] def zeroVG2 : STensor Float32 h(2) := 0
@[noinline] def zeroVG3 : STensor Float32 h(3) := 0
@[noinline] def zeroMG22 : STensor Float32 h(2,2) := 0
@[noinline] def zeroMG33 : STensor Float32 h(3,3) := 0
@[noinline] def constVF2 (c : Float) : STensor Float h(2) := STensor.const c
@[noinline] def constVF3 (c : Float) : STensor Float h(3) := STensor.const c
@[noinline] def constMF22 (c : Float) : STensor Float h(2,2) := STensor.const c
@[noinline] def constMF33 (c : Float) : STensor Float h(3,3) := STensor.const c
@[noinline] def constVG2 (c : Float32) : STensor Float32 h(2) := STensor.const c
@[noinline] def constVG3 (c : Float32) : STensor Float32 h(3) := STensor.const c
@[noinline] def constMG22 (c : Float32) : STensor Float32 h(2,2) := STensor.const c
@[noinline] def constMG33 (c : Float32) : STensor Float32 h(3,3) := STensor.const c

-- `0` is a closed term: the compiler extracts the constructor into a `_closed` constant
run_meta do
  for d in [``zeroVF2, ``zeroVF3, ``zeroMF22, ``zeroMF33, ``zeroVG2, ``zeroVG3, ``zeroMG22,
      ``zeroMG33] do
    let ir ← irOfFamily d (boxed := false)
    unless (ir.splitOn "ctor_").length == 2 do throwError "{d}: not exactly one `ctor_`:\n{ir}"
    assertIRLacks d ["_lam_", "case", "Nat.", "HTuple", "box", "app ", "pap "]
      (family := true) (boxed := false)

run_meta do
  for d in [``constVF2, ``constVF3, ``constMF22, ``constMF33, ``constVG2, ``constVG3, ``constMG22,
      ``constMG33] do
    let ir ← irOfFamily d (boxed := false)
    unless (ir.splitOn "ctor_").length == 2 do throwError "{d}: not exactly one `ctor_`:\n{ir}"
    assertIRLacks d ["_lam_", "_closed", "case", "Nat.", "HTuple", "box", "app ", "pap "]
      (family := true) (boxed := false)

/-! ### `ℝ`: the `STensor` instance, not `Pi.instAdd` -/

example (x y : STensor ℝ h(3)) (i : FinHTuple h(3)) : (x + y)[i] = x[i] + y[i] := by simp

-- the `+` of two `STensor ℝ h(3)` elaborates to `STensor.instAdd`
run_meta do
  let e ← Lean.Elab.Term.TermElabM.run' do
    let ty ← Lean.Elab.Term.elabType (← `(STensor ℝ h(3)))
    Lean.Meta.withLocalDeclD `x ty fun x => do
      let e ← Lean.Meta.mkAppM ``HAdd.hAdd #[x, x]
      Lean.Meta.mkLambdaFVars #[x] e
  let used := e.getUsedConstants
  unless used.contains ``STensor.instAdd do throwError "no STensor.instAdd in {e}"
  if used.contains ``Pi.instAdd then throwError "Pi.instAdd in {e}"

/-! ### `simp` normal form: `x[i]`; `get` and the `Fin` indices rewrite to it (`STensorSimpNF.lean`) -/

example {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [Add R] [Mul R]
    {r : Rank} {s : Shape r} (a : R) (x y : STensor R s) (i : FinHTuple s) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs]
    {r : Rank} {s : Shape r} (f : FinHTuple s → R) (i : FinHTuple s) :
    (STensor.ofFn f : STensor R s)[i] = f i := by simp

example {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs]
    {n : Nat} (f : Fin n → R) (i : Fin n) : (STensor.ofFn1 f : STensor R h(n))[i] = f i := by
  simp

example {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs]
    {Ks : Type} [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
    {J : Type} {nJ : Nat} [IndexType J nJ] {r : Rank} {s : Shape r} [TensorIndexType J nJ r s]
    (t : Tensor R J) (i : FinHTuple s) :
    (STensor.ofTensor t : STensor R s)[i] = t[TensorIndexType.fromFinHTuple (I := J) i] := by
  simp

example {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [Add R]
    {r : Rank} {s : Shape r} (x y : STensor R s) (i : FinHTuple s) :
    (x + y).get i = x[i] + y[i] := by simp

example {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [Add R]
    {n : Nat} (x y : STensor R h(n)) (i : Fin n) : (x + y)[i] = x[(i : ℕ)] + y[(i : ℕ)] := by
  simp

end NumLean.Tests.STensorOps
