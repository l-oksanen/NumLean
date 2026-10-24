module

public import NumLean.Data.STensor
public import Mathlib.Basic.Real.Basic
public import Tests.STensorIR
public meta import Tests.STensorIR
public meta import NumLean.Data.STensor

@[expose] public section

/-!
Checks of the componentwise instances of `STensor` (`NumLean/Data/STensor/GetElem.lean`,
`NumLean/Data/STensor/Ops.lean`): generic code elaborates with only `[STensorOps R Rs]` and the
scalar operations it uses, the component laws are `simp` lemmas, and at `Float` and literal
indices the generic code compiles to straight-line code.
-/

namespace NumLean.Tests.STensorOps

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor NumLean.Tests.STensorIR

/-! ### Generic code -/

section Generic

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

@[inline] def axpy [Add R] [Mul R] (a : R) (x y : STensor R s) : STensor R s := x + a • y

example [Add R] [Mul R] (x : STensor R s) (i : FinHTuple s) : R := x[i]

example [Add R] [Mul R] (a : R) (x y : STensor R s) (i : FinHTuple s) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example [Add R] [Mul R] (a : R) (x y : STensor R s) (i : FinHTuple s) :
    (axpy a x y).get i = x.get i + a * y.get i := by simp [axpy]

example [Add R] [Zero R] [Neg R] [Sub R] (x y : STensor R s) (i : FinHTuple s) :
    (-(x - y) + 0)[i] = -(x[i] - y[i]) + 0 := by simp

example [Add R] [Mul R] {n : Nat} (a : R) (x y : STensor R h(n)) (i : Fin n) :
    (x + a • y)[i] = x[i] + a * y[i] := by simp

example [Add R] [Mul R] {m n : Nat} (a : R) (x y : STensor R h(m, n)) (i : Fin m) (j : Fin n) :
    (x + a • y)[i, j] = x[i, j] + a * y[i, j] := by simp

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

/-! ### `ℝ`: the `STensor` instance, not `Pi.instAdd` -/

example (x y : STensor ℝ h(3)) : (x + y).get = fun i => x.get i + y.get i := by
  funext i; simp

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

end NumLean.Tests.STensorOps
