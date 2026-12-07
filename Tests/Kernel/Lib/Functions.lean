/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public import Tests.Kernel.IR.Matrices

/-!
# Kernel functions defined outside the library

Two functions that the kernel language does not have, defined here, in user code, and called from a kernel:

* `floorP`, a **primitive**: its meaning is `ROps.floor`. It is not one of the library's (`LibOp`), so no backend
  prints it: a kernel that calls it runs the semantics;
* `traceF`, a **library function** with a static parameter (the size `n`): its specification is NumLean's
  `SmallTensor.trace`, its implementation is IR built for that `n`, and `correct` is the proof that they agree,
  for every `n` and every model.

`traceFloor_getElem` is a theorem about the kernel that calls them, in every model. Its proof uses only the
specifications: `KFun.eval_call` and `Prim.Lemmas.eval_call`.

The test runs the kernels on host tensors (the interpreter) against NumLean's own functions, bit for bit, at small
sizes. The same on device tensors, the printed OpenCL text, and the integer width of the launch of `shiftMax` are
tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Functions

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-- `floor`, as a primitive made by a user (no backend prints it). -/
def floorP : Prim [.real] .real where
  name := "floor"
  spec xs := ROps.floor xs.1

/-- The trace of an `n x n` matrix, for every `n`: the specification is NumLean's, the implementation is written
in the kernel notation (a sum that is unrolled for the `n` of the call). -/
kernel_fn traceF {n : Nat} (A : real[n, n]) : real where
  spec := SmallTensor.trace A
  impl := return sum% i in [0:n], A[i, i]
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    refine Stmt.Lemmas.eval_assign_eq ?_
    rw [Expr.Lemmas.eval_sumFin]
    unfold SmallTensor.trace
    congr 1
    funext i
    exact Expr.Lemmas.eval_matGet c ρ _ i i

/-- The Rayleigh quotient `vᵀ A v / vᵀ v`: two arguments and a local that is used once but named. -/
kernel_fn rayleigh {n : Nat} (A : real[n, n]) (v : real[n]) : real where
  spec := SmallTensor.dot v (SmallTensor.matVecMul A v) / SmallTensor.dot v v
  impl :=
    let w := matvec(A, v)
    return dot(v, w) / dot(v, v)
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    -- `matvec` is a call: its correctness theorem gives `SmallTensor.matVecMul`; `dot` is NumLean's by `vdot_eq_dot`
    simp only [Stmt.eval, KFun.correct, Expr.eval, Env.set, Env.get, Vars.vals, RBin.eval, Expr.Lemmas.vdot_eq_dot]
    rfl

/-- Horner evaluation of the polynomial with coefficients `c` (highest first) at `x`: a mutable local and a
loop over the coefficients (unrolled for the `n` of the call). -/
kernel_fn horner {n : Nat} (c : real[n]) (x : real) : real where
  spec := Fin.foldl n (fun acc i => acc * x + c[i]) 0
  impl :=
    let mut acc : real := 0
    for% i in [0:n] do
      acc := acc * x + c[i]
    return acc
  correct := by
    intro R _ Rt _ S Γ cx ρ xs d
    show ((Stmt.assign (.there d) (.var .here)).eval cx
      ((Stmt.seqOf (List.ofFn fun (i : Fin n) =>
        (Stmt.assign .here (.rbin .add (.rbin .mul (.var .here) (.var (.there xs.2.1)))
          (Expr.vecGet (.var (.there xs.1)) i.val)) : Stmt S (.real :: Γ)))).eval cx (litNatVal 0, ρ))).2 = _
    rw [Stmt.Lemmas.eval_seqOf_ofFn,
      Lemmas.Fin.foldl_fst_fixed (fun acc i => acc * ρ.get xs.2.1 + (ρ.get xs.1)[i]) _ ρ (fun a i => by
        show (a * ρ.get xs.2.1 + vcomp (ρ.get xs.1) ((i.val : Nat) : Int), ρ) = _
        rw [Expr.Lemmas.vcomp_vec])]
    rfl

/-- A function that calls other kernel functions: `trace(A) * rayleigh(A, v)`. Its proof uses their
specifications (`KFun.correct`), not their implementations. -/
kernel_fn traceRayleigh {n : Nat} (A : real[n, n]) (v : real[n]) : real where
  spec := SmallTensor.trace A * (SmallTensor.dot v (SmallTensor.matVecMul A v) / SmallTensor.dot v v)
  impl := return traceF(A) * rayleigh(A, v)
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    simp only [Stmt.eval, KFun.correct, Expr.eval, Env.set, Env.get, Vars.vals, RBin.eval]
    rfl

/-- The maximum of two integers, as a primitive (not of the library: no backend prints it), **with its range rule**: the result lies
between the maxima of the lower and of the upper bounds. The rule is what lets the integer analysis keep a launch
that uses the result on machine integers; `range_sound` is its proof. -/
def imaxP : Prim [.int, .int] .int where
  name := "imax"
  spec xs := if xs.1 < xs.2.1 then xs.2.1 else xs.1
  range rs :=
    match rs ⟨0, by decide⟩, rs ⟨1, by decide⟩ with
    | some a, some b => some ⟨max a.lo b.lo, max a.hi b.hi⟩
    | _, _ => none
  range_sound := by
    intro R _ Rt _ v rs h _
    have h0 := h ⟨0, by decide⟩
    have h1 := h ⟨1, by decide⟩
    rcases ha : rs ⟨0, by decide⟩ with _ | a <;> rcases hb : rs ⟨1, by decide⟩ with _ | b <;>
      simp only [ha, hb] at h0 h1 ⊢ <;> try exact Range.Lemmas.InR.none _ _
    have key : ∀ p q : Int, a.lo ≤ p ∧ p ≤ a.hi → b.lo ≤ q ∧ q ≤ b.hi →
        max a.lo b.lo ≤ (if p < q then q else p) ∧ (if p < q then q else p) ≤ max a.hi b.hi := by
      intro p q hp hq
      split <;> omega
    exact key _ _ h0 h1

/-- A clamped shift: `x[max(gid - 5, 3)]`. The index comes from the primitive. -/
def shiftMax : ElemKernel .real := kernel% [x] =>
  return x[imaxP(gid - 5, 3)]

/-- The trace of every matrix plus `floor(2.5 x)`. -/
def traceFloor (n : Nat) : ElemKernel .real := kernel% [A : real[n, n], x] =>
  return traceF(A[gid]) + floorP(x[gid] * 2.5)

/-- The Rayleigh quotient of every matrix with every vector. -/
def rayleighK (n : Nat) : ElemKernel .real := kernel% [A : real[n, n], v : real[n]] =>
  return rayleigh(A[gid], v[gid])

/-- A polynomial per work item, evaluated at a point per work item. -/
def hornerK (n : Nat) : ElemKernel .real := kernel% [c : real[n], x] =>
  return horner(c[gid], x[gid])

/-- A function that calls functions, called twice with the same arguments. -/
def traceRayleighK (n : Nat) : ElemKernel .real := kernel% [A : real[n, n], v : real[n]] =>
  let a := A[gid]
  return traceRayleigh(a, v[gid]) - traceF(a) * rayleigh(a, v[gid])

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

def traceFloorT {N n : Nat} (A : Tensor (SmallTensor R h(n, n)) (Fin N)) (x : R^[N]) : R^[N] :=
  (traceFloor n).run () (↑A, ↑x, ()) (Fin N)

/-- In every model: the kernel computes NumLean's trace and the model's `floor`. -/
theorem traceFloor_getElem {N n : Nat} (A : Tensor (SmallTensor R h(n, n)) (Fin N)) (x : R^[N]) (i : Fin N) :
    (traceFloorT A x)[i] = SmallTensor.trace A[i] + ROps.floor (x[i] * litSciVal 25 true 1) := by
  refine (ElemKernel.Lemmas.getElem_run (traceFloor n) _ _ (Fin N) i).trans ?_
  simp only [traceFloor, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Env.set, RBin.eval, KFun.correct,
    Prim.Lemmas.eval_call, EArgs.eval, Vars.vals, Expr.loadN, Bufs.get, Ins.views]
  rw [BufView.Lemmas.read_natCast _ _ i.isLt, BufView.Lemmas.read_natCast _ _ i.isLt, AnyBuf.Lemmas.view_ofTensorArr_get,
    AnyBuf.Lemmas.view_ofTensor_get]
  rfl

end

/--
info: 'NumLean.Tests.KernelLang.Functions.traceFloor_getElem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms traceFloor_getElem

/-! ### The kernels on host tensors against NumLean's own functions -/

def A4 (N : Nat) : Tensor (SmallTensor Float64 h(4, 4)) (Fin N) := Tensor.ofFn fun i =>
  SmallTensor.ofFn2 fun (a b : Fin 4) => Util.g64 3 (i.val * 16 + a.val * 4 + b.val)

def x1 (N : Nat) : Float64^[N] := Tensor.ofFn fun i => 40.0 * Util.g64 77 i.val

def V4 (N : Nat) : Tensor (SmallTensor Float64 h(4)) (Fin N) := Tensor.ofFn fun i =>
  SmallTensor.ofFn1 fun (a : Fin 4) => 0.5 + Util.g64 9 (i.val * 4 + a.val)

-- a user-defined primitive (floor) and a user-defined library function (trace): host = trace + floor
#guard
  let (A, x) := (A4 12, x1 12)
  mism64 (traceFloorT A x).data.toArray
    (Tensor.ofFn fun i => SmallTensor.trace A[i] + Float.floor (x[i] * 2.5) : Float64^[12]).data.toArray == 0
-- a function with two arguments and a `let`, calling `matvec` and `dot`: host = its specification
#guard
  let (A, V) := (A4 12, V4 12)
  mism64 ((rayleighK 4).run () (↑A, ↑V, ()) (Fin 12) : Float64^[12]).data.toArray
    (Tensor.ofFn fun i => SmallTensor.dot V[i] (SmallTensor.matVecMul A[i] V[i]) / SmallTensor.dot V[i] V[i] :
      Float64^[12]).data.toArray == 0
-- a function that calls functions: the same value computed two ways, so the difference is exactly zero
#guard ((traceRayleighK 4).run () (↑(A4 12), ↑(V4 12), ()) (Fin 12) : Float64^[12]).data.toArray.all (· == 0)
-- a function with a mutable local and a loop: host = its specification
#guard
  let (V, x) := (V4 12, x1 12)
  mism64 ((hornerK 4).run () (↑V, ↑x, ()) (Fin 12) : Float64^[12]).data.toArray
    (Tensor.ofFn fun i => Fin.foldl 4 (fun acc k => acc * x[i] + V[i][k]) 0 : Float64^[12]).data.toArray == 0
-- an integer primitive (max): host = x[max(i - 5, 3)]
#guard
  let x := x1 12
  mism64 (shiftMax.run () (↑x, ()) (Fin 12) : Float64^[12]).data.toArray
    (Tensor.ofFn fun i => x.data.toArray[max (i.val - 5) 3]! : Float64^[12]).data.toArray == 0

end NumLean.Tests.KernelLang.Functions
