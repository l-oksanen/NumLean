/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled
public import NumLean.Kernel.Host.TestLemmas
public import NumLean.Kernel.Run.InPlaceLemmas
import all Init.Util

/-!
# Launches of a compiled kernel: they are the launches of the kernel

For a compiled kernel `c : Host.Compiled R`, in the namespace `Host.Compiled.Lemmas`:

* `launch_eq`: the one launch is the reference semantics of `c.k` (`Kernel.evalTensorAt`); from it `runAt_eq`,
  `run_eq`, `runInPlace_eq`, and for the launches with proofs `runAtPre_eq`, `runPre_eq`, `runInPlacePre_eq`, every
  launch is the reference (`Kernel.evalTensorAt`, `Kernel.evalTensor`, `Kernel.evalAll`), for every team word;
  `runAtIn_eq` likewise;
* `run_eq_run`, `runInPlace_eq_runInPlace`: so it is the
  launch of `c.k` through any instance of `KernelOps R`;
* `test_sound`: the C is called only for a launch that passed the tests of `Host/Test.lean`
  (`Host.Lemmas.test_sound` for the plan that the compiled kernel holds). (`test_eq`, that the test of a compiled
  kernel is the test of its plan, and `callsPre_of_test` are in `Host/Compiled.lean`: the launches use them.)

`Host.Lemmas.semantics_eq`: the launch that does not run the C is the semantics it is given (the message is
`dbgTrace`, whose definition this file reads with `import all Init.Util`).

These follow from the logical definition of `Host.Compiled.trustedCall`, the one trusted declaration
(`Host/Compiled.lean`): they say what the launches are in the logic, and they are as true of the compiled code as
that declaration's assumption is.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The launch that does not run the C is the semantics it is given.** -/
theorem Lemmas.semantics_eq {α : Type} {what why : Unit → String} (f : Unit → α) : semantics what why f = f () :=
  rfl

end NumLean.KernelLang.Host

namespace NumLean.KernelLang.Host.Compiled

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The launch of a compiled kernel is the reference**, for every in-place condition, proof of the launch
obligation and team word. -/
theorem Lemmas.launch_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hinp : inp ≠ c.noAlias → ∃ j : Var c.k.sig.bufs .real, inp = j.idx ∧ (ins.get j).tensor ≍ init ∧
      c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims inp m)
    (proved : Bool) (hp : proved = true → c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) (team : Nat)
    (hteam : 1 < team → c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) :
    c.launch params ins gdims o inp init hinp proved hp team hteam = c.k.evalTensorAt params ins gdims o init := by
  unfold launch
  dsimp only
  split
  · exact Host.Lemmas.semantics_eq _
  · rfl

/-- **The output number `o` of a launch of a compiled kernel is the reference.** -/
theorem Lemmas.runAt_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) :
    c.runAt params ins gdims o init = c.k.evalTensorAt params ins gdims o init :=
  Lemmas.launch_eq ..

/-- **The output number `o` of a launch of a compiled kernel with a proof of the launch obligation is the
reference.** -/
theorem Lemmas.runAtPre_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) :
    c.runAtPre params ins gdims o init hp = c.k.evalTensorAt params ins gdims o init :=
  Lemmas.launch_eq ..

/-- **The launch of a compiled kernel with a proof of the launch obligation is the reference**, for every team
word. -/
theorem Lemmas.runPre_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m)
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) {team : Nat} :
    c.runPre params ins gdims init h hp team = c.k.evalTensor params ins gdims init :=
  Lemmas.launch_eq ..

/-- **The update in place of a compiled kernel with a proof of the launch obligation is the reference**, for
every team word. -/
theorem Lemmas.runInPlacePre_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size)
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) {team : Nat} :
    c.runInPlacePre params ins gdims j h hs hp team = c.k.evalTensor params ins gdims (ins.get j).tensor :=
  Lemmas.launch_eq ..

/-- **The output number `o` of a launch of a compiled kernel whose caller proves the bounds is the reference.** -/
theorem Lemmas.runAtIn_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims)
    (hl : ∀ g < axesSize gdims,
      c.k.body.GuardedLoadsInBounds c.k.groupSize gdims params (Ins.views c.k.sig.bufs ins) g () c.k.initState)
    (hs : ∀ g < axesSize gdims,
      c.k.body.StoresInBounds c.k.sharedSizes (osizes o (m / (c.k.sig.outs.map Ty.width).getD o 1)) c.k.groupSize gdims
        params (Ins.views c.k.sig.bufs ins) g () c.k.initState) :
    c.runAtIn params ins gdims o init hp hl hs = c.k.evalTensorAt params ins gdims o init := by
  unfold runAtIn
  dsimp only
  split
  · exact Host.Lemmas.semantics_eq _
  · rfl

omit [ROps R] in
/-- The call of the C for a verdict is the call of the text that `which` chooses. -/
theorem Lemmas.callOf_eq_callAt (c : Compiled R) (v : Verdict) : c.callOf v = c.callAt (c.which v) := by
  unfold callOf which callAt
  cases c.wide with
  | none => cases v <;> rfl
  | some wd =>
    obtain ⟨sup, w32, w64⟩ := wd
    cases sup <;> cases v <;> rfl

omit [ROps R] in
/-- **The four calls written on the operands of a launch are the call of the C for a verdict**, when each is the
call of its text on the launch. -/
theorem Lemmas.plain_eq (c : Compiled R) (v : Verdict) (m o inp : Nat) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (f32 f64 fw32 fw64 : UInt8 → Rs → Rs)
    (h32 : ∀ flag out, f32 flag out = c.callAt .c32 out m o inp flag params ins gdims 1)
    (h64 : ∀ flag out, f64 flag out = c.callAt .c64 out m o inp flag params ins gdims 1)
    (hw32 : ∀ flag out, fw32 flag out = c.callAt .w32 out m o inp flag params ins gdims 1)
    (hw64 : ∀ flag out, fw64 flag out = c.callAt .w64 out m o inp flag params ins gdims 1) :
    (fun out => c.plain v f32 f64 fw32 fw64 out) = fun out => c.callOf v out m o inp v.flag params ins gdims 1 := by
  funext out
  rw [Lemmas.callOf_eq_callAt]
  unfold plain
  cases c.which v
  · exact h32 _ _
  · exact h64 _ _
  · exact hw32 _ _
  · exact hw64 _ _

omit [ROps R] in
/-- **The test of a launch from the straight-line test on its operands**: `tp` is the test of the literal on the
launch (the test `X.testP<p>` of `@[kernel_extern]`), `cold` the test of the launch; the first runs when the
literal is the plan. -/
theorem Lemmas.test_plain (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (m : Nat) (proved : Bool) (tp : Verdict)
    (htp : tp = c.lit.test c.k params ins gdims 0 m proved) (cold : Verdict)
    (hcold : cold = c.test params ins gdims 0 m proved) :
    (if c.litOK () = true then tp else cold) = c.test params ins gdims 0 m proved := by
  subst hcold
  split
  · next h =>
    have e : c.test params ins gdims 0 m proved = c.test0 params ins gdims m proved := by
      show (if c.litOK () = true then _ else _) = _
      simp only [h, ↓reduceIte]
    rw [e, c.test0_eq, htp]
  · rfl

/-- **A launch of a compiled kernel on operands given as code is the reference.** -/
theorem Lemmas.runOnOperands_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m)) (t : Verdict)
    (ht : t = c.test params ins gdims o m) (run : Verdict → Rs → Rs)
    (hrun : ∀ v, run v = fun out => c.callOf v out m o inp v.flag params ins gdims 1)
    (slow : Unit → Tensor R (Fin m)) (hslow : slow () = c.slowAt params ins gdims o init) :
    c.runOnOperands params ins gdims o inp init t ht run hrun slow hslow = c.k.evalTensorAt params ins gdims o init := by
  unfold runOnOperands
  dsimp only
  split
  · rw [hslow]
    exact Host.Lemmas.semantics_eq _
  · rfl

/-- **The launch of a compiled kernel is the reference**, for every team word. -/
theorem Lemmas.run_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) {team : Nat} :
    c.run params ins gdims init h team = c.k.evalTensor params ins gdims init :=
  Lemmas.launch_eq ..

/-- **The launch of a compiled kernel is the launch of its kernel**, through any instance of `KernelOps`. -/
theorem Lemmas.run_eq_run [KernelOps R] (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) {team : Nat} :
    c.run params ins gdims init h team = c.k.run params ins gdims init h :=
  (Lemmas.run_eq c params ins gdims init h).trans (Kernel.Lemmas.run_eq c.k params ins gdims init h).symm

/-- **The update in place of a compiled kernel is the reference**, for every team word. -/
theorem Lemmas.runInPlace_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size) {team : Nat} :
    c.runInPlace params ins gdims j h hs team = c.k.evalTensor params ins gdims (ins.get j).tensor :=
  Lemmas.launch_eq ..

/-- **The update in place of a compiled kernel is the update in place of its kernel**, through any instance of
`KernelOps`. -/
theorem Lemmas.runInPlace_eq_runInPlace [KernelOps R] (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size) {team : Nat} :
    c.runInPlace params ins gdims j h hs team = c.k.runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlace_eq c params ins gdims j h hs).trans (Kernel.Lemmas.runInPlace_eq c.k params ins gdims j h hs).symm

/-- **The C of a compiled kernel runs only for a launch that passed the tests**: `Host.Lemmas.test_sound` for
the test that the launches of `Host/Compiled.lean` ask, `Host.Compiled.test`. -/
theorem Lemmas.test_sound' (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (proved : Bool) (w : IntW) (h : (c.test params ins gdims o m proved).width? = some w) :
    (proved = false → c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) ∧
    gridOK (Codegen.gridRank c.k) gdims = true ∧ storesOK c.k.sig.bufs ins = true ∧
    (∃ w' : IntW, c.k.launchWidth params ins gdims (osizes o ((m + (c.k.sig.outs.map Ty.width).getD o 1 - 1)
      / (c.k.sig.outs.map Ty.width).getD o 1)) = some w' ∧ w'.limit ≤ w.limit) ∧
    m < w.limit ∧
    ((c.test params ins gdims o m proved).allIn = true →
      c.k.launchInBounds params ins gdims (osizes o (m / (c.k.sig.outs.map Ty.width).getD o 1)) true = true) := by
  rw [Lemmas.test_eq] at h ⊢
  exact Host.Lemmas.test_sound c.k params ins gdims o m proved w h

/-- **The C of a compiled kernel runs only for a launch that passed the tests**: `Host.Lemmas.test_sound` for the
plan that the compiled kernel holds (`Lemmas.test_sound'` is the same for `Host.Compiled.test`, whose verdict
the launches of `Host/Compiled.lean` call `Host.Compiled.trustedCall` with). -/
theorem Lemmas.test_sound (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (proved : Bool) (w : IntW)
    (h : ((c.plan ()).test c.k params ins gdims o m proved).width? = some w) :
    (proved = false → c.k.CallsPre params (Ins.views c.k.sig.bufs ins) gdims) ∧
    gridOK (Codegen.gridRank c.k) gdims = true ∧ storesOK c.k.sig.bufs ins = true ∧
    (∃ w' : IntW, c.k.launchWidth params ins gdims (osizes o ((m + (c.k.sig.outs.map Ty.width).getD o 1 - 1)
      / (c.k.sig.outs.map Ty.width).getD o 1)) = some w' ∧ w'.limit ≤ w.limit) ∧
    m < w.limit ∧
    (((c.plan ()).test c.k params ins gdims o m proved).allIn = true →
      c.k.launchInBounds params ins gdims (osizes o (m / (c.k.sig.outs.map Ty.width).getD o 1)) true = true) := by
  rw [c.plan_eq] at h ⊢
  exact Host.Lemmas.test_sound c.k params ins gdims o m proved w h

end NumLean.KernelLang.Host.Compiled
