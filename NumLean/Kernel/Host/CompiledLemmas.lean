module

public import NumLean.Kernel.Host.Compiled
public import NumLean.Kernel.Host.TestLemmas
import all Init.Util

/-!
# Launches of a compiled kernel: they are the launches of the kernel

For a compiled kernel `c : Host.Compiled R`, in the namespace `Host.Compiled.Lemmas`:

* `runAt_eq`, `run_eq`, `runInPlace_eq`, `runAll_eq`, `runAllInPlace_eq`: every launch is the reference semantics
  of `c.k` (`Kernel.evalTensorAt`, `Kernel.evalTensor`, `Kernel.evalAll`);
* `run_eq_run`, `runInPlace_eq_runInPlace`, `runAll_eq_runAll`, `runAllInPlace_eq_runAllInPlace`: so it is the
  launch of `c.k` through any instance of `KernelOps R`;
* `test_sound`: the C is called only for a launch that passed the tests of `Host/Test.lean`
  (`Host.Lemmas.test_sound` for the plan that the compiled kernel holds).

`Host.Lemmas.semantics_eq`: the launch that does not run the C is the semantics it is given (the message is
`dbgTrace`, whose definition this file reads with `import all Init.Util`).

These follow from the logical definition of `Host.Compiled.store`, the one trusted declaration
(`Host/Compiled.lean`): they say what the launches are in the logic, and they are as true of the compiled code as
that declaration's assumption is.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The launch that does not run the C is the semantics it is given.** -/
theorem Lemmas.semantics_eq {α : Type} (f : Unit → α) : semantics f = f () := by
  unfold semantics dbgTrace
  rfl

end NumLean.KernelLang.Host

namespace NumLean.KernelLang.Host.Compiled

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The output number `o` of a launch of a compiled kernel is the reference.** -/
theorem Lemmas.runAt_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) :
    c.runAt params ins gdims o init = c.k.evalTensorAt params ins gdims o init := by
  unfold runAt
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
    (h32 : ∀ flag out, f32 flag out = c.callAt .c32 out m o inp flag params ins gdims)
    (h64 : ∀ flag out, f64 flag out = c.callAt .c64 out m o inp flag params ins gdims)
    (hw32 : ∀ flag out, fw32 flag out = c.callAt .w32 out m o inp flag params ins gdims)
    (hw64 : ∀ flag out, fw64 flag out = c.callAt .w64 out m o inp flag params ins gdims) :
    (fun out => c.plain v f32 f64 fw32 fw64 out) = fun out => c.callOf v out m o inp v.flag params ins gdims := by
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
    (gdims : List Nat) (m : Nat) (tp : Verdict) (htp : tp = c.lit.test c.k params ins gdims 0 m) (cold : Verdict)
    (hcold : cold = c.test params ins gdims 0 m) :
    (if c.litOK () = true then tp else cold) = c.test params ins gdims 0 m := by
  subst hcold
  split
  · next h =>
    have e : c.test params ins gdims 0 m = c.test0 params ins gdims m := by
      show (if c.litOK () = true then _ else _) = _
      simp only [h, ↓reduceIte]
    rw [e, c.test0_eq, htp]
  · rfl

/-- **A launch of a compiled kernel on operands given as code is the reference.** -/
theorem Lemmas.runBy_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o inp : Nat) {m : Nat} (init : Tensor R (Fin m)) (t : Verdict)
    (ht : t = c.test params ins gdims o m) (w64 : Bool) (run : Verdict → Rs → Rs)
    (hrun : ∀ v, run v = fun out => c.callOf v out m o inp v.flag params ins gdims)
    (slow : Unit → Tensor R (Fin m)) (hslow : slow () = c.slowAt params ins gdims o init) :
    c.runBy params ins gdims o inp init t ht w64 run hrun slow hslow = c.k.evalTensorAt params ins gdims o init := by
  unfold runBy
  split
  · rw [hslow]
    exact Host.Lemmas.semantics_eq _
  · rfl

/-- **The launch of a compiled kernel is the reference.** -/
theorem Lemmas.run_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) :
    c.run params ins gdims init h = c.k.evalTensor params ins gdims init :=
  Lemmas.runAt_eq c params ins gdims 0 init

/-- **The launch of a compiled kernel is the launch of its kernel**, through any instance of `KernelOps`. -/
theorem Lemmas.run_eq_run [KernelOps R] (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims m) :
    c.run params ins gdims init h = c.k.run params ins gdims init h :=
  (Lemmas.run_eq c params ins gdims init h).trans (KernelOps.run_eq c.k params ins gdims init h).symm

/-- **The update in place of a compiled kernel is the reference.** -/
theorem Lemmas.runInPlace_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    c.runInPlace params ins gdims j h hs = c.k.evalTensor params ins gdims (ins.get j).tensor := by
  unfold runInPlace
  split
  · exact Host.Lemmas.semantics_eq _
  · rfl

/-- **The update in place of a compiled kernel is the update in place of its kernel**, through any instance of
`KernelOps`. -/
theorem Lemmas.runInPlace_eq_runInPlace [KernelOps R] (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (j : Var c.k.sig.bufs .real)
    (h : c.k.Independent params (Ins.views c.k.sig.bufs ins) gdims (ins.get j).size)
    (hs : c.k.InPlace params (Ins.views c.k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    c.runInPlace params ins gdims j h hs = c.k.runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlace_eq c params ins gdims j h hs).trans (KernelOps.runInPlace_eq c.k params ins gdims j h hs).symm

/-- The outputs from the number `j` on are the reference. -/
theorem Lemmas.runFrom_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) : (j : Nat) → {ms : List Nat} → (inits : Outs R ms) →
    c.runFrom params ins gdims j inits = c.k.evalFrom params ins gdims j inits
  | _, [], _ => rfl
  | j, _ :: _, (t, ts) => by
    show (c.runAt params ins gdims j t, c.runFrom params ins gdims (j + 1) ts) = _
    rw [Lemmas.runAt_eq, Lemmas.runFrom_eq c params ins gdims (j + 1) ts]
    rfl

/-- **The launch of a compiled kernel, every output, is the reference.** -/
theorem Lemmas.runAll_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : c.k.IndependentAll params (Ins.views c.k.sig.bufs ins) gdims ms) :
    c.runAll params ins gdims inits h = c.k.evalAll params ins gdims inits :=
  Lemmas.runFrom_eq c params ins gdims 0 inits

/-- **The launch of a compiled kernel, every output, is the launch of its kernel**, through any instance of
`KernelOps`. -/
theorem Lemmas.runAll_eq_runAll [KernelOps R] (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : c.k.IndependentAll params (Ins.views c.k.sig.bufs ins) gdims ms) :
    c.runAll params ins gdims inits h = c.k.runAll params ins gdims inits h :=
  (Lemmas.runAll_eq c params ins gdims inits h).trans (KernelOps.runAll_eq c.k params ins gdims inits h).symm

/-- **The launch of a compiled kernel, every output stored as declared, is the reference.** -/
theorem Lemmas.runAllInPlace_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl c.k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : c.k.IndependentAll params (Ins.views c.k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : c.k.InPlaceAll params ins gdims ds) :
    c.runAllInPlace params ins gdims ds inits h hs = c.k.evalAll params ins gdims (OutDecl.outs ins ds inits) :=
  Lemmas.runFrom_eq c params ins gdims 0 (OutDecl.outs ins ds inits)

/-- **The launch of a compiled kernel, every output stored as declared, is the launch of its kernel**, through
any instance of `KernelOps`. -/
theorem Lemmas.runAllInPlace_eq_runAllInPlace [KernelOps R] (c : Compiled R) (params : Env R c.k.sig.params)
    (ins : Ins R c.k.sig.bufs) (gdims : List Nat) (ds : List (OutDecl c.k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : c.k.IndependentAll params (Ins.views c.k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : c.k.InPlaceAll params ins gdims ds) :
    c.runAllInPlace params ins gdims ds inits h hs = c.k.runAllInPlace params ins gdims ds inits h hs :=
  (Lemmas.runAllInPlace_eq c params ins gdims ds inits h hs).trans
    (KernelOps.runAllInPlace_eq c.k params ins gdims ds inits h hs).symm

omit [ROps R] in
/-- **The test of a launch of a compiled kernel is `Host.Plan.test` of the plan of its kernel**: the
straight-line code of the output `0` is the test of the literal (`test0_eq`, checked by the kernel of Lean), and
it runs only when the literal is the plan (`litOK_eq`). -/
theorem Lemmas.test_eq (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) :
    c.test params ins gdims o m = (Plan.of c.k).test c.k params ins gdims o m := by
  unfold test
  cases o with
  | zero =>
    show (if c.litOK () = true then _ else _) = _
    split
    · next h =>
      rw [c.litOK_eq, Plan.same, decide_eq_true_eq] at h
      rw [c.test0_eq, h]
    · rw [c.plan_eq]
  | succ o => rw [c.plan_eq]

/-- **The C of a compiled kernel runs only for a launch that passed the tests**: `Host.Lemmas.test_sound` for
the test that the launches of `Host/Compiled.lean` ask, `Host.Compiled.test`. -/
theorem Lemmas.test_sound' (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (w : IntW) (h : (c.test params ins gdims o m).width? = some w) :
    gridOK (Codegen.gridRank c.k) gdims = true ∧ storesOK c.k.sig.bufs ins = true ∧
    (∃ w' : IntW, c.k.launchWidth params ins gdims (osizes o ((m + (c.k.sig.outs.map Ty.width).getD o 1 - 1)
      / (c.k.sig.outs.map Ty.width).getD o 1)) = some w' ∧ w'.limit ≤ w.limit) ∧
    m < w.limit ∧
    ((c.test params ins gdims o m).allIn = true →
      c.k.launchInBounds params ins gdims (osizes o (m / (c.k.sig.outs.map Ty.width).getD o 1)) true = true) := by
  rw [Lemmas.test_eq] at h ⊢
  exact Host.Lemmas.test_sound c.k params ins gdims o m w h

/-- **The C of a compiled kernel runs only for a launch that passed the tests**: `Host.Lemmas.test_sound` for the
plan that the compiled kernel holds (`Lemmas.test_sound'` is the same for `Host.Compiled.test`, whose verdict
the launches of `Host/Compiled.lean` call `Host.Compiled.store` with). -/
theorem Lemmas.test_sound (c : Compiled R) (params : Env R c.k.sig.params) (ins : Ins R c.k.sig.bufs)
    (gdims : List Nat) (o m : Nat) (w : IntW) (h : ((c.plan ()).test c.k params ins gdims o m).width? = some w) :
    gridOK (Codegen.gridRank c.k) gdims = true ∧ storesOK c.k.sig.bufs ins = true ∧
    (∃ w' : IntW, c.k.launchWidth params ins gdims (osizes o ((m + (c.k.sig.outs.map Ty.width).getD o 1 - 1)
      / (c.k.sig.outs.map Ty.width).getD o 1)) = some w' ∧ w'.limit ≤ w.limit) ∧
    m < w.limit ∧
    (((c.plan ()).test c.k params ins gdims o m).allIn = true →
      c.k.launchInBounds params ins gdims (osizes o (m / (c.k.sig.outs.map Ty.width).getD o 1)) true = true) := by
  rw [c.plan_eq] at h ⊢
  exact Host.Lemmas.test_sound c.k params ins gdims o m w h

end NumLean.KernelLang.Host.Compiled
