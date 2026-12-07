/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Compiled.Code

/-!
# The compiled code of a given kernel and of a family: its launches are the launches of the kernel

* `Host.Code.Lemmas.run_eq`, `runAt_eq`, `runInPlace_eq`, `runAtPre_eq`, `runPre_eq`, `runInPlacePre_eq`,
  `runAtIn_eq`: a launch of the compiled code of `k` is the reference semantics of `k`; `run_eq_run`,
  `runInPlace_eq_runInPlace`, `runPre_eq_run`, `runInPlacePre_eq_runInPlace`: so it is the launch of `k` through
  any instance of `KernelOps R`;
* `Host.Family.Lemmas.run_eq`, `runInPlace_eq`, `runPre_eq`, `runInPlacePre_eq`, `run_eq_run`,
  `runInPlace_eq_runInPlace`, `runPre_eq_run`, `runInPlacePre_eq_runInPlace`: the same for the member `r` of a
  family, whether the table has its compiled code or not.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Code

variable {k : Kernel}

/-- **The launch of the compiled code of `k` is the reference.** -/
theorem Lemmas.run_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    {team : Nat} : c.run params ins gdims init h team = k.evalTensor params ins gdims init := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.run_eq c params ins gdims init h

/-- **The output number `o` of a launch of the compiled code of `k` is the reference.** -/
theorem Lemmas.runAt_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (o : Nat) {m : Nat} (init : Tensor R (Fin m)) :
    c.runAt params ins gdims o init = k.evalTensorAt params ins gdims o init := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runAt_eq c params ins gdims o init

/-- **The launch of the compiled code of `k` is the launch of `k`**, through any instance of `KernelOps`. -/
theorem Lemmas.run_eq_run [KernelOps R] (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) {team : Nat} :
    c.run params ins gdims init h team = k.run params ins gdims init h :=
  (Lemmas.run_eq c params ins gdims init h).trans (Kernel.Lemmas.run_eq k params ins gdims init h).symm

/-- **The update in place of the compiled code of `k` is the reference.** -/
theorem Lemmas.runInPlace_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) {team : Nat} :
    c.runInPlace params ins gdims j h hs team = k.evalTensor params ins gdims (ins.get j).tensor := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runInPlace_eq c params ins gdims j h hs

/-- **The update in place of the compiled code of `k` is the update in place of `k`**, through any instance of
`KernelOps`. -/
theorem Lemmas.runInPlace_eq_runInPlace [KernelOps R] (c : Code k R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) {team : Nat} :
    c.runInPlace params ins gdims j h hs team = k.runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlace_eq c params ins gdims j h hs).trans (Kernel.Lemmas.runInPlace_eq k params ins gdims j h hs).symm

/-- **The output number `o` of a launch of the compiled code of `k` with a proof of the launch obligation is the
reference.** -/
theorem Lemmas.runAtPre_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    c.runAtPre params ins gdims o init hp = k.evalTensorAt params ins gdims o init := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runAtPre_eq c params ins gdims o init hp

/-- **The launch of the compiled code of `k` with a proof of the launch obligation is the reference.** -/
theorem Lemmas.runPre_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) {team : Nat} :
    c.runPre params ins gdims init h hp team = k.evalTensor params ins gdims init := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runPre_eq c params ins gdims init h hp

/-- **The launch of the compiled code of `k` with a proof of the launch obligation is the launch of `k`**,
through any instance of `KernelOps`. -/
theorem Lemmas.runPre_eq_run [KernelOps R] (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) {team : Nat} :
    c.runPre params ins gdims init h hp team = k.run params ins gdims init h :=
  (Lemmas.runPre_eq c params ins gdims init h hp (team := team)).trans (Kernel.Lemmas.run_eq k params ins gdims init h).symm

/-- **The update in place of the compiled code of `k` with a proof of the launch obligation is the reference.** -/
theorem Lemmas.runInPlacePre_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) {team : Nat} :
    c.runInPlacePre params ins gdims j h hs hp team = k.evalTensor params ins gdims (ins.get j).tensor := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runInPlacePre_eq c params ins gdims j h hs hp

/-- **The update in place of the compiled code of `k` with a proof of the launch obligation is the update in
place of `k`**, through any instance of `KernelOps`. -/
theorem Lemmas.runInPlacePre_eq_runInPlace [KernelOps R] (c : Code k R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size)
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) {team : Nat} :
    c.runInPlacePre params ins gdims j h hs hp team = k.runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlacePre_eq c params ins gdims j h hs hp (team := team)).trans
    (Kernel.Lemmas.runInPlace_eq k params ins gdims j h hs).symm

/-- **The output number `o` of a launch of the compiled code of `k` whose caller proves the bounds is the
reference.** -/
theorem Lemmas.runAtIn_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m))
    (hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims)
    (hl : ∀ g < axesSize gdims,
      k.body.GuardedLoadsInBounds k.groupSize gdims params (Ins.views k.sig.bufs ins) g () k.initState)
    (hs : ∀ g < axesSize gdims,
      k.body.StoresInBounds k.sharedSizes (osizes o (m / (k.sig.outs.map Ty.width).getD o 1)) k.groupSize gdims params
        (Ins.views k.sig.bufs ins) g () k.initState) :
    c.runAtIn params ins gdims o init hp hl hs = k.evalTensorAt params ins gdims o init := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runAtIn_eq c params ins gdims o init hp hl hs

end Code

namespace Family

variable {fam : Nat → Kernel}

/-- **The launch of a member of a family is the reference**, compiled or not. -/
theorem Lemmas.run_eq (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) {team : Nat} :
    F.run r params ins gdims init h team = (fam r).evalTensor params ins gdims init := by
  unfold run
  split
  · exact Code.Lemmas.run_eq _ params ins gdims init h
  · exact Host.Lemmas.semantics_eq _

/-- **The launch of a member of a family is the launch of that kernel**, through any instance of `KernelOps`. -/
theorem Lemmas.run_eq_run [KernelOps R] (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) {team : Nat} :
    F.run r params ins gdims init h team = (fam r).run params ins gdims init h :=
  (Lemmas.run_eq F r params ins gdims init h (team := team)).trans (Kernel.Lemmas.run_eq (fam r) params ins gdims init h).symm

/-- **The update in place of a member of a family is the reference**, compiled or not. -/
theorem Lemmas.runInPlace_eq (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size) {team : Nat} :
    F.runInPlace r params ins gdims j h hs team = (fam r).evalTensor params ins gdims (ins.get j).tensor := by
  unfold runInPlace
  split
  · exact Code.Lemmas.runInPlace_eq _ params ins gdims j h hs
  · exact Host.Lemmas.semantics_eq _

/-- **The update in place of a member of a family is the update in place of that kernel**, through any instance
of `KernelOps`. -/
theorem Lemmas.runInPlace_eq_runInPlace [KernelOps R] (F : Family fam R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (gdims : List Nat)
    (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size) {team : Nat} :
    F.runInPlace r params ins gdims j h hs team = (fam r).runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlace_eq F r params ins gdims j h hs (team := team)).trans
    (Kernel.Lemmas.runInPlace_eq (fam r) params ins gdims j h hs).symm

/-- **The launch of a member of a family with a proof of the launch obligation is the reference**, compiled or
not. -/
theorem Lemmas.runPre_eq (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) {team : Nat} :
    F.runPre r params ins gdims init h hp team = (fam r).evalTensor params ins gdims init := by
  unfold runPre
  split
  · exact Code.Lemmas.runPre_eq _ params ins gdims init h hp
  · exact Host.Lemmas.semantics_eq _

/-- **The launch of a member of a family with a proof of the launch obligation is the launch of that kernel**,
through any instance of `KernelOps`. -/
theorem Lemmas.runPre_eq_run [KernelOps R] (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) {team : Nat} :
    F.runPre r params ins gdims init h hp team = (fam r).run params ins gdims init h :=
  (Lemmas.runPre_eq F r params ins gdims init h hp (team := team)).trans
    (Kernel.Lemmas.run_eq (fam r) params ins gdims init h).symm

/-- **The update in place of a member of a family with a proof of the launch obligation is the reference**,
compiled or not. -/
theorem Lemmas.runInPlacePre_eq (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) {team : Nat} :
    F.runInPlacePre r params ins gdims j h hs hp team = (fam r).evalTensor params ins gdims (ins.get j).tensor := by
  unfold runInPlacePre
  split
  · exact Code.Lemmas.runInPlacePre_eq _ params ins gdims j h hs hp
  · exact Host.Lemmas.semantics_eq _

/-- **The update in place of a member of a family with a proof of the launch obligation is the update in place of
that kernel**, through any instance of `KernelOps`. -/
theorem Lemmas.runInPlacePre_eq_runInPlace [KernelOps R] (F : Family fam R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (gdims : List Nat)
    (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size)
    (hp : (fam r).CallsPre params (Ins.views (fam r).sig.bufs ins) gdims) {team : Nat} :
    F.runInPlacePre r params ins gdims j h hs hp team = (fam r).runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlacePre_eq F r params ins gdims j h hs hp (team := team)).trans
    (Kernel.Lemmas.runInPlace_eq (fam r) params ins gdims j h hs).symm

end Family

end NumLean.KernelLang.Host
