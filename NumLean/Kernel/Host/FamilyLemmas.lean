module

public import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Family

/-!
# The compiled code of a given kernel and of a family: its launches are the launches of the kernel

* `Host.Code.Lemmas.run_eq`, `runAt_eq`, `runInPlace_eq`, `runAll_eq`, `runAllInPlace_eq`: a launch of the compiled code of
  `k` is the reference semantics of `k`; `run_eq_run`, `runInPlace_eq_runInPlace`: so it is the launch of `k`
  through any instance of `KernelOps R`;
* `Host.Family.Lemmas.run_eq`, `runInPlace_eq`, `run_eq_run`, `runInPlace_eq_runInPlace`: the same for the
  member `r` of a family, whether the table has its compiled code or not.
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
    {m : Nat} (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    c.run params ins gdims init h = k.evalTensor params ins gdims init := by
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
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    c.run params ins gdims init h = k.run params ins gdims init h :=
  (Lemmas.run_eq c params ins gdims init h).trans (KernelOps.run_eq k params ins gdims init h).symm

/-- **The update in place of the compiled code of `k` is the reference.** -/
theorem Lemmas.runInPlace_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    c.runInPlace params ins gdims j h hs = k.evalTensor params ins gdims (ins.get j).tensor := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runInPlace_eq c params ins gdims j h hs

/-- **The update in place of the compiled code of `k` is the update in place of `k`**, through any instance of
`KernelOps`. -/
theorem Lemmas.runInPlace_eq_runInPlace [KernelOps R] (c : Code k R) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    c.runInPlace params ins gdims j h hs = k.runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlace_eq c params ins gdims j h hs).trans (KernelOps.runInPlace_eq k params ins gdims j h hs).symm

/-- **The launch of the compiled code of `k`, every output, is the reference.** -/
theorem Lemmas.runAll_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {ms : List Nat} (inits : Outs R ms) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    c.runAll params ins gdims inits h = k.evalAll params ins gdims inits := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runAll_eq c params ins gdims inits h

/-- **The launch of the compiled code of `k`, every output stored as declared, is the reference.** -/
theorem Lemmas.runAllInPlace_eq (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) :
    c.runAllInPlace params ins gdims ds inits h hs = k.evalAll params ins gdims (OutDecl.outs ins ds inits) := by
  obtain ⟨c, rfl⟩ := c
  exact Compiled.Lemmas.runAllInPlace_eq c params ins gdims ds inits h hs

end Code

namespace Family

variable {fam : Nat → Kernel}

/-- **The launch of a member of a family is the reference**, compiled or not. -/
theorem Lemmas.run_eq (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) :
    F.run r params ins gdims init h = (fam r).evalTensor params ins gdims init := by
  unfold run
  split
  · exact Code.Lemmas.run_eq _ params ins gdims init h
  · exact Host.Lemmas.semantics_eq _

/-- **The launch of a member of a family is the launch of that kernel**, through any instance of `KernelOps`. -/
theorem Lemmas.run_eq_run [KernelOps R] (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) :
    F.run r params ins gdims init h = (fam r).run params ins gdims init h :=
  (Lemmas.run_eq F r params ins gdims init h).trans (KernelOps.run_eq (fam r) params ins gdims init h).symm

/-- **The update in place of a member of a family is the reference**, compiled or not. -/
theorem Lemmas.runInPlace_eq (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (j : Var (fam r).sig.bufs .real)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims (ins.get j).size)
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size) :
    F.runInPlace r params ins gdims j h hs = (fam r).evalTensor params ins gdims (ins.get j).tensor := by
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
    (hs : (fam r).InPlace params (Ins.views (fam r).sig.bufs ins) gdims j.idx (ins.get j).size) :
    F.runInPlace r params ins gdims j h hs = (fam r).runInPlace params ins gdims j h hs :=
  (Lemmas.runInPlace_eq F r params ins gdims j h hs).trans
    (KernelOps.runInPlace_eq (fam r) params ins gdims j h hs).symm

end Family

end NumLean.KernelLang.Host
