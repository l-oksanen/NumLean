/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.Registry

/-!
# The launches through the registry: they are the launches

`Host.Lemmas.launch_eq`, `launchInPlace_eq` (the reference semantics, whatever the registry holds) and
`Host.Lemmas.launch_eq_run`, `launchInPlace_eq_runInPlace` (the launch of the kernel, through any instance of
`KernelOps`), for the launches of `Host/Compiled/Registry.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Host

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The launch through the registry is the reference**, whatever code the registry holds. -/
theorem Lemmas.launch_eq (k : Kernel) [HasCode k R] (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    launch k params ins gdims init h = k.evalTensor params ins gdims init := by
  unfold launch
  split
  · exact Code.Lemmas.run_eq _ params ins gdims init h
  · exact Host.Lemmas.semantics_eq _

/-- **The update in place through the registry is the reference**, whatever code the registry holds. -/
theorem Lemmas.launchInPlace_eq (k : Kernel) [HasCode k R] (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    launchInPlace k params ins gdims j h hs = k.evalTensor params ins gdims (ins.get j).tensor := by
  unfold launchInPlace
  split
  · exact Code.Lemmas.runInPlace_eq _ params ins gdims j h hs
  · exact Host.Lemmas.semantics_eq _

/-- **The launch through the registry is the launch of the kernel**, through any instance of `KernelOps`. -/
theorem Lemmas.launch_eq_run [KernelOps R] (k : Kernel) [HasCode k R] (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    launch k params ins gdims init h = k.run params ins gdims init h :=
  (Lemmas.launch_eq k params ins gdims init h).trans (Kernel.Lemmas.run_eq k params ins gdims init h).symm

/-- **The update in place through the registry is the update in place of the kernel**, through any instance of
`KernelOps`. -/
theorem Lemmas.launchInPlace_eq_runInPlace [KernelOps R] (k : Kernel) [HasCode k R] (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    launchInPlace k params ins gdims j h hs = k.runInPlace params ins gdims j h hs :=
  (Lemmas.launchInPlace_eq k params ins gdims j h hs).trans (Kernel.Lemmas.runInPlace_eq k params ins gdims j h hs).symm

end Host

end NumLean.KernelLang
