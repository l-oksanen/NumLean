/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.IndependentLemmas
public import NumLean.Kernel.Run.Launch

/-!
# The laws of the launches

In the namespace `Kernel.Lemmas`:

* `getElem_evalTensorAt`, `getElem_evalTensor`, `get_evalAll`: the entries of the reference;
* **the laws of the launches**, in every instance: `run_eq`, `runAll_eq` (`OutDecl.Lemmas.ofFresh_evalFrom`),
  `runNew_eq`, `runAllNew_eq`; `getElem_run_of_store`, `getElem_runAll`, `run_eq_runAll`;
* for the launch into fresh outputs: `runNew_eq_run`, `runAllNew_eq_runAll` (it is the launch from zeros),
  `runNewCovered_eq_runNew` (the launch with the proof that it stores entirely is that launch),
  `evalTensor_init_irrel` (the reference of a launch that stores entirely does not depend on the initial contents),
  `getElem_runNew_of_store`, `getElem_runAllNew`, `run_eq_runNew_of_covers` (a launch that stores to every
  location does not depend on the initial contents).


`KernelOps.Lemmas.eq`: two instances of `KernelOps` are equal (`KernelOps.instSubsingleton`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section AllOutputs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]
/-! ### The reference -/

/-- **An entry of the reference for the output number `j`**: the stores of the launch to that output in the
sequential order, from the contents of `init`. -/
theorem Kernel.Lemmas.getElem_evalTensorAt (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Nat) {m : Nat} (init : Tensor R (Fin m)) (i : Fin m) :
    (k.evalTensorAt params ins gdims j init)[i]
      = Stores.run m (k.outStores params (Ins.views k.sig.bufs ins) gdims j) (initFn init) i.val := by
  unfold Kernel.evalTensorAt
  rw [Tensor.Lemmas.getElem_ofFn, Stores.Lemmas.runArray_getD]
  simp only [Array.size_ofFn]
  apply Stores.Lemmas.run_congr_at
  simp [initFn, Array.getD]

/-- **An entry of the reference**: the stores of the launch to its output `0` in the sequential order, from the
contents of `init`. -/
theorem Kernel.Lemmas.getElem_evalTensor (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (i : Fin m) :
    (k.evalTensor params ins gdims init)[i]
      = Stores.run m (k.outStores params (Ins.views k.sig.bufs ins) gdims 0) (initFn init) i.val :=
  Kernel.Lemmas.getElem_evalTensorAt k params ins gdims 0 init i

/-- The tensor of the output number `j` of the reference from the output `j0` on. -/
theorem Kernel.Lemmas.get_evalFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : ∀ (j0 : Nat) {ms : List Nat} (inits : Outs R ms) (j : Fin ms.length),
    (k.evalFrom params ins gdims j0 inits).get j = k.evalTensorAt params ins gdims (j0 + j.val) (inits.get j)
  | _, [], _, j => j.elim0
  | _, _ :: _, (_, _), ⟨0, _⟩ => rfl
  | j0, _ :: _, (_, ts), ⟨j + 1, h⟩ => by
    have := get_evalFrom k params ins gdims (j0 + 1) ts ⟨j, Nat.lt_of_succ_lt_succ h⟩
    show (k.evalFrom params ins gdims (j0 + 1) ts).get ⟨j, _⟩ = _
    rw [this]
    show k.evalTensorAt params ins gdims (j0 + 1 + j) _ = k.evalTensorAt params ins gdims (j0 + (j + 1)) _
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    rfl

/-- **The tensor of the output number `j` of the reference for every output.** -/
theorem Kernel.Lemmas.get_evalAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms) (j : Fin ms.length) :
    (k.evalAll params ins gdims inits).get j = k.evalTensorAt params ins gdims j.val (inits.get j) := by
  unfold Kernel.evalAll
  rw [get_evalFrom, Nat.zero_add]

/-- The reference for outputs declared `OutDecl.fresh`, read back as outputs of their sizes, is the reference
from the given tensors. -/
theorem OutDecl.Lemmas.ofFresh_evalFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : ∀ (j0 : Nat) {ms : List Nat} (inits : Outs R ms),
    OutDecl.ofFresh ins (k.evalFrom params ins gdims j0
        (OutDecl.outs ins (ms.map OutDecl.fresh) (OutDecl.freshInits inits)))
      = k.evalFrom params ins gdims j0 inits
  | _, [], _ => rfl
  | j0, _ :: _, (t, ts) => by
    show (k.evalTensorAt params ins gdims j0 t, OutDecl.ofFresh ins (k.evalFrom params ins gdims (j0 + 1)
      (OutDecl.outs ins (List.map OutDecl.fresh _) (OutDecl.freshInits ts)))) = _
    rw [OutDecl.Lemmas.ofFresh_evalFrom k params ins gdims (j0 + 1) ts]
    rfl

/-- **The reference does not depend on the initial contents when the launch stores to every location** of its
output (`hc`): every entry is the value of the store that goes there. -/
theorem Kernel.Lemmas.evalTensor_init_irrel (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (a b : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.evalTensor params ins gdims a = k.evalTensor params ins gdims b := by
  ext d
  obtain ⟨x, hx⟩ := hc d
  have hd : (0 : Int) ≤ d.val ∧ (d.val : Int) < (m : Int) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast d.isLt⟩
  rw [getElem_evalTensor, getElem_evalTensor]
  exact (Stores.Lemmas.run_eq_writer (independent_out h) _ hx hd).trans
    (Stores.Lemmas.run_eq_writer (independent_out h) _ hx hd).symm

/-! ### The laws of the launches -/

/-- **Any two instances of `KernelOps R` are equal**: every launch of the class is fixed by its law (it is the
reference semantics), so the class has at most one value. A result therefore never depends on which backend
launched it, and a statement about a launch through one instance is one about every instance. -/
theorem KernelOps.Lemmas.eq (a b : KernelOps R) : a = b := by
  rcases a with ⟨l, le, ln, lne, lp, lnp⟩
  rcases b with ⟨l', le', ln', lne', lp', lnp'⟩
  have h1 : l = l' := by
    funext k params ins gdims ds inits h hs
    rw [le, le']
  have h2 : ln = ln' := by
    funext k params ins gdims ms covered h hc
    rw [lne, lne']
  subst h1; subst h2
  have h3 : lp = lp' := by
    funext k params ins gdims ds inits h hs hp
    exact Subtype.ext ((lp k params ins gdims ds inits h hs hp).2.trans (lp' k params ins gdims ds inits h hs hp).2.symm)
  have h4 : lnp = lnp' := by
    funext k params ins gdims ms covered h hc hp
    exact Subtype.ext ((lnp k params ins gdims ms covered h hc hp).2.trans (lnp' k params ins gdims ms covered h hc hp).2.symm)
  subst h3; subst h4
  rfl

/-- `KernelOps R` has at most one value (`KernelOps.Lemmas.eq`). -/
instance KernelOps.instSubsingleton : Subsingleton (KernelOps R) := ⟨KernelOps.Lemmas.eq⟩

variable [KernelOps R]

/-- The launch computes the reference, in every instance. -/
theorem Kernel.Lemmas.run_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.run params ins gdims init h = k.evalTensor params ins gdims init :=
  congrArg Prod.fst (KernelOps.launch_eq k params ins gdims [.fresh m] (init, ()) h ⟨trivial, List.nodup_nil⟩)

/-- **An entry of the result of a launch**: a store of the launch to the position `d` of the output gives the
entry `d` of the result of `Kernel.run` (the launch is independent, so it is the only store there). -/
theorem Kernel.Lemmas.getElem_run_of_store (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) (d : Nat) (x : R) (hd : d < m)
    (hw : ((d : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    (k.run params ins gdims init h)[(⟨d, hd⟩ : Fin m)] = x := by
  rw [run_eq, getElem_evalTensor]
  exact Stores.Lemmas.run_eq_writer (independent_out h) _ hw
    ⟨Int.natCast_nonneg _, by show (d : Int) < (m : Int); exact_mod_cast hd⟩

/-- The launch that returns every output computes the reference, in every instance. -/
theorem Kernel.Lemmas.runAll_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAll params ins gdims inits h = k.evalAll params ins gdims inits := by
  unfold Kernel.runAll
  rw [KernelOps.launch_eq]
  exact OutDecl.Lemmas.ofFresh_evalFrom k params ins gdims 0 inits

/-- **An entry of an output of a launch that returns every output**: the stores of the launch to that output in
the sequential order, from the contents of its initial tensor. -/
theorem Kernel.Lemmas.getElem_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) (j : Fin ms.length) (i : Fin ms[j.val]) :
    ((k.runAll params ins gdims inits h).get j)[i]
      = Stores.run ms[j.val] (k.outStores params (Ins.views k.sig.bufs ins) gdims j.val) (initFn (inits.get j)) i.val := by
  rw [runAll_eq, get_evalAll, getElem_evalTensorAt]

/-- **The launch with one output is the first output of the launch that returns every output.** -/
theorem Kernel.Lemmas.run_eq_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.run params ins gdims init h
      = (k.runAll params ins gdims (ms := [m]) (init, ())
          (show k.IndependentAll params (Ins.views k.sig.bufs ins) gdims [m] from h)).1 := by
  rw [runAll_eq, run_eq]
  rfl

/-! ### A launch into fresh outputs -/

/-- The launch into a fresh output computes the reference from the tensor of zeros, in every instance. -/
theorem Kernel.Lemmas.runNew_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew params ins gdims m h = k.evalTensor params ins gdims (Tensor.replicate 0) :=
  congrArg Prod.fst (KernelOps.launchNew_eq k params ins gdims [m] false h _)

/-- **The launch into a fresh output is the launch from the tensor of zeros**, in every instance. A theorem about
`Kernel.run` (for every initial tensor) is a theorem about `Kernel.runNew` by this rewrite. -/
theorem Kernel.Lemmas.runNew_eq_run (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew params ins gdims m h = k.run params ins gdims (Tensor.replicate 0) h := by
  rw [runNew_eq, run_eq]

/-- **The launch into a fresh output that it stores entirely is the launch into a fresh output**, in every
instance: both compute the reference from the tensor of zeros. -/
theorem Kernel.Lemmas.runNewCovered_eq_runNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.runNewCovered params ins gdims m h hc = k.runNew params ins gdims m h := by
  rw [runNew_eq]
  exact congrArg Prod.fst (KernelOps.launchNew_eq k params ins gdims [m] true h _)

/-- **An entry of the result of a launch into a fresh output**: a store of the launch to the position `d` gives
the entry `d` (`Kernel.Lemmas.getElem_run_of_store` for `Kernel.runNew`). -/
theorem Kernel.Lemmas.getElem_runNew_of_store (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) (d : Nat) (x : R)
    (hd : d < m) (hw : ((d : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    (k.runNew params ins gdims m h)[(⟨d, hd⟩ : Fin m)] = x := by
  rw [runNew_eq_run]
  exact getElem_run_of_store k params ins gdims _ h d x hd hw

/-- **The result of a launch does not depend on the initial contents when the launch stores to every
location**: then it is the launch into a fresh output. The hypothesis gives, for every position of the output, a
store of the launch that goes there. -/
theorem Kernel.Lemmas.run_eq_runNew_of_covers (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.run params ins gdims init h = k.runNew params ins gdims m h := by
  ext d
  obtain ⟨x, hx⟩ := hc d
  rw [getElem_run_of_store k params ins gdims init h d.val x d.isLt hx,
    getElem_runNew_of_store k params ins gdims m h d.val x d.isLt hx]

/-- The launch into fresh outputs that returns every output computes the reference from tensors of zeros, in
every instance. -/
theorem Kernel.Lemmas.runAllNew_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAllNew params ins gdims ms h = k.evalAll params ins gdims (Outs.zeros ms) :=
  KernelOps.launchNew_eq k params ins gdims ms false h _

/-- **The launch into fresh outputs that returns every output is the launch from tensors of zeros**, in every
instance. -/
theorem Kernel.Lemmas.runAllNew_eq_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAllNew params ins gdims ms h = k.runAll params ins gdims (Outs.zeros ms) h := by
  rw [runAllNew_eq, runAll_eq]

/-- The contents of the tensor of zeros, by position: zero. -/
theorem Lemmas.initFn_replicate_zero (m : Nat) :
    initFn (Tensor.replicate (0 : R) : Tensor R (Fin m)) = fun _ => 0 := by
  funext p
  unfold initFn
  split
  · exact Tensor.Lemmas.getElem_replicate _ _
  · rfl

/-- The tensor of zeros of an output of `Outs.zeros`. -/
theorem Lemmas.get_outs_zeros : ∀ (ms : List Nat) (j : Fin ms.length),
    (Outs.zeros (R := R) ms).get j = Tensor.replicate 0
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: ms, ⟨j + 1, h⟩ => Lemmas.get_outs_zeros ms ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- **An entry of an output of a launch into fresh outputs**: the stores of the launch to that output in the
sequential order, from zeros. -/
theorem Kernel.Lemmas.getElem_runAllNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (j : Fin ms.length) (i : Fin ms[j.val]) :
    ((k.runAllNew params ins gdims ms h).get j)[i]
      = Stores.run ms[j.val] (k.outStores params (Ins.views k.sig.bufs ins) gdims j.val) (fun _ => 0) i.val := by
  rw [runAllNew_eq_runAll, getElem_runAll, Lemmas.get_outs_zeros, Lemmas.initFn_replicate_zero]

end AllOutputs

end NumLean.KernelLang
