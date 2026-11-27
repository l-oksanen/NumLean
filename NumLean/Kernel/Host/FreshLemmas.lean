module

public import NumLean.Kernel.Host.Fresh

/-!
# Launches into a fresh output that the launch stores entirely: what they compute

The theorems about `Host.Code.runNew` and `Host.Family.runNew` (`Host/Fresh.lean`):

* `Code.Lemmas.runNew_eq_run`: the launch into memory that is not initialised is the launch from any initial
  contents `init` (`Code.run`), in particular from zeros;
* `Code.Lemmas.runNew_eq`: it is `Kernel.runNew`, through any instance of `KernelOps`;
* `Family.Lemmas.runNew_eq_run`, `Family.Lemmas.runNew_eq`: the same for the member of a family.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

namespace Host

namespace Code

variable {k : Kernel}

/-- **The launch into a fresh output that the launch stores entirely is the launch from any initial
contents.** -/
theorem Lemmas.runNew_eq_run (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (init : Tensor R (Fin m)) {team : Nat} :
    c.runNew params ins gdims m h hc team = c.run params ins gdims init h team := by
  unfold runNew
  exact @UninitStorage.withUninit_eq _ _ _ c.1.uninit _ _ _ _ init.data (by rw [init.size_data, Nat.mul_one])

/-- **The launch into a fresh output that the launch stores entirely is `Kernel.runNew`**, through any instance
of `KernelOps`. -/
theorem Lemmas.runNew_eq [KernelOps R] (c : Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    {team : Nat} : c.runNew params ins gdims m h hc team = k.runNew params ins gdims m h := by
  rw [runNew_eq_run c params ins gdims m h hc (Tensor.replicate 0), Lemmas.run_eq_run,
    Kernel.Lemmas.runNew_eq_run]

end Code

namespace Family

variable {fam : Nat → Kernel}

/-- **The launch of a member into a fresh output that it stores entirely is the launch from any initial
contents**, compiled or not. -/
theorem Lemmas.runNew_eq_run (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    (init : Tensor R (Fin m)) {team : Nat} :
    F.runNew r params ins gdims m h hc team = F.run r params ins gdims init h := by
  rw [Lemmas.run_eq F r params ins gdims init h]
  let : KernelOps R := instKernelOpsDefault
  have e : ∀ a : Tensor R (Fin m), (fam r).evalTensor params ins gdims a = (fam r).runNew params ins gdims m h :=
    fun a => (Kernel.Lemmas.run_eq (fam r) params ins gdims a h).symm.trans
      (Kernel.Lemmas.run_eq_runNew_of_covers (fam r) params ins gdims a h hc)
  rw [e]
  unfold runNew
  split
  · next c _ =>
    rw [Code.Lemmas.runNew_eq_run c params ins gdims m h hc init, Code.Lemmas.run_eq, e]
  · rw [slow, Host.Lemmas.semantics_eq, e]

/-- **The launch of a member into a fresh output that it stores entirely is `Kernel.runNew`**, through any
instance of `KernelOps`. -/
theorem Lemmas.runNew_eq [KernelOps R] (F : Family fam R) (r : Nat) (params : Env R (fam r).sig.params)
    (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) (m : Nat)
    (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ (fam r).outStores params (Ins.views (fam r).sig.bufs ins) gdims 0)
    {team : Nat} : F.runNew r params ins gdims m h hc team = (fam r).runNew params ins gdims m h := by
  rw [runNew_eq_run F r params ins gdims m h hc (Tensor.replicate 0) (team := team), Lemmas.run_eq_run,
    Kernel.Lemmas.runNew_eq_run]

end Family

end Host

end NumLean.KernelLang
