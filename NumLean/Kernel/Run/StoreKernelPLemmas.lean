module

public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Run.StoreKernelP
public import NumLean.Kernel.Run.StoresLemmas

/-!
# Store kernels with a prelude: the specification

The theorems about the specification of a `StoreKernelP` (`Run/StoreKernelP.lean`), as
`Run/StoreKernelLemmas.lean` for `StoreKernel`:

* `StoreKernelP.Lemmas.inPlace_of_own`: a kernel whose count, prelude and destination do not load the buffer `j`
  and whose value loads it only at the destination of the slot may store into it; `inplace_of_own_p k` proves it
  for a kernel `k` that is a constant, by unfolding the four bodies;
* `StoreKernelP.Lemmas.mem_dests`, `mem_stores`: the destinations and the stores of a launch are those of the
  slots of its work items;
* `StoreKernelP.Lemmas.evalSeq_dest`: under independence, the destination of a slot holds the value of the slot;
* `StoreKernelP.Lemmas.evalSeq_untouched`: a location that is no destination keeps its initial value;
* `StoreKernelP.Lemmas.evalSeq_perm`: under independence, the stores in any order give the specification.

The theorems about the launch itself are in `Run/StoreKernelP/RunLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A store kernel with a prelude that loads the buffer `j` only in the value of a slot, at the destination of
the slot, may store into it.** -/
theorem StoreKernelP.Lemmas.inPlace_of_own (k : StoreKernelP) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (n : Grid) (m j : Nat)
    (hcount : ∀ c : Ctx R (ssig k.sig), k.count.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hpre : ∀ c : Ctx R (ssig k.sig), k.pre.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hdest : ∀ c : Ctx R (ssig k.sig), k.dest.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hval : ∀ c : Ctx R (psig k.sig), k.val.Loads (fun {_} b p => b.idx = j → p = c.params.2.1) c ()) :
    k.InPlace params bufs n m j := by
  intro i _
  refine ⟨Body.Lemmas.loads_mono (fun b _ hne hb _ => absurd hb hne) k.count () (hcount _),
    Body.Lemmas.loads_mono (fun b _ hne hb _ => absurd hb hne) k.pre () (hpre _), fun s _ => ⟨?_, ?_⟩⟩
  · exact Body.Lemmas.loads_mono (fun b _ hne hb _ => absurd hb hne) k.dest () (hdest _)
  · exact Body.Lemmas.loads_mono (fun b _ h hb _ _ => h hb) k.val () (hval _)

/-- The destinations of the stores of a launch are the destinations of the slots of its work items. -/
theorem StoreKernelP.Lemmas.mem_dests (k : StoreKernelP) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (n : Grid) (p : Int) :
    p ∈ (k.stores params bufs n).map Prod.fst ↔
      ∃ i s, i < n.n ∧ s < k.countAt params bufs n i ∧ k.destAt params bufs n i s = p := by
  unfold StoreKernelP.stores
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact ⟨i, s, List.mem_range.mp hi, List.mem_range.mp hs, rfl⟩
  · rintro ⟨i, s, hi, hs, rfl⟩
    exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩⟩, rfl⟩

namespace StoreKernelP

variable (k : StoreKernelP) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat)

/-- **A parallel launch equals the sequential one.** Under independence, the stores of the launch in any order
(any permutation of the single stores of all work items) give the specification. -/
theorem Lemmas.evalSeq_perm (h : k.Independent params bufs n m) {ws : List (Int × R)}
    (p : (k.stores params bufs n).Perm ws) (init : Nat → R) : Stores.run m ws init = k.evalSeq params bufs n m init :=
  (Stores.Lemmas.run_perm h p init).symm

/-- The store of a slot of a work item is a store of the launch. -/
theorem Lemmas.mem_stores {i s : Nat} (hi : i < n.n) (hs : s < k.countAt params bufs n i) :
    (k.destAt params bufs n i s, k.valAt params bufs n i s) ∈ k.stores params bufs n :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩

/-- Under independence, the destination of the slot `s` of the work item `i` holds the value of that slot. -/
theorem Lemmas.evalSeq_dest (h : k.Independent params bufs n m) (init : Nat → R) {i s : Nat} (hi : i < n.n)
    (hs : s < k.countAt params bufs n i) (hd : Stores.InB m (k.destAt params bufs n i s)) :
    k.evalSeq params bufs n m init (k.destAt params bufs n i s).toNat = k.valAt params bufs n i s :=
  Stores.Lemmas.run_eq_writer h init ((StoreKernelP.Lemmas.mem_stores k) params bufs n hi hs) hd

/-- A location that is no destination keeps its initial value. -/
theorem Lemmas.evalSeq_untouched (init : Nat → R) (j : Nat)
    (h : ∀ i s, i < n.n → s < k.countAt params bufs n i → k.destAt params bufs n i s ≠ (j : Int)) :
    k.evalSeq params bufs n m init j = init j := by
  refine Stores.Lemmas.run_of_not_dest m _ init j fun w hw => ?_
  obtain ⟨i, hi, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
  exact h i s (List.mem_range.1 hi) (List.mem_range.1 hs)

end StoreKernelP

/-- `inplace_of_own_p k` proves `k.InPlace … j` for a store kernel with a prelude `k` (a definition to unfold)
whose count, prelude and destination do not load the buffer `j` and whose value loads it only at the destination
of the slot (`StoreKernelP.Lemmas.inPlace_of_own`), by unfolding the four bodies. -/
macro "inplace_of_own_p " k:ident : tactic =>
  `(tactic| (refine StoreKernelP.Lemmas.inPlace_of_own _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      simp only [$k:ident] <;> intro c <;>
      simp [Body.Loads, Stmt.Loads, Expr.Loads, Prim.Lemmas.loads_call, EArgs.Loads,
        Expr.Lemmas.loads_loadN_one, Expr.eval, Var.idx, Env.get]))

end NumLean.KernelLang
