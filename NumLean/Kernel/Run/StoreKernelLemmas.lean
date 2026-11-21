module

public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Kernel.IR.LoadsLemmas

/-!
# Store kernels: when a launch may store into a buffer it reads

`StoreKernel.Lemmas.inPlace_of_own`: a store kernel whose number of slots and destinations are computed without
a load from the buffer `j`, and whose value loads that buffer only at the destination of the slot, may store into
it, for every launch. This is the case of an update `y[d] := f(y[d], …)`: the hypotheses are about the three
bodies alone, in any context, so they are proved once per kernel, by unfolding its bodies.

`StoreKernel.Lemmas.mem_dests`: the destinations of a launch. The tactic `inplace_of_own k` applies
`inPlace_of_own` to a kernel given by a definition.

The theorems about the launch itself are in `Run/StoreKernel/RunLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A store kernel that loads the buffer `j` only at the destination of the slot may store into it.** -/
theorem StoreKernel.Lemmas.inPlace_of_own (k : StoreKernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (n : Grid) (m j : Nat)
    (hcount : ∀ c : Ctx R (ssig k.sig), k.count.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hdest : ∀ c : Ctx R (ssig k.sig), k.dest.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hval : ∀ c : Ctx R (ssig k.sig), k.val.Loads (fun {_} b p => b.idx = j → p = c.params.2.1) c ()) :
    k.InPlace params bufs n m j := by
  intro i _
  refine ⟨Body.Lemmas.loads_mono (fun b _ hne hb _ => absurd hb hne) k.count () (hcount _), fun s _ => ⟨?_, ?_⟩⟩
  · exact Body.Lemmas.loads_mono (fun b _ hne hb _ => absurd hb hne) k.dest () (hdest _)
  · exact Body.Lemmas.loads_mono (fun b _ h hb _ _ => h hb) k.val () (hval _)

/-- The destinations of the stores of a launch are the destinations of the slots of its work items. -/
theorem StoreKernel.Lemmas.mem_dests (k : StoreKernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (n : Grid) (p : Int) :
    p ∈ (k.stores params bufs n).map Prod.fst ↔
      ∃ i s, i < n.n ∧ s < k.countAt params bufs n i ∧ k.destAt params bufs n i s = p := by
  unfold StoreKernel.stores
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact ⟨i, s, List.mem_range.mp hi, List.mem_range.mp hs, rfl⟩
  · rintro ⟨i, s, hi, hs, rfl⟩
    exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩⟩, rfl⟩

/-- `inplace_of_own k` proves `k.InPlace … j` for a store kernel `k` (a definition to unfold) whose bodies load
the buffer `j` only at the destination of the slot (`StoreKernel.Lemmas.inPlace_of_own`), by unfolding the three
bodies. -/
macro "inplace_of_own " k:ident : tactic =>
  `(tactic| (refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ ?_ ?_ ?_ <;> simp only [$k:ident] <;> intro c <;>
      simp [Body.Loads, Stmt.Loads, Expr.Loads, Prim.Lemmas.loads_call, EArgs.Loads,
        Expr.Lemmas.loads_loadN_one, Expr.eval, Var.idx, Env.get]))

end NumLean.KernelLang
