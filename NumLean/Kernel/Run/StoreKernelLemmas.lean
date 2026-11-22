module

public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Run.Internal.StoreKernel
public import NumLean.Kernel.Run.StoresLemmas

/-!
# Store kernels: the specification and the in-place condition

The theorems about `StoreKernel out P` (`Run/StoreKernel.lean`), in the namespace `StoreKernel.Lemmas`. Proved in
`Run/Internal/StoreKernel.lean`, under the names users call:

* `mem_storesW`, `mem_destsW`: the stores of scalars of a launch, and their destinations: the scalar `c` of the
  value of the slot `s` of the work item `i` at `w * destAt i s + c` (`w = out.outWidth`); `scalar_dest_inj`: the
  scalar `w d + c` determines the element `d` and the component `c`;
* `independent_of_injW`: **a launch is independent when the element destination determines the work item and the
  slot**;
* `stores_real`: for an output of reals, one store per slot, of its value at its destination;
* `outStores_toKernel`, `independent_toKernel`, `inPlace_toKernel`: the kernel of a store kernel issues its
  stores, is independent when the store kernel is, and may store into an input buffer when the store kernel may
  (`Kernel.InPlaceW`).

Declared here:

* `inPlace_of_own`: **a store kernel that loads the buffer `j` only at the destination of the slot may store
  into it** (`StoreKernel.InPlaceW` with `w = out.outWidth`, so `StoreKernel.InPlace` for an output of reals): the
  hypotheses are about the bodies alone, in any context, so they are proved once per kernel, by unfolding its
  bodies. This is the case of an update `y[d] := f(y[d], …)`. The tactic `inplace_of_own k` applies it to a
  kernel given by a definition;
* `evalSeq_destW`, `evalSeq_untouchedW`: **the specification at a scalar of a destination**, and at a scalar that
  is no destination;
* `evalSeq_perm`: under independence the stores in any order give the specification;
* for an output of reals, with one store per slot: `mem_stores`, `mem_dests` (the stores and the destinations of
  a launch), `independent_of_inj` (independence when the destination inside the output determines the work item
  and the slot), `inPlace_of_dests` (the in-place condition location by location), `evalSeq_dest` (the
  destination of a slot holds the value of the slot), `evalSeq_untouched` (a location that is no destination
  keeps its contents).

The theorems about the launches are in `Run/StoreKernel/RunLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace StoreKernel.Lemmas

section Generic

variable {out : Ty} {P : Option Ty} (k : StoreKernel out P) (params : Env R k.sig.params)
  (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat)

/-- **A store kernel that loads the buffer `j` only at the destination of the slot may store into it**: the
count, the prelude and the destination do not load the buffer, and the value loads it at the element of the
destination only (the second `int` parameter of the body). -/
theorem inPlace_of_own (j : Nat)
    (hcount : ∀ c : Ctx R (ssig k.sig), k.count.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hpre : ∀ c : Ctx R (ssig k.sig), k.pre.Loads (fun {_} b _ => b.idx ≠ j) c)
    (hdest : ∀ c : Ctx R (ssig k.sig), k.dest.Loads (fun {_} b _ => b.idx ≠ j) c ())
    (hval : ∀ c : Ctx R (vsig k.sig P), k.val.Loads (fun {_} b p => b.idx = j → p = c.params.2.1) c ()) :
    k.InPlaceW params bufs n m out.outWidth j := by
  intro i _
  refine ⟨Body.Lemmas.loads_mono (fun b _ hne hb => absurd hb hne) k.count () (hcount _),
    PreBody.Lemmas.loads_mono (fun b _ hne hb => absurd hb hne) k.pre _ (hpre _), fun s _ => ⟨?_, ?_⟩⟩
  · exact Body.Lemmas.loads_mono (fun b _ hne hb => absurd hb hne) k.dest () (hdest _)
  · refine Body.Lemmas.loads_mono (fun b p h hb c hc _ _ => ?_) k.val () (hval _)
    rw [h hb]
    exact List.mem_map.mpr ⟨_, (mem_slotStores k params bufs n i s _).mpr ⟨c, hc, rfl⟩, rfl⟩

/-- **The specification at a scalar of a destination**: under independence, the scalar `c` of the element at the
destination of the slot `s` of the work item `i` is the scalar `c` of the value of the slot. -/
theorem evalSeq_destW (h : k.Independent params bufs n m) (init : Nat → R) {i s c : Nat} (hi : i < n.n)
    (hs : s < k.countAt params bufs n i) (hc : c < out.outWidth)
    (hin : Stores.InB m ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int))) :
    k.evalSeq params bufs n m init ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int)).toNat
      = out.scalar (k.valAt params bufs n i s) c :=
  Stores.Lemmas.run_eq_writer h init ((mem_storesW k params bufs n _).mpr ⟨i, s, c, hi, hs, hc, rfl⟩) hin

/-- **The specification at a scalar that is no destination**: the initial contents. -/
theorem evalSeq_untouchedW (init : Nat → R) (p : Nat)
    (hno : ∀ i s c, i < n.n → s < k.countAt params bufs n i → c < out.outWidth →
      (out.outWidth : Int) * k.destAt params bufs n i s + (c : Int) ≠ (p : Int)) :
    k.evalSeq params bufs n m init p = init p := by
  refine Stores.Lemmas.run_of_not_dest m _ init p fun x hx => ?_
  obtain ⟨i, s, c, hi, hs, hc, rfl⟩ := (mem_storesW k params bufs n x).mp hx
  exact hno i s c hi hs hc

/-- **A parallel launch equals the sequential one.** Under independence, the stores of the launch in any order
(any permutation of the single stores of all work items) give the specification. -/
theorem evalSeq_perm (h : k.Independent params bufs n m) {ws : List (Int × R)}
    (p : (k.stores params bufs n).Perm ws) (init : Nat → R) : Stores.run m ws init = k.evalSeq params bufs n m init :=
  (Stores.Lemmas.run_perm h p init).symm

end Generic

/-! ### An output of reals: one store per slot -/

section Real

variable {P : Option Ty} (k : StoreKernel .real P) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
  (n : Grid) (m : Nat)

/-- The store of a slot of a work item is a store of the launch. -/
theorem mem_stores {i s : Nat} (hi : i < n.n) (hs : s < k.countAt params bufs n i) :
    (k.destAt params bufs n i s, k.valAt params bufs n i s) ∈ k.stores params bufs n := by
  rw [stores_real]
  exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩⟩

/-- The destinations of the stores of a launch are the destinations of the slots of its work items. -/
theorem mem_dests (p : Int) :
    p ∈ (k.stores params bufs n).map Prod.fst ↔
      ∃ i s, i < n.n ∧ s < k.countAt params bufs n i ∧ k.destAt params bufs n i s = p := by
  rw [stores_real]
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    exact ⟨i, s, List.mem_range.mp hi, List.mem_range.mp hs, rfl⟩
  · rintro ⟨i, s, hi, hs, rfl⟩
    exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩⟩, rfl⟩

/-- **Independence from the destinations**: inside the output, the destination determines the work item and the
slot. -/
theorem independent_of_inj
    (h : ∀ i s i' s', i < n.n → s < k.countAt params bufs n i → i' < n.n → s' < k.countAt params bufs n i' →
      Stores.InB m (k.destAt params bufs n i s) → k.destAt params bufs n i s = k.destAt params bufs n i' s' →
      i = i' ∧ s = s') : k.Independent params bufs n m := by
  unfold StoreKernel.Independent
  rw [stores_real]
  exact Stores.Lemmas.independent_of_inj n.n _ _ _ h

/-- Under independence, the destination of the slot `s` of the work item `i` holds the value of that slot. -/
theorem evalSeq_dest (h : k.Independent params bufs n m) (init : Nat → R) {i s : Nat} (hi : i < n.n)
    (hs : s < k.countAt params bufs n i) (hd : Stores.InB m (k.destAt params bufs n i s)) :
    k.evalSeq params bufs n m init (k.destAt params bufs n i s).toNat = k.valAt params bufs n i s :=
  Stores.Lemmas.run_eq_writer h init (mem_stores k params bufs n hi hs) hd

/-- A location that is no destination keeps its initial value. -/
theorem evalSeq_untouched (init : Nat → R) (j : Nat)
    (h : ∀ i s, i < n.n → s < k.countAt params bufs n i → k.destAt params bufs n i s ≠ (j : Int)) :
    k.evalSeq params bufs n m init j = init j := by
  refine Stores.Lemmas.run_of_not_dest m _ init j fun w hw => ?_
  obtain ⟨i, s, hi, hs, e⟩ := (mem_dests k params bufs n w.1).mp (List.mem_map.mpr ⟨w, hw, rfl⟩)
  exact e ▸ h i s hi hs

/-- **The in-place condition of a store kernel of reals, location by location**: the count, the prelude and the
destination load from the buffer `j` only where no store of the launch goes, and the value of a slot loads it,
where a store goes, only at the slot's own destination. -/
theorem inPlace_of_dests (j : Nat)
    (h : ∀ i, i < n.n →
      k.count.Loads (fun {_} b p => b.idx = j → Stores.InB m p → p ∉ (k.stores params bufs n).map Prod.fst)
        (sctx params bufs n i 0 0) () ∧
      k.pre.Loads (fun {_} b p => b.idx = j → Stores.InB m p → p ∉ (k.stores params bufs n).map Prod.fst)
        (sctx params bufs n i 0 0) ∧
      ∀ s, s < k.countAt params bufs n i →
        k.dest.Loads (fun {_} b p => b.idx = j → Stores.InB m p → p ∉ (k.stores params bufs n).map Prod.fst)
          (sctx params bufs n i s 0) () ∧
        k.val.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
            p ∈ (k.stores params bufs n).map Prod.fst → p = k.destAt params bufs n i s)
          (vctx params bufs n i s (k.destAt params bufs n i s) P (k.preAt params bufs n i)) ()) :
    k.InPlace params bufs n m j := by
  have e : ∀ (p : Int) (c : Nat), c < 1 → ((1 : Nat) : Int) * p + (c : Int) = p := fun p c hc => by
    rw [Nat.lt_one_iff.mp hc]; simp
  have free : ∀ {σ : Ty} (b : Var (ssig k.sig).bufs σ) (p : Int),
      (b.idx = j → Stores.InB m p → p ∉ (k.stores params bufs n).map Prod.fst) →
      FreeLoad 1 j m ((k.stores params bufs n).map Prod.fst) b p := fun b p hp hb c hc => by
    rw [e p c hc]; exact hp hb
  intro i hi
  obtain ⟨hc, hp, hs⟩ := h i hi
  refine ⟨Body.Lemmas.loads_mono free k.count () hc, PreBody.Lemmas.loads_mono (S := k.sig) free k.pre _ hp,
    fun s hs' => ⟨Body.Lemmas.loads_mono free k.dest () (hs s hs').1, ?_⟩⟩
  refine Body.Lemmas.loads_mono (fun b p hv hb c hc hin hd => ?_) k.val () (hs s hs').2
  rw [e p c hc] at hin hd ⊢
  rw [hv hb hin hd]
  exact List.mem_map.mpr ⟨(((Ty.real.outWidth : Nat) : Int) * k.destAt params bufs n i s + ((0 : Nat) : Int),
    Ty.real.scalar (k.valAt params bufs n i s) 0), (mem_slotStores k params bufs n i s _).mpr ⟨0, Nat.one_pos, rfl⟩,
    by simp [Ty.outWidth]⟩

end Real

end StoreKernel.Lemmas

/-- `inplace_of_own k` proves `k.InPlace … j` (`k.InPlaceW … out.outWidth j`) for a store kernel `k` (a definition
to unfold) whose count, prelude and destination do not load the buffer `j` and whose value loads it only at the
destination of the slot (`StoreKernel.Lemmas.inPlace_of_own`), by unfolding the bodies. -/
macro "inplace_of_own " k:ident : tactic =>
  `(tactic| (refine StoreKernel.Lemmas.inPlace_of_own _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp only [$k:ident] <;> intro c <;>
      simp [Body.Loads, Stmt.Loads, Expr.Loads, Prim.Lemmas.loads_call, EArgs.Loads,
        Expr.Lemmas.loads_loadN_one, Expr.eval, Var.idx, Env.get]))

end NumLean.KernelLang
