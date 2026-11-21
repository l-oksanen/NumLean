module

public import NumLean.Kernel.Machine.InBounds
public import NumLean.Kernel.Machine.BoundLemmas
public import NumLean.Kernel.Machine.Internal.InBoundsProg

/-!
# The conditions of a launch are sound: loads and stores in bounds

For a kernel `k` with the conditions `Kernel.boundsWhen k lz = some cs` (`Machine/InBounds.lean`), and a launch
over a grid of `gdims` groups in which the conditions hold (`Kernel.condsHold`, `Kernel.inBounds`):

* **`Kernel.Lemmas.loadsInBounds_of_boundsWhen`** (`lz = false`): for every group of the launch and every step of
  its run, the statement of every work item satisfies `Stmt.InBounds` in its context (`Prog.LoadsInBounds`):
  every load that the semantics evaluates, of a buffer of the launch or of a shared array, is inside it;
* **`Kernel.Lemmas.guardedLoadsInBounds_of_boundsWhen`** (`lz = true`): the same for the loads that are performed
  when `select`, `&&` and `||` are evaluated lazily (`Prog.GuardedLoadsInBounds`): what code needs that keeps a
  load under its guard;
* **`Kernel.Lemmas.storesInBounds_of_boundsWhen`**: every store that a group issues to an output has its index
  inside the output of the size the launch was checked with; `Kernel.Lemmas.stores_inBounds_of_boundsWhen` for
  the stores of the whole launch; `Kernel.Lemmas.progStoresInBounds_of_boundsWhen`: every store of every step,
  also to a shared array, is inside the buffer it goes to (`Prog.StoresInBounds`);
* the same from the test of a launch: `Kernel.Lemmas.loadsInBounds_of_inBounds`,
  `guardedLoadsInBounds_of_inBounds`, `storesInBounds_of_inBounds`; and for a launch on tensors, with no
  hypothesis on the buffers: `Kernel.Lemmas.loadsInBounds_of_launchInBounds`,
  `guardedLoadsInBounds_of_launchInBounds`, `storesInBounds_of_launchInBounds`
  (a buffer of integers carries the proof of its range: `Ins.Lemmas.read_nonneg_of_enonneg`);
* the specifications compared: `Expr.Lemmas.gLoads_false`, `Stmt.Lemmas.gLoads_false`,
  `Prog.Lemmas.gLoadsInBounds_false` (without lazy guards, `GLoads` is `Loads`), and
  `Expr.Lemmas.gLoads_of_loads`, `Stmt.Lemmas.gLoads_of_loads` (what holds of every load holds of the loads that
  are performed).

The hypotheses on the launch: `g` is a group of the grid; the elements of the buffers of integers are within the
magnitudes `eranges` (`he`), and non-negative where `enonneg` says so (`hnn`). Per-element kernels and store
kernels are kernels (`ElemKernel.toKernel`, `StoreKernel.toKernel`), so the theorems hold for them.

The proofs are in `Machine/Internal/InBoundsProg.lean` (programs and the launch), `InBoundsStmt.lean`,
`InBoundsExpr.lean`, `InBoundsLocals.lean` (the symbolic atoms of the locals) and `InBoundsValues.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The two specifications -/

section Spec

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Without lazy guards, the loads that are performed are all the loads** of the expression. -/
theorem Expr.Lemmas.gLoads_false {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S} {Γ : List Ty} (ρ : Env R Γ)
    {τ : Ty} (e : Expr S Γ τ) : e.GLoads false P c ρ ↔ e.Loads P c ρ := by
  induction e with
  | load b i ih => exact and_congr ih Iff.rfl
  | loadv b n i ih => exact and_congr ih Iff.rfl
  | and a b iha ihb | or a b iha ihb =>
    exact ⟨fun h => ⟨iha.mp h.1, ihb.mp (h.2 fun h => Bool.noConfusion h)⟩,
      fun h => ⟨iha.mpr h.1, fun _ => ihb.mpr h.2⟩⟩
  | select k a b ihk iha ihb =>
    exact ⟨fun h => ⟨ihk.mp h.1, iha.mp (h.2.1 fun h => Bool.noConfusion h), ihb.mp (h.2.2 fun h => Bool.noConfusion h)⟩,
      fun h => ⟨ihk.mpr h.1, fun _ => iha.mpr h.2.1, fun _ => ihb.mpr h.2.2⟩⟩
  | vofFn f ih => exact forall_congr' ih
  | call fn xs ih => exact forall_congr' ih
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => exact Iff.rfl
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => exact ih
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb
  | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb => exact and_congr iha ihb

/-- **What holds of every load of an expression holds of the loads that are performed**, with lazy guards or
without. -/
theorem Expr.Lemmas.gLoads_of_loads (lz : Bool) {P : {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) : e.Loads P c ρ → e.GLoads lz P c ρ := by
  induction e with
  | load b i ih => intro h; exact ⟨ih h.1, h.2⟩
  | loadv b n i ih => intro h; exact ⟨ih h.1, h.2⟩
  | and a b iha ihb | or a b iha ihb => intro h; exact ⟨iha h.1, fun _ => ihb h.2⟩
  | select k a b ihk iha ihb => intro h; exact ⟨ihk h.1, fun _ => iha h.2.1, fun _ => ihb h.2.2⟩
  | vofFn f ih => intro h j; exact ih j (h j)
  | call fn xs ih => intro h j; exact ih j (h j)
  | var _ | param _ | gid | len _ | dim _ _ | odim _ | gaxis _ _ | litInt _ | litNat _ | litSci _ _ _
  | litBool _ => intro _; trivial
  | runa _ a ih | ineg a ih | not a ih | toReal a ih | vconst a ih | vuna _ a ih => intro h; exact ih h
  | rbin _ a b iha ihb | ibin _ a b iha ihb | rcmp _ a b iha ihb | icmp _ a b iha ihb
  | vbin _ a b iha ihb | dot a b iha ihb | comp a b iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩

/-- **Without lazy guards, the loads that the run of a statement performs are all its loads.** -/
theorem Stmt.Lemmas.gLoads_false {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop} {c : Ctx R S}
    {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.GLoads false P c ρ ws ↔ s.Loads P c ρ ws := by
  induction s with
  | skip => intro _ _; exact Iff.rfl
  | seq a b iha ihb => intro ρ ws; exact and_congr (iha ρ ws) (ihb _ _)
  | assign v e => intro ρ ws; exact Expr.Lemmas.gLoads_false ρ e
  | setComp v k e => intro ρ ws; exact and_congr (Expr.Lemmas.gLoads_false ρ k) (Expr.Lemmas.gLoads_false ρ e)
  | letMut e rest ih => intro ρ ws; exact and_congr (Expr.Lemmas.gLoads_false ρ e) (ih _ _)
  | ite k t e iht ihe =>
    intro ρ ws
    refine and_congr (Expr.Lemmas.gLoads_false ρ k) ?_
    cases k.eval c ρ
    · exact ihe ρ ws
    · exact iht ρ ws
  | forRange lo hi body ih =>
    intro ρ ws
    exact and_congr (Expr.Lemmas.gLoads_false ρ lo) (and_congr (Expr.Lemmas.gLoads_false ρ hi)
      (forall_congr' fun j => forall_congr' fun _ => ih _ _))
  | store b i e => intro ρ ws; exact and_congr (Expr.Lemmas.gLoads_false ρ i) (Expr.Lemmas.gLoads_false ρ e)

/-- **What holds of every load of the run of a statement holds of the loads that are performed**, with lazy
guards or without. -/
theorem Stmt.Lemmas.gLoads_of_loads (lz : Bool) {P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop}
    {c : Ctx R S} {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (ws : List (Write R S.outs)), s.Loads P c ρ ws → s.GLoads lz P c ρ ws := by
  induction s with
  | skip => intro _ _ _; trivial
  | seq a b iha ihb => intro ρ ws h; exact ⟨iha ρ ws h.1, ihb _ _ h.2⟩
  | assign v e => intro ρ ws h; exact Expr.Lemmas.gLoads_of_loads lz ρ e h
  | setComp v k e =>
    intro ρ ws h; exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ k h.1, Expr.Lemmas.gLoads_of_loads lz ρ e h.2⟩
  | letMut e rest ih => intro ρ ws h; exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ e h.1, ih _ _ h.2⟩
  | ite k t e iht ihe =>
    intro ρ ws h
    refine ⟨Expr.Lemmas.gLoads_of_loads lz ρ k h.1, ?_⟩
    have h2 := h.2
    cases hk : k.eval c ρ with
    | true => rw [hk] at h2; exact iht ρ ws h2
    | false => rw [hk] at h2; exact ihe ρ ws h2
  | forRange lo hi body ih =>
    intro ρ ws h
    exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ lo h.1, Expr.Lemmas.gLoads_of_loads lz ρ hi h.2.1,
      fun j hj => ih _ _ (h.2.2 j hj)⟩
  | store b i e =>
    intro ρ ws h; exact ⟨Expr.Lemmas.gLoads_of_loads lz ρ i h.1, Expr.Lemmas.gLoads_of_loads lz ρ e h.2⟩

variable {shared : List Ty}

/-- **Without lazy guards, the loads of a program that are performed in bounds are all its loads in bounds**:
`Prog.GLoadsInBounds false` is `Prog.LoadsInBounds`. -/
theorem Prog.Lemmas.gLoadsInBounds_false (lsize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ),
      w.GLoadsInBounds false lsize gdims params bufs g δ st ↔ w.LoadsInBounds lsize gdims params bufs g δ st := by
  induction w with
  | skip => intro _ _; exact Iff.rfl
  | seq a b iha ihb => intro δ st; exact and_congr (iha δ st) (ihb δ _)
  | step s => intro δ st; exact forall_congr' fun lid => Stmt.Lemmas.gLoads_false s _ _
  | letMut e rest ih =>
    intro δ st
    exact and_congr (forall_congr' fun lid => Expr.Lemmas.gLoads_false _ e) (ih δ _)
  | forRange lo hi body ih =>
    intro δ st
    exact and_congr (Expr.Lemmas.gLoads_false _ lo) (and_congr (Expr.Lemmas.gLoads_false _ hi)
      (forall_congr' fun k => forall_congr' fun _ => ih _ _))

end Spec

/-! ### Soundness -/

section Kernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **Soundness of `Kernel.boundsWhen` for the loads.** Let `cs` be the conditions of the kernel, and take any
launch over a grid of `gdims` groups in which they hold (`Kernel.condsHold`: for the numbers `Kernel.atoms` of the
launch). Then for every group `g` of the launch and every step of its run, the statement of every work item
satisfies `Stmt.InBounds` in its context: every load that the semantics evaluates is inside its buffer or its
shared array (`Prog.LoadsInBounds`; the initialisers of the private variables and the bounds of the loops of the
group too). The elements of the buffers of integers must be within the magnitudes the launch was given (`he`),
and non-negative where the launch was told so (`hnn`). -/
theorem Kernel.Lemmas.loadsInBounds_of_boundsWhen (k : Kernel) (cs : List SBound.Cond) (h : k.boundsWhen = some cs)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (hcs : k.condsHold cs params bufs gdims osizes eranges enonneg = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.LoadsInBounds k.lsize gdims params bufs g () k.initState :=
  (Prog.Lemmas.gLoadsInBounds_false k.lsize gdims params bufs g k.body () k.initState).mp
    (Kernel.Lemmas.Internal.sound k false cs h params bufs gdims osizes eranges enonneg hcs he hnn g hg).1

/-- **Soundness of `Kernel.boundsWhen` for the loads under lazy guards.** Let `cs` be the conditions of the
kernel found with `lz := true`, and take any launch in which they hold. Then for every group of the launch and
every step of its run, every load that a work item performs when `select`, `&&` and `||` are evaluated lazily is
inside its buffer or its shared array (`Prog.GuardedLoadsInBounds`). -/
theorem Kernel.Lemmas.guardedLoadsInBounds_of_boundsWhen (k : Kernel) (cs : List SBound.Cond)
    (h : k.boundsWhen true = some cs)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (hcs : k.condsHold cs params bufs gdims osizes eranges enonneg = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.GuardedLoadsInBounds k.lsize gdims params bufs g () k.initState :=
  (Kernel.Lemmas.Internal.sound k true cs h params bufs gdims osizes eranges enonneg hcs he hnn g hg).1

/-- **Soundness of `Kernel.boundsWhen` for the stores of every step.** In a launch in which the conditions hold
(found with lazy guards or without), every store that a work item issues in a step of a group has its index
inside the buffer it goes to: a shared array of the size of the kernel, or an output of the size `osizes` the
launch was checked with (`Prog.StoresInBounds`). -/
theorem Kernel.Lemmas.progStoresInBounds_of_boundsWhen (k : Kernel) (lz : Bool) (cs : List SBound.Cond)
    (h : k.boundsWhen lz = some cs)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (hcs : k.condsHold cs params bufs gdims osizes eranges enonneg = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.StoresInBounds k.ssize osizes k.lsize gdims params bufs g () k.initState :=
  (Kernel.Lemmas.Internal.sound k lz cs h params bufs gdims osizes eranges enonneg hcs he hnn g hg).2

/-- **Soundness of `Kernel.boundsWhen` for the stores to the outputs.** In a launch in which the conditions hold,
every store that a group issues to an output has its index inside the output of the size the launch was checked
with (`osizes`). -/
theorem Kernel.Lemmas.storesInBounds_of_boundsWhen (k : Kernel) (lz : Bool) (cs : List SBound.Cond)
    (h : k.boundsWhen lz = some cs)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (hcs : k.condsHold cs params bufs gdims osizes eranges enonneg = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    ∀ w ∈ k.evalGroup params bufs gdims g, 0 ≤ w.idx ∧ w.idx < (osizes.getD w.target.idx 0 : Nat) := by
  intro w hw
  have hs := Kernel.Lemmas.progStoresInBounds_of_boundsWhen k lz cs h params bufs gdims osizes eranges enonneg hcs he
    hnn g hg
  rcases Prog.Lemmas.Internal.out_of_storesInBounds k.ssize osizes k.lsize gdims params bufs g k.body () k.initState hs
    w hw with h0 | h1
  · exact absurd h0 List.not_mem_nil
  · exact h1

/-- **The stores of a launch in which the conditions hold** are all inside their outputs. -/
theorem Kernel.Lemmas.stores_inBounds_of_boundsWhen (k : Kernel) (lz : Bool) (cs : List SBound.Cond)
    (h : k.boundsWhen lz = some cs)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (hcs : k.condsHold cs params bufs gdims osizes eranges enonneg = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int)) :
    ∀ w ∈ k.stores params bufs gdims, 0 ≤ w.idx ∧ w.idx < (osizes.getD w.target.idx 0 : Nat) := by
  intro w hw
  obtain ⟨g, hg, hwg⟩ := List.mem_flatMap.mp hw
  exact Kernel.Lemmas.storesInBounds_of_boundsWhen k lz cs h params bufs gdims osizes eranges enonneg hcs he hnn g
    (List.mem_range.mp hg) w hwg

omit [ROps R] in
/-- What the test of a launch says: the kernel has conditions, and they hold. -/
theorem Kernel.Lemmas.condsHold_of_inBounds (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (enonneg : List Bool) (lz : Bool)
    (h : k.inBounds params bufs gdims osizes eranges enonneg lz = true) :
    ∃ cs, k.boundsWhen lz = some cs ∧ k.condsHold cs params bufs gdims osizes eranges enonneg = true := by
  unfold Kernel.inBounds at h
  split at h
  · exact absurd h (by simp)
  · rename_i cs hcs; exact ⟨cs, hcs, h⟩

/-- **The test of a launch is sound for the loads**: when `Kernel.inBounds` accepts a launch, every load that the
semantics evaluates in the launch is inside its buffer (`Prog.LoadsInBounds`, for every group). -/
theorem Kernel.Lemmas.loadsInBounds_of_inBounds (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (h : k.inBounds params bufs gdims osizes eranges enonneg = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.LoadsInBounds k.lsize gdims params bufs g () k.initState := by
  obtain ⟨cs, h1, h2⟩ := Kernel.Lemmas.condsHold_of_inBounds k params bufs gdims osizes eranges enonneg false h
  exact Kernel.Lemmas.loadsInBounds_of_boundsWhen k cs h1 params bufs gdims osizes eranges enonneg h2 he hnn g hg

/-- **The test of a launch is sound for the loads under lazy guards**: when `Kernel.inBounds` with `lz := true`
accepts a launch, every load that is performed when `select`, `&&` and `||` are evaluated lazily is inside its
buffer (`Prog.GuardedLoadsInBounds`, for every group). -/
theorem Kernel.Lemmas.guardedLoadsInBounds_of_inBounds (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (enonneg : List Bool)
    (h : k.inBounds params bufs gdims osizes eranges enonneg true = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.GuardedLoadsInBounds k.lsize gdims params bufs g () k.initState := by
  obtain ⟨cs, h1, h2⟩ := Kernel.Lemmas.condsHold_of_inBounds k params bufs gdims osizes eranges enonneg true h
  exact Kernel.Lemmas.guardedLoadsInBounds_of_boundsWhen k cs h1 params bufs gdims osizes eranges enonneg h2 he hnn g
    hg

/-- **The test of a launch is sound for the stores**: when `Kernel.inBounds` accepts a launch (with lazy guards or
without), every store of every step is inside the buffer it goes to, and every store that a group issues to an
output is inside the output. -/
theorem Kernel.Lemmas.storesInBounds_of_inBounds (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (enonneg : List Bool) (lz : Bool)
    (h : k.inBounds params bufs gdims osizes eranges enonneg lz = true)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hnn : ∀ (b : Var k.sig.bufs .int) (x : Int), enonneg.getD b.idx false = true → 0 ≤ ((bufs.get b).read x : Int))
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.StoresInBounds k.ssize osizes k.lsize gdims params bufs g () k.initState ∧
      ∀ w ∈ k.evalGroup params bufs gdims g, 0 ≤ w.idx ∧ w.idx < (osizes.getD w.target.idx 0 : Nat) := by
  obtain ⟨cs, h1, h2⟩ := Kernel.Lemmas.condsHold_of_inBounds k params bufs gdims osizes eranges enonneg lz h
  exact ⟨Kernel.Lemmas.progStoresInBounds_of_boundsWhen k lz cs h1 params bufs gdims osizes eranges enonneg h2 he hnn
      g hg,
    Kernel.Lemmas.storesInBounds_of_boundsWhen k lz cs h1 params bufs gdims osizes eranges enonneg h2 he hnn g hg⟩

end Kernel

/-! ### The launch on tensors -/

section Ins

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **An element read from a buffer of integers whose proved range has no negative number is non-negative**, in
bounds or not. -/
theorem Ins.Lemmas.read_nonneg_of_enonneg : {Γ : List Ty} → (ins : Ins R Γ) → (b : Var Γ .int) → (x : Int) →
    (Ins.enonneg Γ ins).getD b.idx false = true → 0 ≤ (((Ins.views Γ ins).get b).read x : Int)
  | _ :: Γ, ins, .here, x => by
    obtain ⟨buf, rest⟩ := ins
    cases buf with
    | ints m d get st r mem zero =>
      intro h
      have hr : 0 ≤ r.lo := by simpa [Ins.enonneg, Ins.eranges, AnyBuf.erange, Var.idx] using h
      show (0 : Int) ≤ (if 0 ≤ x ∧ x.toNat < m then get x.toNat else (0 : Int))
      have := mem x.toNat
      split <;> omega
  | _ :: Γ, ins, .there b, x => by
    have ih := Ins.Lemmas.read_nonneg_of_enonneg ins.2 b x
    simpa [Ins.enonneg, Ins.eranges, Ins.views, Bufs.get, Var.idx] using ih

/-- **The test of a launch on tensors is sound for the loads**: when `Kernel.launchInBounds` accepts a launch,
every load that the semantics evaluates in it is inside its buffer. -/
theorem Kernel.Lemmas.loadsInBounds_of_launchInBounds (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (h : k.launchInBounds params ins gdims osizes = true)
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.LoadsInBounds k.lsize gdims params (Ins.views k.sig.bufs ins) g () k.initState :=
  Kernel.Lemmas.loadsInBounds_of_inBounds k params _ gdims osizes _ _ h (Ins.Lemmas.natAbs_read_le_emags ins)
    (Ins.Lemmas.read_nonneg_of_enonneg ins) g hg

/-- **The test of a launch on tensors is sound for the loads under lazy guards.** -/
theorem Kernel.Lemmas.guardedLoadsInBounds_of_launchInBounds (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (h : k.launchInBounds params ins gdims osizes true = true)
    (g : Nat) (hg : g < axesSize gdims) :
    k.body.GuardedLoadsInBounds k.lsize gdims params (Ins.views k.sig.bufs ins) g () k.initState :=
  Kernel.Lemmas.guardedLoadsInBounds_of_inBounds k params _ gdims osizes _ _ h (Ins.Lemmas.natAbs_read_le_emags ins)
    (Ins.Lemmas.read_nonneg_of_enonneg ins) g hg

/-- **The test of a launch on tensors is sound for the stores**: every store of every step is inside the buffer
it goes to, and every store that a group issues to an output is inside the output. -/
theorem Kernel.Lemmas.storesInBounds_of_launchInBounds (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (lz : Bool)
    (h : k.launchInBounds params ins gdims osizes lz = true) (g : Nat) (hg : g < axesSize gdims) :
    k.body.StoresInBounds k.ssize osizes k.lsize gdims params (Ins.views k.sig.bufs ins) g () k.initState ∧
      ∀ w ∈ k.evalGroup params (Ins.views k.sig.bufs ins) gdims g,
        0 ≤ w.idx ∧ w.idx < (osizes.getD w.target.idx 0 : Nat) :=
  Kernel.Lemmas.storesInBounds_of_inBounds k params _ gdims osizes _ _ lz h (Ins.Lemmas.natAbs_read_le_emags ins)
    (Ins.Lemmas.read_nonneg_of_enonneg ins) g hg

end Ins

end NumLean.KernelLang
