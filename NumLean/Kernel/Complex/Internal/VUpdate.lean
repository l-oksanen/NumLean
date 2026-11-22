module

public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Complex.VUpdate
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.Run.Internal.StoreKernel
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas

/-!
# Kernels that update one small array per work item: the proofs

The proofs of the theorems of `Complex/VUpdateLemmas.lean`, in the namespace `VUpdate.Internal`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace VUpdate.Internal

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {r : Rank} {s : Shape r}
  (k : VUpdate s) (params : Env R k.params) (bufs : Bufs R k.bufs) (gdims : List Nat)

/-- The store of the work item `g`. -/
abbrev write (g : Nat) : Write R k.sig.outs :=
  { τ := .arr s, target := .here, idx := k.destAt params bufs gdims g, val := k.valAt params bufs gdims g }

/-- The step issues the store of the work item. -/
theorem stepStmt_writes (g : Nat) :
    k.stepStmt.writes (k.ctx params bufs gdims g) () = [write k params bufs gdims g] := rfl

/-- What a group of the kernel stores: the store of its work item. -/
theorem evalGroup_toKernel (g : Nat) :
    k.toKernel.evalGroup params bufs gdims g = [write k params bufs gdims g] := by
  show (([] : List (Write R k.sig.outs)) ++ (List.finRange 1).flatMap fun lid : Fin 1 =>
      Write.toOuts (S := k.sig) (shared := [])
        (Vector.ofFn fun lid : Fin 1 => k.stepStmt.writes
          (wctx (S := k.sig) (shared := []) (d := 0) gdims params bufs g () () lid.val) ())[lid]) = _
  simp only [List.nil_append, List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Write.Lemmas.toOuts_nil_shared, Fin.getElem_fin, Vector.getElem_ofFn]
  exact stepStmt_writes k params bufs gdims g

/-- The stores of scalars of the work item `g`. -/
def scalars (g : Nat) : List (Int × R) :=
  (List.finRange s.numel).map fun c =>
    ((s.numel : Int) * k.destAt params bufs gdims g + (c.val : Int), SmallTensor.getFlat (k.valAt params bufs gdims g) c)

/-- The launch stores the scalars of the elements of its work items, in order. -/
theorem outStores_toKernel :
    k.toKernel.outStores params bufs gdims 0
      = (List.range (axesSize gdims)).flatMap fun g => scalars k params bufs gdims g := by
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup_toKernel]
  simp [Write.scalarsAt, Var.idx, scalars]

/-- A position of a scalar of an element determines the element: `n d + c` with `c < n`. -/
theorem eq_of_scalar_eq {n : Nat} {d d' : Int} {c c' : Nat} (hc : c < n) (hc' : c' < n)
    (h : (n : Int) * d + (c : Int) = (n : Int) * d' + (c' : Int)) : d = d' := by
  have hn : (0 : Int) < (n : Int) := by omega
  rcases Int.lt_trichotomy d d' with hlt | heq | hgt
  · exfalso
    have h1 : (n : Int) * (d + 1) ≤ (n : Int) * d' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at h1
    omega
  · exact heq
  · exfalso
    have h1 : (n : Int) * (d' + 1) ≤ (n : Int) * d := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.mul_add, Int.mul_one] at h1
    omega

/-- **The launch is independent** when different work items have different destinations. -/
theorem independent_toKernel (m : Nat)
    (hinj : ∀ g g', g < axesSize gdims → g' < axesSize gdims →
      k.destAt params bufs gdims g = k.destAt params bufs gdims g' → g = g') :
    k.toKernel.Independent params bufs gdims m := by
  refine Kernel.Lemmas.independent_of (fun g _ => ?_) ?_
  · have hs : Stmt.StepSafe (S := k.sig) (shared := []) (d := 0) k.toKernel.lsize gdims params bufs g
        k.stepStmt :=
      Prog.Lemmas.stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores, VUpdate.stepStmt, Stmt.storesTo, Var.idx])
    have ha : (Prog.step k.stepStmt : Prog k.sig [] 0 []).AllSteps
        (fun s => Stmt.StepSafe (S := k.sig) (shared := []) k.toKernel.lsize gdims params bufs g s) := hs
    exact Prog.Lemmas.raceFree_of_allSteps (S := k.sig) (shared := []) k.toKernel.lsize gdims params bufs g _ ha () _
  · rw [outStores_toKernel]
    refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g _ => ?_)
      (fun g hg g' hg' a ha b hb _ hab => ?_)
    · unfold Stores.Independent scalars
      refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
      rw [List.map_map]
      refine (List.nodup_finRange _).map_on fun c _ c' _ h => ?_
      have h' : (s.numel : Int) * k.destAt params bufs gdims g + (c.val : Int)
          = (s.numel : Int) * k.destAt params bufs gdims g + (c'.val : Int) := h
      exact Fin.ext (by omega)
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨c', _, rfl⟩ := List.mem_map.mp hb
      exact hinj g g' (List.mem_range.mp hg) (List.mem_range.mp hg') (eq_of_scalar_eq c.isLt c'.isLt hab)

/-- **The launch may store into its input buffer `j`** when a work item loads that buffer only for the old
element, at the scalars of its own destination. -/
theorem inPlace_toKernel (j m : Nat)
    (hdest : ∀ g, g < axesSize gdims →
      k.dest.Loads (fun {_} b _ => b.idx ≠ j) (k.ctx params bufs gdims g) ())
    (hx : ∀ g, g < axesSize gdims →
      k.x.Loads (fun {_} b _ => b.idx ≠ j) (k.ctx params bufs gdims g) (k.destAt params bufs gdims g, ()))
    (hy : ∀ g, g < axesSize gdims →
      k.y.Loads (fun {_} b p => b.idx = j →
          ∃ c : Fin s.numel, p = (s.numel : Int) * k.destAt params bufs gdims g + (c.val : Int))
        (k.ctx params bufs gdims g) (k.xAt params bufs gdims g, k.destAt params bufs gdims g, ()))
    (hval : ∀ g, g < axesSize gdims →
      k.val.Loads (fun {_} b _ => b.idx ≠ j) (k.ctx params bufs gdims g)
        (k.yAt params bufs gdims g, k.xAt params bufs gdims g, k.destAt params bufs gdims g, ())) :
    k.toKernel.InPlace params bufs gdims j m := by
  intro g hg lid
  have hlid : lid.val = 0 := Nat.lt_one_iff.mp lid.isLt
  rw [hlid]
  refine Stmt.Lemmas.loads_mono (fun _ {_} _ _ h => Lemmas.inPlaceLoadAt_one_iff.mpr h) _ _ [] ?_
  show Stmt.Loads (S := VUpdate.wsig s k.params k.bufs) (fun (ws : List (Write R (VUpdate.wsig s k.params k.bufs).outs))
        {σ₁ : Ty} (b : Var (VUpdate.wsig s k.params k.bufs).bufs σ₁) (i : Int) =>
      (b.idx = ([] : List Ty).length + j → Stores.InB m i → i ∈ ((k.toKernel.outStores params bufs gdims 0).map Prod.fst) →
        i ∈ (Write.outDests (Write.toOuts (S := k.sig) (shared := [])
          (k.stepStmt.writes (k.ctx params bufs gdims g) ()))) ∧
          i ∉ Write.outDests (Write.toOuts (S := k.sig) (shared := []) ws)))
    (k.ctx params bufs gdims g) k.stepStmt () []
  rw [stepStmt_writes, Write.Lemmas.toOuts_nil_shared]
  -- a load from another buffer satisfies the condition
  have hfree : ∀ (own : List Int) (ws : List (Write R ([] ++ k.sig.outs))) {σ₁ : Ty} (b : Var k.bufs σ₁) (i : Int),
      b.idx ≠ j → (b.idx = ([] : List Ty).length + j → Stores.InB m i →
        i ∈ (k.toKernel.outStores params bufs gdims 0).map Prod.fst →
        i ∈ own ∧ i ∉ Write.outDests (Write.toOuts (S := k.sig) (shared := []) ws)) := by
    intro own ws σ₁ b i hne hb
    exact absurd (by simpa using hb) hne
  refine ⟨Expr.Lemmas.loads_mono (fun b i h => hfree _ _ b i h) _ _ (hdest g hg),
    Expr.Lemmas.loads_mono (fun b i h => hfree _ _ b i h) _ _ (hx g hg), ?_, trivial,
    Expr.Lemmas.loads_mono (fun b i h => hfree _ _ b i h) _ _ (hval g hg)⟩
  refine Expr.Lemmas.loads_mono (fun {σ₁} b i h => ?_) _ _ (hy g hg)
  intro hb hin hd
  obtain ⟨c, rfl⟩ := h (by simpa using hb)
  refine ⟨?_, by simp [Write.outDests, Write.outDestsAt, Write.toOuts]⟩
  simp only [Write.outDests, Write.outDestsAt, List.flatMap_cons, List.flatMap_nil, List.append_nil, Write.scalarsAt, Var.idx,
    ite_true, List.map_map]
  exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩

section Run

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]
  (ins : Ins R k.bufs) (j : Var k.bufs .real)
  (h : k.toKernel.Independent params (Ins.views k.bufs ins) gdims (ins.get j).size)
  (hs : k.toKernel.InPlace params (Ins.views k.bufs ins) gdims j.idx (ins.get j).size)

/-- The update in place is the stores of the work items, from the contents of the buffer before the launch. -/
theorem getElem_runInPlace (i : Fin (ins.get j).size) :
    (k.toKernel.runInPlace params ins gdims j h hs)[i]
      = Stores.run (ins.get j).size
          ((List.range (axesSize gdims)).flatMap fun g => scalars k params (Ins.views k.bufs ins) gdims g)
          (initFn (ins.get j).tensor) i.val := by
  rw [Kernel.Lemmas.runInPlace_eq, Kernel.Lemmas.getElem_evalTensor,
    outStores_toKernel]

/-- **The scalar `c` of the element at the destination of the work item `g`** is the scalar `c` of the element it
stores. -/
theorem getElem_runInPlace_dest (g : Nat) (hg : g < axesSize gdims) (c : Fin s.numel) (i : Fin (ins.get j).size)
    (hi : (i.val : Int) = (s.numel : Int) * k.destAt params (Ins.views k.bufs ins) gdims g + (c.val : Int)) :
    (k.toKernel.runInPlace params ins gdims j h hs)[i]
      = SmallTensor.getFlat (k.valAt params (Ins.views k.bufs ins) gdims g) c := by
  rw [getElem_runInPlace]
  have hind := Kernel.Lemmas.independent_out h
  rw [outStores_toKernel] at hind
  have hmem : ((s.numel : Int) * k.destAt params (Ins.views k.bufs ins) gdims g + (c.val : Int),
        SmallTensor.getFlat (k.valAt params (Ins.views k.bufs ins) gdims g) c)
      ∈ (List.range (axesSize gdims)).flatMap fun g => scalars k params (Ins.views k.bufs ins) gdims g :=
    List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩⟩
  have key := Stores.Lemmas.run_eq_writer hind (initFn (ins.get j).tensor) hmem
    (by rw [← hi]; exact ⟨Int.natCast_nonneg _, (Int.ofNat_lt.mpr i.isLt : (i.val : Int) < ((ins.get j).size : Int))⟩)
  rw [← hi, Int.toNat_natCast] at key
  exact key

/-- **A scalar that is at no destination keeps its contents.** -/
theorem getElem_runInPlace_other (i : Fin (ins.get j).size)
    (hno : ∀ g, g < axesSize gdims → ∀ c : Fin s.numel,
      (s.numel : Int) * k.destAt params (Ins.views k.bufs ins) gdims g + (c.val : Int) ≠ (i.val : Int)) :
    (k.toKernel.runInPlace params ins gdims j h hs)[i] = (ins.get j).tensor[i] := by
  rw [getElem_runInPlace]
  refine (Stores.Lemmas.run_of_not_dest _ _ _ i.val fun w hw => ?_).trans (KernelLang.Lemmas.initFn_fin _ i)
  obtain ⟨g, hg, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
  exact hno g (List.mem_range.mp hg) c

end Run

end VUpdate.Internal

end NumLean.KernelLang
