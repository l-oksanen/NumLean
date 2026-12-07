/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Relation.Internal.Rel
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.IR.MatrixLemmas

/-!
# Relations that come with their transpose: what is true about them

The theorems about `Relation/Rel.lean`; the long proofs are in `Relation/Internal/Rel.lean`. In the
namespace `Rel.Lemmas`:

* `Transposed.sum_eq`, `Transposed.adjoint`: a sum over the pairs of a relation is the sum over the pairs of its
  transpose, and the adjoint identity of a gather over the reals;
* `shiftN_transposed`, `shift2_transposed`, `table_transposed`, `ofSlots_transposed`: the grid shift (any number
  of axes; two axes), a checked table and a relation given by slots that are inverse to each other are relations
  with their transpose (`shiftAxes_eq_some_iff`: the shifted multi-index; `shift2_fwd_eq_some_iff`, `shift2_bwd`:
  the two enumerations of the grid shift with two axes);
* `TableOk.congr`: the check of a table depends on the entries it looks at only;
* `relabel_transposed`: a relation renamed along two equivalences (`Rel.relabel`, and with it `Rel.shift1D`,
  `shift2`, `shift2Flat`, `shiftNFlat`, `onIndex`) is a relation with its transpose when the relation is;
  `block_transposed`: the block relation is;

in the namespace `Table.Lemmas`:

* `transposed`: a table that passes the check is a relation with its transpose;
* `ptrBuf?_entry`, `itemsBuf?_entry`, `connBuf?_entry`, `tableOk_bufs`: the buffers of a table hold its entries,
  and pass the check when the table does;

and in the namespace `Lemmas`:

* `accSum_eq_sum`: the accumulated sum of a loop is a `Finset` sum over a commutative monoid;
* `flatT_getElem_pair`, `flatT_fin`: the flat form of a tensor over `Fin m × Fin s` at a row-major position, and
  of a tensor over `Fin n`.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- The left-associated sum of a loop (`accSum`, `Lemmas.forLoop_acc`) is the sum, over a commutative monoid. -/
theorem Lemmas.accSum_eq_sum {M : Type} [AddCommMonoid M] (a : M) (f : Nat → M) (n : Nat) :
    accSum a f n = a + ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Lemmas.accSum_succ, ih, Finset.sum_range_succ, add_assoc]

namespace Rel

variable {I J : Type}

open Classical in
/-- **The sum over the forward enumeration is the sum over the backward enumeration.** This is the adjoint
identity of every gather through the relation. -/
theorem Lemmas.Transposed.sum_eq [Fintype I] [Fintype J] {M : Type} [AddCommMonoid M] {r : Rel I J} (h : r.Transposed)
    (φ : I → Nat → J → M) :
    ∑ i, ∑ k ∈ Finset.range (r.fcount i), r.fterm φ i k = ∑ j, ∑ k' ∈ Finset.range (r.bcount j), r.bterm φ j k' :=
  Internal.Transposed.sum_eq h φ

/-- **The adjoint identity of a gather**: `⟨A u, w⟩ = ⟨u, Aᵀ w⟩`, for every transposed relation and all weights.
A kernel author proves that the primal kernel computes `gather` and the adjoint kernel `gatherT`, entry by entry;
this theorem does the rest. -/
theorem Lemmas.Transposed.adjoint [Fintype I] [Fintype J] {M : Type} [CommSemiring M] {r : Rel I J} (h : r.Transposed)
    (a : I → Nat → M) (u : J → M) (w : I → M) :
    ∑ i, w i * r.gather a u i = ∑ j, u j * r.gatherT a w j := by
  have key := (Rel.Lemmas.Transposed.sum_eq h) fun i k j => w i * (a i k * u j)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (key.trans (Finset.sum_congr rfl fun j _ => ?_))
  · unfold gather
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold fterm
    cases r.fwd i k <;> simp
  · unfold gatherT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    unfold bterm
    cases r.bwd j k' with
    | none => simp
    | some p => simp only; ring

/-- The law of `ofSlots`: the two maps of every slot are inverse to each other. -/
theorem Lemmas.ofSlots_transposed (s : Nat) (f : Nat → I → Option J) (g : Nat → J → Option I)
    (h : ∀ k, k < s → ∀ i j, f k i = some j ↔ g k j = some i) : (ofSlots s f g).Transposed where
  sound j k' i k hk' hb := by
    simp only [ofSlots, Option.map_eq_some_iff, Prod.mk.injEq] at hb
    obtain ⟨i', hg, rfl, rfl⟩ := hb
    exact ⟨hk', (h k' hk' i' j).mpr hg⟩
  complete i k j hk hf := ⟨k, hk, by simp only [ofSlots]; rw [(h k hk i j).mp hf]; rfl⟩
  inj j k₁ k₂ p _ _ h₁ h₂ := by
    simp only [ofSlots, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨_, _, rfl⟩ := h₁
    obtain ⟨_, _, h₂⟩ := h₂
    exact (congrArg Prod.snd h₂).symm

theorem Lemmas.shiftAxes_eq_some_iff {d : Nat} (m : Fin d → Nat) (off : Fin d → Int) (i : Fin d → Nat)
    (j : (a : Fin d) → Fin (m a)) : shiftAxes m off i = some j ↔ ∀ a, ((j a).val : Int) = i a + off a := by
  unfold shiftAxes
  split
  next h =>
    rw [Option.some.injEq, funext_iff]
    refine forall_congr' fun a => ?_
    rw [Fin.ext_iff]
    have := h a
    simp only
    omega
  next h =>
    simp only [reduceCtorEq, false_iff]
    intro hj
    apply h
    intro a
    have := hj a
    have := (j a).isLt
    omega

/-- **The transposition law of the grid shift**, for any number of axes, any extents on the two sides and any
offsets. -/
theorem Lemmas.shiftN_transposed {d : Nat} (n m : Fin d → Nat) (s : Nat) (off : Nat → Fin d → Int) :
    (shiftN n m s off).Transposed :=
  Lemmas.ofSlots_transposed _ _ _ fun k _ i j => by
    rw [Lemmas.shiftAxes_eq_some_iff, Lemmas.shiftAxes_eq_some_iff]
    refine forall_congr' fun a => ?_
    omega

/-- **The transposition law of a table that passes the check.** -/
theorem Lemmas.table_transposed (m s n : Nat) (conn ptr items : Nat → Int) (h : TableOk m s n conn ptr items) :
    (table m s n conn ptr items).Transposed :=
  Internal.table_transposed m s n conn ptr items h

/-- The check looks at `conn` below `s * m`, at `ptr` up to `n` and at the items of the rows: arrays that agree
there pass it together. (The buffers of a kernel read zero beyond their length, the arrays of `Table.rel` read
their defaults.) -/
theorem Lemmas.TableOk.congr {m s n : Nat} {conn ptr items conn' ptr' items' : Nat → Int}
    (h : TableOk m s n conn ptr items) (hc : ∀ p, p < s * m → conn' p = conn p) (hp : ∀ j, j ≤ n → ptr' j = ptr j)
    (hi : ∀ j, j < n → ∀ k', k' < (ptr (j + 1) - ptr j).toNat →
      items' ((ptr j).toNat + k') = items ((ptr j).toNat + k')) :
    TableOk m s n conn' ptr' items' :=
  Internal.TableOk.congr h hc hp hi

end Rel

namespace Table

/-- A table that passes the check is a Lemmas.transposed relation. -/
theorem Lemmas.transposed (t : Table) (h : t.check = true) : t.rel.Transposed :=
  Rel.Lemmas.table_transposed _ _ _ _ _ _ (of_decide_eq_true h)

section Bufs

variable {R Rs : Type} [NumLean.ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
  [NumLean.SmallTensorOps R Rt] [NumLean.HasDefaultFlatRepr R Rs] [NumLean.ArrayType Rs R]

/-- The flat form of a tensor over `Fin m × Fin s` at a row-major position. -/
theorem _root_.NumLean.KernelLang.Lemmas.flatT_getElem_pair {X Ks K : Type} {nX : Nat} [NumLean.HasDefaultFlatRepr X Ks]
    [NumLean.ArrayType Ks K] [NumLean.HasFlatRepr X Ks nX] {m s : Nat} (x : NumLean.Tensor X (Fin m × Fin s))
    (i : Fin m) (k : Fin s) (h : i.val * s + k.val < m * s) :
    (flatT x)[(⟨i.val * s + k.val, h⟩ : Fin (m * s))] = x[(i, k)] := by
  have e : (⟨i.val * s + k.val, h⟩ : Fin (m * s)) = NumLean.IndexType.toFin (i, k) := by
    apply Fin.ext
    show i.val * s + k.val = k.val + s * i.val
    rw [Nat.mul_comm, Nat.add_comm]
  rw [e]
  rfl

/-- The flat form of a tensor over `Fin n` is the tensor. -/
theorem _root_.NumLean.KernelLang.Lemmas.flatT_fin {X Ks K : Type} {nX : Nat} [NumLean.HasDefaultFlatRepr X Ks]
    [NumLean.ArrayType Ks K] [NumLean.HasFlatRepr X Ks nX] {n : Nat} (x : NumLean.Tensor X (Fin n)) :
    flatT x = x := rfl

/-- The pointer buffer reads the pointer of the table up to `n`, and its entries are not negative. -/
theorem Lemmas.ptrBuf?_entry (t : Table) {b : AnyBuf R .int} (h : t.ptrBuf? = some b) (j : Nat) (hj : j ≤ t.n) :
    b.entry j = (t.ptr.getD j 0).toInt ∧ 0 ≤ b.entry j := by
  obtain ⟨e, h0, _⟩ := AnyBuf.Lemmas.entry_ofInt32In? h j (Nat.lt_succ_of_le hj)
  refine ⟨e.trans ?_, h0⟩
  rw [Lemmas.flatT_fin, NumLean.Tensor.Lemmas.getElem_ofFn]

/-- The items buffer reads the items of the table. -/
theorem Lemmas.itemsBuf?_entry (t : Table) {b : AnyBuf R .int} (h : t.itemsBuf? = some b) (q : Nat)
    (hq : q < t.items.size) : b.entry q = (t.items.getD q (-1)).toInt := by
  obtain ⟨e, _⟩ := AnyBuf.Lemmas.entry_ofInt32In? h q hq
  refine e.trans ?_
  rw [Lemmas.flatT_fin, NumLean.Tensor.Lemmas.getElem_ofFn]
  show (t.items.getD q 0).toInt = _
  have e0 : ∀ d : Int32, t.items.getD q d = t.items[q] := fun d => by simp [Array.getD, hq]
  rw [e0, e0]

/-- The connectivity buffer reads the connectivity of the table below `s * m`. -/
theorem Lemmas.connBuf?_entry (t : Table) {b : AnyBuf R .int} (h : t.connBuf? = some b) (p : Nat) (hp : p < t.s * t.m) :
    b.entry p = (t.conn.getD p (-1)).toInt := by
  have hs : 0 < t.s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp
  have hp' : p < t.m * t.s := by rw [Nat.mul_comm]; exact hp
  have hd : p / t.s * t.s + p % t.s = p := Nat.div_add_mod' p t.s
  obtain ⟨e, _⟩ := AnyBuf.Lemmas.entry_ofInt32In? h p hp'
  refine e.trans ?_
  have hi : p / t.s < t.m := Nat.div_lt_of_lt_mul hp
  have e2 := Lemmas.flatT_getElem_pair (NumLean.Tensor.ofFn fun i : Fin t.m × Fin t.s =>
    t.conn.getD (i.1.val * t.s + i.2.val) (-1) : NumLean.Tensor Int32 (Fin t.m × Fin t.s))
    ⟨p / t.s, hi⟩ ⟨p % t.s, Nat.mod_lt _ hs⟩ (by show p / t.s * t.s + p % t.s < t.m * t.s; rw [hd]; exact hp')
  have e3 : (⟨p, hp'⟩ : Fin (t.m * t.s)) = ⟨p / t.s * t.s + p % t.s, by rw [hd]; exact hp'⟩ := Fin.ext hd.symm
  rw [e3, e2, NumLean.Tensor.Lemmas.getElem_ofFn]
  show (t.conn.getD (p / t.s * t.s + p % t.s) (-1)).toInt = _
  rw [hd]

/-- **The buffers of a table that passes the check pass the check**: the arrays that the kernels read (the
entries of the three buffers) satisfy `Rel.TableOk`, so `Rel.table` of them is a Lemmas.transposed relation. -/
theorem Lemmas.tableOk_bufs (t : Table) (h : t.check = true) {connB ptrB itemsB : AnyBuf R .int}
    (hc : t.connBuf? = some connB) (hp : t.ptrBuf? = some ptrB) (hi : t.itemsBuf? = some itemsB) :
    Rel.TableOk t.m t.s t.n connB.entry ptrB.entry itemsB.entry := by
  have h0 := of_decide_eq_true h
  refine (Rel.Lemmas.TableOk.congr h0) (fun p hp' => (Table.Lemmas.connBuf?_entry t) hc p hp') (fun j hj => ((Table.Lemmas.ptrBuf?_entry t) hp j hj).1) ?_
  intro j hj k' hk'
  have hpos : 0 ≤ (t.items.getD (((t.ptr.getD j 0).toInt).toNat + k') (-1)).toInt := (h0.1 j hj k' hk').1.1
  by_cases hq : ((t.ptr.getD j 0).toInt).toNat + k' < t.items.size
  · exact (Table.Lemmas.itemsBuf?_entry t) hi _ hq
  · exfalso
    have e : ∀ q, ¬q < t.items.size → t.items.getD q (-1) = -1 := fun q hq => by simp [Array.getD, hq]
    rw [e _ hq] at hpos
    exact absurd hpos (by decide)

end Bufs

end Table

/-! ### Relations on flat positions -/

namespace Rel

variable {I J I' J' : Type}

/-- A renamed relation with its transpose is a relation with its transpose. -/
theorem Lemmas.relabel_transposed {r : Rel I' J'} (h : r.Transposed) (eI : I ≃ I') (eJ : J ≃ J') :
    (r.relabel eI eJ).Transposed where
  sound j k' i k hk' hb := by
    obtain ⟨⟨i', k₀⟩, hp, e⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨h1, h2⟩ := h.sound (eJ j) k' i' k₀ hk' hp
    refine ⟨by simpa [relabel] using h1, ?_⟩
    simp [relabel, h2]
  complete i k j hk hf := by
    obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨k', hk', hb⟩ := h.complete (eI i) k j' hk hj'
    exact ⟨k', by simpa [relabel] using hk', by simp [relabel, hb]⟩
  inj j k₁ k₂ p h1 h2 hb1 hb2 := by
    obtain ⟨p1, hp1, e1⟩ := Option.map_eq_some_iff.mp hb1
    obtain ⟨p2, hp2, e2⟩ := Option.map_eq_some_iff.mp hb2
    have e : p1 = p2 := by
      have e3 := e1.trans e2.symm
      obtain ⟨e4, e5⟩ := Prod.mk.inj e3
      exact Prod.ext (eI.symm.injective e4) e5
    exact h.inj (eJ j) k₁ k₂ p1 h1 h2 hp1 (e ▸ hp2)

/-- **The transposition law of the grid shift**, two axes: the case of `shiftN_transposed`. -/
theorem Lemmas.shift2_transposed (ny nx my mx s : Nat) (off : Nat → Int × Int) :
    (shift2 ny nx my mx s off).Transposed :=
  Lemmas.relabel_transposed (Lemmas.shiftN_transposed _ _ _ _) _ _

/-- **The forward enumeration of the grid shift with two axes**: slot `k` of `i` reads `j` exactly when `j` is
`i + off k`. -/
theorem Lemmas.shift2_fwd_eq_some_iff (ny nx my mx s : Nat) (off : Nat → Int × Int) (i : Fin ny × Fin nx)
    (k : Nat) (j : Fin my × Fin mx) :
    (shift2 ny nx my mx s off).fwd i k = some j ↔
      (j.1.val : Int) = i.1.val + (off k).1 ∧ (j.2.val : Int) = i.2.val + (off k).2 := by
  simp only [shift2, relabel, shiftN, ofSlots, Option.map_eq_some_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have h := (Lemmas.shiftAxes_eq_some_iff _ _ _ f).mp hf
    exact ⟨h ⟨0, by omega⟩, h ⟨1, by omega⟩⟩
  · rintro ⟨h0, h1⟩
    refine ⟨pairEquiv my mx j, (Lemmas.shiftAxes_eq_some_iff _ _ _ _).mpr fun a => ?_, Equiv.symm_apply_apply _ _⟩
    match a with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1

/-- **The backward enumeration of the grid shift with two axes** is the forward enumeration of the shift by the
negated offsets, with the slot. -/
theorem Lemmas.shift2_bwd (ny nx my mx s : Nat) (off : Nat → Int × Int) (j : Fin my × Fin mx) (k : Nat) :
    (shift2 ny nx my mx s off).bwd j k
      = ((shift2 my mx ny nx s fun k => (-(off k).1, -(off k).2)).fwd j k).map fun i => (i, k) := by
  have e : (fun a => -pair2 (off k).1 (off k).2 a) = pair2 (-(off k).1) (-(off k).2) := by
    funext a
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  simp only [shift2, relabel, shiftN, ofSlots, Option.map_map, e]
  rfl

/-- The block relation is a relation with its transpose. -/
theorem Lemmas.block_transposed (m s : Nat) : (block m s).Transposed :=
  Internal.block_transposed m s

end Rel

end NumLean.KernelLang
