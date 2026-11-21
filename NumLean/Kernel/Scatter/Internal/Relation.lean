module

public import NumLean.Kernel.Scatter.Relation
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.IR.MatrixLemmas

/-!
# Lemmas about relations and their transposes

In the namespace `Rel.Lemmas`:

* `Transposed.sum_eq`: **the sum over the forward slots is the sum over the backward slots**;
* `Transposed.adjoint`: the gather through the transpose is the adjoint of the gather through the relation;
* `ofSlots_transposed`, and for the grid shift `shift1_eq_some_iff`, `shift1_transpose`, `shiftAxes_eq_some_iff`,
  `shiftN_transposed`, `shiftPt_eq_some_iff`, `shiftPt_transpose`, `shift2_transposed`;
* `table_transposed`, `TableOk.congr`: an explicit table that satisfies `Rel.TableOk` is transposed;
* `shiftFlat_eq_enc2`: the kernel side of the grid shift;
* `relabel_transposed`, `block_transposed`: a renamed relation (`Rel.relabel`: `shift1D`, `shift2Flat`,
  `shiftNFlat`, `onIndex`) and the block relation are transposed.

In the namespace `Table.Lemmas`: `transposed` (a table accepted by `Table.check` is transposed), and for its
buffers `ptrBuf?_entry`, `itemsBuf?_entry`, `connBuf?_entry` and `tableOk_bufs`.

In `NumLean.KernelLang.Lemmas`: `accSum_eq_sum`, `shiftIdx_spec`, `flatT_getElem_pair`, `flatT_fin`.
-/

@[expose] public section

namespace NumLean.KernelLang

set_option linter.deprecated false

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
    ∑ i, ∑ k ∈ Finset.range (r.fcount i), r.fterm φ i k = ∑ j, ∑ k' ∈ Finset.range (r.bcount j), r.bterm φ j k' := by
  -- both are the sum over the pairs of slots that the backward enumeration links
  have hL : ∀ i, ∀ k ∈ Finset.range (r.fcount i), r.fterm φ i k
      = ∑ j, ∑ k' ∈ Finset.range (r.bcount j), if r.bwd j k' = some (i, k) then φ i k j else 0 := by
    intro i k hk
    have hk := Finset.mem_range.mp hk
    unfold fterm
    cases hf : r.fwd i k with
    | none =>
      symm
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k' hk' => ?_
      rw [if_neg]
      intro hb
      have := (h.sound j k' i k (Finset.mem_range.mp hk') hb).2
      rw [hf] at this
      nomatch this
    | some j₀ =>
      obtain ⟨k₀, hk₀, hb₀⟩ := h.complete i k j₀ hk hf
      symm
      rw [Finset.sum_eq_single j₀, Finset.sum_eq_single k₀, if_pos hb₀]
      · intro k' hk' hne
        rw [if_neg]
        intro hb
        exact hne (h.inj j₀ k' k₀ (i, k) (Finset.mem_range.mp hk') hk₀ hb hb₀)
      · intro hn
        exact absurd (Finset.mem_range.mpr hk₀) hn
      · intro j _ hne
        refine Finset.sum_eq_zero fun k' hk' => ?_
        rw [if_neg]
        intro hb
        have := (h.sound j k' i k (Finset.mem_range.mp hk') hb).2
        rw [hf] at this
        exact hne (Option.some.inj this).symm
      · intro hn
        exact absurd (Finset.mem_univ _) hn
  have hR : ∀ j, ∀ k' ∈ Finset.range (r.bcount j), r.bterm φ j k'
      = ∑ i, ∑ k ∈ Finset.range (r.fcount i), if r.bwd j k' = some (i, k) then φ i k j else 0 := by
    intro j k' hk'
    have hk' := Finset.mem_range.mp hk'
    unfold bterm
    cases hb : r.bwd j k' with
    | none =>
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]
      exact fun hh => nomatch hh
    | some p =>
      obtain ⟨i₀, k₀⟩ := p
      have hk₀ := (h.sound j k' i₀ k₀ hk' hb).1
      symm
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single k₀, if_pos rfl]
      · intro k _ hne
        rw [if_neg]
        intro hh
        exact hne (Prod.mk.inj (Option.some.inj hh)).2.symm
      · intro hn
        exact absurd (Finset.mem_range.mpr hk₀) hn
      · intro i _ hne
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [if_neg]
        intro hh
        exact hne (Prod.mk.inj (Option.some.inj hh)).1.symm
      · intro hn
        exact absurd (Finset.mem_univ _) hn
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hL i),
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl (hR j)]
  calc ∑ i, ∑ k ∈ Finset.range (r.fcount i), ∑ j, ∑ k' ∈ Finset.range (r.bcount j),
        (if r.bwd j k' = some (i, k) then φ i k j else 0)
      = ∑ p ∈ Finset.univ.sigma fun i => Finset.range (r.fcount i),
          ∑ q ∈ Finset.univ.sigma fun j => Finset.range (r.bcount j),
            (if r.bwd q.1 q.2 = some (p.1, p.2) then φ p.1 p.2 q.1 else 0) := by
        rw [Finset.sum_sigma']
        exact Finset.sum_congr rfl fun p _ => by rw [Finset.sum_sigma']
    _ = ∑ q ∈ Finset.univ.sigma fun j => Finset.range (r.bcount j),
          ∑ p ∈ Finset.univ.sigma fun i => Finset.range (r.fcount i),
            (if r.bwd q.1 q.2 = some (p.1, p.2) then φ p.1 p.2 q.1 else 0) := Finset.sum_comm
    _ = _ := by
        symm
        rw [Finset.sum_sigma']
        exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_sigma']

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

theorem Lemmas.shift1_eq_some_iff (m : Nat) (off : Int) (i : Nat) (j : Fin m) :
    shift1 m off i = some j ↔ (j.val : Int) = i + off := by
  unfold shift1
  split
  · rw [Option.some.injEq, Fin.ext_iff]
    simp only
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

/-- One axis: `j = i + off` read from the other side is `i = j - off`. -/
theorem Lemmas.shift1_transpose {n m : Nat} (off : Int) (i : Fin n) (j : Fin m) :
    shift1 m off i.val = some j ↔ shift1 n (-off) j.val = some i := by
  rw [Lemmas.shift1_eq_some_iff, Lemmas.shift1_eq_some_iff]
  omega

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

theorem Lemmas.shiftPt_eq_some_iff (my mx : Nat) (dy dx : Int) (iy ix : Nat) (j : Fin my × Fin mx) :
    shiftPt my mx dy dx iy ix = some j ↔ (j.1.val : Int) = iy + dy ∧ (j.2.val : Int) = ix + dx := by
  obtain ⟨jy, jx⟩ := j
  simp only [shiftPt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨(Lemmas.shift1_eq_some_iff _ _ _ _).mp ha, (Lemmas.shift1_eq_some_iff _ _ _ _).mp hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨jy, (Lemmas.shift1_eq_some_iff _ _ _ _).mpr h1, jx, (Lemmas.shift1_eq_some_iff _ _ _ _).mpr h2, rfl, rfl⟩

/-- Two axes: the shift read from the other side is the shift by the negated offset. -/
theorem Lemmas.shiftPt_transpose {ny nx my mx : Nat} (dy dx : Int) (i : Fin ny × Fin nx) (j : Fin my × Fin mx) :
    shiftPt my mx dy dx i.1.val i.2.val = some j ↔ shiftPt ny nx (-dy) (-dx) j.1.val j.2.val = some i := by
  rw [Lemmas.shiftPt_eq_some_iff, Lemmas.shiftPt_eq_some_iff]
  omega

/-- **The transposition law of the grid shift**, two axes. -/
theorem Lemmas.shift2_transposed (ny nx my mx s : Nat) (off : Nat → Int × Int) : (shift2 ny nx my mx s off).Transposed :=
  Lemmas.ofSlots_transposed _ _ _ fun k _ i j => Lemmas.shiftPt_transpose (off k).1 (off k).2 i j

/-- **The transposition law of a table that passes the check.** -/
theorem Lemmas.table_transposed (m s n : Nat) (conn ptr items : Nat → Int) (h : TableOk m s n conn ptr items) :
    (table m s n conn ptr items).Transposed where
  sound j k' i k hk' hb := by
    obtain ⟨⟨hp0, hpm⟩, hc⟩ := h.1 j.val j.isLt k' hk'
    simp only [table] at hb
    rw [dif_pos ⟨hp0, hpm⟩, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpm
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [table, Nat.mod_lt _ hs, ↓reduceIte, Nat.div_add_mod', hc, dec]
    rw [dif_pos ⟨by omega, by have := j.isLt; omega⟩]
    simp
  complete i k j hk hf := by
    have hk : k < s := hk
    have hf : (if k < s then dec n (conn (i.val * s + k)) else none) = some j := hf
    rw [if_pos hk] at hf
    unfold dec at hf
    split at hf
    next hv =>
      obtain ⟨k', hk', hi⟩ := h.2.1 i.val i.isLt k hk hv.1 hv.2
      have hj : (conn (i.val * s + k)).toNat = j.val := by rw [← Option.some.inj hf]
      rw [hj] at hk' hi
      refine ⟨k', hk', ?_⟩
      have hlt : i.val * s + k < s * m := by
        calc i.val * s + k < i.val * s + s := by omega
          _ = s * (i.val + 1) := by ring
          _ ≤ s * m := Nat.mul_le_mul_left _ i.isLt
      simp only [table, hi, Int.toNat_natCast]
      rw [dif_pos ⟨Int.natCast_nonneg _, hlt⟩]
      have hs : 0 < s := by omega
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      refine ⟨?_, ?_⟩
      · rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hk, Nat.add_zero]
      · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    next => nomatch hf
  inj j k₁ k₂ p hk₁ hk₂ h₁ h₂ := by
    -- the two items are the same position of `conn`
    have key : items ((ptr j.val).toNat + k₁) = items ((ptr j.val).toNat + k₂) := by
      obtain ⟨⟨a0, am⟩, _⟩ := h.1 j.val j.isLt k₁ hk₁
      obtain ⟨⟨b0, bm⟩, _⟩ := h.1 j.val j.isLt k₂ hk₂
      simp only [table] at h₁ h₂
      rw [dif_pos ⟨a0, am⟩] at h₁
      rw [dif_pos ⟨b0, bm⟩] at h₂
      have e := h₁.trans h₂.symm
      rw [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at e
      have := Nat.div_add_mod (items ((ptr j.val).toNat + k₁)).toNat s
      have := Nat.div_add_mod (items ((ptr j.val).toNat + k₂)).toNat s
      simp only at e
      have e3 : (items ((ptr j.val).toNat + k₁)).toNat = (items ((ptr j.val).toNat + k₂)).toNat := by
        rw [← Nat.div_add_mod (items ((ptr j.val).toNat + k₁)).toNat s,
          ← Nat.div_add_mod (items ((ptr j.val).toNat + k₂)).toNat s, e.1, e.2]
      omega
    rcases Nat.lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exact absurd key.symm (h.2.2.1 j.val j.isLt k₂ hk₂ k₁ hlt)
    · exact heq
    · exact absurd key (h.2.2.1 j.val j.isLt k₁ hk₁ k₂ hgt)

/-- The check looks at `conn` below `s * m`, at `ptr` up to `n` and at the items of the rows: arrays that agree
there pass it together. (The buffers of a kernel read zero beyond their length, the arrays of `Table.rel` read
their defaults.) -/
theorem Lemmas.TableOk.congr {m s n : Nat} {conn ptr items conn' ptr' items' : Nat → Int}
    (h : TableOk m s n conn ptr items) (hc : ∀ p, p < s * m → conn' p = conn p) (hp : ∀ j, j ≤ n → ptr' j = ptr j)
    (hi : ∀ j, j < n → ∀ k', k' < (ptr (j + 1) - ptr j).toNat →
      items' ((ptr j).toNat + k') = items ((ptr j).toNat + k')) :
    TableOk m s n conn' ptr' items' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj k' hk'
    rw [hp (j + 1) hj, hp j (Nat.le_of_lt hj)] at hk'
    rw [hp j (Nat.le_of_lt hj), hi j hj k' hk']
    obtain ⟨hr, hcn⟩ := h.1 j hj k' hk'
    exact ⟨hr, by rw [hc _ hr.2]; exact hcn⟩
  · intro i hi' k hk h0 hn
    have hlt : i * s + k < s * m := by
      calc i * s + k < i * s + s := by omega
        _ = s * (i + 1) := by ring
        _ ≤ s * m := Nat.mul_le_mul_left _ hi'
    rw [hc _ hlt] at h0 hn ⊢
    obtain ⟨k', hk', e⟩ := h.2.1 i hi' k hk h0 hn
    have hcn : (conn (i * s + k)).toNat < n := by omega
    rw [hp _ hcn, hp _ (Nat.le_of_lt hcn)]
    exact ⟨k', hk', by rw [hi _ hcn k' hk']; exact e⟩
  · intro j hj k₁ hk₁ k₂ hk₂
    rw [hp (j + 1) hj, hp j (Nat.le_of_lt hj)] at hk₁
    rw [hp j (Nat.le_of_lt hj), hi j hj k₁ hk₁, hi j hj k₂ (by omega)]
    exact h.2.2.1 j hj k₁ hk₁ k₂ hk₂
  · intro j hj
    rw [hp j (Nat.le_of_lt hj)]
    exact h.2.2.2 j hj

end Rel

/-- **The kernel side is the specification side**: on the row-major position of the point `(iy, ix)`, `shiftFlat`
is the encoding of `shiftPt`. -/
theorem Rel.Lemmas.shiftFlat_eq_enc2 (nx my mx : Nat) (dy dx : Int) (iy ix : Nat) (hix : ix < nx) :
    Rel.shiftFlat ((iy * nx + ix : Nat) : Int) nx my mx dy dx = Rel.enc2 (Rel.shiftPt my mx dy dx iy ix) := by
  have hd : ((iy * nx + ix : Nat) : Int).tdiv (nx : Int) = (iy : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hix, Nat.zero_add]
  have hm : ((iy * nx + ix : Nat) : Int).tmod (nx : Int) = (ix : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hix]
  unfold Rel.shiftFlat
  rw [hd, hm]
  unfold Rel.shiftPt Rel.shift1
  by_cases hy : 0 ≤ (iy : Int) + dy ∧ (iy : Int) + dy < my
  · by_cases hx : 0 ≤ (ix : Int) + dx ∧ (ix : Int) + dx < mx
    · rw [if_pos ⟨Int.natCast_nonneg _, hy.1, hy.2, hx.1, hx.2⟩, dif_pos hy, dif_pos hx]
      simp only [Option.bind_some, Option.map_some, Rel.enc2]
      push_cast
      rw [Int.toNat_of_nonneg hy.1, Int.toNat_of_nonneg hx.1]
    · rw [if_neg (fun h => hx ⟨h.2.2.2.1, h.2.2.2.2⟩), dif_pos hy, dif_neg hx]
      rfl
  · rw [if_neg (fun h => hy ⟨h.2.1, h.2.2.1⟩), dif_neg hy]
    rfl

/-- The specification of `shiftIdx`, applied. -/
theorem Lemmas.shiftIdx_spec {R : Type} [NumLean.ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
    [NumLean.SmallTensorOps R Rt] (g nx my mx dy dx : Int) :
    shiftIdx.spec (R := R) (g, nx, my, mx, dy, dx, ()) = Rel.shiftFlat g nx my mx dy dx := rfl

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

/-- The block relation is a relation with its transpose. -/
theorem Lemmas.block_transposed (m s : Nat) : (block m s).Transposed where
  sound j k' i k _ hb := by
    have hpos : 0 < m * s := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.mul_zero] at hpos
      exact Nat.lt_irrefl _ hpos
    simp only [block, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨Nat.mod_lt _ hs, ?_⟩
    simp only [block, Nat.mod_lt _ hs, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext (Nat.div_add_mod' j.val s)
  complete i k j hk hf := by
    have hk : k < s := hk
    simp only [block, hk, ↓reduceDIte, Option.some.injEq] at hf
    subst hf
    refine ⟨0, Nat.one_pos, ?_⟩
    have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
    have e1 : (i.val * s + k) / s = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hk, Nat.zero_add]
    have e2 : (i.val * s + k) % s = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    simp only [block, Option.some.injEq, Prod.mk.injEq]
    exact ⟨Fin.ext e1, e2⟩
  inj _ k₁ k₂ _ h1 h2 _ _ := by
    have e1 : k₁ = 0 := Nat.lt_one_iff.mp h1
    have e2 : k₂ = 0 := Nat.lt_one_iff.mp h2
    rw [e1, e2]

end Rel

end NumLean.KernelLang
