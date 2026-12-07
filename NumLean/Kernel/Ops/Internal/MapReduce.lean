/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.MapReduce
public import NumLean.Kernel.Ops.Internal.Reduce
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas
public import NumLean.Kernel.Run.StoreKernel.RunLemmas

/-!
# The reductions of an element-wise map: the proofs

The proofs of the theorems about `Ops.gatherMap`, `Ops.mapMax`, `Ops.mapMaxSeg`, `Ops.mapMaxSeg2`
(`Ops/MapReduce.lean`), listed in `Ops/MapReduceLemmas.lean`:

* `getElem_gatherMap`: the entry `t` of the gather is the tree at the entry of the layout at `fromFin t`;
* `mapMax_eq_foldl`: the fold is the left fold of `ROps.max` of the law of `TensorKernelOps.tensorMapMax`;
* `mapMaxSeg_eq_foldl`, `mapMaxSeg2_eq_foldl`: the folds by segments are that fold when `ROps.max` is associative
  (through `mfold`, the fold over a range of entries, and `mfold_append`, `mfold_segs`, `mfold_parts`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops.Internal

open NumLean.Tensor

variable {q : Rank} {shape : Shape q}
variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The entry `t` of `gatherMap`**: the tree at the entry of the layout at `fromFin t`, in every model. -/
theorem getElem_gatherMap {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (t : Fin shape.numel) :
    (gatherMap k params xs xmap)[t]
      = k.eval (fun _ => xs.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) t)) params := by
  have hpos := Layout.Lemmas.posN_ints0 xmap t.val t.isLt
  unfold gatherMap
  refine (StoreKernel.Lemmas.getElem_runNew (k.gmapN (Layout.grid1 xmap).dims.length) _ (AnyBuf.ofTensor xs, ())
    (Layout.grid1 xmap) shape.numel _ t).trans ?_
  have key := StoreKernel.Lemmas.evalSeq_dest (k.gmapN (Layout.grid1 xmap).dims.length)
    (k.layoutParams _ (Layout.ints0 xmap) params) ((AnyBuf.ofTensor xs).view, ()) (Layout.grid1 xmap)
    shape.numel (MapExpr.Lemmas.gmapN_independent k _ _ params _ _ shape.numel) (fun _ => 0)
    (i := t.val) (s := 0) t.isLt (by rw [MapExpr.Lemmas.gmapN_countAt]; omega)
    (by rw [MapExpr.Lemmas.gmapN_destAt]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast t.isLt⟩)
  rw [MapExpr.Lemmas.gmapN_destAt, MapExpr.Lemmas.gmapN_valAt] at key
  refine key.trans ?_
  congr 1
  funext v
  match v with
  | 0 =>
    show (AnyBuf.ofTensor xs).view.read (Update.posN (Layout.ints0 xmap) _ (0 * _) _ _) = _
    rw [Nat.zero_mul, hpos]
    exact AnyBuf.Lemmas.read_ofTensor xs ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
      (IndexType.fromFin (I := FinHTuple shape) t).isLt⟩

/-- Two left folds over `Fin N` and `Fin M` with `N = M` and the same steps are equal. -/
theorem foldl_cast {α : Type} {N M : Nat} (h : N = M) (g : α → Fin N → α) (g' : α → Fin M → α)
    (hg : ∀ acc (j : Fin N), g acc j = g' acc (Fin.cast h j)) (a : α) : Fin.foldl N g a = Fin.foldl M g' a := by
  subst h
  congr 1
  funext acc j
  exact hg acc j

/-- **The fold of `mapMax` is the left fold of `ROps.max` of the law**, through a layout of one axis of `m + 1`
entries, in every model. -/
theorem mapMax_eq_foldl {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    mapMax k params xs xmap
      = Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
          (f (xs.atLayout xmap (FinHTuple.ofFin 0))) := by
  unfold mapMax
  refine (StoreKernel.Lemmas.getElem_runNew (k.maxN (Layout.dims1 xmap).length) _ (AnyBuf.ofTensor xs, ())
    (1 : Nat) 1 _ (0 : Fin 1)).trans ?_
  have key := StoreKernel.Lemmas.evalSeq_dest (k.maxN (Layout.dims1 xmap).length)
    (k.foldParams _ (Layout.ints1 xmap) ((h(m + 1) : Shape _).numel : Int) params) ((AnyBuf.ofTensor xs).view, ())
    (1 : Nat) 1 (MapExpr.Lemmas.maxN_independent k _ _ _ params _ 1) (fun _ => 0)
    (i := 0) (s := 0) (by decide) (by rw [MapExpr.Lemmas.maxN_countAt]; omega)
    (by rw [MapExpr.Lemmas.maxN_destAt]; exact ⟨le_refl _, by decide⟩)
  rw [MapExpr.Lemmas.maxN_destAt, MapExpr.Lemmas.maxN_valAt] at key
  refine key.trans ?_
  have hnum : ((h(m + 1) : Shape _).numel : Nat) = m + 1 := rfl
  have h0 : (Bufs.get Var.here (((AnyBuf.ofTensor xs).view, ()) : Bufs R [.real])).read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) 0)
      = xs.atLayout xmap (FinHTuple.ofFin 0) :=
    read_pos xs xmap 0 (by rw [hnum]; omega)
  rw [h0, hk]
  refine foldl_cast (by rw [hnum]; omega) _ _ (fun acc j => ?_) _
  have hj : 1 + j.val < m + 1 := by
    have h1 := j.isLt
    have h2 : ((((h(m + 1) : Shape _).numel : Nat) : Int) - 1).toNat = m := by rw [hnum]; omega
    omega
  have e : (1 + (j.val : Int)) = ((1 + j.val : Nat) : Int) := by push_cast; rfl
  have hread : (Bufs.get Var.here (((AnyBuf.ofTensor xs).view, ()) : Bufs R [.real])).read
      (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (1 + (j.val : Int)))
      = xs.atLayout xmap (FinHTuple.ofFin ⟨j.val + 1, by omega⟩) := by
    rw [e]
    refine (read_pos xs xmap (1 + j.val) (hj.trans_eq hnum.symm)).trans ?_
    show xs.atLayout xmap _ = _
    congr 1
    simp only [Nat.add_comm 1]
    rfl
  show ROps.max acc (k.eval _ params) = ROps.max acc (f _)
  rw [hk]
  exact congrArg (fun v => ROps.max acc (f v)) hread

/-! ### The fold by segments -/

/-- The left fold of `ROps.max` over `E lo, E (lo + 1), …, E (lo + k)`. -/
def mfold (E : Int → R) (lo : Int) : Nat → R
  | 0 => E lo
  | k + 1 => ROps.max (mfold E lo k) (E (lo + ((k + 1 : Nat) : Int)))

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- The left fold over `Fin k` of the entries after `lo` is `mfold`. -/
theorem foldl_eq_mfold (E : Int → R) (lo : Int) : ∀ k : Nat,
    Fin.foldl k (fun acc (j : Fin k) => ROps.max acc (E (lo + (1 + (j.val : Int))))) (E (lo + 0)) = mfold E lo k
  | 0 => by simp [mfold]
  | k + 1 => by
    rw [Fin.foldl_succ_last]
    show ROps.max (Fin.foldl k (fun acc (j : Fin k) => ROps.max acc (E (lo + (1 + (j.val : Int))))) (E (lo + 0))) _ = _
    rw [foldl_eq_mfold E lo k]
    show _ = ROps.max _ _
    congr 2
    simp only [Fin.val_last]
    push_cast
    ring

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- **For an associative `ROps.max`, a fold over two consecutive ranges is the maximum of their folds.** -/
theorem mfold_append (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (E : Int → R) (lo : Int) (a : Nat) : ∀ b : Nat,
    mfold E lo (a + 1 + b) = ROps.max (mfold E lo a) (mfold E (lo + ((a + 1 : Nat) : Int)) b)
  | 0 => rfl
  | b + 1 => by
    show ROps.max (mfold E lo (a + 1 + b)) (E (lo + ((a + 1 + b + 1 : Nat) : Int))) = _
    rw [mfold_append hassoc E lo a b, hassoc]
    show _ = ROps.max _ (ROps.max _ (E (lo + ((a + 1 : Nat) : Int) + ((b + 1 : Nat) : Int))))
    congr 3
    push_cast
    ring

/-- The entry `e` (a row-major position) of a layout, through the tree: what the folds read. -/
def entF {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (e : Int) : R :=
  k.eval (fun _ => (AnyBuf.ofTensor xs).view.read
    (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e)) params

/-- **`mapMax` is the fold of the entries** `0, …, numel - 1`, through a layout of any shape. -/
theorem mapMax_eq_mfold {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) :
    mapMax k params xs xmap = mfold (entF k params xs xmap) 0 (((shape.numel : Nat) : Int) - 1).toNat := by
  unfold mapMax
  refine (StoreKernel.Lemmas.getElem_runNew (k.maxN (Layout.dims1 xmap).length) _ (AnyBuf.ofTensor xs, ())
    (1 : Nat) 1 _ (0 : Fin 1)).trans ?_
  have key := StoreKernel.Lemmas.evalSeq_dest (k.maxN (Layout.dims1 xmap).length)
    (k.foldParams _ (Layout.ints1 xmap) ((shape.numel : Nat) : Int) params) ((AnyBuf.ofTensor xs).view, ())
    (1 : Nat) 1 (MapExpr.Lemmas.maxN_independent k _ _ _ params _ 1) (fun _ => 0)
    (i := 0) (s := 0) (by decide) (by rw [MapExpr.Lemmas.maxN_countAt]; omega)
    (by rw [MapExpr.Lemmas.maxN_destAt]; exact ⟨le_refl _, by decide⟩)
  rw [MapExpr.Lemmas.maxN_destAt, MapExpr.Lemmas.maxN_valAt] at key
  refine key.trans ?_
  have e := foldl_eq_mfold (entF k params xs xmap) 0 ((((shape.numel : Nat) : Int) - 1).toNat)
  simp only [Int.zero_add] at e
  exact e

omit [KernelOps R] in
/-- The entry `e` of a tensor read through the identity layout, `e` inside it. -/
theorem read_id {G : Nat} (t : R^[G]) (e : Nat) (he : e < G) :
    (AnyBuf.ofTensor t).view.read (Axes.posZ (Layout.ints1 (Layout.id h(G))) (Layout.dims1 (Layout.id h(G))).length 0
      (2 * (Layout.dims1 (Layout.id h(G))).length) (e : Int)) = t[(⟨e, he⟩ : Fin G)] :=
  (read_pos t (Layout.id h(G)) e he).trans (Tensor.Lemmas.atLayout_id_ofFin t ⟨e, he⟩)

/-- **The maximum of a segment** of `mapMaxSeg`: the entry `g` of the maxima of the segments is the fold of the
segment `g C, …`. -/
theorem getElem_segs {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (C G : Nat) (g : Fin G) :
    ((k.maxSegN (Layout.dims1 xmap).length).runNew
        (k.segParams _ (Layout.ints1 xmap) ((shape.numel : Nat) : Int) (C : Int) params) (AnyBuf.ofTensor xs, ())
        (G : Nat) G (MapExpr.Lemmas.maxSegN_independent k _ _ _ _ params _ _ G)
        (K := k.maxSegFamCached _) (LazyCached.Lemmas.get_table _ _ _))[g]
      = mfold (entF k params xs xmap) ((g.val : Int) * C)
          (Min.min (C : Int) (((shape.numel : Nat) : Int) - (g.val : Int) * C) - 1).toNat := by
  refine (StoreKernel.Lemmas.getElem_runNew (k.maxSegN (Layout.dims1 xmap).length) _ (AnyBuf.ofTensor xs, ())
    (G : Nat) G _ g).trans ?_
  have key := StoreKernel.Lemmas.evalSeq_dest (k.maxSegN (Layout.dims1 xmap).length)
    (k.segParams _ (Layout.ints1 xmap) ((shape.numel : Nat) : Int) (C : Int) params) ((AnyBuf.ofTensor xs).view, ())
    (G : Nat) G (MapExpr.Lemmas.maxSegN_independent k _ _ _ _ params _ _ G) (fun _ => 0)
    (i := g.val) (s := 0) g.isLt (by rw [MapExpr.Lemmas.maxSegN_countAt]; omega)
    (by rw [MapExpr.Lemmas.maxSegN_destAt]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast g.isLt⟩)
  rw [MapExpr.Lemmas.maxSegN_destAt, MapExpr.Lemmas.maxSegN_valAt] at key
  exact key.trans (foldl_eq_mfold (entF k params xs xmap) _ _)

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- **The fold of the maxima of the segments is the fold of all the entries**, for an associative `ROps.max`: the
fold of the first `t + 1` maxima is the fold of the entries up to the end of the segment `t`. -/
theorem mfold_segs (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c)) (E : Int → R)
    (N C : Nat) (hC : 0 < C) (P : Int → R)
    (hP : ∀ g : Nat, g * C < N → P g = mfold E ((g : Int) * C) (Min.min (C : Int) ((N : Int) - (g : Int) * C) - 1).toNat) :
    ∀ t : Nat, t * C < N → mfold P 0 t = mfold E 0 (Min.min (((t + 1) * C : Nat) : Int) (N : Int) - 1).toNat
  | 0, h => by
    have e := hP 0 (by omega)
    simp only [Nat.cast_zero] at e
    rw [show mfold P 0 0 = P 0 from rfl, e]
    congr 1
    · simp
    · congr 1
      push_cast
      simp
  | t + 1, h => by
    have ht : t * C < N := by
      have : t * C ≤ (t + 1) * C := Nat.mul_le_mul_right C (Nat.le_succ t)
      omega
    show ROps.max (mfold P 0 t) (P (0 + ((t + 1 : Nat) : Int))) = _
    rw [mfold_segs hassoc E N C hC P hP t ht, Int.zero_add, hP (t + 1) h]
    have hmin : Min.min (((t + 1) * C : Nat) : Int) (N : Int) = (((t + 1) * C : Nat) : Int) := by
      rw [Int.min_def]; split <;> omega
    rw [hmin]
    have hpos : 1 ≤ (t + 1) * C := Nat.mul_pos (Nat.succ_pos t) hC
    have hA : ((((t + 1) * C : Nat) : Int) - 1).toNat + 1 = (t + 1) * C := by omega
    have hlen : 1 ≤ Min.min (C : Int) ((N : Int) - ((t + 1 : Nat) : Int) * C) := by
      rw [Int.min_def]; split
      · omega
      · push_cast at h ⊢; nlinarith
    have hB : (((t + 1 + 1) * C : Nat) : Int) ⊓ (N : Int) - 1
        = ((((t + 1) * C : Nat) : Int) - 1) + 1 + (Min.min (C : Int) ((N : Int) - ((t + 1 : Nat) : Int) * C) - 1) := by
      rw [Int.min_def, Int.min_def]
      split <;> split <;> push_cast at * <;> nlinarith
    have hB' : ((((t + 1 + 1) * C : Nat) : Int) ⊓ (N : Int) - 1).toNat
        = ((((t + 1) * C : Nat) : Int) - 1).toNat + 1
          + (Min.min (C : Int) ((N : Int) - ((t + 1 : Nat) : Int) * C) - 1).toNat := by
      rw [hB]; omega
    rw [hB', mfold_append hassoc]
    congr 2
    rw [hA]
    push_cast
    ring

omit [KernelOps R] in
/-- The entries of a layout of one axis through the tree are `f` of the entries, when the tree computes `f`. -/
theorem entF_eq {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) (e : Nat) (he : e < m + 1) :
    entF k params xs xmap (e : Int) = f (xs.atLayout xmap (FinHTuple.ofFin ⟨e, he⟩)) := by
  unfold entF
  rw [hk]
  exact congrArg f (read_pos xs xmap e he)

omit [KernelOps R] in
/-- The fold of the law is the fold of the entries through the tree. -/
theorem foldl_law_eq_mfold {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
        (f (xs.atLayout xmap (FinHTuple.ofFin 0)))
      = mfold (entF k params xs xmap) 0 m := by
  have e := foldl_eq_mfold (entF k params xs xmap) 0 m
  simp only [Int.zero_add] at e
  rw [← e, show (0 : Int) = ((0 : Nat) : Int) from rfl, entF_eq k params f hk xs xmap 0 (by omega)]
  congr 1
  funext acc j
  have h1 : (1 + (j.val : Int)) = ((1 + j.val : Nat) : Int) := by push_cast; rfl
  rw [h1, entF_eq k params f hk xs xmap (1 + j.val) (by omega)]
  have hs : (j.succ : Fin (m + 1)) = ⟨1 + j.val, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
  rw [hs]

omit [KernelOps R] in
/-- **The fold of the maxima of the segments**, read through the identity layout, is the fold of all the entries. -/
theorem mfold_parts (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c)) (E : Int → R)
    (N C G : Nat) (hC : 0 < C) (hG1 : 1 ≤ G) (hGC : (G - 1) * C < N) (hGN : N ≤ G * C) (parts : R^[G])
    (hparts : ∀ g : Fin G, parts[g] = mfold E ((g.val : Int) * C)
      (Min.min (C : Int) ((N : Int) - (g.val : Int) * C) - 1).toNat) :
    mfold (entF (.var 0 : MapExpr R 1 0) ![] parts (Layout.id h(G))) 0 (((G : Nat) : Int) - 1).toNat
      = mfold E 0 (N - 1) := by
  have hP : ∀ g : Nat, g * C < N → entF (.var 0 : MapExpr R 1 0) ![] parts (Layout.id h(G)) (g : Int)
      = mfold E ((g : Int) * C) (Min.min (C : Int) ((N : Int) - (g : Int) * C) - 1).toNat := by
    intro g hg
    have hgG : g < G := by
      by_contra hc
      have : G * C ≤ g * C := Nat.mul_le_mul_right C (by omega)
      omega
    unfold entF
    show (AnyBuf.ofTensor parts).view.read _ = _
    rw [read_id parts g hgG]
    exact hparts ⟨g, hgG⟩
  have e := mfold_segs hassoc E N C hC _ hP (G - 1) hGC
  have hT : (((G : Nat) : Int) - 1).toNat = G - 1 := by omega
  rw [hT, e]
  congr 1
  have : G - 1 + 1 = G := by omega
  rw [this, Int.min_def]
  split <;> push_cast at * <;> omega

/-- The numbers of the segments: `G = ⌈N / C⌉` segments of `C` entries cover the `N ≥ 1` entries. -/
theorem seg_bounds (N C : Nat) (hN : 1 ≤ N) (hC : 0 < C) :
    1 ≤ (N + C - 1) / C ∧ ((N + C - 1) / C - 1) * C < N ∧ N ≤ (N + C - 1) / C * C := by
  have hdiv := Nat.lt_div_mul_add (a := N + C - 1) hC
  have hdiv' := Nat.div_mul_le_self (N + C - 1) C
  refine ⟨(Nat.le_div_iff_mul_le hC).mpr (by omega), ?_, by omega⟩
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- **`mapMaxSeg` is the fold of the entries** through a layout of any shape with entries, when `ROps.max` is
associative. -/
theorem mapMaxSeg_eq_mfold (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (C : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hN : 1 ≤ shape.numel) :
    mapMaxSeg C k params xs xmap = mfold (entF k params xs xmap) 0 (shape.numel - 1) := by
  have hC : 0 < max C 1 := by omega
  obtain ⟨hG1, hGC, hGN⟩ := seg_bounds shape.numel (max C 1) hN hC
  unfold mapMaxSeg
  dsimp only
  rw [mapMax_eq_mfold]
  exact mfold_parts hassoc (entF k params xs xmap) shape.numel (max C 1) _ hC hG1 hGC hGN _
    (fun g => getElem_segs k params xs xmap (max C 1) _ g)

/-- **`mapMaxSeg` is the left fold of `ROps.max` of the law of `tensorMapMax`** when `ROps.max` is associative,
through a layout of one axis of `m + 1` entries, for every length of the segments, in every model. -/
theorem mapMaxSeg_eq_foldl (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (C : Nat) {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    mapMaxSeg C k params xs xmap
      = Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
          (f (xs.atLayout xmap (FinHTuple.ofFin 0))) := by
  rw [mapMaxSeg_eq_mfold hassoc C k params xs xmap (by show 1 ≤ m + 1; omega),
    foldl_law_eq_mfold k params f hk xs xmap]
  rfl

/-- **`mapMaxSeg2` is the fold of the entries** through a layout of any shape with entries, when `ROps.max` is
associative. -/
theorem mapMaxSeg2_eq_mfold (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (C₁ C₂ : Nat) {nparam n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (xs : R^[n])
    (xmap : Layout shape h(n)) (hN : 1 ≤ shape.numel) :
    mapMaxSeg2 C₁ C₂ k params xs xmap = mfold (entF k params xs xmap) 0 (shape.numel - 1) := by
  have hC : 0 < max C₁ 1 := by omega
  obtain ⟨hG1, hGC, hGN⟩ := seg_bounds shape.numel (max C₁ 1) hN hC
  unfold mapMaxSeg2
  dsimp only
  rw [mapMaxSeg_eq_mfold hassoc C₂ _ _ _ _ (by show 1 ≤ (shape.numel + max C₁ 1 - 1) / max C₁ 1; exact hG1)]
  have e := mfold_parts hassoc (entF k params xs xmap) shape.numel (max C₁ 1) _ hC hG1 hGC hGN _
    (fun g => getElem_segs k params xs xmap (max C₁ 1) _ g)
  have hT : ((((shape.numel + max C₁ 1 - 1) / max C₁ 1 : Nat) : Int) - 1).toNat
      = (h((shape.numel + max C₁ 1 - 1) / max C₁ 1) : Shape _).numel - 1 := by
    show _ = (shape.numel + max C₁ 1 - 1) / max C₁ 1 - 1
    omega
  rw [hT] at e
  exact e

/-- **`mapMaxSeg2` is the left fold of `ROps.max` of the law of `tensorMapMax`** when `ROps.max` is associative. -/
theorem mapMaxSeg2_eq_foldl (hassoc : ∀ a b c : R, ROps.max (ROps.max a b) c = ROps.max a (ROps.max b c))
    (C₁ C₂ : Nat) {nparam m n : Nat} (k : MapExpr R 1 nparam) (params : Fin nparam → R) (f : R → R)
    (hk : IsMap₁ k params f) (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) :
    mapMaxSeg2 C₁ C₂ k params xs xmap
      = Fin.foldl m (fun acc i => ROps.max acc (f (xs.atLayout xmap (FinHTuple.ofFin i.succ))))
          (f (xs.atLayout xmap (FinHTuple.ofFin 0))) := by
  rw [mapMaxSeg2_eq_mfold hassoc C₁ C₂ k params xs xmap (by show 1 ≤ m + 1; omega),
    foldl_law_eq_mfold k params f hk xs xmap]
  rfl

end NumLean.KernelLang.Ops.Internal
