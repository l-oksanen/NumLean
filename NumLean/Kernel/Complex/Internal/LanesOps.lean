/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Lanes
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Ops.Lanes
public import NumLean.Kernel.Ops.Internal.Gemv
public import NumLean.Kernel.Ring.Internal.Reduce
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# Complex reductions and the matrix-vector product by lanes: what the operations compute

The proofs of the theorems of `Complex/Ops/LanesLemmas.lean` that hold in every model: the entries of the
launches, and the operations of `Complex/Ops/Lanes.lean` as the specifications on pairs of `Complex/Lib/Lanes.lean`
(`Cx.reduce2`, `Cx.tree`, `Cx.laneAdd`, `Cx.laneMulAdd`) of the entries the layouts select.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Internal

open Cx.Lemmas

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The tree depends on the values of its `2 ^ lg` lanes only, level by level. -/
theorem tree_congr_aux (lg : Nat) {f f' : Nat → SmallTensor R h(2)} (h : ∀ v, v < 2 ^ lg → f v = f' v) :
    ∀ (k : Nat), k ≤ lg → ∀ v, v < 2 ^ (lg - k) → tree lg f k v = tree lg f' k v
  | 0, _, v, hv => h v (by simpa using hv)
  | k + 1, hk, v, hv => by
    have hs : lg - (k + 1) = lg - 1 - k := by omega
    have h2 : 2 ^ (lg - k) = 2 * 2 ^ (lg - 1 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [hs] at hv
    show (if v < 2 ^ (lg - 1 - k) then add (tree lg f k v) (tree lg f k (v + 2 ^ (lg - 1 - k))) else tree lg f k v)
      = (if v < 2 ^ (lg - 1 - k) then add (tree lg f' k v) (tree lg f' k (v + 2 ^ (lg - 1 - k))) else tree lg f' k v)
    rw [ite_eq_left hv, ite_eq_left hv, tree_congr_aux lg h k (by omega) v (by omega),
      tree_congr_aux lg h k (by omega) (v + 2 ^ (lg - 1 - k)) (by omega)]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **The tree depends on the values of its `2 ^ lg` lanes only.** -/
theorem tree_congr (lg : Nat) {f f' : Nat → SmallTensor R h(2)} (h : ∀ v, v < 2 ^ lg → f v = f' v) :
    tree lg f lg 0 = tree lg f' lg 0 :=
  tree_congr_aux lg h lg (Nat.le_refl _) 0 (by simp)

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- A lane of a sum depends on the pairs at its positions only. -/
theorem laneAdd_congr {rd rd' : Int → SmallTensor R h(2)} (n P p : Int)
    (h : ∀ i : Nat, i < Reduce.laneCount n P p → rd (p + (i : Int) * P) = rd' (p + (i : Int) * P)) :
    laneAdd rd n P p = laneAdd rd' n P p := by
  unfold laneAdd
  have key : ∀ m, m ≤ Reduce.laneCount n P p →
      forLoop 0 m (fun i acc => add acc (rd (p + i * P))) (0 : SmallTensor R h(2))
        = forLoop 0 m (fun i acc => add acc (rd' (p + i * P))) 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [KernelLang.Lemmas.forLoop_succ, KernelLang.Lemmas.forLoop_succ, ih (by omega), Int.zero_add, h m (by omega)]
  exact key _ (Nat.le_refl _)

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- A lane of a sum of products depends on the factors at its positions only. -/
theorem laneMulAdd_congr {a a' b b' : Int → SmallTensor R h(2)} (n P p : Int)
    (h : ∀ i : Nat, i < Reduce.laneCount n P p →
      a (p + (i : Int) * P) = a' (p + (i : Int) * P) ∧ b (p + (i : Int) * P) = b' (p + (i : Int) * P)) :
    laneMulAdd a b n P p = laneMulAdd a' b' n P p := by
  unfold laneMulAdd
  have key : ∀ m, m ≤ Reduce.laneCount n P p →
      forLoop 0 m (fun i acc => muladd acc (a (p + i * P)) (b (p + i * P))) (0 : SmallTensor R h(2))
        = forLoop 0 m (fun i acc => muladd acc (a' (p + i * P)) (b' (p + i * P))) 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [KernelLang.Lemmas.forLoop_succ, KernelLang.Lemmas.forLoop_succ, ih (by omega), Int.zero_add,
        (h m (by omega)).1, (h m (by omega)).2]
  exact key _ (Nat.le_refl _)

/-- The position `Expr.posAt` computes with the integers of the identity layout of one axis: the row-major
position. -/
theorem posZ_idInts (e : Int) : Axes.posZ idInts 1 0 (2 * 1) e = e := by
  simp [Axes.posZ, Axes.digitZ, idInts, List.finRange]

/-- The position in the layout of `A` that `cgemvLanesN` computes with `gemvInts`: that of `Layout.ints1`. -/
theorem posZ_gemvInts_A {ra rc : Rank} {rows : Shape ra} {cols : Shape rc} {an xn : Nat}
    (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) (e : Int) :
    Axes.posZ (gemvInts amap xmap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length) e
      = Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length) e := by
  have hf : ∀ j, j < 3 * (Layout.dims1 amap).length + 1 → gemvInts amap xmap j = Layout.ints1 amap j := by
    intro j hj
    simp [gemvInts, hj]
  unfold Axes.posZ Axes.digitZ
  rw [hf _ (by omega)]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  have hk := k.isLt
  rw [hf (2 * (Layout.dims1 amap).length + 1 + k.val) (by omega), hf (0 + k.val) (by omega),
    hf (0 + (Layout.dims1 amap).length + k.val) (by omega)]

/-- The position in the layout of `x` that `cgemvLanesN` computes with `gemvInts`: that of `Layout.ints1`. -/
theorem posZ_gemvInts_x {ra rc : Rank} {rows : Shape ra} {cols : Shape rc} {an xn : Nat}
    (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) (e : Int) :
    Axes.posZ (gemvInts amap xmap) (Layout.dims1 xmap).length (3 * (Layout.dims1 amap).length + 1)
        (3 * (Layout.dims1 amap).length + 1 + 2 * (Layout.dims1 xmap).length) e
      = Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e := by
  have hf : ∀ j, gemvInts amap xmap (3 * (Layout.dims1 amap).length + (1 + j)) = Layout.ints1 xmap j := by
    intro j
    unfold gemvInts
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  unfold Axes.posZ Axes.digitZ
  simp only [Nat.add_assoc, Nat.zero_add, hf]

variable [KernelOps R]

attribute [local irreducible] Cx.tree

/-- **The pairs of a launch into a fresh flat output whose groups store one pair each**: when the stores of the
launch are the two parts of `V g` at `2 g` and `2 g + 1` for every group `g`, the entry `g` of the output read as
pairs is `V g`. -/
theorem getElem_pairs_runNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (G : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) [G] (G * 2)) (V : Nat → SmallTensor R h(2))
    (hs : k.outStores params (Ins.views k.sig.bufs ins) [G] 0
      = (List.range G).flatMap fun g : Nat => (List.range 2).map fun c : Nat =>
          ((2 : Int) * (g : Int) + (c : Int), part c (V g)))
    (g : Fin G) : (pairsOfFlat (k.runNew params ins [G] (G * 2) h))[g] = V g.val := by
  rw [getElem_pairsOfFlat]
  have mem : ∀ c : Nat, c < 2 → (((2 * g.val + c : Nat) : Int), part c (V g.val))
      ∈ k.outStores params (Ins.views k.sig.bufs ins) [G] 0 := by
    intro c hc
    rw [hs]
    refine List.mem_flatMap.mpr ⟨g.val, List.mem_range.mpr g.isLt, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, ?_⟩⟩
    push_cast
    rfl
  have e0 := Kernel.Lemmas.getElem_runNew_of_store k params ins [G] (G * 2) h (2 * g.val + 0) _
    (by have := g.isLt; omega) (mem 0 (by omega))
  have e1 := Kernel.Lemmas.getElem_runNew_of_store k params ins [G] (G * 2) h (2 * g.val + 1) _
    (by have := g.isLt; omega) (mem 1 (by omega))
  refine ext ?_ ?_
  · rw [re_mk]; exact e0
  · rw [im_mk]; exact e1

/-- **The sum of `G` pairs by one group**: the tree over the `2 ^ 8` lanes of the pairs. In every model. -/
theorem getElem_sumPairs {G : Nat} (part : Tensor (SmallTensor R h(2)) (Fin G)) :
    (sumPairs part)[(0 : Fin 1)]
      = tree 8 (fun v => laneAdd (fun e => (AnyBuf.ofTensorArr part).view.read e) (G : Int) ((2 ^ 8 : Nat) : Int)
          (v : Int)) 8 0 := by
  have h := getElem_pairs_runNew (csumLanesN 8 1) ((G : Int), (((1 * 2 ^ 8 : Nat) : Int), Env.ints idInts _))
    (AnyBuf.ofTensorArr part, ()) 1 (Internal.csumLanesN_independent 8 _ _ _ _ _ 1 (1 * 2)) _
    (outStores_csumLanesN 8 1 _ _ idInts (AnyBuf.ofTensorArr part).view 1) 0
  unfold sumPairs
  refine h.trans ?_
  refine tree_congr 8 fun v _ => ?_
  show laneAdd (fun e => (AnyBuf.ofTensorArr part).view.read (Axes.posZ idInts 1 0 (2 * 1) e)) _ _ _ = _
  simp only [posZ_idInts]
  congr 1
  simp

end Pairs

end Cx.Internal

namespace Ops.Internal

open Ops.Lemmas

attribute [local irreducible] Cx.tree

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

section Reduce

variable {q : Rank} {shape : Shape q}

/-- **The pair a lane reads for the row-major position `e` of a layout**: the pair of the entry the layout sends
`fromFin e` to. -/
theorem read_pairs_pos {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (e : Nat) (he : e < shape.numel) :
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
        (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) (e : Int))
      = Cx.toPair (xs.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩)) := by
  rw [Axes.Lemmas.posZ_ints1 xmap e he, ← atLayout_toPairs, Cx.Internal.atLayout_eq_fin]
  exact read_ofTensorArr _ ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
    (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt⟩

/-- The pair a lane of the dot product reads in the first layout. -/
theorem read_pairs_dotX {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (ymap : Layout shape h(m))
    (e : Nat) (he : e < shape.numel) :
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) (e : Int))
      = Cx.toPair (xs.atLayout xmap (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩)) := by
  rw [Ops.Internal.dot_posX xmap ymap e he, ← atLayout_toPairs, Cx.Internal.atLayout_eq_fin]
  exact read_ofTensorArr _ ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt xmap _
    (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt⟩

/-- The pair a lane of the dot product reads in the second layout. -/
theorem read_pairs_dotY {n m : Nat} (xmap : Layout shape h(n)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (e : Nat) (he : e < shape.numel) :
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view.read
        (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) (e : Int))
      = Cx.toPair (ys.atLayout ymap (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩)) := by
  rw [Ops.Internal.dot_posY xmap ymap e he, ← atLayout_toPairs, Cx.Internal.atLayout_eq_fin]
  exact read_ofTensorArr _ ⟨_, FinHTupleMap.Lemmas.eval_toScalar_lt ymap _
    (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt⟩

variable [KernelOps R]

/-- **The entries of the lane sums of a layout, in every model**: the halving tree over the lane sums of the
group. -/
theorem getElem_csumPartialsByLanes (G : Nat) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (g : Fin G) :
    (csumPartialsByLanes (R := R) G xs xmap)[g]
      = Cx.tree 8 (fun v => Cx.laneSumF (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 :=
  Cx.Internal.getElem_pairs_runNew (csumLanesN 8 (Layout.dims1 xmap).length) _ _ G _ _
    (Cx.Internal.outStores_csumLanesN 8 _ _ _ _ _ G) g

/-- **The entries of the lane dot products of two layouts, in every model**: the halving tree over the lane dot
products of the group. -/
theorem getElem_cdotPartialsByLanes (G : Nat) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (g : Fin G) :
    (cdotPartialsByLanes (R := R) G xs xmap ys ymap)[g]
      = Cx.tree 8 (fun v => Cx.laneDotF (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view
          (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length))
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1))
          (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val : Int) * 2 ^ 8 + (v : Int))) 8 0 :=
  Cx.Internal.getElem_pairs_runNew (cdotLanesN 8 (Layout.dims2 xmap ymap).length) _ _ G _ _
    (Cx.Internal.outStores_cdotLanesN 8 _ _ _ _ _ _ G) g

/-- **The second launch on the values of the first**: `Cx.sumPairs` of `G` pairs that are the trees over the
lanes `lane` is `Cx.reduce2 G lane`. -/
theorem sumPairs_eq_reduce2 {G : Nat} (part : Tensor (SmallTensor R h(2)) (Fin G))
    (lane : Nat → SmallTensor R h(2))
    (hpart : ∀ g : Fin G, part[g] = Cx.tree 8 (fun w => lane (g.val * 2 ^ 8 + w)) 8 0) :
    (Cx.sumPairs part)[(0 : Fin 1)] = Cx.reduce2 G lane := by
  rw [Cx.Internal.getElem_sumPairs]
  unfold Cx.reduce2
  refine Cx.Internal.tree_congr 8 fun v hv => Cx.Internal.laneAdd_congr _ _ _ fun i hi => ?_
  have hlt : v + i * 2 ^ 8 < G := Reduce.Internal.lane_pos_lt hv hi
  have e : (v : Int) + (i : Int) * ((2 ^ 8 : Nat) : Int) = ((v + i * 2 ^ 8 : Nat) : Int) := by push_cast; rfl
  rw [e, read_ofTensorArr part ⟨_, hlt⟩, hpart, Int.toNat_natCast]

omit [KernelOps R] in
/-- **One group: the one launch on the values of its lanes**: `csumPartialsByLanes 1` (`cdotPartialsByLanes 1`) of a group
whose lanes are `lane` is the tree over them. -/
theorem part1_eq_tree (part : Tensor (SmallTensor R h(2)) (Fin 1)) (lane : Nat → SmallTensor R h(2))
    (hpart : part[(0 : Fin 1)] = Cx.tree 8 (fun w => lane (0 * 2 ^ 8 + w)) 8 0) :
    part[(0 : Fin 1)] = Cx.tree 8 lane 8 0 := by
  rw [hpart]
  simp only [Nat.zero_mul, Nat.zero_add]

/-- **`csumByLanes` on pairs, in every model**: the launches (`Cx.reduceL`: one for one group, else two) over the lanes
of the pairs of the entries, read at the positions of the layout. -/
theorem csumByLanes_eq_reduceL (G : Nat) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    csumByLanes G xs xmap = Cx.ofPair (Cx.reduceL G fun p =>
      Cx.laneAdd (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))
        (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) (p : Int)) := by
  unfold csumByLanes Cx.reduceL
  rw [Cx.Lemmas.getElem_ofPairs]
  have hg : ∀ (G : Nat) (g : Fin G), (csumPartialsByLanes (R := R) G xs xmap)[g] = Cx.tree 8 (fun w =>
      Cx.laneAdd (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
          (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))
        (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val * 2 ^ 8 + w : Nat) : Int)) 8 0 := by
    intro G g
    rw [getElem_csumPartialsByLanes]
    refine Cx.Internal.tree_congr 8 fun w _ => ?_
    have e : ((g.val * 2 ^ 8 + w : Nat) : Int) = (g.val : Int) * 2 ^ 8 + (w : Int) := by push_cast; rfl
    rw [e]
    rfl
  split
  · rename_i h1
    subst h1
    exact congrArg Cx.ofPair (part1_eq_tree _ _ (hg 1 0))
  · exact congrArg Cx.ofPair (sumPairs_eq_reduce2 _ _ (hg G))

/-- **`cdotByLanes` on pairs, in every model**: the launches (`Cx.reduceL`) over the lanes of the products
`conj(x) * y` of the pairs of the entries, read at the positions of the two layouts. -/
theorem cdotByLanes_eq_reduceL (G : Nat) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    cdotByLanes G xs xmap ys ymap = Cx.ofPair (Cx.reduceL G fun p =>
      Cx.laneMulAdd
        (fun e => Cx.conjIf true ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) e)))
        (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) e))
        (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) (p : Int)) := by
  unfold cdotByLanes Cx.reduceL
  rw [Cx.Lemmas.getElem_ofPairs]
  have hg : ∀ (G : Nat) (g : Fin G), (cdotPartialsByLanes (R := R) G xs xmap ys ymap)[g] = Cx.tree 8 (fun w =>
      Cx.laneMulAdd
        (fun e => Cx.conjIf true ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) xs)).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (2 * (Layout.dims2 xmap ymap).length) e)))
        (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) ys)).view.read
          (Axes.posZ (dotInts xmap ymap) (Layout.dims2 xmap ymap).length 0 (3 * (Layout.dims2 xmap ymap).length + 1) e))
        (shape.numel : Int) ((G * 2 ^ 8 : Nat) : Int) ((g.val * 2 ^ 8 + w : Nat) : Int)) 8 0 := by
    intro G g
    rw [getElem_cdotPartialsByLanes]
    refine Cx.Internal.tree_congr 8 fun w _ => ?_
    have e : ((g.val * 2 ^ 8 + w : Nat) : Int) = (g.val : Int) * 2 ^ 8 + (w : Int) := by push_cast; rfl
    rw [e]
    rfl
  split
  · rename_i h1
    subst h1
    exact congrArg Cx.ofPair (part1_eq_tree _ _ (hg 1 0))
  · exact congrArg Cx.ofPair (sumPairs_eq_reduce2 _ _ (hg G))

end Reduce

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} [KernelOps R]

/-- **The entries of the fresh product by lanes, on pairs, in every model**: `alpha` times the halving tree over
the `2 ^ lg` lanes of the products `op(A[amap (i, k)]) * x[xmap k]` of the row, read at the positions of the two
layouts. -/
theorem getElem_cgemvNewByLanesPairs {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (i : FinHTuple rows) (lg : Nat := 8) :
    (cgemvNewByLanesPairs conjA alpha A amap x xmap lg)[IndexType.toFin i]
      = Cx.mul (Cx.toPair alpha) (Cx.tree lg (fun v => Cx.laneMulAdd
          (fun e => Cx.conjIf conjA ((AnyBuf.ofTensorArr (Cx.toPairs (R := R) A)).view.read
            (Axes.posZ (Layout.ints1 amap) (Layout.dims1 amap).length 0 (2 * (Layout.dims1 amap).length)
              (((IndexType.toFin i).val : Int) * (cols.numel : Int) + e))))
          (fun e => (AnyBuf.ofTensorArr (Cx.toPairs (R := R) x)).view.read
            (Axes.posZ (Layout.ints1 xmap) (Layout.dims1 xmap).length 0 (2 * (Layout.dims1 xmap).length) e))
          (cols.numel : Int) ((2 ^ lg : Nat) : Int) (v : Int)) lg 0) := by
  have h := Cx.Internal.getElem_pairs_runNew
    (cgemvLanesN conjA lg (Layout.dims1 amap).length (Layout.dims1 xmap).length)
    ((cols.numel : Int), (Cx.toPair alpha, Env.ints (Cx.gemvInts amap xmap) _))
    (AnyBuf.ofTensorArr (Cx.toPairs (R := R) A), (AnyBuf.ofTensorArr (Cx.toPairs (R := R) x), ()))
    rows.numel (Cx.Internal.cgemvLanesN_independent conjA lg _ _ _ _ _ _ _ rows.numel (rows.numel * 2)) _
    (Cx.Internal.outStores_cgemvLanesN conjA lg _ _ _ _ _ _ _ rows.numel) (IndexType.toFin i)
  unfold cgemvNewByLanesPairs
  refine h.trans (congrArg (Cx.mul (Cx.toPair alpha)) (Cx.Internal.tree_congr lg fun v _ => ?_))
  unfold Cx.rowLane Cx.laneMulAdd
  simp only [Cx.Internal.posZ_gemvInts_A, Cx.Internal.posZ_gemvInts_x]
  rfl

end Gemv

end Ops.Internal

end NumLean.KernelLang
