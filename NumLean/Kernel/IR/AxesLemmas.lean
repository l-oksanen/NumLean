module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The indices of a work item along the axes of its launch

* `Axes.Lemmas.axisStride_eq`: the stride of the axis `k` is the product of the extents after it;
* `Axes.Lemmas.flat_append`, `flat_lt`: the row-major position splits along a split of the axes, and is below
  the number of positions;
* `Axes.Lemmas.axisIndex_flat`: **`axisIndex` recovers the indices from the row-major position**;
* `Axes.Lemmas.digits_flat`: so the indices of the work item at `flat dims ds` are `ds`;
* `Axes.Lemmas.digits_eq_dig`: the indices are the quotients and remainders by the strides of the axes;
* `Axes.Lemmas.norm_spec`: **the normalisation keeps the number of positions and the position of every work item
  in every layout**;
* `Expr.Lemmas.eval_axisSum`: the expression `Expr.axisSum` is the offset plus `Axes.dot` of the indices of the
  work item with the values of the strides.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Axes

/-- A product by a fold over consecutive positions. -/
theorem Lemmas.foldl_range'_mul (es : List Nat) : ∀ (g : Nat → Nat) (s a : Nat),
    (∀ j (h : j < es.length), g (s + j) = es[j]) →
    (List.range' s es.length).foldl (fun acc l => acc * g l) a = a * es.prod := by
  induction es with
  | nil => intro g s a _; simp
  | cons e es ih =>
    intro g s a h
    rw [List.length_cons, List.range'_succ, List.foldl_cons, ih g (s + 1) (a * g s) (fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rw [List.getElem_cons_succ] at this
      rw [← this]; congr 1; omega)]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0, List.prod_cons, Nat.mul_assoc]

/-- **The stride of an axis** is the product of the extents of the axes after it. -/
theorem Lemmas.axisStride_eq (dims : List Nat) (k : Nat) :
    axisStride dims dims.length k = (dims.drop (k + 1)).prod := by
  unfold axisStride
  have h := foldl_range'_mul (dims.drop (k + 1)) (fun l => dims.getD l 1) (k + 1) 1 (fun j hj => by
    rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hj; omega)]
    rfl)
  rw [List.length_drop, Nat.one_mul] at h
  exact h

/-- The row-major position splits along a split of the axes. -/
theorem Lemmas.flat_append : ∀ (a c b d : List Nat), a.length = c.length →
    flat (a ++ b) (c ++ d) = flat a c * b.prod + flat b d
  | [], [], b, d, _ => by simp [flat]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | e :: a, x :: c, b, d, h => by
    show x * (a ++ b).prod + flat (a ++ b) (c ++ d) = (x * a.prod + flat a c) * b.prod + flat b d
    rw [flat_append a c b d (by simpa using h), List.prod_append]
    ring

/-- The row-major position is below the number of positions. -/
theorem Lemmas.flat_lt : ∀ (dims ds : List Nat), ds.length = dims.length →
    (∀ k (h : k < dims.length) (h' : k < ds.length), ds[k] < dims[k]) → flat dims ds < dims.prod
  | [], [], _, _ => by simp [flat]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: es, d :: ds, h, hb => by
    show d * es.prod + flat es ds < (e :: es).prod
    have h0 : d < e := hb 0 (by simp) (by simp)
    have ih := flat_lt es ds (by simpa using h) (fun k hk hk' => hb (k + 1) (by simpa using hk) (by simpa using hk'))
    rw [List.prod_cons]
    calc d * es.prod + flat es ds < d * es.prod + es.prod := by omega
      _ = (d + 1) * es.prod := by ring
      _ ≤ e * es.prod := Nat.mul_le_mul_right _ h0

/-- The position on the axes up to `k`: the position before it times the extent, plus the index. -/
theorem Lemmas.flat_take_succ (dims ds : List Nat) (k : Nat) (hk : k < dims.length) (hk' : k < ds.length) :
    flat (dims.take (k + 1)) (ds.take (k + 1)) = flat (dims.take k) (ds.take k) * dims[k] + ds[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.take_succ_eq_append_getElem hk',
    flat_append _ _ _ _ (by simp; omega)]
  simp [flat]

/-- **`axisIndex` recovers the indices from the row-major position.** -/
theorem Lemmas.axisIndex_flat (dims ds : List Nat) (hl : ds.length = dims.length)
    (hb : ∀ k (h : k < dims.length) (h' : k < ds.length), ds[k] < dims[k]) (k : Nat) (hk : k < dims.length) :
    axisIndex dims (flat dims ds) dims.length k = ds[k]'(by omega) := by
  have hk' : k < ds.length := by omega
  -- the position, split after the axis `k`
  have hsplit : flat dims ds = flat (dims.take (k + 1)) (ds.take (k + 1)) * (dims.drop (k + 1)).prod
      + flat (dims.drop (k + 1)) (ds.drop (k + 1)) := by
    conv_lhs => rw [← List.take_append_drop (k + 1) dims, ← List.take_append_drop (k + 1) ds]
    exact flat_append _ _ _ _ (by simp; omega)
  have hlt : flat (dims.drop (k + 1)) (ds.drop (k + 1)) < (dims.drop (k + 1)).prod :=
    flat_lt _ _ (by simp; omega) (fun j hj hj' => by
      rw [List.getElem_drop, List.getElem_drop]
      exact hb _ (by simp at hj; omega) (by simp at hj'; omega))
  have hq : flat dims ds / (dims.drop (k + 1)).prod = flat (dims.take (k + 1)) (ds.take (k + 1)) := by
    rw [hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
  unfold axisIndex
  rw [axisStride_eq, hq, flat_take_succ dims ds k hk hk']
  by_cases h0 : k = 0
  · subst h0
    simp [flat]
  · rw [ite_eq_right h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      Nat.mul_add_mod_of_lt (hb k hk hk')]

/-- **The indices of the work item at the position of `ds` are `ds`.** -/
theorem Lemmas.digits_flat (dims ds : List Nat) (hl : ds.length = dims.length)
    (hb : ∀ k (h : k < dims.length) (h' : k < ds.length), ds[k] < dims[k]) : digits dims (flat dims ds) = ds := by
  refine List.ext_getElem (by simp [digits, hl]) fun k h1 h2 => ?_
  simp only [digits, List.getElem_map, List.getElem_range]
  exact axisIndex_flat dims ds hl hb k (by simpa [digits] using h1)

/-- `Axes.dot` splits along a split of the axes. -/
theorem Lemmas.dot_append : ∀ (a : List Nat) (c : List Int) (b : List Nat) (d : List Int), a.length = c.length →
    dot (a ++ b) (c ++ d) = dot a c + dot b d
  | [], [], _, _, _ => by simp [dot]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: a, y :: c, b, d, h => by
    show (x : Int) * y + dot (a ++ b) (c ++ d) = ((x : Int) * y + dot a c) + dot b d
    rw [dot_append a c b d (by simpa using h)]
    ring

/-- The indices from the axis `k` on. -/
theorem Lemmas.digits_from (dims : List Nat) (gid r k n : Nat) :
    (List.range (n + 1)).map (fun j => axisIndex dims gid r (k + j))
      = axisIndex dims gid r k :: (List.range n).map (fun j => axisIndex dims gid r (k + 1 + j)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ rfl (List.map_congr_left fun j _ => ?_)
  show axisIndex dims gid r (k + (j + 1)) = _
  congr 1; omega

/-- The indices by division are as many as the axes. -/
theorem Lemmas.length_dig : ∀ (dims : List Nat) (i : Nat), (dig dims i).length = dims.length
  | [], _ => rfl
  | _ :: es, i => by simp [dig, length_dig es]

/-- The indices by division are inside the axes, for a position on the axes. -/
theorem Lemmas.dig_lt : ∀ (dims : List Nat) (i : Nat), i < dims.prod →
    ∀ k (h : k < dims.length) (h' : k < (dig dims i).length), (dig dims i)[k] < dims[k]
  | [], _, _, k, h, _ => by simp at h
  | e :: es, i, hi, k, h, h' => by
    rw [List.prod_cons] at hi
    have hP : 0 < es.prod := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hi; omega
    cases k with
    | zero =>
      show i / es.prod < e
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)
    | succ k =>
      show (dig es (i % es.prod))[k]'(by simpa [dig] using h') < es[k]'(by simpa using h)
      exact dig_lt es _ (Nat.mod_lt _ hP) k _ _

/-- The row-major position of the indices by division is the position. -/
theorem Lemmas.flat_dig : ∀ (dims : List Nat) (i : Nat), i < dims.prod → flat dims (dig dims i) = i
  | [], i, hi => by simp at hi; simp [flat, hi]
  | e :: es, i, hi => by
    rw [List.prod_cons] at hi
    have hP : 0 < es.prod := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hi; omega
    show i / es.prod * es.prod + flat es (dig es (i % es.prod)) = i
    rw [flat_dig es _ (Nat.mod_lt _ hP)]
    exact Nat.div_add_mod' i es.prod

/-- **`Axes.digits` is the indices by division**, for a position on the axes. -/
theorem Lemmas.digits_eq_dig (dims : List Nat) (i : Nat) (hi : i < dims.prod) : digits dims i = dig dims i := by
  conv_lhs => rw [← flat_dig dims i hi]
  exact digits_flat dims _ (length_dig dims i) (dig_lt dims i hi)

/-- The stride of a merged axis: the entry of the strides of the inner axis times its extent. -/
theorem Lemmas.getD_map_mul (s : List Int) (e : Int) (l : Nat) : (s.map (· * e)).getD l 0 = s.getD l 0 * e := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[l]? <;> simp

/-- **The normalisation keeps the number of positions and the position of every work item in every layout.** -/
theorem Lemmas.norm_spec : ∀ (axes : List (Nat × List Int)),
    ((norm axes).map (·.1)).prod = (axes.map (·.1)).prod ∧
    ∀ (l i : Nat), i < (axes.map (·.1)).prod → pos (norm axes) l i = pos axes l i
  | [] => ⟨rfl, fun _ _ _ => rfl⟩
  | (e, s) :: rest => by
    obtain ⟨hp, hq⟩ := norm_spec rest
    -- the position on the axes `(e, s) :: rest`
    have hcons : ∀ (e : Nat) (s : List Int) (rest : List (Nat × List Int)) (l i : Nat),
        pos ((e, s) :: rest) l i
          = ((i / (rest.map (·.1)).prod : Nat) : Int) * s.getD l 0 + pos rest l (i % (rest.map (·.1)).prod) :=
      fun _ _ _ _ _ => rfl
    by_cases h1 : e = 1
    · subst h1
      have hn : norm ((1, s) :: rest) = norm rest := by simp [norm]
      rw [hn]
      refine ⟨by rw [hp]; simp, fun l i hi => ?_⟩
      have hi' : i < (rest.map (·.1)).prod := by simpa using hi
      rw [hcons, Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', hq l i hi']
      simp
    · cases hr : norm rest with
      | nil =>
        have hn : norm ((e, s) :: rest) = [(e, s)] := by simp [norm, h1, hr]
        rw [hn]
        rw [hr] at hp hq
        have hP : (rest.map (·.1)).prod = 1 := by simpa using hp.symm
        refine ⟨by simp [hP], fun l i hi => ?_⟩
        rw [hcons, hcons, hP, ← hq l (i % 1) (by rw [hP]; omega)]
        simp
      | cons a rest'' =>
        obtain ⟨e', s'⟩ := a
        rw [hr] at hp hq
        have hP : (rest.map (·.1)).prod = e' * (rest''.map (·.1)).prod := by rw [← hp]; simp
        by_cases hm : s = s'.map (· * (e' : Int))
        · have hn : norm ((e, s) :: rest) = (e * e', s') :: rest'' := by simp [norm, h1, hr, hm]
          rw [hn]
          refine ⟨by simp [hP, Nat.mul_assoc], fun l i hi => ?_⟩
          have hi' : i < e * (rest.map (·.1)).prod := by simpa using hi
          have hPpos : 0 < (rest.map (·.1)).prod := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hi'; omega
          rw [hcons e s rest, ← hq l _ (Nat.mod_lt _ hPpos), hcons e' s' rest'', hcons (e * e') s' rest'', hm,
            getD_map_mul, hP]
          generalize (rest''.map (·.1)).prod = Q at *
          have hQ : 0 < Q := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hP; omega
          -- the index on the merged axis, and the position on the rest
          have hd : i / Q = i / (e' * Q) * e' + i % (e' * Q) / Q := by
            conv_lhs => rw [← Nat.div_add_mod i (e' * Q)]
            rw [show e' * Q * (i / (e' * Q)) = Q * (i / (e' * Q) * e') by ring, Nat.mul_add_div hQ]
          have hmod : i % (e' * Q) % Q = i % Q := Nat.mod_mul_left_mod i e' Q
          rw [hmod, hd]
          push_cast
          ring
        · have hn : norm ((e, s) :: rest) = (e, s) :: (e', s') :: rest'' := by simp [norm, h1, hr, hm]
          rw [hn]
          refine ⟨by simp [hP], fun l i hi => ?_⟩
          have hi' : i < e * (rest.map (·.1)).prod := by simpa using hi
          have hPpos : 0 < (rest.map (·.1)).prod := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hi'; omega
          have hP' : (((e', s') :: rest'').map (·.1)).prod = (rest.map (·.1)).prod := hp
          rw [hcons e s ((e', s') :: rest''), hcons e s rest, hP', hq l _ (Nat.mod_lt _ hPpos)]

/-- The extents of the axes made from extents and strides. -/
theorem Lemmas.ofLayouts_dims (dims : List Nat) (strs : List (List Int)) :
    (ofLayouts dims strs).map (·.1) = dims := by
  unfold ofLayouts
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp

/-- The strides of a layout on the axes made from extents and strides. -/
theorem Lemmas.ofLayouts_strides (dims : List Nat) (strs : List (List Int)) (l : Nat) (hl : l < strs.length)
    (hs : strs[l].length = dims.length) : strides (ofLayouts dims strs) l = strs[l] := by
  unfold strides ofLayouts
  rw [List.map_map]
  refine List.ext_getElem (by simp [hs]) fun k h1 h2 => ?_
  simp only [List.getElem_map, Function.comp, List.getElem_zipIdx, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The normalised axes give every work item the position it has on the axes**, in every layout: for a
position on the axes, `Axes.dot` of its indices on the normalised axes with the normalised strides is `Axes.dot`
of its indices with the strides of the layout. -/
theorem Lemmas.dot_normOf (dims : List Nat) (strs : List (List Int)) (l : Nat) (hl : l < strs.length)
    (hs : strs[l].length = dims.length) (i : Nat) (hi : i < dims.prod) :
    dot (digits ((normOf dims strs).map (·.1)) i) (strides (normOf dims strs) l) = dot (digits dims i) strs[l] := by
  obtain ⟨hp, hq⟩ := norm_spec (ofLayouts dims strs)
  rw [ofLayouts_dims] at hp hq
  have h := hq l i hi
  unfold pos at h
  rw [ofLayouts_dims] at h
  rw [digits_eq_dig _ i (by unfold normOf; rw [hp]; exact hi), digits_eq_dig dims i hi]
  have e := ofLayouts_strides dims strs l hl hs
  unfold strides at e
  rw [e] at h
  exact h

/-- The normalised axes have the positions of the axes. -/
theorem Lemmas.prod_normOf (dims : List Nat) (strs : List (List Int)) :
    ((normOf dims strs).map (·.1)).prod = dims.prod := by
  have := (norm_spec (ofLayouts dims strs)).1
  rw [ofLayouts_dims] at this
  exact this

/-- `Axes.dot` of two lists given by position is the sum of the products. -/
theorem Lemmas.dot_map (a : Nat → Nat) (b : Nat → Int) : ∀ (l : List Nat),
    dot (l.map a) (l.map b) = (l.map fun k => (a k : Int) * b k).sum
  | [] => rfl
  | k :: l => by
    show (a k : Int) * b k + dot (l.map a) (l.map b) = _
    rw [dot_map a b l]; simp

/-- The stride of the last axis is `1`. -/
theorem Lemmas.axisStride_last (dims : List Nat) (k : Nat) (hk : k + 1 = dims.length) :
    axisStride dims dims.length k = 1 := by
  rw [axisStride_eq, List.drop_of_length_le (by omega)]; rfl

/-- **The index a kernel computes for an entry is its index along the axis**: when the integers hold the strides
and the extents of the axes `dims`. -/
theorem Lemmas.digitZ_eq (f : Nat → Int) (dims : List Nat) (D : Nat) (e k : Nat) (hk : k < dims.length)
    (hs : ∀ j, j < dims.length → f (D + j) = (axisStride dims dims.length j : Nat))
    (he : ∀ j (h : j < dims.length), f (D + dims.length + j) = (dims[j] : Nat)) :
    digitZ f dims.length D (e : Int) k = (axisIndex dims e dims.length k : Nat) := by
  unfold digitZ axisIndex
  have hq : (if k + 1 = dims.length then (e : Int) else (e : Int).tdiv (f (D + k)))
      = ((e / axisStride dims dims.length k : Nat) : Int) := by
    split
    · rename_i h; rw [axisStride_last dims k h, Nat.div_one]
    · rw [hs k hk, Int.ofNat_tdiv]
  simp only [hq]
  split
  · rfl
  · rw [he k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, Int.ofNat_tmod]

/-- **The position a kernel computes for an entry**: the offset plus `Axes.dot` of the indices of the entry with
the strides, when the integers hold the strides and the extents of the axes `dims`. -/
theorem Lemmas.posZ_eq (f : Nat → Int) (dims : List Nat) (D B : Nat) (e : Nat)
    (hs : ∀ j, j < dims.length → f (D + j) = (axisStride dims dims.length j : Nat))
    (he : ∀ j (h : j < dims.length), f (D + dims.length + j) = (dims[j] : Nat)) :
    posZ f dims.length D B (e : Int)
      = f B + dot (digits dims e) ((List.range dims.length).map fun j => f (B + 1 + j)) := by
  unfold posZ digits
  rw [dot_map, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 2
  refine List.map_congr_left fun k _ => ?_
  show digitZ f dims.length D (e : Int) k.val * f (B + 1 + k.val) = _
  rw [digitZ_eq f dims D e k.val k.isLt hs he]
  rfl

/-- **The position `Expr.posAt` computes for the entry at the row-major position `e`**: the offset plus `Axes.dot`
of the indices of the entry with the strides of the layout. -/
theorem Lemmas.posZ_layoutInts (dims : List Nat) (off : Int) (strs : List Int) (hs : strs.length = dims.length)
    (e : Nat) :
    Axes.posZ (layoutInts dims off strs) dims.length 0 (2 * dims.length) (e : Int)
      = off + Axes.dot (Axes.digits dims e) strs := by
  have h1 : ∀ j, j < dims.length → layoutInts dims off strs (0 + j) = (axisStride dims dims.length j : Nat) := by
    intro j hj
    unfold layoutInts
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  have h2 : ∀ j (h : j < dims.length), layoutInts dims off strs (0 + dims.length + j) = (dims[j] : Nat) := by
    intro j hj
    unfold layoutInts
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  have h3 : layoutInts dims off strs (2 * dims.length) = off := by
    unfold layoutInts
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp [Nat.two_mul]
  have h4 : (List.range dims.length).map (fun j => layoutInts dims off strs (2 * dims.length + 1 + j)) = strs := by
    refine List.ext_getElem (by simp [hs]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    unfold layoutInts
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    have e : 2 * dims.length + 1 + j - ((List.range dims.length).map fun k =>
        ((axisStride dims dims.length k : Nat) : Int)).length - (dims.map fun d => ((d : Nat) : Int)).length = j + 1 := by
      simp; omega
    rw [e, List.getElem?_cons_succ, List.getElem?_eq_getElem hj2]
    rfl
  rw [Axes.Lemmas.posZ_eq _ dims 0 (2 * dims.length) e h1 h2, h3, h4]

/-- **The position `Expr.posAt` computes with `Axes.axesInts`** for a layout whose offset and strides start at
the position `pre.length` of the tail: the offset plus `Axes.dot` of the indices of the entry with the strides. -/
theorem Lemmas.posZ_axesInts (dims : List Nat) (pre post : List Int) (off : Int) (strs : List Int)
    (hs : strs.length = dims.length) (e : Nat) :
    Axes.posZ (axesInts dims (pre ++ off :: strs ++ post)) dims.length 0 (2 * dims.length + pre.length) (e : Int)
      = off + Axes.dot (Axes.digits dims e) strs := by
  have h1 : ∀ j, j < dims.length →
      axesInts dims (pre ++ off :: strs ++ post) (0 + j) = (axisStride dims dims.length j : Nat) := by
    intro j hj
    unfold axesInts
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  have h2 : ∀ j (h : j < dims.length),
      axesInts dims (pre ++ off :: strs ++ post) (0 + dims.length + j) = (dims[j] : Nat) := by
    intro j hj
    unfold axesInts
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  have hget : ∀ t, axesInts dims (pre ++ off :: strs ++ post) (2 * dims.length + pre.length + t)
      = (off :: strs ++ post).getD t 0 := by
    intro t
    unfold axesInts
    have hl : ((List.range dims.length).map fun k => ((axisStride dims dims.length k : Nat) : Int)) ++
        ((dims.map fun d => ((d : Nat) : Int)) ++ (pre ++ off :: strs ++ post))
        = (((List.range dims.length).map fun k => ((axisStride dims dims.length k : Nat) : Int)) ++
            (dims.map fun d => ((d : Nat) : Int)) ++ pre) ++ (off :: strs ++ post) := by
      simp [List.append_assoc]
    have hlen : (((List.range dims.length).map fun k => ((axisStride dims dims.length k : Nat) : Int)) ++
        (dims.map fun d => ((d : Nat) : Int)) ++ pre).length = 2 * dims.length + pre.length := by
      simp; omega
    rw [hl, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
      List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left]
  have h3 : axesInts dims (pre ++ off :: strs ++ post) (2 * dims.length + pre.length) = off := by
    have := hget 0
    simpa using this
  have h4 : (List.range dims.length).map
      (fun j => axesInts dims (pre ++ off :: strs ++ post) (2 * dims.length + pre.length + 1 + j)) = strs := by
    refine List.ext_getElem (by simp [hs]) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.add_assoc, hget (1 + j), Nat.add_comm 1 j, List.getD_eq_getElem?_getD, List.cons_append,
      List.getElem?_cons_succ, List.getElem?_append_left hj2, List.getElem?_eq_getElem hj2]
    rfl
  rw [Axes.Lemmas.posZ_eq _ dims 0 (2 * dims.length + pre.length) e h1 h2, h3, h4]

end Axes

section Eval

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- **The value of `Expr.axisSum`**: `acc` plus `Axes.dot` of the indices of the work item along the axes
`k, k + 1, …` with the values of the strides. -/
theorem Expr.Lemmas.eval_axisSum (c : Ctx R S) (ρ : Env R Γ) (r : Nat) : ∀ (strs : List (Expr S Γ .int)) (k : Nat)
    (acc : Expr S Γ .int),
    (Expr.axisSum r strs k acc).eval c ρ
      = acc.eval c ρ + Axes.dot ((List.range strs.length).map fun j => axisIndex c.odims c.gid r (k + j))
          (strs.map fun s => s.eval c ρ)
  | [], _, acc => by simp [Expr.axisSum, Axes.dot]
  | s :: ss, k, acc => by
    rw [Expr.axisSum, eval_axisSum c ρ r ss (k + 1), List.length_cons, Axes.Lemmas.digits_from, List.map_cons]
    show (acc.eval c ρ + ((axisIndex c.odims c.gid r k : Nat) : Int) * s.eval c ρ) + _
      = acc.eval c ρ + (((axisIndex c.odims c.gid r k : Nat) : Int) * s.eval c ρ + _)
    ring

omit [ROps R] in
/-- The value of the parameter `k` of `N` integer parameters. -/
theorem Env.Lemmas.get_ints : ∀ (N k : Nat) (h : k < N) (f : Nat → Int),
    (Env.ints (R := R) f N).get (ivar N k h) = f k
  | _ + 1, 0, _, _ => rfl
  | N + 1, k + 1, h, f => get_ints N k (Nat.lt_of_succ_lt_succ h) (fun j => f (j + 1))

/-- **The value of `Expr.layoutPos`**: the offset plus `Axes.dot` of the indices of the work item with the
strides, when the integer parameters have the values `f`. -/
theorem Expr.Lemmas.eval_layoutPos (c : Ctx R S) (ρ : Env R Γ) (r N B : Nat) (h : B + r < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), c.params.get (lift (ivar N k hk)) = f k) :
    (Expr.layoutPos (Γ := Γ) r N B h lift).eval c ρ
      = f B + Axes.dot ((List.range r).map fun j => axisIndex c.odims c.gid r j)
          ((List.range r).map fun j => f (B + 1 + j)) := by
  unfold Expr.layoutPos
  rw [Expr.Lemmas.eval_axisSum, List.length_ofFn]
  congr 1
  · exact hf B (by omega)
  · congr 1
    · exact List.map_congr_left fun j _ => by rw [Nat.zero_add]
    · refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
      exact hf _ _

/-- The value of `Expr.linSum`. -/
theorem Expr.Lemmas.eval_linSum (c : Ctx R S) (ρ : Env R Γ) : ∀ (l : List (Expr S Γ .int × Expr S Γ .int))
    (acc : Expr S Γ .int),
    (Expr.linSum l acc).eval c ρ = acc.eval c ρ + (l.map fun ab => ab.1.eval c ρ * ab.2.eval c ρ).sum
  | [], acc => by simp [Expr.linSum]
  | (a, b) :: t, acc => by
    rw [Expr.linSum, eval_linSum c ρ t]
    show (acc.eval c ρ + a.eval c ρ * b.eval c ρ) + _ = _
    simp only [List.map_cons, List.sum_cons]
    ring

/-- The value of `Expr.digitAt`. -/
theorem Expr.Lemmas.eval_digitAt (c : Ctx R S) (ρ : Env R Γ) (r N D : Nat) (hD : D + 2 * r ≤ N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), c.params.get (lift (ivar N k hk)) = f k) (e : Expr S Γ .int) (k : Fin r) :
    (Expr.digitAt r N D hD lift e k).eval c ρ = Axes.digitZ f r D (e.eval c ρ) k.val := by
  unfold Expr.digitAt Axes.digitZ
  by_cases h1 : k.val + 1 = r <;> by_cases h0 : k.val = 0 <;>
    (simp only [h1, ↓reduceIte]; simp only [h0, ↓reduceIte, Expr.eval, IBin.eval, hf])

/-- **The value of `Expr.posAt`**: `Axes.posZ` of the value of the entry position, when the integer parameters
have the values `f`. -/
theorem Expr.Lemmas.eval_posAt (c : Ctx R S) (ρ : Env R Γ) (r N D B : Nat) (hD : D + 2 * r ≤ N) (hB : B + r < N)
    (lift : Var (List.replicate N Ty.int) .int → Var S.params .int) (f : Nat → Int)
    (hf : ∀ k (hk : k < N), c.params.get (lift (ivar N k hk)) = f k) (e : Expr S Γ .int) :
    (Expr.posAt r N D B hD hB lift e).eval c ρ = Axes.posZ f r D B (e.eval c ρ) := by
  unfold Expr.posAt Axes.posZ
  rw [Expr.Lemmas.eval_linSum, List.ofFn_eq_map, List.map_map]
  congr 1
  · exact hf B (by omega)
  · congr 1
    refine List.map_congr_left fun k _ => ?_
    show (Expr.digitAt r N D hD lift e k).eval c ρ * _ = _
    rw [Expr.Lemmas.eval_digitAt c ρ r N D hD lift f hf]
    congr 1
    exact hf _ _

end Eval

end NumLean.KernelLang
