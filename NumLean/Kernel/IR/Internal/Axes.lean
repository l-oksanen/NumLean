module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The indices of a work item along the axes of its launch: the long proofs

The proofs of the theorems of `IR/AxesLemmas.lean` that are long, and of the lemmas these need; the statements
with their docstrings are there, in the namespace `Axes.Lemmas`. Here each is `Axes.Internal.<name>`:

* `Internal.norm_spec` (with `Internal.getD_map_mul`): the normalisation keeps the number of positions and the
  position of every work item in every layout;
* `Internal.posZ_layoutInts`, `Internal.posZ_axesInts`: the position `Expr.posAt` computes from the integers of
  `Axes.layoutInts` and `Axes.axesInts`, with what they stand on: `Internal.posZ_eq`, `Internal.digitZ_eq`,
  `Internal.dot_map`, `Internal.axisStride_last`, `Internal.axisStride_eq`, `Internal.foldl_range'_mul`.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Axes

/-- The proof of `Lemmas.foldl_range'_mul`. -/
theorem Internal.foldl_range'_mul (es : List Nat) : ∀ (g : Nat → Nat) (s a : Nat),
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

/-- The proof of `Lemmas.axisStride_eq`. -/
theorem Internal.axisStride_eq (dims : List Nat) (k : Nat) :
    axisStride dims dims.length k = (dims.drop (k + 1)).prod := by
  unfold axisStride
  have h := foldl_range'_mul (dims.drop (k + 1)) (fun l => dims.getD l 1) (k + 1) 1 (fun j hj => by
    rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hj; omega)]
    rfl)
  rw [List.length_drop, Nat.one_mul] at h
  exact h

/-- The proof of `Lemmas.getD_map_mul`. -/
theorem Internal.getD_map_mul (s : List Int) (e : Int) (l : Nat) : (s.map (· * e)).getD l 0 = s.getD l 0 * e := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[l]? <;> simp

/-- The proof of `Lemmas.norm_spec`. -/
theorem Internal.norm_spec : ∀ (axes : List (Nat × List Int)),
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

/-- The proof of `Lemmas.dot_map`. -/
theorem Internal.dot_map (a : Nat → Nat) (b : Nat → Int) : ∀ (l : List Nat),
    dot (l.map a) (l.map b) = (l.map fun k => (a k : Int) * b k).sum
  | [] => rfl
  | k :: l => by
    show (a k : Int) * b k + dot (l.map a) (l.map b) = _
    rw [dot_map a b l]; simp

/-- The proof of `Lemmas.axisStride_last`. -/
theorem Internal.axisStride_last (dims : List Nat) (k : Nat) (hk : k + 1 = dims.length) :
    axisStride dims dims.length k = 1 := by
  rw [axisStride_eq, List.drop_of_length_le (by omega)]; rfl

/-- The proof of `Lemmas.digitZ_eq`. -/
theorem Internal.digitZ_eq (f : Nat → Int) (dims : List Nat) (D : Nat) (e k : Nat) (hk : k < dims.length)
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

/-- The proof of `Lemmas.posZ_eq`. -/
theorem Internal.posZ_eq (f : Nat → Int) (dims : List Nat) (D B : Nat) (e : Nat)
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

/-- The proof of `Lemmas.posZ_layoutInts`. -/
theorem Internal.posZ_layoutInts (dims : List Nat) (off : Int) (strs : List Int) (hs : strs.length = dims.length)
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
  rw [posZ_eq _ dims 0 (2 * dims.length) e h1 h2, h3, h4]

/-- The proof of `Lemmas.posZ_axesInts`. -/
theorem Internal.posZ_axesInts (dims : List Nat) (pre post : List Int) (off : Int) (strs : List Int)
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
  rw [posZ_eq _ dims 0 (2 * dims.length + pre.length) e h1 h2, h3, h4]

end Axes

end NumLean.KernelLang
