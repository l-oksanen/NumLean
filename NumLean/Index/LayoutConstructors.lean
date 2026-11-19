module

public import NumLean.Index.Layout
public import NumLean.Index.Internal.RowMajor

/-!
# Constructors of bounded affine maps

`FinHTupleMap.id`, `const`, `strided1D`, `contiguous1D`, `comp`, `fst`, `fstMap`, `snd`, `sndMap`,
`prod`, `unitBatch`, `pair`, `rowMajorMap`, `linearizeRowMajor`, `colMajorMap`, `linearizeColMajor`,
`point` and `cast`, each with its `eval_*` statement, and the same for shapes: `Tensor.Layout.id`,
`rowMajor`, `colMajor`, `contiguous1D` and `swap`. It serves `FinHTupleMap` in
`NumLean/Index/Layout.lean`.
-/

@[expose] public section

namespace NumLean

namespace FinHTupleMap

variable {p q : HTuple.Profile} {src : HTuple Nat p} {dst : HTuple Nat q}

/-- Identity bounded affine map. -/
def id (src : HTuple Nat p) : FinHTupleMap src src where
  toHTupleMap := HTupleMap.id Nat p
  inBounds := by
    intro i hi
    simpa using hi

@[simp]
theorem Lemmas.id_eval (src : HTuple Nat p) (i : HTuple Nat p) : id src i = i := by
  simp [id, eval]

open NumLean.FinHTupleMap.Lemmas

/-- Constant bounded affine map. -/
def const (src : HTuple Nat p) (dst : HTuple Nat q)
    (x : HTuple Nat q) (hx : x <ₑ dst := by get_elem_tactic) :
    FinHTupleMap src dst where
  toHTupleMap := HTupleMap.const p x
  inBounds := by
    intro i hi
    simpa only [HTupleMap.Lemmas.eval_const] using hx

@[simp]
theorem Lemmas.eval_const (src : HTuple Nat p) {dst : HTuple Nat q}
    (x : HTuple Nat q) (hx : x <ₑ dst) (i : HTuple Nat p) :
    const src dst x hx i = x := by
  simp [const, eval]

/-- Rank-1 strided map `i ↦ off + i * inc`. -/
def strided1D {len n : Nat} (off inc : Nat)
    (hb : off + len * inc ≤ n ∧ inc ≠ 0) : FinHTupleMap h(len) h(n) where
  toHTupleMap := ⟨h(off), h(h(inc))⟩
  inBounds := by
    intro i hi
    cases i with | leaf i =>
    simp only [HTuple.Lemmas.elementwiseLT_leaf] at hi ⊢
    have hinc : 0 < inc := Nat.pos_of_ne_zero hb.2
    have hidx : i * inc < len * inc := Nat.mul_lt_mul_of_pos_right hi hinc
    simp [HTupleMap.eval, HTuple.dot, HTuple.dotWith]
    omega

/-- Rank-1 contiguous map `i ↦ off + i`. -/
def contiguous1D {len n : Nat} (off : Nat) (h : off + len ≤ n) : FinHTupleMap h(len) h(n) :=
  strided1D off 1 (by omega)

@[simp]
theorem Lemmas.eval_strided1D {len n : Nat} (off inc : Nat)
    (hb : off + len * inc ≤ n ∧ inc ≠ 0) (i : HTuple Nat .leaf) :
    strided1D off inc hb i = h(off + i.toScalar * inc) := by
  cases i
  simp [strided1D, eval, HTupleMap.eval, HTuple.dot, HTuple.dotWith, nsmul_eq_mul]

@[simp]
theorem Lemmas.eval_contiguous1D {len n : Nat} (off : Nat) (hb : off + len ≤ n)
    (i : HTuple Nat .leaf) :
    contiguous1D off hb i = h(off + i.toScalar) := by
  cases i
  simp [contiguous1D, eval_strided1D]

/-- Compose bounded affine maps. -/
def comp {mid : HTuple Nat q} {r : HTuple.Profile} {dst : HTuple Nat r}
    (g : FinHTupleMap mid dst) (f : FinHTupleMap src mid) : FinHTupleMap src dst where
  toHTupleMap := HTupleMap.comp g.toHTupleMap f.toHTupleMap
  inBounds := by
    intro i hi
    rw [HTupleMap.Lemmas.eval_comp]
    exact g.inBounds (f.toHTupleMap.eval i) (f.inBounds i hi)

@[simp]
theorem Lemmas.eval_comp {mid : HTuple Nat q} {r : HTuple.Profile} {dst : HTuple Nat r}
    (g : FinHTupleMap mid dst) (f : FinHTupleMap src mid) (i : HTuple Nat p) :
    g.comp f i = g (f i) := by
  simp [comp, eval]

/-- Project the left component of the bounded destination. -/
def fst {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src (HTuple.prod dst dst')) : FinHTupleMap src dst where
  toHTupleMap := f.toHTupleMap.fst
  inBounds := by
    intro i hi
    have h := f.inBounds i hi
    cases hf : f.toHTupleMap.eval i with | prod x y =>
      simp [HTupleMap.Lemmas.eval_fst, hf] at h ⊢
      exact h.1

/-- Canonical bounded projection onto the left component of a product shape. -/
abbrev fstMap {r : HTuple.Profile} (shape : HTuple Nat p) (shape' : HTuple Nat r) :
    FinHTupleMap (HTuple.prod shape shape') shape := (id (shape.prod shape')).fst

@[simp]
theorem Lemmas.eval_fst {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src (HTuple.prod dst dst')) (i : HTuple Nat p) :
    f.fst i = (f i).fst := by
  simp [fst, eval]

/-- Project the right component of the bounded destination. -/
def snd {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src (HTuple.prod dst' dst)) : FinHTupleMap src dst where
  toHTupleMap := f.toHTupleMap.snd
  inBounds := by
    intro i hi
    have h := f.inBounds i hi
    cases hf : f.toHTupleMap.eval i with | prod x y =>
      simp [HTupleMap.Lemmas.eval_snd, hf] at h ⊢
      exact h.2

/-- Canonical bounded projection onto the right component of a product shape. -/
abbrev sndMap {r : HTuple.Profile} (shape : HTuple Nat p) (shape' : HTuple Nat r) :
    FinHTupleMap (HTuple.prod shape shape') shape' := (id (shape.prod shape')).snd

@[simp]
theorem Lemmas.eval_snd {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src (HTuple.prod dst' dst)) (i : HTuple Nat p) :
    f.snd i = (f i).snd := by
  simp [snd, eval]

/-- A map composed with the projection `sndMap` ignores the first (batch) coordinate: the layout
`g.comp (sndMap bs m)` has stride `0` along `bs`. -/
@[simp]
theorem Lemmas.eval_comp_sndMap {mid : HTuple Nat q} {r : HTuple.Profile} {dst : HTuple Nat r}
    (g : FinHTupleMap mid dst) (bs : HTuple Nat p) (b : HTuple Nat p) (x : HTuple Nat q) :
    (g.comp (sndMap bs mid)) (HTuple.prod b x) = g x := by
  simp [sndMap, eval_snd, eval_comp]

/-- Pair two bounded affine maps with the same source. -/
def prod {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src dst') :
    FinHTupleMap src (HTuple.prod dst dst') where
  toHTupleMap := HTupleMap.prod f.toHTupleMap g.toHTupleMap
  inBounds := by
    intro i hi
    simpa [eval, HTupleMap.Lemmas.eval_prod] using And.intro (f.inBounds i hi) (g.inBounds i hi)

@[simp]
theorem Lemmas.eval_prod {r : HTuple.Profile} {dst' : HTuple Nat r}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src dst') (i : HTuple Nat p) :
    f.prod g i = HTuple.prod (f i) (g i) := by
  simp [prod, eval]

/-- `f` read through a rank-0 batch axis in front: the layout of an unbatched call of `tensorGemm`.
It has the offset of `f` and the strides `.prod .unit f.stride`; the batch axis has no entries to
index, so evaluation just ignores it. -/
def unitBatch (f : FinHTupleMap src dst) : FinHTupleMap (HTuple.prod h() src) dst where
  toHTupleMap := ⟨f.offset, HTuple.prod h() f.stride⟩
  inBounds := by
    intro i hi
    cases i with | prod b i =>
    cases b
    have := f.inBounds i hi.2
    simpa [HTupleMap.eval, HTuple.dot, HTuple.dotWith] using this

@[simp]
theorem Lemmas.eval_unitBatch (f : FinHTupleMap src dst) (i : HTuple Nat (.prod .unit p)) :
    f.unitBatch i = f i.snd := by
  cases i with | prod b i =>
  cases b
  simp [unitBatch, eval, HTupleMap.eval, HTuple.dot, HTuple.dotWith]

/-- Pair two bounded affine maps with independent sources. -/
def pair {p' q' : HTuple.Profile} {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src' dst') :
    FinHTupleMap (HTuple.prod src src') (HTuple.prod dst dst') :=
  (f.comp (fstMap src src')).prod (g.comp (sndMap src src'))

@[simp]
theorem Lemmas.eval_pair {p' q' : HTuple.Profile} {src' : HTuple Nat p'} {dst' : HTuple Nat q'}
    (f : FinHTupleMap src dst) (g : FinHTupleMap src' dst')
    (i : HTuple Nat (.prod p p')) :
    f.pair g i = HTuple.prod (f i.fst) (g i.snd) := by
  simp [pair]

/-- Canonical bounded row-major linearization map for a shape. -/
def rowMajorMap (shape : HTuple Nat p) : FinHTupleMap shape h(shape.numel) where
  toHTupleMap := HTupleMap.rowMajorMap shape
  inBounds := by
    intro i hi
    exact HTupleMap.Lemmas.eval_rowMajorMap_lt_card hi

@[simp]
theorem Lemmas.eval_rowMajorMap (shape : HTuple Nat p) (i : HTuple Nat p) :
    rowMajorMap shape i = h(i.rowMajorIndex shape) := by
  simp [rowMajorMap, eval]

theorem Lemmas.eval_rowMajorMap_eq_linearIndex (shape : HTuple Nat p) (i : HTuple Nat p) :
    rowMajorMap shape i = h(HTuple.Range.linearIndex 0 shape i) := by
  simp [HTuple.Range.linearIndex_zero]

/-- Linearize the bounded destination of a map into its row-major flat index. -/
abbrev linearizeRowMajor (f : FinHTupleMap src dst) : FinHTupleMap src h(dst.numel) :=
  (rowMajorMap dst).comp f

/-- Canonical bounded column-major linearization map for a shape. -/
def colMajorMap (shape : HTuple Nat p) : FinHTupleMap shape h(shape.numel) where
  toHTupleMap := HTupleMap.colMajorMap shape
  inBounds := by
    intro i hi
    exact HTupleMap.Lemmas.eval_colMajorMap_lt_card hi

@[simp]
theorem Lemmas.eval_colMajorMap (shape : HTuple Nat p) (i : HTuple Nat p) :
    colMajorMap shape i = h(i.colMajorIndex shape) := by
  simp [colMajorMap, eval]

/-- Linearize the bounded destination of a map into its column-major flat index. -/
abbrev linearizeColMajor (f : FinHTupleMap src dst) : FinHTupleMap src h(dst.numel) :=
  (colMajorMap dst).comp f

def point (shape : HTuple Nat p) (x : HTuple Nat p) (h : x <ₑ shape := by get_elem_tactic) :
    FinHTupleMap h(1) shape where
  toHTupleMap := HTupleMap.const .leaf x
  inBounds := by
    intro i hi
    simp [h]

@[simp]
theorem Lemmas.eval_point (shape : HTuple Nat p) (x : HTuple Nat .leaf) (y : HTuple Nat p)
    (h : y <ₑ shape := by get_elem_tactic) :
  (point shape y) x = y := by simp [point]

def cast {p q} {src : HTuple Nat p} {dst : HTuple Nat q}
    (f : FinHTupleMap src dst) (src') (dst')
    (hsrc : src' = src := by exact show _ by simp)
    (hdst : dst' = dst := by exact show _ by simp) :
    FinHTupleMap src' dst' where
  toHTupleMap := f.toHTupleMap
  inBounds := by
    intros
    have := f.inBounds
    simp_all

@[simp]
theorem Lemmas.eval_cast {p q} {src : HTuple Nat p} {dst : HTuple Nat q}
    (f : FinHTupleMap src dst) (src' dst')
    (hsrc : src' = src) (hdst : dst' = dst) (i : HTuple Nat p) :
    f.cast src' dst' hsrc hdst i = f i := by
  simp [cast, eval]

/-- A cast row-major layout evaluates to the row-major index. A pre-simp (`↓`) lemma: plain `simp`
would first rewrite `shape.numel` inside the arguments of the cast, after which `eval_cast` and
`eval_rowMajorMap` no longer match the stated `dst'`. -/
@[simp ↓]
theorem Lemmas.eval_cast_rowMajorMap {p} (shape : HTuple Nat p) (src' dst')
    (hsrc : src' = shape) (hdst : dst' = h(shape.numel)) (i : HTuple Nat p) :
    ((rowMajorMap shape).cast src' dst' hsrc hdst) i = h(i.rowMajorIndex shape) := by
  rw [eval_cast, eval_rowMajorMap]

end FinHTupleMap


namespace Tensor

abbrev Layout.id {p : Rank} (shape : Shape p) :
    Layout shape shape :=
  FinHTupleMap.id shape

abbrev Layout.rowMajor {p : Rank} (shape : Shape p) : Layout shape h(shape.numel) :=
  FinHTupleMap.rowMajorMap shape

abbrev Layout.colMajor {p : Rank} (shape : Shape p) : Layout shape h(shape.numel) :=
  FinHTupleMap.colMajorMap shape

abbrev Layout.contiguous1D {len n : Nat} (off : Nat) (h : off + len ≤ n) :
    Layout h(len) h(n) :=
  FinHTupleMap.contiguous1D off h

/-- The swap layout: the tuple `(t, s)` of `t.prod s` is read at `(s, t)` of `s.prod t`, so a view
through it is the transpose. -/
abbrev Layout.swap {p q : Rank} (s : Shape p) (t : Shape q) : Layout (s.prod t) (t.prod s) :=
  (FinHTupleMap.sndMap s t).prod (FinHTupleMap.fstMap s t)

end Tensor

end NumLean
