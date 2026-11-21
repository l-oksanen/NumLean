module

public import NumLean.Kernel.IR.KFun
public import NumLean.Kernel.IR.IntervalLemmas

/-!
# Small arrays of integers: `int[n]`

`Ty.iarr s` is NumLean's `SmallTensor Int s`: the components are the mathematical integers, as for `int`. The
integer analysis keeps **one range for all the components** of such a value, so a launch whose integer vectors
fit runs on machine integers.

Every operation is a **primitive** with a range rule and its proof (`Prim.range_sound`):

* `igetAt k`, `iget`: a component (at an index known when the kernel is built, or computed); `0` out of bounds;
* `isetAt k`, `iset`: the array with one component replaced (unchanged out of bounds);
* `iadd`, `isub`, `imul`: componentwise arithmetic.

The front end writes them: `ivec(a, b, c)`, `p[k]`, `p[k] := e`, `p + q`. An integer vector that is a parameter
or comes from a selection has no known range yet, and such a launch runs the semantics.

The theorems are in `Lib/IVecLemmas.lean`. Proof obligations kept here: `Lemmas.mem_icomp` and
`Lemmas.mem_isetc`, the range proofs of `Lib.iget` and `Lib.iset`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor Range

/-- Component `k` (row-major) of a small array of integers, `0` out of bounds. -/
def icomp {r : Rank} {s : Shape r} (v : SmallTensor Int s) (k : Int) : Int :=
  if h : 0 ≤ k ∧ k.toNat < s.numel then v.getFlat ⟨k.toNat, h.2⟩ else 0

/-- `v` with component `k` replaced by `x`; `v` when `k` is out of bounds. -/
def isetc {r : Rank} {s : Shape r} (v : SmallTensor Int s) (k : Int) (x : Int) : SmallTensor Int s :=
  if 0 ≤ k ∧ k.toNat < s.numel then SmallTensor.ofFlat fun j => if j.val = k.toNat then x else v.getFlat j
  else v

/-- Proof obligation of `Lib.iget` and `Lib.igetAt` (their range): a component read with `icomp` is in the range of
the components, joined with `0` for a position out of bounds. -/
theorem Lemmas.mem_icomp {r : Rank} {s : Shape r} {v : SmallTensor Int s} {i : Itv}
    (h : ∀ k : Fin s.numel, Itv.Mem (v.getFlat k) i) (k : Int) : Itv.Mem (icomp v k) (i.join (.point 0)) := by
  unfold icomp
  split
  · exact Range.Lemmas.Itv.mem_join_left (h _)
  · exact Range.Lemmas.Itv.mem_join_right (Range.Lemmas.Itv.mem_point 0)

/-- Proof obligation of `Lib.iset` and `Lib.isetAt` (their range): after `isetc` every component is in the join of the
old range and the range of the new value. -/
theorem Lemmas.mem_isetc {r : Rank} {s : Shape r} {v : SmallTensor Int s} {x : Int} {i j : Itv}
    (h : ∀ k : Fin s.numel, Itv.Mem (v.getFlat k) i) (hx : Itv.Mem x j) (k : Int) (c : Fin s.numel) :
    Itv.Mem ((isetc v k x).getFlat c) (i.join j) := by
  unfold isetc
  split
  · rw [SmallTensor.Lemmas.getFlat_ofFlat]
    split
    · exact Range.Lemmas.Itv.mem_join_right hx
    · exact Range.Lemmas.Itv.mem_join_left (h c)
  · exact Range.Lemmas.Itv.mem_join_left (h c)

namespace Lib

variable {r : Rank} {s : Shape r}

/-- `v[k]` for an index `k` known when the kernel is built. -/
def igetAt (k : Nat) : Prim [.iarr s] .int where
  name := "igetAt"
  tag := s!"\{0@{k}}"
  spec xs := icomp xs.1 (k : Int)
  range rs := (rs ⟨0, by simp⟩).map fun i => i.join (.point 0)
  range_sound := by
    intro R _ Rt _ v rs h
    have h0 := h ⟨0, by simp⟩
    rcases hr : rs ⟨0, by simp⟩ with _ | i
    · exact Range.Lemmas.InR.none _ _
    · rw [hr] at h0
      exact Lemmas.mem_icomp h0 _

/-- `v[k]` for a computed index `k`. -/
def iget : Prim [.iarr s, .int] .int where
  name := "iget"
  tag := (List.range s.numel).foldr (fun c rest => s!"((\{1}) == {c} ? \{0@{c}} : {rest})") "((I)0)"
  spec xs := icomp xs.1 xs.2.1
  range rs := (rs ⟨0, by simp⟩).map fun i => i.join (.point 0)
  range_sound := by
    intro R _ Rt _ v rs h
    have h0 := h ⟨0, by simp⟩
    rcases hr : rs ⟨0, by simp⟩ with _ | i
    · exact Range.Lemmas.InR.none _ _
    · rw [hr] at h0
      exact Lemmas.mem_icomp h0 _

/-- `v` with the component `k` (known when the kernel is built) replaced. -/
def isetAt (k : Nat) : Prim [.iarr s, .int] (.iarr s) where
  name := "isetAt"
  tag := s!"#set:{k}"
  spec xs := isetc xs.1 (k : Int) xs.2.1
  range rs := lift2 Itv.join (rs ⟨0, by simp⟩) (rs ⟨1, by simp⟩)
  range_sound := by
    intro R _ Rt _ v rs h
    have h0 := h ⟨0, by simp⟩
    have h1 := h ⟨1, by simp⟩
    rcases ha : rs ⟨0, by simp⟩ with _ | a <;> rcases hb : rs ⟨1, by simp⟩ with _ | b <;>
      simp only [lift2] <;> try exact Range.Lemmas.InR.none _ _
    rw [ha] at h0
    rw [hb] at h1
    exact fun c => Lemmas.mem_isetc h0 h1 _ c

/-- `v` with the component at a computed index replaced. -/
def iset : Prim [.iarr s, .int, .int] (.iarr s) where
  name := "iset"
  tag := "#setd"
  spec xs := isetc xs.1 xs.2.1 xs.2.2.1
  range rs := lift2 Itv.join (rs ⟨0, by simp⟩) (rs ⟨2, by simp⟩)
  range_sound := by
    intro R _ Rt _ v rs h
    have h0 := h ⟨0, by simp⟩
    have h2 := h ⟨2, by simp⟩
    rcases ha : rs ⟨0, by simp⟩ with _ | a <;> rcases hb : rs ⟨2, by simp⟩ with _ | b <;>
      simp only [lift2] <;> try exact Range.Lemmas.InR.none _ _
    rw [ha] at h0
    rw [hb] at h2
    exact fun c => Lemmas.mem_isetc h0 h2 _ c

/-- A componentwise operation with its interval rule. -/
def ibinop (name tag : String) (f : Int → Int → Int) (g : Itv → Itv → Itv)
    (hg : ∀ {x y : Int} {a b : Itv}, Itv.Mem x a → Itv.Mem y b → Itv.Mem (f x y) (g a b)) :
    Prim [.iarr s, .iarr s] (.iarr s) where
  name := name
  tag := tag
  spec xs := SmallTensor.ofFlat fun k => f ((xs.1 : SmallTensor Int s).getFlat k) ((xs.2.1 : SmallTensor Int s).getFlat k)
  range rs := lift2 g (rs ⟨0, by simp⟩) (rs ⟨1, by simp⟩)
  range_sound := by
    intro R _ Rt _ v rs h
    have h0 := h ⟨0, by simp⟩
    have h1 := h ⟨1, by simp⟩
    rcases ha : rs ⟨0, by simp⟩ with _ | a <;> rcases hb : rs ⟨1, by simp⟩ with _ | b <;>
      simp only [lift2] <;> try exact Range.Lemmas.InR.none _ _
    rw [ha] at h0
    rw [hb] at h1
    intro c
    show Itv.Mem (SmallTensor.getFlat (SmallTensor.ofFlat _) c) _
    rw [SmallTensor.Lemmas.getFlat_ofFlat]
    exact hg (h0 c) (h1 c)

/-- Componentwise `+`. -/
def iadd : Prim [.iarr s, .iarr s] (.iarr s) :=
  ibinop "iadd" "(I)((U)({0@}) + (U)({1@}))" (· + ·) Itv.add Range.Lemmas.Itv.mem_add
/-- Componentwise `-`. -/
def isub : Prim [.iarr s, .iarr s] (.iarr s) :=
  ibinop "isub" "(I)((U)({0@}) - (U)({1@}))" (· - ·) Itv.sub Range.Lemmas.Itv.mem_sub
/-- Componentwise `*`. -/
def imul : Prim [.iarr s, .iarr s] (.iarr s) :=
  ibinop "imul" "(I)((U)({0@}) * (U)({1@}))" (· * ·) Itv.mul Range.Lemmas.Itv.mem_mul

end Lib

end NumLean.KernelLang
