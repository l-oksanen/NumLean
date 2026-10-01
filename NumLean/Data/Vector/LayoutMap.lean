module

public import NumLean.Data.Vector.Basic
public import NumLean.Data.Tensor.Layout
public import NumLean.Data.FinHTuple.Fold
public import NumLean.Data.HTuple.Fold
public import NumLean.Meta.ForAll.Notation

@[expose] public section

namespace NumLean
namespace Tensor

namespace Layout

open Classical

/-- Update exactly the entries targeted by a flat layout.

`map layout xs f` traverses the logical source shape of `layout`; at each logical index `i`, it
replaces the physical entry `xs[layout i]` by `f i xs[layout i]`. Entries outside
`layout.rangeNat` are left unchanged. -/
def map {C : Type u} {α : Type v} {valid : C → Nat → Prop}
    [GetElem C Nat α valid] [SetElem C Nat α valid]
    {n : Nat} {r : Rank} {shape : Shape r}
    (layout : Layout shape h(n)) (xs : C)
    (f : FinHTuple shape → α → α)
    (hvalid : ∀ xs i, i < n → valid xs i := by intros; get_elem_tactic) : C :=
  Fold.fold (0...shape) xs fun i hi xs =>
    setElem xs (layout i : Nat)
      (f ⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩ (getElem xs (layout i : Nat)
        (hvalid xs (layout i : Nat) (by simpa using layout.eval_toScalar_lt_of_mem i hi))))
      (hvalid xs (layout i : Nat) (by simpa using layout.eval_toScalar_lt_of_mem i hi))

@[simp]
theorem getElem_map {α : Type u} {n : Nat} {r : Rank} {shape : Shape r}
    (layout : Layout shape h(n)) (xs : Vector α n) (f : FinHTuple shape → α → α)
    (hlayout : layout.Injective) (j : Nat) (hj : j < n) :
    (map layout xs f)[j]
      = if h : j ∈ layout.rangeNat then
          f (layout.rangeNatInv j h) xs[j]
        else
          xs[j] := by
  simpa only [map, FinHTupleMap.eval, SetElem.setElem] using
    Fold.fold_layout_ext (map := layout) (init := xs) (hmap := hlayout)
      (f := fun i hi xi => f ⟨i, hi⟩ xi) (j := j) (hj := hj)

set_option backward.do.legacy false

def map₂ {C : Type u} {α : Type v} {valid : C → Nat → Prop}
    [GetElem C Nat α valid] [SetElem C Nat α valid]
    {n : Nat} {r : Rank} {shape : Shape r}
    (layout layout' : Layout shape h(n)) (xs : C)
    (f : FinHTuple shape → α → α → α)
    (hvalid : ∀ xs i, i < n → valid xs i := by intros; get_elem_tactic) : C :=
  Fold.fold (0...shape) xs fun i hi xs =>
    let j : Nat := layout i
    let j' : Nat := layout' i
    let xj := getElem xs j (hvalid xs j (by simpa using layout.eval_toScalar_lt_of_mem i hi))
    let xj' := getElem xs j' (hvalid xs j' (by simpa using layout'.eval_toScalar_lt_of_mem i hi))
    setElem xs j (f ⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩ xj xj')
      (hvalid xs j (by simpa using layout.eval_toScalar_lt_of_mem i hi))

private theorem ne_apply_of_disjoint_range {n : Nat} {r : Rank} {shape : Shape r}
    {layout layout' : Layout shape h(n)}
    (h : Disjoint layout.range layout'.range) (i j : FinHTuple shape) :
    (layout i : Nat) ≠ (layout' j : Nat) := by
  intro hij
  have htuple : layout i = layout' j := by
    apply HTuple.toScalar_injective
    simpa using hij
  exact (Set.disjoint_left.mp h) ⟨i, rfl⟩ ⟨j, htuple.symm⟩

@[simp]
theorem getElem_map₂ {α : Type u} {n : Nat} {r : Rank} {shape : Shape r}
    (layout layout' : Layout shape h(n)) (xs : Vector α n) (f : FinHTuple shape → α → α → α)
    (hlayout : layout.Injective) (h : Disjoint layout.range layout'.range) (j : Nat) (hj : j < n) :
    (map₂ layout layout' xs f)[j]
      = if h : j ∈ layout.rangeNat then
          let i := (layout.rangeNatInv j h)
          let j' := layout' i
          let jNat : Nat := j'
          f i xs[j] (getElem xs jNat (by
            simpa using layout'.eval_toScalar_lt i.val i.isLt))
        else
          xs[j] := by
  simp [map₂]
  let range := ((0 : Shape r)...shape)
  let stepCur : Vector α n → {i // i ∈ range} → Vector α n := fun ys i =>
    let hlt := (HTuple.Range.mem_iff_le_lt.mp i.2).2
    let hlayout : (layout i.1 : Nat) < n := by
      simpa using layout.eval_toScalar_lt_of_mem i.1 i.2
    let hlayout' : (layout' i.1 : Nat) < n := by
      simpa using layout'.eval_toScalar_lt_of_mem i.1 i.2
    setElem ys (layout i.1 : Nat)
      (f ⟨i.1, hlt⟩ (getElem ys (layout i.1 : Nat) hlayout)
        (getElem ys (layout' i.1 : Nat) hlayout')) hlayout
  let stepInit : Vector α n → {i // i ∈ range} → Vector α n := fun ys i =>
    let hlt := (HTuple.Range.mem_iff_le_lt.mp i.2).2
    let hlayout : (layout i.1 : Nat) < n := by
      simpa using layout.eval_toScalar_lt_of_mem i.1 i.2
    let hlayout' : (layout' i.1 : Nat) < n := by
      simpa using layout'.eval_toScalar_lt_of_mem i.1 i.2
    setElem ys (layout i.1 : Nat)
      (f ⟨i.1, hlt⟩ (getElem ys (layout i.1 : Nat) hlayout)
        (getElem xs (layout' i.1 : Nat) hlayout')) hlayout
  let sourcePreserved : Vector α n → Prop := fun ys =>
    ∀ k : FinHTuple shape,
      getElem ys (layout' k : Nat) (by simpa using layout'.eval_toScalar_lt k.val k.isLt) =
        getElem xs (layout' k : Nat) (by simpa using layout'.eval_toScalar_lt k.val k.isLt)
  have hfold_eq :
      Fold.fold (0...shape) (init := xs) (fun i hi ys =>
        setElem ys (layout i : Nat)
          (f ⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩
            (getElem ys (layout i : Nat) (by simpa using layout.eval_toScalar_lt_of_mem i hi))
            (getElem ys (layout' i : Nat) (by simpa using layout'.eval_toScalar_lt_of_mem i hi)))
          (by simpa using layout.eval_toScalar_lt_of_mem i hi)) =
      Fold.fold (0...shape) (init := xs) (fun i hi ys =>
        setElem ys (layout i : Nat)
          (f ⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩
            (getElem ys (layout i : Nat) (by simpa using layout.eval_toScalar_lt_of_mem i hi))
            (getElem xs (layout' i : Nat) (by simpa using layout'.eval_toScalar_lt_of_mem i hi)))
          (by simpa using layout.eval_toScalar_lt_of_mem i hi)) := by
    rw [LawfulFold.fold_eq_foldl, LawfulFold.fold_eq_foldl]
    change (NumLean.entries range).foldl stepCur xs = (NumLean.entries range).foldl stepInit xs
    have hmain : ∀ entries : List {i // i ∈ range}, ∀ ysCur ysInit : Vector α n,
        ysCur = ysInit → sourcePreserved ysInit →
        entries.foldl stepCur ysCur = entries.foldl stepInit ysInit ∧
          sourcePreserved (entries.foldl stepInit ysInit) := by
      intro entries
      induction entries with
      | nil =>
          intro ysCur ysInit heq hsrc
          exact ⟨heq, hsrc⟩
      | cons i entries ih =>
          intro ysCur ysInit heq hsrc
          have hreadInit :
              getElem ysInit (layout' i.1 : Nat)
                (by simpa using layout'.eval_toScalar_lt_of_mem i.1 i.2) =
                getElem xs (layout' i.1 : Nat)
                  (by simpa using layout'.eval_toScalar_lt_of_mem i.1 i.2) :=
            hsrc (⟨i.1, (HTuple.Range.mem_iff_le_lt.mp i.2).2⟩ : FinHTuple shape)
          have hstep : stepCur ysCur i = stepInit ysInit i := by
            simp [stepCur, stepInit, heq, hreadInit]
          have hsrc_step : sourcePreserved (stepInit ysInit i) := by
            intro k
            have hneq : (layout i.1 : Nat) ≠ (layout' k : Nat) :=
              ne_apply_of_disjoint_range h
                (⟨i.1, (HTuple.Range.mem_iff_le_lt.mp i.2).2⟩ : FinHTuple shape) k
            have hget := LawfulSetElem.getElem_setElem_neq
              ysInit (layout i.1 : Nat) (layout' k : Nat)
              (f ⟨i.1, (HTuple.Range.mem_iff_le_lt.mp i.2).2⟩ ysInit[(layout i.1 : Nat)]
                xs[(layout' i.1 : Nat)])
              (by simpa using layout.eval_toScalar_lt_of_mem i.1 i.2)
              (by simpa using layout'.eval_toScalar_lt k.val k.isLt) hneq
            calc
              (stepInit ysInit i)[(layout' k : Nat)]
                  = ysInit[(layout' k : Nat)] := by
                    simpa [stepInit] using hget
              _ = xs[(layout' k : Nat)] := hsrc k
          exact ih (stepCur ysCur i) (stepInit ysInit i) hstep hsrc_step
    exact (hmain (NumLean.entries range) xs xs rfl (by intro k; rfl)).1
  calc
    (Fold.fold (0...shape) (init := xs) (fun i hi ys =>
        setElem ys (layout i : Nat)
          (f ⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩
            (getElem ys (layout i : Nat) (by simpa using layout.eval_toScalar_lt_of_mem i hi))
            (getElem ys (layout' i : Nat) (by simpa using layout'.eval_toScalar_lt_of_mem i hi)))
          (by simpa using layout.eval_toScalar_lt_of_mem i hi)))[j]
        = (Fold.fold (0...shape) (init := xs) (fun i hi ys =>
            setElem ys (layout i : Nat)
              (f ⟨i, (HTuple.Range.mem_iff_le_lt.mp hi).2⟩
                (getElem ys (layout i : Nat) (by simpa using layout.eval_toScalar_lt_of_mem i hi))
                (getElem xs (layout' i : Nat) (by simpa using layout'.eval_toScalar_lt_of_mem i hi)))
              (by simpa using layout.eval_toScalar_lt_of_mem i hi)))[j] := by
          exact congrArg (fun ys => ys[j]) hfold_eq
    _ = (if h : j ∈ layout.rangeNat then
          f (layout.rangeNatInv j h) xs[j]
            (getElem xs (layout' (layout.rangeNatInv j h) : Nat) (by
              simpa using layout'.eval_toScalar_lt (layout.rangeNatInv j h).val
                (layout.rangeNatInv j h).isLt))
        else
          xs[j]) := by
          simpa [FinHTupleMap.eval, SetElem.setElem] using
            (Fold.fold_layout_ext (map := layout) (init := xs) (hmap := hlayout)
              (f := fun i hi xi => f ⟨i, hi⟩ xi
                (getElem xs (layout' i : Nat) (by simpa using layout'.eval_toScalar_lt i hi)))
              (j := j) (hj := hj))


end Layout
end Tensor
end NumLean
