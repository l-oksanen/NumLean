module

public import NumLean.Data.Vector.Basic
public import NumLean.Data.Tensor.Layout
public import NumLean.Interfaces.Fold.Lemmas
public import NumLean.Meta.ForAll

@[expose] public section

namespace NumLean
namespace Vector

open Tensor

/-- Ordered reference scatter-add.

The fold follows `for_all i in 0...shape`; repeated destination locations deliberately update
the accumulator repeatedly, so this definition also fixes floating-point accumulation order. -/
def tensorScatterAdd [Add K] {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m)) : Vector K m :=
  Fold.fold (0...shape) dst fun i hi acc =>
    let source := getElem src (srcMap i : Nat) (by
      simpa using srcMap.eval_toScalar_lt_of_mem i hi)
    let destination := getElem acc (dstMap i : Nat) (by
      simpa using dstMap.eval_toScalar_lt_of_mem i hi)
    setElem acc (dstMap i : Nat) (destination + source) (by
      simpa using dstMap.eval_toScalar_lt_of_mem i hi)

/-- The ordered fold that is the specification of `tensorScatterAdd`. -/
theorem tensorScatterAdd_eq_orderedFold [Add K] {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m)) :
    tensorScatterAdd src srcMap dst dstMap =
      Fold.fold (0...shape) dst fun i hi acc =>
        let source := getElem src (srcMap i : Nat) (by
          simpa using srcMap.eval_toScalar_lt_of_mem i hi)
        let destination := getElem acc (dstMap i : Nat) (by
          simpa using dstMap.eval_toScalar_lt_of_mem i hi)
        setElem acc (dstMap i : Nat) (destination + source) (by
          simpa using dstMap.eval_toScalar_lt_of_mem i hi) := rfl

/-- The source contribution selected by a logical scatter position. -/
def tensorScatterContribution {K : Type} {n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n)) (i : FinHTuple shape) : K :=
  src[srcMap i]

/-- The ordered per-destination reference result.  This independent scalar fold starts at the
initial destination value and adds only logical visits mapped to `destination`. -/
def tensorScatterAddAt [Add K] {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m)) (destination : Fin m) : K :=
  Fold.fold (0...shape) dst[destination] fun i hi acc =>
    if (dstMap i : Nat) = destination.1 then
      acc + getElem src (srcMap i : Nat) (by
        simpa using srcMap.eval_toScalar_lt_of_mem i hi)
    else
      acc

/-- Per-destination specification of the ordered reference implementation. -/
theorem get_tensorScatterAdd [Add K] {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n))
    (dst : Vector K m) (dstMap : Layout shape h(m)) (destination : Fin m) :
    (tensorScatterAdd src srcMap dst dstMap)[destination] =
      tensorScatterAddAt src srcMap dst dstMap destination := by
  rw [tensorScatterAdd, tensorScatterAddAt, LawfulFold.fold_eq_foldl,
    LawfulFold.fold_eq_foldl]
  let range := (0...shape)
  let vectorStep : Vector K m → {i : HTuple Nat r // i ∈ range} → Vector K m := fun acc i =>
    let source := getElem src (srcMap i.1 : Nat) (by
      simpa [range] using srcMap.eval_toScalar_lt_of_mem i.1 i.2)
    let destinationValue := getElem acc (dstMap i.1 : Nat) (by
      simpa [range] using dstMap.eval_toScalar_lt_of_mem i.1 i.2)
    setElem acc (dstMap i.1 : Nat) (destinationValue + source) (by
      simpa [range] using dstMap.eval_toScalar_lt_of_mem i.1 i.2)
  let scalarStep : K → {i : HTuple Nat r // i ∈ range} → K := fun acc i =>
    if (dstMap i.1 : Nat) = destination.1 then
      acc + getElem src (srcMap i.1 : Nat) (by
        simpa [range] using srcMap.eval_toScalar_lt_of_mem i.1 i.2)
    else acc
  change ((NumLean.entries range).foldl vectorStep dst)[destination] =
    (NumLean.entries range).foldl scalarStep dst[destination]
  have hfold : ∀ entries : List {i : HTuple Nat r // i ∈ range}, ∀ acc : Vector K m,
      (entries.foldl vectorStep acc)[destination] =
        entries.foldl scalarStep acc[destination] := by
    intro entries
    induction entries with
    | nil => intro acc; rfl
    | cons i entries ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      apply congrArg (fun value => entries.foldl scalarStep value)
      unfold vectorStep scalarStep
      by_cases hi : (dstMap i.1 : Nat) = destination.1
      · simp only [hi, ↓reduceIte]
        change (acc.set destination.1 _ _)[destination.1] = _
        rw [Vector.getElem_set]
        simp
      · simp only [hi, ↓reduceIte]
        change (acc.set (dstMap i.1 : Nat) _ _)[destination.1] = _
        exact Vector.getElem_set_ne (xs := acc)
          (by simpa [range] using dstMap.eval_toScalar_lt_of_mem i.1 i.2)
          destination.2 hi
  exact hfold (NumLean.entries range) dst

/-- The commutative finite-sum presentation of exactly the logical contributions routed to one
destination.  It is intentionally separate from `tensorScatterAddAt`, whose fold order is the
specification used for Float. -/
noncomputable def tensorScatterContributionSum [AddCommMonoid K] {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m))
    (destination : Fin m) : K := by
  classical
  exact ∑ i ∈ (NumLean.entries (0...shape)).toFinset,
    if (dstMap i.1 : Nat) = destination.1 then
      tensorScatterContribution src srcMap ⟨i.1, (HTuple.Range.mem_iff_le_lt.mp i.2).2⟩ else 0

open Classical in
/-- The finite-sum contribution model is indexed by the same canonical logical traversal. -/
theorem tensorScatterContributionSum_eq_finsetSum [AddCommMonoid K]
    {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m))
    (destination : Fin m) :
    tensorScatterContributionSum src srcMap dstMap destination =
      ∑ i ∈ (NumLean.entries (0...shape)).toFinset,
        if (dstMap i.1 : Nat) = destination.1 then
          tensorScatterContribution src srcMap ⟨i.1, (HTuple.Range.mem_iff_le_lt.mp i.2).2⟩ else 0 := by
  classical
  unfold tensorScatterContributionSum
  rfl

open Classical in
/-- For commutative addition, the ordered destination fold is the initial value plus the finite
sum of precisely the source contributions mapped to that destination. -/
theorem tensorScatterAddAt_eq_initial_add_contributionSum [AddCommMonoid K]
    {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Vector K n) (srcMap : Layout shape h(n)) (dst : Vector K m)
    (dstMap : Layout shape h(m)) (destination : Fin m) :
    tensorScatterAddAt src srcMap dst dstMap destination =
      dst[destination] + tensorScatterContributionSum src srcMap dstMap destination := by
  rw [tensorScatterAddAt]
  have hstep :
      (fun i hi acc => if (dstMap i : Nat) = destination.1 then
        acc + getElem src (srcMap i : Nat) (by simpa using srcMap.eval_toScalar_lt_of_mem i hi)
      else acc) =
      (fun i hi acc => acc + if (dstMap i : Nat) = destination.1 then
        getElem src (srcMap i : Nat) (by simpa using srcMap.eval_toScalar_lt_of_mem i hi)
      else 0) := by
    funext i hi acc
    split <;> simp_all
  rw [hstep, Fold.fold_eq_sum]
  unfold tensorScatterContributionSum
  rfl

end Vector
end NumLean
