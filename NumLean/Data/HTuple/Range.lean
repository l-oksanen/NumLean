module

public import NumLean.Data.HTuple.Order

@[expose] public section

namespace NumLean

namespace HTuple

private theorem sub_zero_nat {p : Profile} (x : HTuple Nat p) : x - 0 = x := by
  induction p with
  | unit =>
      cases x
      rfl
  | leaf =>
      cases x with | leaf x => simp
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      simp [hp, hq]

namespace Range

/-- Pointwise membership for half-open hierarchical tuple ranges. -/
@[inline] def Valid {α : Type u} [LE α] [LT α] : {p : Profile} →
    HTuple α p → HTuple α p → HTuple α p → Prop
  | .leaf, .leaf lo, .leaf hi, .leaf idx => idx ∈ (lo...hi)
  | .unit, .unit, .unit, .unit => True
  | .prod _ _, .prod lo₀ lo₁, .prod hi₀ hi₁, .prod idx₀ idx₁ =>
      Valid lo₀ hi₀ idx₀ ∧ Valid lo₁ hi₁ idx₁

theorem valid_iff_le_lt {p : Profile} [LE α] [LT α]
    {lo hi idx : HTuple α p} :
    Valid lo hi idx ↔ lo ≤ₑ idx ∧ idx <ₑ hi := by
  induction p with
  | unit =>
      cases lo
      cases hi
      cases idx
      exact ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
  | leaf =>
      cases lo with | leaf lo =>
      cases hi with | leaf hi =>
      cases idx with | leaf idx =>
      rw [HTuple.elementwiseLE_leaf, HTuple.elementwiseLT_leaf]
      change (idx ∈ (lo...hi)) ↔ lo ≤ idx ∧ idx < hi
      exact Std.Rco.mem_iff
  | prod p q hp hq =>
      cases lo with | prod lo₀ lo₁ =>
      cases hi with | prod hi₀ hi₁ =>
      cases idx with | prod idx₀ idx₁ =>
      change (Valid lo₀ hi₀ idx₀ ∧ Valid lo₁ hi₁ idx₁) ↔
        (.prod lo₀ lo₁ : HTuple α (.prod p q)) ≤ₑ .prod idx₀ idx₁ ∧
          (.prod idx₀ idx₁ : HTuple α (.prod p q)) <ₑ .prod hi₀ hi₁
      rw [hp, hq, HTuple.elementwiseLE_prod, HTuple.elementwiseLT_prod]
      tauto

theorem mem_iff_Valid {p : Profile} [LE α] [LT α]
    {idx : HTuple α p} {lo hi : HTuple α p} :
    idx ∈ (lo...hi) ↔ Valid lo hi idx := by
  rw [mem_iff_le_lt, valid_iff_le_lt]

/-- Product of two zero-origin range members is a member of the zero-origin product range. -/
@[get_tensor_elem =>]
theorem mem_zero_prod {p q : Profile} {idx₀ : HTuple Nat p} {idx₁ : HTuple Nat q}
    {hi₀ : HTuple Nat p} {hi₁ : HTuple Nat q}
    (hidx₀ : idx₀ ∈ ((0 : HTuple Nat p)...hi₀))
    (hidx₁ : idx₁ ∈ ((0 : HTuple Nat q)...hi₁)) :
    idx₀.prod idx₁ ∈ ((0 : HTuple Nat (.prod p q))...(hi₀.prod hi₁)) := by
  rw [mem_iff_Valid] at hidx₀ hidx₁ ⊢
  exact ⟨hidx₀, hidx₁⟩

/-- Cardinality of a half-open natural tuple range. -/
@[inline] def card : {p : Profile} → HTuple Nat p → HTuple Nat p → Nat
  | _, lo, hi => (hi - lo).numel

/-- The number of elements of `0...ns` is the cardinality of the range. -/
theorem numel_eq_range_card_zero {p : Profile} (ns : HTuple Nat p) :
    ns.numel = card 0 ns := by
  change ns.numel = (ns - 0).numel
  rw [sub_zero_nat]

/-- Row-major linear index inside a natural tuple range, with the rightmost coordinate fastest. -/
@[inline] def linearIndex : {p : Profile} → HTuple Nat p → HTuple Nat p → HTuple Nat p → Nat
  | _, lo, hi, idx => (idx - lo).rowMajorIndex (hi - lo)

@[simp] theorem card_leaf (lo hi : Nat) : card (.leaf lo) (.leaf hi) = hi - lo := rfl

@[simp] theorem card_unit : card (HTuple.unit : HTuple Nat .unit) HTuple.unit = 1 := rfl

@[simp] theorem card_prod {p q : Profile}
    (lo₀ hi₀ : HTuple Nat p) (lo₁ hi₁ : HTuple Nat q) :
    card (.prod lo₀ lo₁) (.prod hi₀ hi₁) = card lo₀ hi₀ * card lo₁ hi₁ := rfl

theorem linearIndex_zero {p : Profile} (shape idx : HTuple Nat p) :
    linearIndex 0 shape idx = idx.rowMajorIndex shape := by
  induction p with
  | unit =>
      cases shape
      cases idx
      rfl
  | leaf =>
      cases shape with | leaf shape =>
      cases idx with | leaf idx =>
      simp [linearIndex, HTuple.rowMajorIndex]
  | prod p q hp hq =>
      cases shape with | prod shape₀ shape₁ =>
      cases idx with | prod idx₀ idx₁ =>
      simp [linearIndex, HTuple.rowMajorIndex, sub_zero_nat]

end Range

end HTuple

end NumLean
