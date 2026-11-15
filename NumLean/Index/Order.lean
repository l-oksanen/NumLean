module

public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.UInt
public import NumLean.Scalar.Internal.Float64.Basic

/-!
# Order wrappers

Wrappers that select an order on a type without changing its default one:
* `LexOrder α`, `ColexOrder α`, `ElementwiseOrder α` (lexicographic, colexicographic and
  elementwise comparison),
* the builders `linearOrderOfVal`, `ltOfVal`, `leOfVal` that transport an order along the
  projection `val`, and the per-wrapper `linearOrderOf`, `ltOf`, `leOf`,
* the relations `lexLT`, `lexLE`, `colexLT`, `colexLE`, `elementwiseLT`, `elementwiseLE` on `α`,
  with the notation `<ˡ ≤ˡ <ᶜ ≤ᶜ <ₑ ≤ₑ`,
* the lemmas `lexLT_iff_mk_lt`, … `elementwiseLE_iff_mk_le` unfolding them to the wrappers,
* the section `CoreScalarInstances`: the orders on the core scalar types (`Nat`, `Int`, the
  fixed-width unsigned integers and the floating-point types),
* the coercions `CoeOut (LexOrder α) α`, `CoeOut (ColexOrder α) α`, `CoeOut (ElementwiseOrder α) α`.

The orders on products `α × β` are in `NumLean/Index/Instances/Prod.lean`.
-/

@[expose] public section

namespace NumLean

/-- Wrapper selecting NumLean's lexicographic order as the standard order on a type. -/
@[ext]
structure LexOrder (α : Type u) where
  val : α
  deriving DecidableEq, Repr

/-- Wrapper selecting NumLean's colexicographic order as the standard order on a type. -/
@[ext]
structure ColexOrder (α : Type u) where
  val : α
  deriving DecidableEq, Repr

/-- Wrapper selecting NumLean's elementwise order as the standard order on a type. -/
@[ext]
structure ElementwiseOrder (α : Type u) where
  val : α
  deriving DecidableEq, Repr

/-- Transfer a linear order along an injective projection `val`, so that `x ≤ y` unfolds to
`val x ≤ val y`. -/
@[reducible]
def linearOrderOfVal {W : Type u → Type u} {α : Type u} [LinearOrder α] (val : W α → α)
    (inj : ∀ x y, val x = val y → x = y) : LinearOrder (W α) where
  le x y := val x ≤ val y
  lt x y := val x < val y
  le_refl x := le_rfl
  le_trans x y z hxy hyz := le_trans hxy hyz
  lt_iff_le_not_ge x y := lt_iff_le_not_ge
  le_antisymm x y hxy hyx := inj x y (le_antisymm hxy hyx)
  le_total x y := le_total (val x) (val y)
  toDecidableLE x y := inferInstanceAs (Decidable (val x ≤ val y))
  toDecidableLT x y := inferInstanceAs (Decidable (val x < val y))

/-- Transfer a strict order along a projection `val`. -/
@[reducible]
def ltOfVal {W : Type u → Type u} {α : Type u} [LT α] (val : W α → α) : LT (W α) where
  lt x y := val x < val y

/-- Transfer a non-strict order along a projection `val`. -/
@[reducible]
def leOfVal {W : Type u → Type u} {α : Type u} [LE α] (val : W α → α) : LE (W α) where
  le x y := val x ≤ val y

namespace LexOrder

/-- Transfer an existing linear order to the lexicographic-order wrapper. -/
@[reducible]
def linearOrderOf [LinearOrder α] : LinearOrder (LexOrder α) :=
  linearOrderOfVal (W := LexOrder) val fun _ _ h => LexOrder.ext h

/-- Transfer an existing strict order to the lexicographic-order wrapper. -/
@[reducible]
def ltOf [LT α] : LT (LexOrder α) := ltOfVal (W := LexOrder) val

/-- Transfer an existing non-strict order to the lexicographic-order wrapper. -/
@[reducible]
def leOf [LE α] : LE (LexOrder α) := leOfVal (W := LexOrder) val

end LexOrder

namespace ColexOrder

/-- Transfer an existing linear order to the colexicographic-order wrapper. -/
@[reducible]
def linearOrderOf [LinearOrder α] : LinearOrder (ColexOrder α) :=
  linearOrderOfVal (W := ColexOrder) val fun _ _ h => ColexOrder.ext h

/-- Transfer an existing strict order to the colexicographic-order wrapper. -/
@[reducible]
def ltOf [LT α] : LT (ColexOrder α) := ltOfVal (W := ColexOrder) val

/-- Transfer an existing non-strict order to the colexicographic-order wrapper. -/
@[reducible]
def leOf [LE α] : LE (ColexOrder α) := leOfVal (W := ColexOrder) val

end ColexOrder

namespace ElementwiseOrder

/-- Transfer an existing linear order to the elementwise-order wrapper. -/
@[reducible]
def linearOrderOf [LinearOrder α] : LinearOrder (ElementwiseOrder α) :=
  linearOrderOfVal (W := ElementwiseOrder) val fun _ _ h => ElementwiseOrder.ext h

/-- Transfer an existing strict order to the elementwise-order wrapper. -/
@[reducible]
def ltOf [LT α] : LT (ElementwiseOrder α) := ltOfVal (W := ElementwiseOrder) val

/-- Transfer an existing non-strict order to the elementwise-order wrapper. -/
@[reducible]
def leOf [LE α] : LE (ElementwiseOrder α) := leOfVal (W := ElementwiseOrder) val

end ElementwiseOrder

def lexLT {α} [LT (LexOrder α)] (x y : α) : Prop := LexOrder.mk x < LexOrder.mk y
def lexLE {α} [LE (LexOrder α)] (x y : α) : Prop := LexOrder.mk x ≤ LexOrder.mk y

def colexLT {α} [LT (ColexOrder α)] (x y : α) : Prop := ColexOrder.mk x < ColexOrder.mk y
def colexLE {α} [LE (ColexOrder α)] (x y : α) : Prop := ColexOrder.mk x ≤ ColexOrder.mk y

/-- `x <ₑ y`: the `<` of the `LT (ElementwiseOrder α)` instance, for `HTuple` and `Vector` the
strict elementwise order (every entry strictly smaller).

It is **not** the `<` of `Preorder (ElementwiseOrder _)`: that one is `≤ ∧ ¬ ≥`, as the `Preorder`
class requires. Mathlib's strict-order lemmas on the wrapper are about that `<`; `<ₑ` always
resolves to the `LT` instance, and only the `≤` lemmas apply to `≤ₑ`. -/
def elementwiseLT {α} [LT (ElementwiseOrder α)] (x y : α) : Prop :=
    ElementwiseOrder.mk x < ElementwiseOrder.mk y
/-- `x ≤ₑ y`: the `≤` of `ElementwiseOrder α`, for `HTuple` and `Vector` every entry `≤`. It is the
`≤` of `Preorder (ElementwiseOrder _)`. -/
def elementwiseLE {α} [LE (ElementwiseOrder α)] (x y : α) : Prop :=
    ElementwiseOrder.mk x ≤ ElementwiseOrder.mk y

infix:50 " <ˡ " => lexLT
infix:50 " ≤ˡ " => lexLE
infix:50 " <ᶜ " => colexLT
infix:50 " ≤ᶜ " => colexLE
/-- `<ₑ` is `elementwiseLT`, not the `<` of `Preorder (ElementwiseOrder _)` (`≤ ∧ ¬ ≥`); see there. -/
infix:50 " <ₑ " => elementwiseLT
infix:50 " ≤ₑ " => elementwiseLE

instance : CoeOut (LexOrder α) α where
  coe x := x.val

@[grind =]
theorem lexLT_iff_mk_lt {α} [LT (LexOrder α)] (a b : α) :
    (a <ˡ b) ↔ (LexOrder.mk a < LexOrder.mk b) := by trivial

@[grind =]
theorem lexLE_iff_mk_le {α} [LE (LexOrder α)] (a b : α) :
    (a ≤ˡ b) ↔ (LexOrder.mk a ≤ LexOrder.mk b) := by trivial

@[grind =]
theorem colexLT_iff_mk_lt {α} [LT (ColexOrder α)] (a b : α) :
    (a <ᶜ b) ↔ (ColexOrder.mk a < ColexOrder.mk b) := by trivial

@[grind =]
theorem colexLE_iff_mk_le {α} [LE (ColexOrder α)] (a b : α) :
    (a ≤ᶜ b) ↔ (ColexOrder.mk a ≤ ColexOrder.mk b) := by trivial

@[grind =]
theorem elementwiseLT_iff_mk_lt {α} [LT (ElementwiseOrder α)] (a b : α) :
    (a <ₑ b) ↔ (ElementwiseOrder.mk a < ElementwiseOrder.mk b) := by trivial

@[grind =]
theorem elementwiseLE_iff_mk_le {α} [LE (ElementwiseOrder α)] (a b : α) :
    (a ≤ₑ b) ↔ (ElementwiseOrder.mk a ≤ ElementwiseOrder.mk b) := by trivial

section CoreScalarInstances

-- The instances are generated for each scalar type and wrapper (not by a global `[LT α] : LT
-- (LexOrder α)`, which would overlap the structured `LexOrder (Vector α n)`, `LexOrder (α × β)`
-- and HTuple instances).
set_option hygiene false in
/-- `LinearOrder` of the three order wrappers of the given types. -/
local macro "wrapper_linear_orders " ts:ident* : command => do
  let cmds ← ts.mapM fun t => `(
    instance : LinearOrder (LexOrder $t) := LexOrder.linearOrderOf
    instance : LinearOrder (ColexOrder $t) := ColexOrder.linearOrderOf
    instance : LinearOrder (ElementwiseOrder $t) := ElementwiseOrder.linearOrderOf)
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

set_option hygiene false in
/-- `LT`, `LE`, `DecidableLT` and `DecidableLE` of the three order wrappers of the given types. -/
local macro "wrapper_orders " ts:ident* : command => do
  let cmds ← ts.mapM fun t => `(
    instance : LT (LexOrder $t) := LexOrder.ltOf
    instance : LE (LexOrder $t) := LexOrder.leOf
    instance : DecidableLT (LexOrder $t) := fun x y => inferInstanceAs (Decidable (x.val < y.val))
    instance : DecidableLE (LexOrder $t) := fun x y => inferInstanceAs (Decidable (x.val ≤ y.val))
    instance : LT (ColexOrder $t) := ColexOrder.ltOf
    instance : LE (ColexOrder $t) := ColexOrder.leOf
    instance : DecidableLT (ColexOrder $t) := fun x y => inferInstanceAs (Decidable (x.val < y.val))
    instance : DecidableLE (ColexOrder $t) := fun x y => inferInstanceAs (Decidable (x.val ≤ y.val))
    instance : LT (ElementwiseOrder $t) := ElementwiseOrder.ltOf
    instance : LE (ElementwiseOrder $t) := ElementwiseOrder.leOf
    instance : DecidableLT (ElementwiseOrder $t) :=
      fun x y => inferInstanceAs (Decidable (x.val < y.val))
    instance : DecidableLE (ElementwiseOrder $t) :=
      fun x y => inferInstanceAs (Decidable (x.val ≤ y.val)))
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

wrapper_linear_orders Nat Int

wrapper_orders UInt8 UInt16 UInt32 UInt64 USize Int8 Int16 Int32 Int64 Float64 Float32

end CoreScalarInstances

namespace ColexOrder

instance : CoeOut (ColexOrder α) α where
  coe x := x.val

end ColexOrder

namespace ElementwiseOrder

instance : CoeOut (ElementwiseOrder α) α where
  coe x := x.val

end ElementwiseOrder

end NumLean
