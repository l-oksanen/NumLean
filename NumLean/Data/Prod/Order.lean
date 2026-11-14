module

public import NumLean.Interfaces.Order
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Orders on products

NumLean installs no `LT` or `LE` on `α × β`: `<` and `≤` on a product are Mathlib's, the
componentwise `≤` (`Prod.instLE_mathlib`) and the `<` of `Prod.instPreorder`.

The orders on products are the explicit ones on the wrappers of `NumLean/Interfaces/Order.lean`,
and none of them is the default:
* lexicographic `<ˡ`/`≤ˡ` (`LexOrder (α × β)`, first component first; `lexLT_mk`, `lexLE_mk`),
* colexicographic `<ᶜ`/`≤ᶜ` (`ColexOrder (α × β)`, second component first),
* elementwise `<ₑ`/`≤ₑ` (`ElementwiseOrder (α × β)`, both components).

The position of an index in the linearization of an `IndexType` is compared with
`toFin i < toFin j`.
-/

namespace NumLean

namespace Prod

variable {α : Type u} {β : Type v}

instance instElementwiseLT [LT (ElementwiseOrder α)] [LT (ElementwiseOrder β)] :
    LT (ElementwiseOrder (α × β)) where
  lt x y := x.val.1 <ₑ y.val.1 ∧ x.val.2 <ₑ y.val.2

@[simp, grind =]
theorem elementwiseLT_mk [LT (ElementwiseOrder α)] [LT (ElementwiseOrder β)]
    {a c : α} {b d : β} :
    (((a, b) : α × β) <ₑ (c, d)) ↔ a <ₑ c ∧ b <ₑ d := Iff.rfl

instance instElementwiseLE [LE (ElementwiseOrder α)] [LE (ElementwiseOrder β)] :
    LE (ElementwiseOrder (α × β)) where
  le x y := x.val.1 ≤ₑ y.val.1 ∧ x.val.2 ≤ₑ y.val.2

@[simp, grind =]
theorem elementwiseLE_mk [LE (ElementwiseOrder α)] [LE (ElementwiseOrder β)]
    {a c : α} {b d : β} :
    (((a, b) : α × β) ≤ₑ (c, d)) ↔ a ≤ₑ c ∧ b ≤ₑ d := Iff.rfl

instance instLexLT [LT (LexOrder α)] [LT (LexOrder β)] : LT (LexOrder (α × β)) where
  lt x y := x.val.1 <ˡ y.val.1 ∨ (x.val.1 = y.val.1 ∧ x.val.2 <ˡ y.val.2)

@[simp, grind =]
theorem lexLT_mk [LT (LexOrder α)] [LT (LexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) <ˡ (c, d)) ↔ a <ˡ c ∨ (a = c ∧ b <ˡ d) := Iff.rfl

instance instLexLE [LT (LexOrder α)] [LT (LexOrder β)] : LE (LexOrder (α × β)) where
  le x y := x.val = y.val ∨ x.val <ˡ y.val

@[simp, grind =]
theorem lexLE_mk [LT (LexOrder α)] [LT (LexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) ≤ˡ (c, d)) ↔ (a, b) = (c, d) ∨ ((a, b) : α × β) <ˡ (c, d) :=
  Iff.rfl

instance instColexLT [LT (ColexOrder α)] [LT (ColexOrder β)] : LT (ColexOrder (α × β)) where
  lt x y := x.val.2 <ᶜ y.val.2 ∨ (x.val.2 = y.val.2 ∧ x.val.1 <ᶜ y.val.1)

@[simp, grind =]
theorem colexLT_mk [LT (ColexOrder α)] [LT (ColexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) <ᶜ (c, d)) ↔ b <ᶜ d ∨ (b = d ∧ a <ᶜ c) := Iff.rfl

instance instColexLE [LT (ColexOrder α)] [LT (ColexOrder β)] : LE (ColexOrder (α × β)) where
  le x y := x.val = y.val ∨ x.val <ᶜ y.val

@[simp, grind =]
theorem colexLE_mk [LT (ColexOrder α)] [LT (ColexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) ≤ᶜ (c, d)) ↔ (a, b) = (c, d) ∨ ((a, b) : α × β) <ᶜ (c, d) :=
  Iff.rfl

instance instLexOrderLinearOrder [LinearOrder α] [LinearOrder β] :
    LinearOrder (LexOrder (α × β)) :=
  LinearOrder.lift' (fun x : LexOrder (α × β) => toLex x.val) (by
    intro x y h
    cases x
    cases y
    simp only [LexOrder.mk.injEq]
    exact toLex.injective h)

instance instColexOrderLinearOrder [LinearOrder α] [LinearOrder β] :
    LinearOrder (ColexOrder (α × β)) :=
  LinearOrder.lift' (fun x : ColexOrder (α × β) => toLex (x.val.2, x.val.1)) (by
    intro x y h
    cases x with | mk x =>
    cases y with | mk y =>
    have hswap : (x.2, x.1) = (y.2, y.1) := toLex.injective h
    exact congrArg ColexOrder.mk (Prod.ext (congrArg Prod.snd hswap) (congrArg Prod.fst hswap)))

instance instElementwiseOrderPreorder [Preorder (ElementwiseOrder α)] [Preorder (ElementwiseOrder β)] :
    Preorder (ElementwiseOrder (α × β)) where
  le x y := x.val.1 ≤ₑ y.val.1 ∧ x.val.2 ≤ₑ y.val.2
  lt x y := (x.val.1 ≤ₑ y.val.1 ∧ x.val.2 ≤ₑ y.val.2) ∧
    ¬ (y.val.1 ≤ₑ x.val.1 ∧ y.val.2 ≤ₑ x.val.2)
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hxy hyz := ⟨le_trans hxy.1 hyz.1, le_trans hxy.2 hyz.2⟩
  lt_iff_le_not_ge _ _ := Iff.rfl

end Prod

end NumLean
