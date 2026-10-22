module

public import NumLean.Data.Tensor.Rank

@[expose] public section

namespace NumLean
namespace Tensor

/-- Shape of a tensor.

`Shape p` stores the axis sizes for a tensor whose index structure is `p`. For example,
`Shape hp(•)` is a one-dimensional length, while `Shape hp(•,•)` is a pair of sizes that can be
read as matrix rows and columns.

The notation `h(...)` builds an `HTuple` matching the profile: `h(n)` is a leaf value, commas build
products, and nested `h(...)` terms preserve grouping. Thus `Shape hp(•,•)` is a readable spelling
of `HTuple Nat (.prod .leaf .leaf)`.

Examples:
- `h(n) : Shape hp(•)` is the shape of a vector of length `n`.
- `h(m,n) : Shape hp(•,•)` is the shape of an `m × n` matrix.
- `h(b,c,y,x) : Shape hp(•,•,•,•)` is a common rank-4 tensor shape, such as
  batch/channel/height/width.
- `h(h(m,n), h(k,l)) : Shape hp((•,•),(•,•))` is a rank-4 shape grouped as a matrix whose rows
  and columns are themselves two-dimensional indices.

This is the NumLean analogue of a shape tuple in NumPy or PyTorch, such as `(m, n)`, except the
rank/profile `p` is tracked in the type.

**Note:** This is an abbreviation for `HTuple Nat p`. Because it is an abbreviation, it inherits
all `HTuple` operations, such as `shape.prod shape'`, `shape.numel`, and tuple notation like
`h(m,n)`. Lean may display the resulting type as `HTuple Nat p` instead of `Tensor.Shape p`, but
the two are definitionally the same. -/
abbrev Shape (p : Rank) := HTuple Nat p

namespace Shape

/-! ### The leading axis

The leading axis of a shape is its leftmost leaf. Growing an array along it (`NDArray.push`,
`NDArray.append`) changes that size and nothing else. -/

/-- The size of the leading (leftmost) axis: `h(m, n).leading = m`; the unit shape has none, so
it counts as `0`. -/
@[inline]
def leading : {r : Rank} → Shape r → Nat
  | _, .unit => 0
  | _, .leaf n => n
  | _, .prod l _ => leading l

/-- Replace the size of the leading axis, keeping the other axes. -/
@[inline]
def withLeading : {r : Rank} → Shape r → Nat → Shape r
  | _, .unit, _ => .unit
  | _, .leaf _, n => .leaf n
  | _, .prod l r, n => .prod (withLeading l n) r

/-- Two shapes agree except in the size of the leading axis. The profiles may a priori differ;
`SameExceptLeading.rank_eq` shows that they do not. -/
inductive SameExceptLeading : {p q : Rank} → Shape p → Shape q → Prop
  | leaf (m n : Nat) : SameExceptLeading (.leaf m) (.leaf n)
  | prod {p p' q : Rank} {l : Shape p} {l' : Shape p'} (r : Shape q) :
      SameExceptLeading l l' → SameExceptLeading (.prod l r) (.prod l' r)

/-- Structural decision procedure for `SameExceptLeading`. -/
def decSameExceptLeading : {p q : Rank} → (s : Shape p) → (t : Shape q) →
    Decidable (SameExceptLeading s t)
  | _, _, .leaf m, .leaf n => isTrue (.leaf m n)
  | _, _, .prod (right := q₁) l r, .prod (right := q₂) l' r' =>
    if hq : q₁ = q₂ then by
      subst hq
      exact match HTuple.decEq r r' with
        | isTrue hr => by
          subst hr
          exact match decSameExceptLeading l l' with
            | isTrue h => isTrue (.prod r h)
            | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
        | isFalse h => isFalse (by intro h'; cases h'; exact h rfl)
    else isFalse (by intro h'; cases h'; exact hq rfl)
  | _, _, .unit, .unit => isFalse (by intro h; cases h)
  | _, _, .unit, .leaf _ => isFalse (by intro h; cases h)
  | _, _, .unit, .prod _ _ => isFalse (by intro h; cases h)
  | _, _, .leaf _, .unit => isFalse (by intro h; cases h)
  | _, _, .leaf _, .prod _ _ => isFalse (by intro h; cases h)
  | _, _, .prod _ _, .unit => isFalse (by intro h; cases h)
  | _, _, .prod _ _, .leaf _ => isFalse (by intro h; cases h)

instance {p q : Rank} (s : Shape p) (t : Shape q) : Decidable (SameExceptLeading s t) :=
  decSameExceptLeading s t

theorem SameExceptLeading.rank_eq {p q : Rank} {s : Shape p} {t : Shape q}
    (h : SameExceptLeading s t) : p = q := by
  induction h with
  | leaf => rfl
  | prod r _ ih => rw [ih]

/-- The profile has a leading axis, that is, its leftmost leaf is not `unit`. Only the shape of a
unit leading factor has no axis size to read. -/
def HasLeadingAxis : Rank → Prop
  | .unit => False
  | .leaf => True
  | .prod l _ => HasLeadingAxis l

theorem leading_withLeading {r : Rank} (hr : HasLeadingAxis r) (s : Shape r) (n : Nat) :
    (s.withLeading n).leading = n := by
  induction s with
  | unit => exact hr.elim
  | leaf => rfl
  | prod l r ihl _ => exact ihl hr

/-- Appending along the leading axis adds the numbers of elements. -/
theorem numel_withLeading_leading_add {p q : Rank} {s : Shape p} {s' : Shape q}
    (h : SameExceptLeading s s') :
    (s.withLeading (s.leading + s'.leading)).numel = s.numel + s'.numel := by
  induction h with
  | leaf m n => rfl
  | prod r _ ih =>
    simp only [withLeading, leading, HTuple.numel, ih, Nat.add_mul]

end Shape

end Tensor
end NumLean
