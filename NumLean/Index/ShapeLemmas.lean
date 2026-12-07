/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Shape

/-!
# Lemmas on shapes

The `Decidable (Shape.SameExceptLeading s t)` instance and the lemmas on the leading axis of a
shape: `SameExceptLeading.rank_eq`, `leading_withLeading`, `numel_withLeading_leading_add`. It serves
`NumLean/Index/Shape.lean`.
-/

@[expose] public section

namespace NumLean
namespace Tensor

namespace Shape

instance {p q : Rank} (s : Shape p) (t : Shape q) : Decidable (SameExceptLeading s t) :=
  decSameExceptLeading s t

theorem SameExceptLeading.rank_eq {p q : Rank} {s : Shape p} {t : Shape q}
    (h : SameExceptLeading s t) : p = q := by
  induction h with
  | leaf => rfl
  | prod r _ ih => rw [ih]

theorem Lemmas.leading_withLeading {r : Rank} (hr : HasLeadingAxis r) (s : Shape r) (n : Nat) :
    (s.withLeading n).leading = n := by
  induction s with
  | unit => exact hr.elim
  | leaf => rfl
  | prod l r ihl _ => exact ihl hr

open NumLean.Tensor.Shape.Lemmas

/-- Appending along the leading axis adds the numbers of elements. -/
theorem Lemmas.numel_withLeading_leading_add {p q : Rank} {s : Shape p} {s' : Shape q}
    (h : SameExceptLeading s s') :
    (s.withLeading (s.leading + s'.leading)).numel = s.numel + s'.numel := by
  induction h with
  | leaf m n => rfl
  | prod r _ ih =>
    simp only [withLeading, leading, HTuple.numel, ih, Nat.add_mul]

end Shape

end Tensor
end NumLean
