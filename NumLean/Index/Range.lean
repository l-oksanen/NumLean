module

public import NumLean.Index.HTuple

@[expose] public section

/-!
# Ranges of hierarchical tuples

For a shape `s : HTuple Nat p`, the rectangle `0...s`:
* `numel` (the number of its elements), with its run-time body `numelImpl` and `@[csimp]` lemma
  `numel_eq_numelImpl` (they stay with `numel` so that every module compiling `numel` sees it),
* `rowMajorStride`, `rowMajorIndex`, `rowMajorUnflatten` and the column-major
  `colMajorStride`, `colMajorIndex`, `colMajorUnflatten`.

The simp lemmas of `numel` and the identities `rowMajorIndex_eq_dot_rowMajorStride`,
`colMajorIndex_eq_dot_colMajorStride` are in `NumLean/Index/RangeLemmas.lean`. The bijection proofs of
the row- and column-major index will be in `NumLean/Index/Internal/RowMajor.lean`.
-/

namespace NumLean

namespace HTuple

/-- Number of elements in the bounded rectangle `0...shape`. -/
@[inline] def numel {p : Profile} : HTuple Nat p → Nat
  | .unit => 1
  | .leaf n => n
  | .prod l r => l.numel * r.numel

/-- `numel` again, as a separate recursive copy: the fallback of `numelImpl`, which may not call
`numel` itself (the `csimp` replaces `numel` by `numelImpl`). -/
def numelRec {p : Profile} : HTuple Nat p → Nat
  | .unit => 1
  | .leaf n => n
  | .prod l r => l.numelRec * r.numelRec

theorem numelRec_eq_numel {p : Profile} (s : HTuple Nat p) : s.numelRec = s.numel := by
  induction s with
  | unit => rfl
  | leaf n => rfl
  | prod l r hl hr => simp only [numelRec, numel, hl, hr]

/-- Run-time body of `numel` (by `numel_eq_numelImpl`, `@[csimp]`): non-recursive at ranks 1 and 2,
so that `numel` of a literal shape `h(n)` or `h(m, n)` folds to a literal at compile time; the
recursive `numel` is never inlined, and a literal shape left a call of it in a `_closed` constant
(an element offset `i * numel s` of a tensor of small tensors). Other profiles run `numelRec`.

`inline_if_reduce`, not `inline`: it is inlined only where the profile is a constructor (a literal
shape), so at a symbolic shape `numel s` stays one call; inlined there, its case tree would sit at
the top of every instance whose type mentions `numel s` (e.g. the length of
`HasFlatRepr (SmallTensor R s) Ks s.numel`) and stop the compiler from inlining the instance's
projections. -/
@[inline_if_reduce] def numelImpl {p : Profile} (s : HTuple Nat p) : Nat :=
  match p, s with
  | .leaf, .leaf n => n
  | .prod .leaf .leaf, .prod (.leaf m) (.leaf n) => m * n
  | .unit, s | .prod .unit _, s | .prod (.prod _ _) _, s | .prod .leaf .unit, s
  | .prod .leaf (.prod _ _), s => s.numelRec

@[csimp] theorem numel_eq_numelImpl : @numel = @numelImpl := by
  funext p s
  match p, s with
  | .leaf, .leaf _ => rfl
  | .prod .leaf .leaf, .prod (.leaf _) (.leaf _) => rfl
  | .unit, s | .prod .unit _, s | .prod (.prod _ _) _, s | .prod .leaf .unit, s
  | .prod .leaf (.prod _ _), s => exact (numelRec_eq_numel s).symm

/-- Row-major stride for `0...shape`, with the rightmost coordinate innermost. -/
@[inline] def rowMajorStride {p : Profile} (shape : HTuple Nat p) : HTuple Nat p :=
  match p, shape with
  | .unit, .unit => .unit
  | .leaf, .leaf _ => .leaf 1
  | .prod _ _, .prod l r => .prod ((rowMajorStride l).map (fun x => r.numel * x)) (rowMajorStride r)

/-- Row-major index inside `0...shape`, with the rightmost coordinate innermost. -/
@[inline] def rowMajorIndex {p : Profile} (x : HTuple Nat p) (shape : HTuple Nat p) : Nat :=
  match p, x, shape with
  | .unit, .unit, .unit => 0
  | .leaf, .leaf i, .leaf _ => i
  | .prod _ _, .prod il ir, .prod sl sr => rowMajorIndex ir sr + sr.numel * rowMajorIndex il sl

/-- Column-major stride for `0...shape`, with the leftmost coordinate innermost. -/
@[inline] def colMajorStride {p : Profile} (shape : HTuple Nat p) : HTuple Nat p :=
  match p, shape with
  | .unit, .unit => .unit
  | .leaf, .leaf _ => .leaf 1
  | .prod _ _, .prod l r => .prod (colMajorStride l) ((colMajorStride r).map (fun x => l.numel * x))

/-- Column-major index inside `0...shape`, with the leftmost coordinate innermost. -/
@[inline] def colMajorIndex {p : Profile} (x : HTuple Nat p) (shape : HTuple Nat p) : Nat :=
  match p, x, shape with
  | .unit, .unit, .unit => 0
  | .leaf, .leaf i, .leaf _ => i
  | .prod _ _, .prod il ir, .prod sl sr => colMajorIndex il sl + sl.numel * colMajorIndex ir sr

/-- Inverse of row-major indexing inside `0...shape`, with the rightmost coordinate innermost. -/
@[inline] def rowMajorUnflatten {p : Profile} (shape : HTuple Nat p) (i : Nat) : HTuple Nat p :=
  match p, shape with
  | .unit, .unit => .unit
  | .leaf, .leaf _ => .leaf i
  | .prod _ _, .prod l r =>
      .prod (rowMajorUnflatten l (i / r.numel)) (rowMajorUnflatten r (i % r.numel))

/-- Inverse of column-major indexing inside `0...shape`, with the leftmost coordinate innermost. -/
@[inline] def colMajorUnflatten {p : Profile} (shape : HTuple Nat p) (i : Nat) : HTuple Nat p :=
  match p, shape with
  | .unit, .unit => .unit
  | .leaf, .leaf _ => .leaf i
  | .prod _ _, .prod l r =>
      .prod (colMajorUnflatten l (i % l.numel)) (colMajorUnflatten r (i / l.numel))

end HTuple

end NumLean
