/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.FinHTuple
public import NumLean.Index.FinHTupleLemmas
public import NumLean.Loop
public import NumLean.Index.Shape
public import NumLean.Index.ShapeLemmas
public import NumLean.Index.Internal.Pretty

/-!
# Small tensors `SmallTensor R s`

`SmallTensor R s` is the small tensor of scalars `R` and shape `s`, in the representation that the
scalar's family `SmallTensorOps R Rs` chooses for the shape. The class carries only storage: `get`,
`ofFn`, `const` and their three laws.

The API is the wrappers `SmallTensor.get` and `SmallTensor.ofFn`, whose signatures mention `SmallTensor R s`:
with the bare fields the scalar `R` is not determined by the argument (`SmallTensor R s` unfolds to
`Rs s`, and `Rs` is an `outParam` of `R`, not the other way round), so
`SmallTensorOps.ofFn fun i => …` has a stuck instance problem. The wrappers unify `SmallTensor R s` with
the argument's type first, which assigns `R`.

`const` is a field, and not `ofFn fun _ => c`, because the generated `ofFn` applies its component function
under an `inline` marker, which the compiler rejects once the function is a constant (see `Ops.lean`). The
laws are default proofs `by intros; rfl`, as for the other `XOps` classes: they hold for floats. There is
no generic instance of `SmallTensorOps` for every scalar: `Rs` is an `outParam` of `R`, so the family is a
function of the scalar and each scalar has its own instance. Generic code needs only
`{Rs} [SmallTensorOps R Rs]` and the scalar classes it uses.

Using it in hot code:

* Mark generic kernels `@[inline]`, so that they are compiled at the literal shapes of the caller: without
  it the specialization keeps the dimensions as parameters and the dimension-generic sum is compiled
  (`axpyMv` in `Tests/SmallTensor/LinAlgExit.lean`).
* Write loops with a `SmallTensor` accumulator, as a tail-recursive function or `Fin.foldl`, the accumulator
  starting at `0` and updated as `acc + c • v`: when it is unshared the compiler updates it in place, and
  the only allocation is on the shared path.
* A value passed to a non-inlined recursive function is boxed once per call: pass its components and rebuild
  the value with `⊞` inside.
* Use `const c` (or `⊞ _ => c`, or `0`) for fills, never `ofFn fun _ => c`; a constant summand in
  `unrolledSum` is unsupported for the same reason (`n • c` instead).
* Annotate the binders of sums, `unrolledSum fun (j : Fin n) => A[i, j] * v[j]`: otherwise `n` is
  undetermined and `x[i]` does not elaborate.
* Write `SmallTensor.dot` (or `x.dot y`) where `NumLean.Tensor` is open: the unqualified `dot` is
  ambiguous with `Tensor.dot` when the arguments are not typed.

The instances of `SmallTensor` that a reader should know, each in its file:

* `GetElem` by `FinHTuple s`, and at ranks 1 and 2 by `Fin` and `Nat` indices (here);
* `SmallTensorOps` per scalar: `ℝ`, `ℚ`, `Float64`, `Float32`, `AdaptiveFloat F` (`Scalars.lean`);
* `Zero`, `Add`, `Sub`, `Neg`, `SMul R`, `HasFlatRepr` and `HasDefaultFlatRepr` (`Operations.lean`);
* `AddCommGroup` and `Module R` (`Module.lean`);
* `Inner R` and `RNorm` on vectors (`LinAlg.lean`).

The type is written `R^⟦m, n⟧` (`SmallTensor R h(m, n)`, the counterpart of `Tensor`'s `R^[m, n]`), and
printed that way. The theorems are in `SmallTensor/BasicLemmas.lean`, in the namespace
`SmallTensor.Lemmas` (`SmallTensor.Lemmas.getElem_ofFn`, `SmallTensor.Lemmas.ext`, …), so that `x.`
completion offers the functions only.
-/

@[expose] public section

namespace NumLean

open Tensor

open Tensor

/-- A scalar type `R` and its family `Rs` of small-tensor representations, one type per shape.

`const` is the small tensor with every component `c`. It is a field and not `ofFn fun _ => c`
because the generated `ofFn` applies the component function under an `inline` marker, which the
compiler rejects once the function is a constant (the lambda reduces to a parameter): every
broadcast and fill goes through `const`, which the generator emits as the structure constructor on
`c` repeated, with no component function.

The laws `get_ofFn`, `ofFn_get` and `get_const` are storage laws that hold for floats too, so they
are fields (default proofs `by intros; rfl`, as in `ArrayType`, which has no `LawfulArrayType`).
Nothing else belongs here: no `sum`, no fold. -/
class SmallTensorOps (R : Type) (Rs : outParam ({r : Rank} → Shape r → Type)) where
  /-- The component at a multi-index. -/
  get : {r : Rank} → {s : Shape r} → Rs s → FinHTuple s → R
  /-- The small tensor with the given components. -/
  ofFn : {r : Rank} → {s : Shape r} → (FinHTuple s → R) → Rs s
  /-- The small tensor with every component `c`. -/
  const : {r : Rank} → {s : Shape r} → R → Rs s
  get_ofFn : ∀ {r : Rank} {s : Shape r} (f : FinHTuple s → R) (i : FinHTuple s),
    get (ofFn f) i = f i := by intros; rfl
  ofFn_get : ∀ {r : Rank} {s : Shape r} (x : Rs s), ofFn (get x) = x := by intros; rfl
  get_const : ∀ {r : Rank} {s : Shape r} (c : R) (i : FinHTuple s),
    get (const (s := s) c) i = c := by intros; rfl

/-- The small tensor of scalars `R` and shape `s`.

A plain `def`, neither `abbrev` nor `@[reducible]`: instance search must key on `SmallTensor`, so that
the instances declared on `SmallTensor R s` are found at a variable shape `s`. With a reducible
definition the key unfolds to the family `Rs s`, a stuck application, and those instances were
not found. -/
def SmallTensor (R : Type) {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank}
    (s : Shape r) : Type :=
  Rs s

/-- `R^⟦m, n⟧` is `SmallTensor R h(m, n)`, the small-tensor counterpart of `R^[m, n]`: the shape is
written as in `h(…)`, with nested groups in parentheses (`R^⟦(m, n), k⟧`). It binds like an exponent,
so `List ℝ^⟦n⟧` is `List (ℝ^⟦n⟧)`. `SmallTensor R h(…)` is printed this way. -/
macro:max R:term:max "^⟦" s:htuple_stx "⟧" : term => `(SmallTensor $R h($s))

open Lean PrettyPrinter in
/-- Print `SmallTensor R h(…)` as `R^⟦…⟧`. -/
@[app_unexpander SmallTensor] meta def unexpandSmallTensor : Unexpander
  | `($(_) $R h($s:htuple_stx)) => `($R^⟦$s⟧)
  | _ => throw ()

namespace FinHTuple

/-- The multi-index `h(i)` of a vector. Built directly from `HTuple.leaf`, not through an `Equiv`,
so it folds at literal indices. -/
@[inline] def ix1 {n : Nat} (i : Fin n) : FinHTuple h(n) :=
  ⟨.leaf i.val, HTuple.Lemmas.elementwiseLT_leaf.2 i.2⟩

/-- The multi-index `h(i, j)` of a matrix. -/
@[inline] def ix2 {m n : Nat} (i : Fin m) (j : Fin n) : FinHTuple h(m, n) :=
  (ix1 i).prod (ix1 j)

end FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}

/-- The component of `x` at the multi-index `i`. -/
@[inline] def get (x : SmallTensor R s) (i : FinHTuple s) : R :=
  SmallTensorOps.get x i

/-- The small tensor with components `f i`. -/
@[inline] def ofFn (f : FinHTuple s → R) : SmallTensor R s :=
  SmallTensorOps.ofFn f

/-- The small tensor with every component `c`. Use this, not `ofFn fun _ => c`, for a constant:
at the covered shapes of a generated family the latter does not compile. -/
@[inline] def const (c : R) : SmallTensor R s :=
  SmallTensorOps.const c

end SmallTensor

namespace SmallTensor

/-! ### Indexing

`x[i]` by a multi-index `FinHTuple s`, and at ranks 1 and 2 by `Fin` and `Nat` indices
(`x[i]`, `x[i, j]`); the bounds of `Nat` indices are proved by `get_elem_tactic`. -/

section GetElem

open FinHTuple

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs]

variable {m n : Nat}

instance {r : Rank} {s : Shape r} : GetElem (SmallTensor R s) (FinHTuple s) R (fun _ _ => True) where
  getElem x i _ := x.get i

instance : GetElem (R^⟦n⟧) (Fin n) R (fun _ _ => True) where
  getElem x i _ := x.get (ix1 i)

instance : GetElem (R^⟦n⟧) Nat R (fun _ i => i < n) where
  getElem x i h := x.get (ix1 ⟨i, h⟩)

instance : GetElem (R^⟦m, n⟧) (Fin m × Fin n) R (fun _ _ => True) where
  getElem x ij _ := x.get (ix2 ij.1 ij.2)

instance : GetElem (R^⟦m, n⟧) (Nat × Nat) R
    (fun _ ij => ij.1 < m ∧ ij.2 < n) where
  getElem x ij h := x.get (ix2 ⟨ij.1, h.1⟩ ⟨ij.2, h.2⟩)

end GetElem

end SmallTensor

end NumLean
