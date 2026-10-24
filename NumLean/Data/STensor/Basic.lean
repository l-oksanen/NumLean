module

public import NumLean.Data.FinHTuple.Basic
public import NumLean.Data.Tensor.Shape

/-!
# Small tensors `STensor R s`

`STensor R s` is the small tensor of scalars `R` and shape `s`, in the representation that the
scalar's family `STensorOps R Rs` chooses for the shape. The class carries only storage: `get`,
`ofFn`, `const` and their three laws.

The API is the wrappers `STensor.get` and `STensor.ofFn`, whose signatures mention `STensor R s`:
with the bare fields the scalar `R` is not determined by the argument (`STensor R s` unfolds to
`Rs s`, and `Rs` is an `outParam` of `R`, not the other way round), so
`STensorOps.ofFn fun i => …` has a stuck instance problem. The wrappers unify `STensor R s` with
the argument's type first, which assigns `R`.
-/

@[expose] public section

namespace NumLean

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
class STensorOps (R : Type) (Rs : outParam ({r : Rank} → Shape r → Type)) where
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

A plain `def`, neither `abbrev` nor `@[reducible]`: instance search must key on `STensor`, so that
the instances declared on `STensor R s` are found at a variable shape `s`. With a reducible
definition the key unfolds to the family `Rs s`, a stuck application, and those instances were
not found (PR #11). -/
def STensor (R : Type) {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank}
    (s : Shape r) : Type :=
  Rs s

namespace FinHTuple

/-- The multi-index `h(i)` of a vector. Built directly from `HTuple.leaf`, not through an `Equiv`,
so it folds at literal indices. -/
@[inline] def ix1 {n : Nat} (i : Fin n) : FinHTuple h(n) :=
  ⟨.leaf i.val, HTuple.elementwiseLT_leaf.2 i.2⟩

/-- The multi-index `h(i, j)` of a matrix. -/
@[inline] def ix2 {m n : Nat} (i : Fin m) (j : Fin n) : FinHTuple h(m, n) :=
  (ix1 i).prod (ix1 j)

end FinHTuple

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {r : Rank} {s : Shape r}

/-- The component of `x` at the multi-index `i`. -/
@[inline] def get (x : STensor R s) (i : FinHTuple s) : R :=
  STensorOps.get x i

/-- The small tensor with components `f i`. -/
@[inline] def ofFn (f : FinHTuple s → R) : STensor R s :=
  STensorOps.ofFn f

/-- The small tensor with every component `c`. Use this, not `ofFn fun _ => c`, for a constant:
at the covered shapes of a generated family the latter does not compile. -/
@[inline] def const (c : R) : STensor R s :=
  STensorOps.const c

@[simp] theorem get_ofFn (f : FinHTuple s → R) (i : FinHTuple s) :
    (ofFn f : STensor R s).get i = f i :=
  STensorOps.get_ofFn f i

@[simp] theorem ofFn_get (x : STensor R s) : ofFn x.get = x :=
  STensorOps.ofFn_get x

@[simp] theorem get_const (c : R) (i : FinHTuple s) : (const c : STensor R s).get i = c :=
  STensorOps.get_const c i

@[ext] theorem ext {x y : STensor R s} (h : ∀ i, x.get i = y.get i) : x = y := by
  rw [← ofFn_get x, ← ofFn_get y]
  congr 1
  funext i
  exact h i

end STensor

end NumLean
