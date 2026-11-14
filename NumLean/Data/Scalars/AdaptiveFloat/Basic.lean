module

public import NumLean.Data.Buffer
public import NumLean.Rounding.Internal.IEEE.ErrorFree
public import NumLean.Rounding.Internal.IEEE.OfBits
@[expose] public section

/-!
# Adaptive-precision floats (Shewchuk's floating-point expansions)

An `AdaptiveFloat F` is an unevaluated sum of floats `c₀ + c₁ + ⋯ + c_{m-1}` of `F`, stored packed
in a `Buffer F`. It carries as many bits as its components need; the exact value is the sum of
the components (`eval`), as in *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates* (Shewchuk, 1997, §2.4).

The invariant is not bundled in the type: components are finite, in increasing magnitude, with
zeros eliminated, and each one is a multiple of some `2 ^ k` with the previous one below `2 ^ k`.
This is `AdaptiveFloat.Nonoverlapping`, the predicate `Rounding.Nonoverlapping` of the real
values of the components. It gives the sign theorem: the sign of the sum is the sign of the last
component, and the sum is `0` iff there are no components.

Generic in `[ROps F] [IEEEBinary F]`, so it holds for `Float64` and `Float32` alike. `AdaptiveFloat F`
has `+ - *` and the other scalar instances through `Scalar.lean`, but no `ROps` and no lawful
ring: the operations are exact only on values satisfying `Within`.

* `toList`, `values`: the specification views of the components (never used at run time).
* `eval`, `magSum`: the exact sum and the sum of magnitudes.
* `evalRat`: `eval` as a rational, slow, for tests and cold paths.
* `ofFloat a`: the one-component value, or the empty one when `a` is zero (`-0` too).
-/

namespace NumLean

open IEEEBinary

/-- An unevaluated sum of floats, packed. The invariant is `AdaptiveFloat.Nonoverlapping`. -/
structure AdaptiveFloat (F : Type) {n : ℕ} [ByteRepr F n] [NeZero n] where
  /-- The components, in increasing magnitude when the value is nonoverlapping. -/
  comps : Buffer F

namespace AdaptiveFloat

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n]

/-- The value with no components, `0`. -/
@[inline] def empty : AdaptiveFloat F := ⟨Buffer.emptyWithCapacity 0⟩

instance : Inhabited (AdaptiveFloat F) := ⟨empty⟩

/-- The number of components. -/
@[inline] def size (e : AdaptiveFloat F) : ℕ := e.comps.size

/-- The components as a list: the specification view, never used at run time. -/
def toList (e : AdaptiveFloat F) : List F := e.comps.toArray.toList

@[simp] theorem toList_empty : (empty : AdaptiveFloat F).toList = [] := by
  simp [empty, toList]

@[simp] theorem size_empty : (empty : AdaptiveFloat F).size = 0 := by
  simp [size, empty]

section Real

variable [ROps F] [IEEEBinary F]

/-- The real values of the components. -/
noncomputable def values (e : AdaptiveFloat F) : List ℝ := e.toList.map toReal

/-- The exact value: the sum of the components. -/
noncomputable def eval (e : AdaptiveFloat F) : ℝ := e.values.sum

/-- The sum of the magnitudes of the components. -/
noncomputable def magSum (e : AdaptiveFloat F) : ℝ := Rounding.magSum e.values

/-- The components are nonzero, in increasing magnitude, each one on a grid above the previous
one (`Rounding.Nonoverlapping` of the real values). -/
def Nonoverlapping (e : AdaptiveFloat F) : Prop := Rounding.Nonoverlapping e.values

/-- The exact value as a rational. Slow (rational arithmetic): for tests and cold paths. -/
def evalRat (e : AdaptiveFloat F) : ℚ := (e.toList.map IEEEBinary.toRat).sum

theorem cast_evalRat (e : AdaptiveFloat F) : ((e.evalRat : ℚ) : ℝ) = e.eval := by
  unfold evalRat eval values
  induction e.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih, IEEEBinary.cast_toRat]

/-- The run-time zero test; `-0` counts as zero. `IEEEBinary` has laws for `<` and none for `==`. -/
@[inline] def isNonzero (x : F) : Bool := decide (x < 0) || decide (0 < x)

theorem isNonzero_iff {x : F} (hx : ROps.IsFinite x) : isNonzero x = true ↔ toReal x ≠ 0 := by
  simp only [isNonzero, Bool.or_eq_true, decide_eq_true_eq]
  rw [lt_iff_toReal_lt hx isFinite_zero, lt_iff_toReal_lt isFinite_zero hx, toReal_zero]
  exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => h.lt_or_gt⟩

theorem toReal_eq_zero_of_not_isNonzero {x : F} (hx : ROps.IsFinite x)
    (h : ¬ isNonzero x = true) : toReal x = 0 :=
  by_contra fun h0 => h ((isNonzero_iff hx).2 h0)

/-- The value with the single component `a` if `a` is nonzero, and the empty one otherwise. -/
@[inline] def ofFloat (a : F) : AdaptiveFloat F :=
  if isNonzero a then ⟨(Buffer.emptyWithCapacity 1).push a⟩ else empty

theorem Nonoverlapping.isFinite {e : AdaptiveFloat F} (he : e.Nonoverlapping) {x : F}
    (hx : x ∈ e.toList) : ROps.IsFinite x :=
  isFinite_of_toReal_ne_zero (he.ne_zero _ (List.mem_map_of_mem hx))

@[simp] theorem values_empty : (empty : AdaptiveFloat F).values = [] := by
  simp [values]

@[simp] theorem eval_empty : (empty : AdaptiveFloat F).eval = 0 := by
  simp [eval]

@[simp] theorem magSum_empty : (empty : AdaptiveFloat F).magSum = 0 := by
  simp [magSum]

theorem nonoverlapping_empty : (empty : AdaptiveFloat F).Nonoverlapping := by
  simpa [Nonoverlapping, values] using Rounding.Nonoverlapping.nil

omit [IEEEBinary F] in
theorem toList_ofFloat (a : F) :
    (ofFloat a).toList = if isNonzero a then [a] else [] := by
  unfold ofFloat
  split_ifs <;> simp [toList, empty, Buffer.toArray_push]

theorem eval_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).eval = toReal a := by
  unfold eval values
  rw [toList_ofFloat]
  by_cases h : isNonzero a = true
  · simp [h]
  · simp [h, toReal_eq_zero_of_not_isNonzero ha h]

theorem nonoverlapping_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).Nonoverlapping := by
  unfold Nonoverlapping values
  rw [toList_ofFloat]
  by_cases h : isNonzero a = true
  · simpa [h] using Rounding.Nonoverlapping.singleton ((isNonzero_iff ha).1 h)
  · simpa [h] using Rounding.Nonoverlapping.nil

end Real

end AdaptiveFloat

end NumLean
