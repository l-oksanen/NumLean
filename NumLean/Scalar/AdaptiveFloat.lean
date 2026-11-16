module

public import NumLean.Scalar.Internal.AdaptiveFloat.Loops
/-!
# Adaptive-precision floats (Shewchuk's floating-point expansions)

Tier 1: the type and the operations a user calls. The basic lemmas are in
`Scalar/AdaptiveFloatLemmas.lean`.

An `AdaptiveFloat F` is an unevaluated sum of floats `c₀ + c₁ + ⋯ + c_{m-1}` of `F`, stored packed
in a `Buffer F`. It carries as many bits as its components need; the exact value is the sum of
the components (`eval`), as in *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates* (Shewchuk, 1997, §2.4).

The invariant is not bundled in the type: components are finite, in increasing magnitude, with
zeros eliminated, and each one is a multiple of some `2 ^ k` with the previous one below `2 ^ k`.
This is `AdaptiveFloat.Nonoverlapping`, the predicate `Rounding.Nonoverlapping` of the real
values of the components. It gives the sign theorem: the sign of the sum is the sign of the last
component, and the sum is `0` iff there are no components.

Generic in `[ROps F] [IEEEBinary F]`, so it holds for `Float64` and `Float32` alike. There is no
`ROps` and no lawful ring: the operations are exact only on values satisfying `Within`.

* `toList`, `values`: the specification views of the components (never used at run time).
* `eval`, `magSum`: the exact sum and the sum of magnitudes.
* `evalRat`: `eval` as a rational, slow, for tests and cold paths.
* `ofFloat a`: the one-component value, or the empty one when `a` is zero (`-0` too).
* `sign e`: the sign of the last component, one read; the sign of `eval e` for a nonoverlapping `e`.
* `isNonoverlapping e`: decides `Nonoverlapping` in rational arithmetic; slow, for tests.
* `grow e b`: Grow-Expansion (Shewchuk 1997, §2.4, Theorem 10), `e + b` with one `twoSum` per
  component, zero errors dropped. Exact and nonoverlapping under `GrowMargin e b`; the magnitude
  sum grows by at most `growFactor F`.
* `foldComps g init e`: the left fold over the components, the one run-time loop that reads them.
* `sum`, `neg`, `sub`: `sum e f` grows every component of `f` into `e`, `neg` negates every
  component (in place when the buffer is not shared), `sub e f = sum e (neg f)`.
* `scale e b`: `twoProd` of every component with `b`, both parts grown into an accumulator;
  `mul e f` sums `scale e y` over the components `y` of `f`.

Run-time code: `grow`, `sign`, `sum`, `neg`, `sub`, `scale`, `mul`; their loops are in
`Scalar/Internal/AdaptiveFloat/Loops.lean` and compile to loops over packed floats with no boxing
(`Tests/IR/AdaptiveFloatIR.lean`). Slow checks, for tests and cold paths: `evalRat`,
`isNonoverlapping`.

Where the rest is:

* `Scalar/AdaptiveFloatLemmas.lean`: the basic lemmas (`eval_ofFloat`, `cast_evalRat`, …). The
  characterizations `toList_grow` and `foldComps_eq_foldl` are here, next to their definitions.
* `Scalar/AdaptiveFloatSpec.lean`: the specification statements: `grow_spec` (exact, keeps
  `Nonoverlapping`), `size_grow_le`, `onGrid_grow`, `magSum_grow_le` (the magnitude grows by at
  most `growFactor F`); `sign_eq_sign_eval`, `eval_eq_zero_iff`; `isNonoverlapping_iff`; and the
  graded exactness theorems `sum_spec`, `neg_spec`, `sub_spec`, `scale_spec`, `mul_spec`.
* `Scalar/AdaptiveFloat/`: the side conditions, `Within` (with `ProductExact`, `FitsMargin`,
  `GrowBudget`) and `InputRange`.
* `Scalar/AdaptiveFloat/Instances.lean`: the scalar instances (`0 1 + - *`, `ToReal`, `RingOps`).
* `Scalar/Internal/AdaptiveFloat/`: the loops (`Loops.lean`) and the proofs of the specification
  statements (`Grow`, `Sign`, `Sum`, `Mul`), as namesakes in `NumLean.Internal.AdaptiveFloat`.
* `SmallTensor/Internal/Scalars/AdaptiveFloat.lean`, `SmallTensor/Internal/AdaptiveFloatDet.lean`,
  `SmallTensor/DetLemmas.lean`: the `SmallTensorOps` instance, the Laplace induction and the exact
  determinant and permanent theorems.
-/

@[expose] public section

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

/-- The value with the single component `a` if `a` is nonzero, and the empty one otherwise. -/
@[inline] def ofFloat (a : F) : AdaptiveFloat F :=
  if isNonzero a then ⟨(Buffer.emptyWithCapacity 1).push a⟩ else empty

end Real

/-! ### `sign` -/

section Sign

variable [ROps F]

/-- The sign of the last component, `0` if there is none: the sign of the value when the
components are nonoverlapping (`sign_eq_sign_eval`). -/
@[inline] def sign (e : AdaptiveFloat F) : SignType :=
  if h : 0 < e.comps.size then signOf (e.comps.get (e.comps.size - 1) (by omega)) else 0

end Sign

section Ops

variable [ROps F] [IEEEBinary F]

/-! ### `isNonoverlapping` -/

/-- The check of `Nonoverlapping` on the exact rational values of the components: all nonzero,
and each one on the grid `2 ^ (Int.log 2 |previous| + 1)`. Slow: for tests and cold paths. -/
def isNonoverlapping (e : AdaptiveFloat F) : Bool :=
  let l := e.toList.map IEEEBinary.toRat
  l.all (fun x => decide (x ≠ 0)) &&
    decide (l.IsChain fun x y => x ≠ 0 ∧ (y / 2 ^ (Int.log 2 |x| + 1)).den = 1)

/-! ### `grow` and `foldComps` -/

/-- `grow` with the bound `e.comps.size < USize.size` checked: the verified loop. Otherwise (no
allocation holds that many components) the spec fallback. -/
@[inline] def growCore (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  if hm : e.comps.size < USize.size then
    ⟨grow.loop e.comps (USize.ofNatLT _ hm) (USize.toNat_ofNatLT ..) 0 b
      (Buffer.emptyWithCapacity (e.comps.size + 1))⟩
  else
    ⟨Buffer.ofArray (growList b e.toList).toArray⟩

/-- Run-time body of `grow`, attached with `@[implemented_by]`: the same loop with the bound
`e.comps.size.toUSize`. Sound because a buffer has fewer than `USize.size` elements (its bytes
fit in memory), so `toUSize` does not wrap, and `lcProof` is the equation `mu.toNat = e.size`
that the spec branch of `growCore` has checked. -/
@[inline] unsafe def growImpl (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  ⟨grow.loop e.comps e.comps.size.toUSize lcProof 0 b
    (Buffer.emptyWithCapacity (e.comps.size + 1))⟩

/-- **Grow-Expansion** (Shewchuk 1997, §2.4): `e + b` with one `twoSum` per component, zero
errors dropped. Only the run-time bound `mu` is outside the proof: the loop itself is the verified
one (`toList_grow`). -/
@[implemented_by growImpl] def grow (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  growCore e b

omit [IEEEBinary F] in
/-- The components of `grow e b` are `growList b` of those of `e`, for all `e` and `b`. -/
theorem toList_grow (e : AdaptiveFloat F) (b : F) : (grow e b).toList = growList b e.toList := by
  unfold grow growCore
  split_ifs with hm
  · simp only [toList]
    rw [toList_grow_loop]
    simp
  · simp [toList]

/-! ### `foldComps`: the run-time loop over the components -/

section FoldComps

omit [ROps F] [IEEEBinary F]

variable {β : Type}

/-- `foldComps` with the bound `e.comps.size < USize.size` checked: the verified loop. Otherwise
(no allocation holds that many components) the spec fallback. -/
@[inline] def foldCompsCore (g : β → F → β) (init : β) (e : AdaptiveFloat F) : β :=
  if hm : e.comps.size < USize.size then
    foldComps.loop g e.comps (USize.ofNatLT _ hm) (USize.toNat_ofNatLT ..) 0 init
  else
    e.toList.foldl g init

/-- Run-time body of `foldComps`, attached with `@[implemented_by]`: the same loop with the bound
`e.comps.size.toUSize`. Sound for the reason given at `growImpl`: a buffer has fewer than
`USize.size` elements, and `lcProof` is the equation `mu.toNat = e.size` that the spec branch of
`foldCompsCore` has checked. -/
@[inline] unsafe def foldCompsImpl (g : β → F → β) (init : β) (e : AdaptiveFloat F) : β :=
  foldComps.loop g e.comps e.comps.size.toUSize lcProof 0 init

/-- The left fold of `g` over the components of `e`, in order, without converting the payload to a
list or an array. The one run-time loop that the operations of `AdaptiveFloat` use to read all
components (`foldComps_eq_foldl`). -/
@[implemented_by foldCompsImpl] def foldComps (g : β → F → β) (init : β) (e : AdaptiveFloat F) :
    β :=
  foldCompsCore g init e

/-- `foldComps` is the left fold over `toList`, for all arguments. -/
theorem foldComps_eq_foldl (g : β → F → β) (init : β) (e : AdaptiveFloat F) :
    foldComps g init e = e.toList.foldl g init := by
  unfold foldComps foldCompsCore
  split_ifs with hm
  · rw [foldComps_loop_eq]
    simp [toList]
  · rfl

end FoldComps

/-- No overflow in `grow e b`: twice the bound is at most `maxFinite F`. -/
def GrowMargin (e : AdaptiveFloat F) (b : F) : Prop :=
  2 * growBound b e.toList ≤ maxFinite F

/-- The growth factor of the magnitude sum in `grow`: `1 + 2 ^ (3 - p) = 1 + 8 u`. -/
noncomputable abbrev growFactor (F : Type) [ROps F] [IEEEBinary F] : ℝ :=
  1 + 2 ^ (3 - (precision F : ℤ))

/-! ### `sum`, `neg`, `sub` -/

/-- The sum of two values: `grow` each component of `f` into `e`.

The fast path `sum empty f = f` exists because the `unrolledAltSum` loop at `n ≥ 17` starts with
`0 + f 0`: without it the first term would be copied component by component. -/
@[inline] def sum (e f : AdaptiveFloat F) : AdaptiveFloat F :=
  if e.size = 0 then f else foldComps grow e f

/-- The negation: every component negated, in place when the buffer is not shared. -/
@[inline] def neg (e : AdaptiveFloat F) : AdaptiveFloat F :=
  ⟨Buffer.mapInPlace (fun x => -x) e.comps⟩

/-- The difference: `e` plus the negation of `f`. -/
@[inline] def sub (e f : AdaptiveFloat F) : AdaptiveFloat F := sum e (neg f)

/-! ### `scale`, `mul` -/

/-- `e * b`: `twoProd` of every component with `b`, both parts grown into the accumulator. -/
@[inline] def scale (e : AdaptiveFloat F) (b : F) : AdaptiveFloat F :=
  foldComps (fun acc x =>
    let st := IEEEBinary.twoProd x b
    grow (grow acc st.1) st.2) empty e

/-- The product `e * f`: for every component `y` of `f`, `scale e y` is summed into the accumulator.

Each component of `f` costs at most `4 * e.size` calls of `grow` (`2 * e.size` in `scale`, at most
`2 * e.size` in `sum`), so `mul` makes at most `4 * e.size * f.size` calls; `mul_spec` budgets one
more for the split of a product. -/
@[inline] def mul (e f : AdaptiveFloat F) : AdaptiveFloat F :=
  foldComps (fun acc y => sum acc (scale e y)) empty f

end Ops

end AdaptiveFloat

end NumLean
