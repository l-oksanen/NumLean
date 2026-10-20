module

public import Init

/-!
# Fast float literals and `Nat` conversions

In Lean v4.34.1 `Float.ofScientific` (every float literal), `Float.ofNat` and `Nat.toFloat` (and the
`Float32` versions) are Lean code built on `Float.Model`, about 100 ns per call. The compiler does
not fold them, and closed-term extraction often fails to hoist a literal (e.g. when the literal's
`Bool` argument is shared with a loop condition, or after specialisation), so a literal in a loop
costs 100 ns per iteration.

This module changes compiled code only:

* `floatOfScientificFast` & co. are `@[reducible]` with core's definitions as their logical bodies,
  and `@[extern c inline]` at run time: core's exact fast path in C, with core's code (exported
  from here as `numlean_*_slow`) for the rare other cases. Results are bit-identical to core's
  (`Tests/FastLiterals.lean`). With literal arguments the C compiler folds them to constants.
* `@[csimp]` lemmas (all `rfl`) replace `Float.ofScientific`, `Float.ofNat`, `Nat.toFloat` and the
  `Float32` versions in code compiled after this module.
* High-priority `OfScientific`/`OfNat` instances make literals use them (core's instances inline
  their own compiled code, which `csimp` does not reach). They are equal to core's at instance
  transparency, so there is no diamond. A literal whose type is only fixed by defaulting (`#eval
  0.5`) still uses core's default instance.

The module imports only `Init` and is precompiled (`lakefile.lean`), so `#eval` finds the native
code, also in downstream packages.
-/

@[expose] public section

namespace NumLean.FastLiterals
/-- Core's `Float.ofScientific`, compiled before the `csimp` lemma below exists: the slow path of
`floatOfScientificFast` and the reference in tests. -/
@[export numlean_float_of_scientific_slow, noinline]
def floatOfScientificSlow (m : Nat) (s : Bool) (e : Nat) : Float := Float.ofScientific m s e

/-- `Float.ofScientific`, at run time core's fast path in inline C (`m < 2^53`, `e ≤ 22`: both `m` and
`10^e` are exact, so one IEEE division or multiplication is correctly rounded), with core's code
for the other cases. With literal arguments the C compiler folds it to a constant. -/
@[reducible, extern c inline "({ b_lean_obj_arg m_ = (#1); uint8_t s_ = (#2); b_lean_obj_arg e_ = (#3); extern double numlean_float_of_scientific_slow(lean_obj_arg, uint8_t, lean_obj_arg); static const double p10_[23] = {1e0,1e1,1e2,1e3,1e4,1e5,1e6,1e7,1e8,1e9,1e10,1e11,1e12,1e13,1e14,1e15,1e16,1e17,1e18,1e19,1e20,1e21,1e22}; (lean_is_scalar(m_) && lean_is_scalar(e_) && lean_unbox(m_) < 9007199254740992ULL && lean_unbox(e_) <= 22) ? (s_ ? (double)lean_unbox(m_) / p10_[lean_unbox(e_)] : (double)lean_unbox(m_) * p10_[lean_unbox(e_)]) : (lean_inc(m_), lean_inc(e_), numlean_float_of_scientific_slow(m_, s_, e_)); })"]
def floatOfScientificFast (m : @& Nat) (s : Bool) (e : @& Nat) : Float := Float.ofScientific m s e

@[csimp] theorem _root_.Float.ofScientific_eq_fast : @Float.ofScientific = @floatOfScientificFast := rfl

/-- Core's `Float.ofNat` (compiled before the `csimp` lemma): the slow path of `floatOfNatFast`. -/
@[export numlean_float_of_nat_slow, noinline]
def floatOfNatSlow (n : Nat) : Float := Float.ofNat n

/-- `Float.ofNat`, at run time `(double)n` for `n < 2^53` in inline C, core's code otherwise. -/
@[reducible, extern c inline "({ b_lean_obj_arg n_ = (#1); extern double numlean_float_of_nat_slow(lean_obj_arg); (lean_is_scalar(n_) && lean_unbox(n_) < 9007199254740992ULL) ? (double)lean_unbox(n_) : (lean_inc(n_), numlean_float_of_nat_slow(n_)); })"]
def floatOfNatFast (n : @& Nat) : Float := Float.ofNat n

@[csimp] theorem _root_.Float.ofNat_eq_fast : @Float.ofNat = @floatOfNatFast := rfl
@[csimp] theorem _root_.Nat.toFloat_eq_fast : @Nat.toFloat = @floatOfNatFast := rfl

instance (priority := high) instOfScientificFloatFast : OfScientific Float := ⟨floatOfScientificFast⟩
instance (priority := high) instOfNatFloatFast (n : Nat) : OfNat Float n := ⟨floatOfNatFast n⟩

/-! The instances agree with core's at instance transparency (no diamond). -/
example : (instOfScientificFloatFast : OfScientific Float) = instOfScientificFloat := by
  with_reducible_and_instances rfl
example (n : Nat) : (instOfNatFloatFast n : OfNat Float n) = instOfNatFloat := by
  with_reducible_and_instances rfl

/-! ### `Float32` (core's fast path: `m < 2^23`, `e ≤ 10`) -/

/-- Core's `Float32.ofScientific` (compiled before the `csimp` lemma). -/
@[export numlean_float32_of_scientific_slow, noinline]
def float32OfScientificSlow (m : Nat) (s : Bool) (e : Nat) : Float32 := Float32.ofScientific m s e

/-- `Float32.ofScientific`, at run time core's fast path in inline C (`m < 2^23`, `e ≤ 10`). -/
@[reducible, extern c inline "({ b_lean_obj_arg m_ = (#1); uint8_t s_ = (#2); b_lean_obj_arg e_ = (#3); extern float numlean_float32_of_scientific_slow(lean_obj_arg, uint8_t, lean_obj_arg); static const float p10f_[11] = {1e0f,1e1f,1e2f,1e3f,1e4f,1e5f,1e6f,1e7f,1e8f,1e9f,1e10f}; (lean_is_scalar(m_) && lean_is_scalar(e_) && lean_unbox(m_) < 8388608ULL && lean_unbox(e_) <= 10) ? (s_ ? (float)lean_unbox(m_) / p10f_[lean_unbox(e_)] : (float)lean_unbox(m_) * p10f_[lean_unbox(e_)]) : (lean_inc(m_), lean_inc(e_), numlean_float32_of_scientific_slow(m_, s_, e_)); })"]
def float32OfScientificFast (m : @& Nat) (s : Bool) (e : @& Nat) : Float32 := Float32.ofScientific m s e

@[csimp] theorem _root_.Float32.ofScientific_eq_fast : @Float32.ofScientific = @float32OfScientificFast := rfl

/-- Core's `Float32.ofNat` (compiled before the `csimp` lemma). -/
@[export numlean_float32_of_nat_slow, noinline]
def float32OfNatSlow (n : Nat) : Float32 := Float32.ofNat n

/-- `Float32.ofNat`, at run time `(float)n` for `n < 2^23` in inline C, core's code otherwise. -/
@[reducible, extern c inline "({ b_lean_obj_arg n_ = (#1); extern float numlean_float32_of_nat_slow(lean_obj_arg); (lean_is_scalar(n_) && lean_unbox(n_) < 8388608ULL) ? (float)lean_unbox(n_) : (lean_inc(n_), numlean_float32_of_nat_slow(n_)); })"]
def float32OfNatFast (n : @& Nat) : Float32 := Float32.ofNat n

@[csimp] theorem _root_.Float32.ofNat_eq_fast : @Float32.ofNat = @float32OfNatFast := rfl
@[csimp] theorem _root_.Nat.toFloat32_eq_fast : @Nat.toFloat32 = @float32OfNatFast := rfl

instance (priority := high) instOfScientificFloat32Fast : OfScientific Float32 := ⟨float32OfScientificFast⟩
instance (priority := high) instOfNatFloat32Fast (n : Nat) : OfNat Float32 n := ⟨float32OfNatFast n⟩

example : (instOfScientificFloat32Fast : OfScientific Float32) = instOfScientificFloat32 := by
  with_reducible_and_instances rfl
example (n : Nat) : (instOfNatFloat32Fast n : OfNat Float32 n) = instOfNatFloat32 := by
  with_reducible_and_instances rfl

end NumLean.FastLiterals
