/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init

/-!
# The elementary functions of `Float` and `Float32`, called and never computed by the C compiler

`Float.cos x` is an `opaque` of Lean whose compiled code is a call of `cos` of the C library. The C compiler knows
that function, and replaces the call where it can: clang computes `cosf(0.85f)` itself, in double precision and
rounded, and writes `x * x` for `pow(x, 2.0)`. Both have another last bit than the C library gives for some
arguments, so one term has two values, the one of a compiled constant and the one of the same function applied at run
time (from which `False` follows by `native_decide`). With `-fveclib=… -fno-math-errno` clang also calls a vector library,
with other last bits again, for a loop of calls and for neighbouring calls outside a loop (`⟨Float.exp x, Float.exp y⟩`).

Here every function has a twin with the same logical value (`@[csimp]`, by `rfl`), whose C passes each argument
and the result through an `asm` without instructions. The compiler knows nothing of the arguments, so what runs is the
call, and nothing of the result, so no vectoriser reaches the call from its uses and joins it with a neighbour. It costs
nothing: the numbers stay in their registers (`"x"`: SSE, as the flag `-mfma` of the package asks for x86-64), and a
loop with a call of the C library is not vectorised anyway. Literals and arithmetic on them are still folded:
IEEE arithmetic has one result.

The twins are used in code compiled after this module. A power `x ^ y` of floats is the instance of core, which holds
the compiled code of core, so `Scalar/Float64.lean` and `Scalar/Float32.lean` have instances of their own
(`instHomogeneousPowFloatCall`, …), equal to core's at the transparency of instances. `sqrt`, `fma`, `floor`, `ceil`,
`round`, `fabs` have one correct result and stay as they are. The kernels do the same in their own C
(`KernelLang.Dialect.hostElementary`).

**Trusted:** the C of a twin calls the function that the `extern` of core names. Tested in
`Tests/Scalar/ElementaryCalls.lean`.

The module imports only `Init` and is precompiled (`lakefile.lean`), so `#eval` finds the native code.
-/

@[expose] public section

namespace NumLean.ElementaryCalls

/-! ### `Float` -/

/-- `Float.sin`, the sine: the call of `sin`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_sin(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def sin64 (x : Float) : Float := Float.sin x
@[csimp] theorem sin64_eq : @Float.sin = @sin64 := rfl

/-- `Float.cos`, the cosine: the call of `cos`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_cos(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def cos64 (x : Float) : Float := Float.cos x
@[csimp] theorem cos64_eq : @Float.cos = @cos64 := rfl

/-- `Float.tan`, the tangent: the call of `tan`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_tan(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def tan64 (x : Float) : Float := Float.tan x
@[csimp] theorem tan64_eq : @Float.tan = @tan64 := rfl

/-- `Float.asin`, the arcsine: the call of `asin`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_asin(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def asin64 (x : Float) : Float := Float.asin x
@[csimp] theorem asin64_eq : @Float.asin = @asin64 := rfl

/-- `Float.acos`, the arccosine: the call of `acos`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_acos(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def acos64 (x : Float) : Float := Float.acos x
@[csimp] theorem acos64_eq : @Float.acos = @acos64 := rfl

/-- `Float.atan`, the arctangent: the call of `atan`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_atan(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def atan64 (x : Float) : Float := Float.atan x
@[csimp] theorem atan64_eq : @Float.atan = @atan64 := rfl

/-- `Float.sinh`, the hyperbolic sine: the call of `sinh`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_sinh(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def sinh64 (x : Float) : Float := Float.sinh x
@[csimp] theorem sinh64_eq : @Float.sinh = @sinh64 := rfl

/-- `Float.cosh`, the hyperbolic cosine: the call of `cosh`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_cosh(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def cosh64 (x : Float) : Float := Float.cosh x
@[csimp] theorem cosh64_eq : @Float.cosh = @cosh64 := rfl

/-- `Float.tanh`, the hyperbolic tangent: the call of `tanh`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_tanh(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def tanh64 (x : Float) : Float := Float.tanh x
@[csimp] theorem tanh64_eq : @Float.tanh = @tanh64 := rfl

/-- `Float.asinh`, the inverse hyperbolic sine: the call of `asinh`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_asinh(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def asinh64 (x : Float) : Float := Float.asinh x
@[csimp] theorem asinh64_eq : @Float.asinh = @asinh64 := rfl

/-- `Float.acosh`, the inverse hyperbolic cosine: the call of `acosh`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_acosh(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def acosh64 (x : Float) : Float := Float.acosh x
@[csimp] theorem acosh64_eq : @Float.acosh = @acosh64 := rfl

/-- `Float.atanh`, the inverse hyperbolic tangent: the call of `atanh`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_atanh(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def atanh64 (x : Float) : Float := Float.atanh x
@[csimp] theorem atanh64_eq : @Float.atanh = @atanh64 := rfl

/-- `Float.exp`, the exponential: the call of `exp`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_exp(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def exp64 (x : Float) : Float := Float.exp x
@[csimp] theorem exp64_eq : @Float.exp = @exp64 := rfl

/-- `Float.exp2`, the power of two: the call of `exp2`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_exp2(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def exp2_64 (x : Float) : Float := Float.exp2 x
@[csimp] theorem exp2_64_eq : @Float.exp2 = @exp2_64 := rfl

/-- `Float.log`, the natural logarithm: the call of `log`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_log(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def log64 (x : Float) : Float := Float.log x
@[csimp] theorem log64_eq : @Float.log = @log64 := rfl

/-- `Float.log2`, the logarithm to base 2: the call of `log2`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_log2(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def log2_64 (x : Float) : Float := Float.log2 x
@[csimp] theorem log2_64_eq : @Float.log2 = @log2_64 := rfl

/-- `Float.log10`, the logarithm to base 10: the call of `log10`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_log10(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def log10_64 (x : Float) : Float := Float.log10 x
@[csimp] theorem log10_64_eq : @Float.log10 = @log10_64 := rfl

/-- `Float.cbrt`, the cube root: the call of `cbrt`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; __asm__(\"\" : \"+x\"(a_)); double r_ = __builtin_cbrt(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def cbrt64 (x : Float) : Float := Float.cbrt x
@[csimp] theorem cbrt64_eq : @Float.cbrt = @cbrt64 := rfl

/-- `Float.atan2`, the angle of a point: the call of `atan2`, its arguments and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; double b_ = #2; __asm__(\"\" : \"+x\"(a_), \"+x\"(b_)); double r_ = __builtin_atan2(a_, b_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def atan2_64 (y x : Float) : Float := Float.atan2 y x
@[csimp] theorem atan2_64_eq : @Float.atan2 = @atan2_64 := rfl

/-- `Float.pow`, the power: the call of `pow`, its arguments and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ double a_ = #1; double b_ = #2; __asm__(\"\" : \"+x\"(a_), \"+x\"(b_)); double r_ = __builtin_pow(a_, b_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def pow64 (x y : Float) : Float := Float.pow x y
@[csimp] theorem pow64_eq : @Float.pow = @pow64 := rfl

/-! ### `Float32` -/

/-- `Float32.sin`, the sine: the call of `sinf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_sinf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def sin32 (x : Float32) : Float32 := Float32.sin x
@[csimp] theorem sin32_eq : @Float32.sin = @sin32 := rfl

/-- `Float32.cos`, the cosine: the call of `cosf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_cosf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def cos32 (x : Float32) : Float32 := Float32.cos x
@[csimp] theorem cos32_eq : @Float32.cos = @cos32 := rfl

/-- `Float32.tan`, the tangent: the call of `tanf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_tanf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def tan32 (x : Float32) : Float32 := Float32.tan x
@[csimp] theorem tan32_eq : @Float32.tan = @tan32 := rfl

/-- `Float32.asin`, the arcsine: the call of `asinf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_asinf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def asin32 (x : Float32) : Float32 := Float32.asin x
@[csimp] theorem asin32_eq : @Float32.asin = @asin32 := rfl

/-- `Float32.acos`, the arccosine: the call of `acosf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_acosf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def acos32 (x : Float32) : Float32 := Float32.acos x
@[csimp] theorem acos32_eq : @Float32.acos = @acos32 := rfl

/-- `Float32.atan`, the arctangent: the call of `atanf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_atanf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def atan32 (x : Float32) : Float32 := Float32.atan x
@[csimp] theorem atan32_eq : @Float32.atan = @atan32 := rfl

/-- `Float32.sinh`, the hyperbolic sine: the call of `sinhf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_sinhf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def sinh32 (x : Float32) : Float32 := Float32.sinh x
@[csimp] theorem sinh32_eq : @Float32.sinh = @sinh32 := rfl

/-- `Float32.cosh`, the hyperbolic cosine: the call of `coshf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_coshf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def cosh32 (x : Float32) : Float32 := Float32.cosh x
@[csimp] theorem cosh32_eq : @Float32.cosh = @cosh32 := rfl

/-- `Float32.tanh`, the hyperbolic tangent: the call of `tanhf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_tanhf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def tanh32 (x : Float32) : Float32 := Float32.tanh x
@[csimp] theorem tanh32_eq : @Float32.tanh = @tanh32 := rfl

/-- `Float32.asinh`, the inverse hyperbolic sine: the call of `asinhf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_asinhf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def asinh32 (x : Float32) : Float32 := Float32.asinh x
@[csimp] theorem asinh32_eq : @Float32.asinh = @asinh32 := rfl

/-- `Float32.acosh`, the inverse hyperbolic cosine: the call of `acoshf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_acoshf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def acosh32 (x : Float32) : Float32 := Float32.acosh x
@[csimp] theorem acosh32_eq : @Float32.acosh = @acosh32 := rfl

/-- `Float32.atanh`, the inverse hyperbolic tangent: the call of `atanhf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_atanhf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def atanh32 (x : Float32) : Float32 := Float32.atanh x
@[csimp] theorem atanh32_eq : @Float32.atanh = @atanh32 := rfl

/-- `Float32.exp`, the exponential: the call of `expf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_expf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def exp32 (x : Float32) : Float32 := Float32.exp x
@[csimp] theorem exp32_eq : @Float32.exp = @exp32 := rfl

/-- `Float32.exp2`, the power of two: the call of `exp2f`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_exp2f(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def exp2_32 (x : Float32) : Float32 := Float32.exp2 x
@[csimp] theorem exp2_32_eq : @Float32.exp2 = @exp2_32 := rfl

/-- `Float32.log`, the natural logarithm: the call of `logf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_logf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def log32 (x : Float32) : Float32 := Float32.log x
@[csimp] theorem log32_eq : @Float32.log = @log32 := rfl

/-- `Float32.log2`, the logarithm to base 2: the call of `log2f`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_log2f(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def log2_32 (x : Float32) : Float32 := Float32.log2 x
@[csimp] theorem log2_32_eq : @Float32.log2 = @log2_32 := rfl

/-- `Float32.log10`, the logarithm to base 10: the call of `log10f`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_log10f(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def log10_32 (x : Float32) : Float32 := Float32.log10 x
@[csimp] theorem log10_32_eq : @Float32.log10 = @log10_32 := rfl

/-- `Float32.cbrt`, the cube root: the call of `cbrtf`, its argument and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; __asm__(\"\" : \"+x\"(a_)); float r_ = __builtin_cbrtf(a_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def cbrt32 (x : Float32) : Float32 := Float32.cbrt x
@[csimp] theorem cbrt32_eq : @Float32.cbrt = @cbrt32 := rfl

/-- `Float32.atan2`, the angle of a point: the call of `atan2f`, its arguments and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; float b_ = #2; __asm__(\"\" : \"+x\"(a_), \"+x\"(b_)); float r_ = __builtin_atan2f(a_, b_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def atan2_32 (y x : Float32) : Float32 := Float32.atan2 y x
@[csimp] theorem atan2_32_eq : @Float32.atan2 = @atan2_32 := rfl

/-- `Float32.pow`, the power: the call of `powf`, its arguments and its result hidden from the C compiler. -/
@[reducible, extern c inline "({ float a_ = #1; float b_ = #2; __asm__(\"\" : \"+x\"(a_), \"+x\"(b_)); float r_ = __builtin_powf(a_, b_); __asm__(\"\" : \"+x\"(r_)); r_; })"]
def pow32 (x y : Float32) : Float32 := Float32.pow x y
@[csimp] theorem pow32_eq : @Float32.pow = @pow32 := rfl

end NumLean.ElementaryCalls
