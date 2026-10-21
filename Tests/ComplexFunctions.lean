module

public import NumLean

@[expose] public section

namespace NumLean.Tests.ComplexFunctions

open NumLean

/-! Compile-time: the laws of the complex functions hold at `ℂ`, and at `ℝ` the complex
fields are the real functions. The `ofComplex` laws are not `rfl`, because `ToReal.ofReal` is
`Function.invFun`; they close by rewriting with `ToReal.ofReal_real`. The `cabs`/`carg` laws, which
only read `toReal`, and the direct statements stay `rfl`. -/

noncomputable example (z : ℂ) : RCOps.clog (R := ℝ) z =
    RCOps.ofComplex (R := ℝ) (K := ℂ) (Complex.log (RCOps.toComplex (R := ℝ) z)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
noncomputable example (z : ℂ) : RCOps.csqrt (R := ℝ) z =
    RCOps.ofComplex (R := ℝ) (K := ℂ) (complexSqrt (RCOps.toComplex (R := ℝ) z)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
noncomputable example (z : ℂ) : RCOps.ctan (R := ℝ) z =
    RCOps.ofComplex (R := ℝ) (K := ℂ) (Complex.tan (RCOps.toComplex (R := ℝ) z)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
noncomputable example (z : ℂ) : RCOps.csinh (R := ℝ) z =
    RCOps.ofComplex (R := ℝ) (K := ℂ) (Complex.sinh (RCOps.toComplex (R := ℝ) z)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
noncomputable example (z : ℂ) : RCOps.ccosh (R := ℝ) z =
    RCOps.ofComplex (R := ℝ) (K := ℂ) (Complex.cosh (RCOps.toComplex (R := ℝ) z)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
noncomputable example (z : ℂ) : RCOps.ctanh (R := ℝ) z =
    RCOps.ofComplex (R := ℝ) (K := ℂ) (Complex.tanh (RCOps.toComplex (R := ℝ) z)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
example (z : ℂ) : toReal (RCOps.cabs (R := ℝ) z) =
    ‖RCOps.toComplex (R := ℝ) z‖ := rfl
example (z : ℂ) : toReal (RCOps.carg (R := ℝ) z) =
    Complex.arg (RCOps.toComplex (R := ℝ) z) := rfl
noncomputable example (z w : ℂ) : RCOps.cpow (R := ℝ) z w =
    RCOps.ofComplex (R := ℝ) (K := ℂ)
      (Complex.cpow (RCOps.toComplex (R := ℝ) z) (RCOps.toComplex (R := ℝ) w)) := by
  simp only [RCOps.ofComplex, ToReal.ofReal_real]; rfl
-- and directly
noncomputable example (z : ℂ) : RCOps.clog (R := ℝ) z = Complex.log z := rfl
noncomputable example (z : ℂ) : RCOps.csqrt (R := ℝ) z = complexSqrt z := rfl
example (z : ℂ) : RCOps.cabs (R := ℝ) z = ‖z‖ := rfl
example (z : ℂ) : RCOps.carg (R := ℝ) z = Complex.arg z := rfl
example (z : ℂ) : complexSqrt z * complexSqrt z = z := complexSqrt.mul_self z

example (x : ℝ) : RCOps.clog (R := ℝ) x = Real.log x := RCOps.clog_real x
example (x : ℝ) : RCOps.csqrt (R := ℝ) x = Real.sqrt x := RCOps.csqrt_real x
example (x : ℝ) : RCOps.ctan (R := ℝ) x = Real.tan x := RCOps.ctan_real x
example (x : ℝ) : RCOps.ctanh (R := ℝ) x = Real.tanh x := RCOps.ctanh_real x
example (x : ℝ) : RCOps.cabs (R := ℝ) x = |x| := RCOps.cabs_real x
example (x : ℝ) : RCOps.carg (R := ℝ) x = if x < 0 then Real.pi else 0 := RCOps.carg_real x

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"ComplexFunctions eval failed: {name}"

/-- Runtime checks at a complex float type `K` over `R`. `ofF` converts `Float` constants, `tol`
is the relative tolerance, `big` a value whose square overflows `R`. -/
def runAt {R K : Type} [ROps R] [RCOps R K] (tag : String) (ofF : Float → R) (tol : R) (big : R) :
    IO Unit := do
  let c (name : String) (ok : Bool) := check s!"{tag} {name}" ok
  let mk (x y : Float) : K := RCOps.make (R := R) (ofF x) (ofF y)
  let re (z : K) : R := RCOps.re (R := R) z
  let im (z : K) : R := RCOps.im (R := R) z
  let cabs (z : K) : R := RCOps.cabs (R := R) z
  let close (a b : K) : Bool :=
    cabs (a - b) ≤ tol * ROps.max 1 (cabs b)
  let closeR (a b : R) : Bool := ROps.abs (a - b) ≤ tol * ROps.max 1 (ROps.abs b)
  let eqC (a b : K) : Bool := re a == re b && im a == im b
  let pi : R := ROps.pi
  let zs : List K := [mk 1 0, mk 0 1, mk (-1) 0.5, mk (-2) (-3), mk 3 (-4), mk 0.5 0.25,
    mk (-0.1) 2, mk 1e-3 (-1e-3), mk 100 50, mk (-7) 1e-6, mk 2 1e-8, mk (-1e5) 3e4]
  for (z, i) in zs.zipIdx do
    let c (name : String) (ok : Bool) := c s!"{name} at point {i}" ok
    let s := RCOps.csqrt (R := R) z
    c "cexp (clog z) = z" <| close (RCOps.cexp (RCOps.clog (R := R) z)) z
    c "csqrt z * csqrt z = z" <| close (s * s) z
    c "csqrt has re ≥ 0" <| ofF 0 ≤ re s
    c "cpow z 2 = z * z" <| close (RCOps.cpow (R := R) z (mk 2 0)) (z * z)
    let w := mk 0.3 (-1.2)
    c "cpow z w = cexp (w * clog z)" <|
      close (RCOps.cpow (R := R) z w) (RCOps.cexp (w * RCOps.clog (R := R) z))
  -- the reference formulas overflow on the last points (`cosh 100` in `Float32`, `cosh 3e4`)
  for (z, i) in (zs.take 8).zipIdx do
    let c (name : String) (ok : Bool) := c s!"{name} at point {i}" ok
    c "ctan = csin / ccos" <|
      close (RCOps.ctan (R := R) z) (RCOps.csin (R := R) z / RCOps.ccos (R := R) z)
    let ez := RCOps.cexp (R := R) z
    let emz := RCOps.cexp (R := R) (-z)
    let half := mk 0.5 0
    c "csinh = (e^z - e^-z)/2" <| close (RCOps.csinh (R := R) z) (half * (ez - emz))
    c "ccosh = (e^z + e^-z)/2" <| close (RCOps.ccosh (R := R) z) (half * (ez + emz))
    c "ctanh = csinh / ccosh" <|
      close (RCOps.ctanh (R := R) z) (RCOps.csinh (R := R) z / RCOps.ccosh (R := R) z)
  -- square root
  c "csqrt (-4) = 2i" <| eqC (RCOps.csqrt (R := R) (mk (-4) 0)) (mk 0 2)
  c "csqrt (-4 - 0i) = -2i" <| eqC (RCOps.csqrt (R := R) (mk (-4) (-0.0))) (mk 0 (-2))
  c "csqrt 4 = 2" <| eqC (RCOps.csqrt (R := R) (mk 4 0)) (mk 2 0)
  c "csqrt 0 = 0" <| eqC (RCOps.csqrt (R := R) (mk 0 0)) (mk 0 0)
  for x in [-2.0, -9.0, -1e-3, -3e7] do
    c s!"csqrt ({x}) has re = 0" <| re (RCOps.csqrt (R := R) (mk x 0)) == ofF 0
  c "csqrt 2i = 1 + i" <| close (RCOps.csqrt (R := R) (mk 0 2)) (mk 1 1)
  -- logarithm and argument
  c "clog (-1) = πi" <| eqC (RCOps.clog (R := R) (mk (-1) 0)) (RCOps.make (R := R) (ofF 0) pi)
  c "clog 1 = 0" <| eqC (RCOps.clog (R := R) (mk 1 0)) (mk 0 0)
  c "carg (-1) = π" <| RCOps.carg (R := R) (mk (-1) 0) == pi
  c "carg (-1 - 0i) = -π" <| RCOps.carg (R := R) (mk (-1) (-0.0)) == -pi
  c "carg 0 = 0" <| RCOps.carg (R := R) (mk 0 0) == ofF 0
  c "carg i = π/2" <| closeR (RCOps.carg (R := R) (mk 0 1)) (pi / ofF 2)
  c "carg (1 + i) = π/4" <| closeR (RCOps.carg (R := R) (mk 1 1)) (pi / ofF 4)
  c "carg (-1 + i) = 3π/4" <| closeR (RCOps.carg (R := R) (mk (-1) 1)) (ofF 3 * pi / ofF 4)
  c "carg (-1 - i) = -3π/4" <|
    closeR (RCOps.carg (R := R) (mk (-1) (-1))) (-(ofF 3 * pi / ofF 4))
  c "carg (1 - i) = -π/4" <| closeR (RCOps.carg (R := R) (mk 1 (-1))) (-(pi / ofF 4))
  -- modulus
  c "cabs (3 + 4i) = 5" <| cabs (mk 3 4) == ofF 5
  c "cabs (-3 - 4i) = 5" <| cabs (mk (-3) (-4)) == ofF 5
  c "cabs 0 = 0" <| cabs (mk 0 0) == ofF 0
  let bb : K := RCOps.make (R := R) big big
  c "cabs (big + big i) finite" <| ROps.isFinite (cabs bb)
  c "cabs (big + big i) = √2 big" <| closeR (cabs bb) (ROps.sqrt (ofF 2) * big)
  let inf : R := ofF 1 / ofF 0
  let nan : R := ofF 0 / ofF 0
  c "cabs (∞ + NaN i) = ∞" <| cabs (RCOps.make (R := R) inf nan) == inf
  c "cabs (1 + NaN i) = NaN" <| ROps.isNaN (cabs (RCOps.make (R := R) (ofF 1) nan))
  -- tangent, hyperbolic tangent: no overflow
  c "ctan (π/4) = 1" <|
    close (RCOps.ctan (R := R) (RCOps.make (R := R) (pi / ofF 4) (ofF 0))) (mk 1 0)
  c "ctanh 1e3 = 1" <| eqC (RCOps.ctanh (R := R) (mk 1e3 0)) (mk 1 0)
  c "ctanh (-1e3) = -1" <| eqC (RCOps.ctanh (R := R) (mk (-1e3) 0)) (mk (-1) 0)
  c "ctan 1e3 i = i" <| eqC (RCOps.ctan (R := R) (mk 0 1e3)) (mk 0 1)
  -- `cpow` at zero follows Mathlib
  c "cpow 0 0 = 1" <| eqC (RCOps.cpow (R := R) (mk 0 0) (mk 0 0)) (mk 1 0)
  c "cpow 0 2 = 0" <| eqC (RCOps.cpow (R := R) (mk 0 0) (mk 2 0)) (mk 0 0)
  c "cpow 0 (-1) = 0" <| eqC (RCOps.cpow (R := R) (mk 0 0) (mk (-1) 0)) (mk 0 0)

/-- On real scalars the complex fields are the real functions. -/
def runReal {R : Type} [ROps R] (tag : String) : IO Unit := do
  let c (name : String) (ok : Bool) := check s!"{tag} {name}" ok
  c "cabs (-3) = 3" <| RCOps.cabs (R := R) (K := R) (-3) == 3
  c "carg (-1) = π" <| RCOps.carg (R := R) (K := R) (-1) == ROps.pi
  c "carg 2 = 0" <| RCOps.carg (R := R) (K := R) 2 == 0
  c "carg NaN = NaN" <| ROps.isNaN (RCOps.carg (R := R) (K := R) (0 / 0))
  c "csqrt 4 = 2" <| RCOps.csqrt (R := R) (K := R) 4 == 2
  c "clog 1 = 0" <| RCOps.clog (R := R) (K := R) 1 == 0
  c "ctanh 0 = 0" <| RCOps.ctanh (R := R) (K := R) 0 == 0

def run : IO Unit := do
  runAt (R := Float) (K := Complex64) "Complex64" id 1e-14 1e200
  runAt (R := Float32) (K := Complex32) "Complex32" Float.toFloat32 1e-5 1e30
  runReal (R := Float) "Float"
  runReal (R := Float32) "Float32"

end NumLean.Tests.ComplexFunctions
