/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Host.Ops.MapLemmas
public meta import NumLean.Kernel.Lib.Map
public import Tests.Kernel.Host.AxpySelfGerUtil
public import Tests.Util

/-!
# The compiled kernels of element-wise maps against the Lean functions

`run`, at `Float32` and `Float64`, bit for bit: `Host.mapAll` and `Host.zipAll` of trees that use every constructor of
`MapExpr` (inputs, parameters, literals, `+ - * /`, `neg`, `abs`, `sqrt`, `exp`, `log`, `sin`, `cos`, `min`, `max`),
compiled by `@[kernel_extern]` on constants, against `Vector.map` / `Vector.zipWith` of the Lean function the tree
computes (`IsMap₁`, `IsMap₂`, proved by `compile_map`), on data with negative entries (`sqrt`, `log` of a negative
number: NaN, compared by bits), at sizes `0, 1, 7, 1000`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.MapK

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Host.SelfGer NumLean.Tests.Util

/-- `x ↦ max (sqrt |x| * p₀ - 1.5) (sin x / (cos x + 3)) + min (log |x|) (exp (-x))` at `Float64`. -/
def t1 : MapExpr Float64 1 1 :=
  .add (.max (.sub (.mul (.sqrt (.abs (.var 0))) (.param 0)) (.lit 1.5))
      (.div (.sin (.var 0)) (.add (.cos (.var 0)) (.lit 3.0))))
    (.min (.log (.abs (.var 0))) (.exp (.neg (.var 0))))
/-- `t1` at `Float32`. -/
def t1f : MapExpr Float32 1 1 :=
  .add (.max (.sub (.mul (.sqrt (.abs (.var 0))) (.param 0)) (.lit 1.5))
      (.div (.sin (.var 0)) (.add (.cos (.var 0)) (.lit 3.0))))
    (.min (.log (.abs (.var 0))) (.exp (.neg (.var 0))))
/-- `(x, y) ↦ sqrt x - y / p₀` at `Float64` (NaN where `x < 0`). -/
def t2 : MapExpr Float64 2 1 := .sub (.sqrt (.var 0)) (.div (.var 1) (.param 0))
/-- `t2` at `Float32`. -/
def t2f : MapExpr Float32 2 1 := .sub (.sqrt (.var 0)) (.div (.var 1) (.param 0))

/-- The kernel of `t1`. -/
@[kernel_extern] def t1K : ElemKernel .real := t1.elemKernel
/-- The kernel of `t1f`. -/
@[kernel_extern] def t1fK : ElemKernel .real := t1f.elemKernel
/-- The kernel of `t2`. -/
@[kernel_extern] def t2K : ElemKernel .real := t2.elemKernel
/-- The kernel of `t2f`. -/
@[kernel_extern] def t2fK : ElemKernel .real := t2f.elemKernel

/-- The Lean function of `t1`. -/
def f1 {R : Type} [ROps R] (p : R) (x : R) : R :=
  ROps.max (ROps.sqrt (ROps.abs x) * p - 1.5) (ROps.sin x / (ROps.cos x + 3.0)) +
    ROps.min (ROps.log (ROps.abs x)) (ROps.exp (-x))

/-- The Lean function of `t2`. -/
def f2 {R : Type} [ROps R] (p : R) (x y : R) : R := ROps.sqrt x - y / p

theorem h1 (p : Float64) : IsMap₁ t1 ![p] (f1 p) := fun _ => rfl
theorem h1f (p : Float32) : IsMap₁ t1f ![p] (f1 p) := fun _ => rfl
theorem h2 (p : Float64) : IsMap₂ t2 ![p] (f2 p) := fun _ => rfl
theorem h2f (p : Float32) : IsMap₂ t2f ![p] (f2 p) := fun _ => rfl

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The cases at one precision. -/
@[specialize] def cases (prec : String) (ofFloat : Float → R) (bits : R → UInt64) (u1 : MapExpr R 1 1)
    (u2 : MapExpr R 2 1) (c1 : Host.Code u1.elemKernel.toKernel R) (c2 : Host.Code u2.elemKernel.toKernel R)
    (g1 : R → R → R) (g2 : R → R → R → R) : IO Unit := do
  let p : R := ofFloat 0.75
  for n in [0, 1, 7, 1000] do
    let xs : R^[n] := mk ofFloat n 3
    let ys : R^[n] := mk ofFloat n 8
    check s!"mapAll {prec} {n}" <|
      (Host.mapAll u1 ![p] c1 xs).toVector.toList.map bits == (xs.toVector.map (g1 p)).toList.map bits
    check s!"zipAll {prec} {n}" <|
      (Host.zipAll u2 ![p] c2 xs ys).toVector.toList.map bits ==
        (Vector.zipWith (g2 p) xs.toVector ys.toVector).toList.map bits

def run : IO Unit := do
  cases "f64" id Float.toBits t1 t2 t1K.host64 t2K.host64 f1 f2
  cases "f32" Float.toFloat32 (fun x => x.toBits.toUInt64) t1f t2f t1fK.host32 t2fK.host32 f1 f2
  IO.println "mapAll: the compiled kernels of the trees equal the Lean functions bit for bit"

end NumLean.Tests.KernelLang.Host.MapK
