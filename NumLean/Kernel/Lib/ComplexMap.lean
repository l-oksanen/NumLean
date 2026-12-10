/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.MapLayout
public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Interface.MapExpr.Complex

/-!
# The kernel of a complex element-wise map (`ComplexMapExpr.cmapN`)

A `ComplexMapExpr R K nvar nrparam ncparam` (`Interface/MapExpr/Complex.lean`) is the two-sorted tree of an
element-wise map of complex scalars that `compile_map` finds; `ComplexTensorKernelOps`
(`Interface/ComplexTensorKernel.lean`) takes it next to the function. Here it becomes a kernel of the language, on
complex numbers as pairs `real[2]` (`Complex/Pair.lean`).

The kernels, at the end of the file:

* `ComplexMapExpr.cmapN k r`: **the store kernel of the tree through layouts of `r` normalised axes**, the complex
  counterpart of `MapExpr.mapN`: the work item updates the complex entry of the first input at its position in the
  first layout with the tree at the entries of the inputs, each at its position in its own layout. The inputs are
  the flat storages (`real`, two scalars per entry, read by one vector load each), the output is a buffer of
  `real[2]` (the first input, in place). Launched by `Ops.cmap`, `Ops.czip` (`Kernel/Ops/ComplexMap.lean`);
* `RealMapExpr.rgmapN k r`: the kernel of a real-valued tree of complex entries, whose work item `g` stores the
  real value at the entry `g` of a fresh real output (the entries a reduction folds). Launched by
  `Ops.gatherRealMap`;
* `cmapFam`, `cmapFamCached`, `rgmapFam`, `rgmapFamCached`: their families by the number of axes, from lazy tables
  (`LazyCached`, `Lib/MapLayout.lean`).

What they are built from, in the order of the file:

* **the arithmetic on pairs of the operations that `Complex/Pair.lean` does not have**: `CMap.neg`, `CMap.inv`,
  `CMap.div` (`z / w = z * w⁻¹`, `w⁻¹ = (c / d, -e / d)` with `d = c c + e e`) and `CMap.abs x y` (the scaled
  hypot of NumLean's `Complex64.abs`, its tests of infinities and `NaN` included), each written with the real
  operations of NumLean's `Complex64` and `Complex32` in the same order;
* `ComplexPairMapArith R K`: **the complex scalar `K` computes these operations by exactly these formulas**
  (`ComplexPairArith` and negation, division, `cabs`). Instances: `Complex64` over `Float64` and
  `Complex32` over `Float32`;
* `ComplexMapExpr.evalP`, `RealMapExpr.evalP`: **the tree on pairs**, in every model of the reals: what the
  kernel computes. Under `ComplexPairMapArith` it is the tree (`ComplexMapExpr.Lemmas.evalP_toPair`,
  `Lib/ComplexMapLemmas.lean`);
* `ComplexMapExpr.lits`, `nlits`: the literals of the tree as reals (a complex literal is two), in the order of a
  walk; the IR holds no value of a scalar, so a literal is a real parameter of the kernel, as for `MapExpr`;
* `ComplexMapExpr.body`, `RealMapExpr.body`: **the body of the tree in the IR**, one local per node (`let mut`),
  so that an operand is computed once whatever the depth (the complex product reads each operand twice); written
  in continuation-passing style, the leaves (the inputs, the parameters) given by `CMap.Leaves`;
* `CMap.sig`, `CMap.liftInt`, `CMap.liftReal`, `CMap.posOf`, `CMap.parOf`, `CMap.inputIn`, `CMap.inputAt`,
  `CMap.leavesIn`, `CMap.leavesAt`: the signature of the two kernels and how their bodies reach their parameters
  and inputs.

The theorems are in `Lib/ComplexMapLemmas.lean`, proved in `Lib/Internal/ComplexMap.lean`. Proof obligations kept
here: the fields of the instances of `ComplexPairMapArith`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The tests of a real -/

/-- `isnan(x)`: the primitive of `ROps.isNaN` (printed `x != x`). -/
def CMap.isNaNPrim : Prim [.real] .bool where
  name := "isnan"
  lib := some .isNaN
  spec xs := ROps.isNaN xs.1

/-- `isinf(x)`: the primitive of `ROps.isInf` (printed `x - x != x - x && x == x`). -/
def CMap.isInfPrim : Prim [.real] .bool where
  name := "isinf"
  lib := some .isInf
  spec xs := ROps.isInf xs.1

/-! ### The arithmetic on pairs -/

namespace CMap

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The negation, part by part. -/
def neg (p : SmallTensor R h(2)) : SmallTensor R h(2) := Cx.mk (-Cx.re p) (-Cx.im p)

/-- The squared modulus `c c + e e` of `(c, e)`: the denominator of the inverse. -/
def nsq (p : SmallTensor R h(2)) : R := Cx.re p * Cx.re p + Cx.im p * Cx.im p

/-- **The inverse** `(c / d, -e / d)` of `(c, e)`, `d = c c + e e`: NumLean's `Complex64` inverse. -/
def inv (p : SmallTensor R h(2)) : SmallTensor R h(2) := Cx.mk (Cx.re p / nsq p) (-Cx.im p / nsq p)

/-- **The quotient** `p * q⁻¹`: NumLean's `Complex64` division. -/
def div (p q : SmallTensor R h(2)) : SmallTensor R h(2) := Cx.mul p (inv q)

/-- The larger of two moduli `a`, `b` (`b` when `a < b`), the scale of the hypot. -/
def hmax (a b : R) : R := if a < b then b else a

/-- The smaller of two moduli. -/
def hmin (a b : R) : R := if a < b then a else b

/-- The hypot of two moduli `a`, `b` that are finite and not `NaN`: `m * sqrt (1 + (s / m)²)` with `m` the larger,
`s` the smaller, and `0` when `m == 0`. -/
def hfin (a b : R) : R :=
  if hmax a b == 0 then 0 else hmax a b * ROps.sqrt (1 + hmin a b / hmax a b * (hmin a b / hmax a b))

/-- **The modulus of `(x, y)`, NumLean's `Complex64.abs`**: the scaled hypot of `|x|`, `|y|`; `1 / 0` (infinity) when a
part is infinite, `|x| + |y|` (`NaN`) when a part is `NaN`. -/
def absAB (a b : R) : R :=
  if ROps.isInf a || ROps.isInf b then 1 / 0
  else if ROps.isNaN a || ROps.isNaN b then a + b
  else hfin a b

/-- **The modulus of `(x, y)`**: `absAB |x| |y|`. -/
def abs (x y : R) : R := absAB (ROps.abs x) (ROps.abs y)

end

end CMap

end NumLean.KernelLang

namespace NumLean

open NumLean.KernelLang NumLean.Tensor

/-- **The complex scalar `K` computes the operations of a complex map on pairs**: those of `ComplexPairArith`, and
negation, division and the modulus by the formulas of `CMap.neg`, `CMap.div`, `CMap.abs`. The equations are literal, so they fix the floating-point evaluation. -/
class ComplexPairMapArith (R : outParam Type) (K : Type) [ROps R] [RCOps R K] : Prop
    extends KernelLang.ComplexPairArith R K where
  re_neg : ∀ z : K, RCOps.re (-z) = -RCOps.re z
  im_neg : ∀ z : K, RCOps.im (-z) = -RCOps.im z
  re_div : ∀ z w : K, RCOps.re (z / w) =
    RCOps.re z * (RCOps.re w / (RCOps.re w * RCOps.re w + RCOps.im w * RCOps.im w))
      - RCOps.im z * (-RCOps.im w / (RCOps.re w * RCOps.re w + RCOps.im w * RCOps.im w))
  im_div : ∀ z w : K, RCOps.im (z / w) =
    RCOps.re z * (-RCOps.im w / (RCOps.re w * RCOps.re w + RCOps.im w * RCOps.im w))
      + RCOps.im z * (RCOps.re w / (RCOps.re w * RCOps.re w + RCOps.im w * RCOps.im w))
  cabs_eq : ∀ z : K, RCOps.cabs z = CMap.abs (RCOps.re z) (RCOps.im z)

/-- `1 / 0` is the infinity of `Float64`. -/
theorem ComplexPairMapArith.Lemmas.one_div_zero_f64 : (1 : Float64) / 0 = Float.inf := by decide

/-- `1 / 0` is the infinity of `Float32`. -/
theorem ComplexPairMapArith.Lemmas.one_div_zero_f32 : (1 : Float32) / 0 = Float32.inf := by decide

/-- `Complex64` computes the operations of a complex map on pairs of `Float64`, by definition (`1 / 0` is its
infinity). -/
instance : ComplexPairMapArith Float64 Complex64 where
  re_neg _ := rfl
  im_neg _ := rfl
  re_div _ _ := rfl
  im_div _ _ := rfl
  cabs_eq z := by
    show Complex64.abs z = _
    unfold Complex64.abs CMap.abs CMap.absAB CMap.hfin CMap.hmax CMap.hmin
    rw [ComplexPairMapArith.Lemmas.one_div_zero_f64]
    rfl

/-- `Complex32` computes the operations of a complex map on pairs of `Float32`, by definition (`1 / 0` is its
infinity). -/
instance : ComplexPairMapArith Float32 Complex32 where
  re_neg _ := rfl
  im_neg _ := rfl
  re_div _ _ := rfl
  im_div _ _ := rfl
  cabs_eq z := by
    show Complex32.abs z = _
    unfold Complex32.abs CMap.abs CMap.absAB CMap.hfin CMap.hmax CMap.hmin
    rw [ComplexPairMapArith.Lemmas.one_div_zero_f32]
    rfl

/-! ### The tree on pairs and its literals -/

variable {R K : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  {nvar nrparam ncparam : Nat}

mutual

/-- **The complex tree on pairs**: its value at the inputs `vars` and the parameters `rparams`, `cparams` given as
pairs, by the arithmetic on pairs. What the kernel of the tree computes, in every model. -/
def ComplexMapExpr.evalP (k : ComplexMapExpr R K nvar nrparam ncparam) (vars : Fin nvar → SmallTensor R h(2))
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → SmallTensor R h(2)) : SmallTensor R h(2) :=
  match k with
  | .var i => vars i
  | .param i => cparams i
  | .lit c => Cx.toPair c
  | .add a b => Cx.add (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)
  | .sub a b => Cx.sub (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)
  | .mul a b => Cx.mul (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)
  | .div a b => CMap.div (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)
  | .neg a => CMap.neg (a.evalP vars rparams cparams)
  | .conj a => Cx.conj (a.evalP vars rparams cparams)
  | .make a b => Cx.mk (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)

/-- **The real tree on pairs**: the real counterpart of `ComplexMapExpr.evalP`. -/
def RealMapExpr.evalP (k : RealMapExpr R K nvar nrparam ncparam) (vars : Fin nvar → SmallTensor R h(2))
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → SmallTensor R h(2)) : R :=
  match k with
  | .param i => rparams i
  | .lit c => c
  | .add a b => a.evalP vars rparams cparams + b.evalP vars rparams cparams
  | .sub a b => a.evalP vars rparams cparams - b.evalP vars rparams cparams
  | .mul a b => a.evalP vars rparams cparams * b.evalP vars rparams cparams
  | .div a b => a.evalP vars rparams cparams / b.evalP vars rparams cparams
  | .neg a => -a.evalP vars rparams cparams
  | .abs a => ROps.abs (a.evalP vars rparams cparams)
  | .sqrt a => ROps.sqrt (a.evalP vars rparams cparams)
  | .exp a => ROps.exp (a.evalP vars rparams cparams)
  | .log a => ROps.log (a.evalP vars rparams cparams)
  | .sin a => ROps.sin (a.evalP vars rparams cparams)
  | .cos a => ROps.cos (a.evalP vars rparams cparams)
  | .min a b => ROps.min (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)
  | .max a b => ROps.max (a.evalP vars rparams cparams) (b.evalP vars rparams cparams)
  | .npow n a => a.evalP vars rparams cparams ^ n
  | .re a => Cx.re (a.evalP vars rparams cparams)
  | .im a => Cx.im (a.evalP vars rparams cparams)
  | .cabs a => CMap.abs (Cx.re (a.evalP vars rparams cparams)) (Cx.im (a.evalP vars rparams cparams))

end

mutual

/-- The literals of the complex tree as reals (a complex literal is its real and its imaginary part), in the order of
a walk (the first operand first). -/
def ComplexMapExpr.lits : ComplexMapExpr R K nvar nrparam ncparam → List R
  | .var _ | .param _ => []
  | .lit c => [RCOps.re c, RCOps.im c]
  | .add a b | .sub a b | .mul a b | .div a b => a.lits ++ b.lits
  | .neg a | .conj a => a.lits
  | .make a b => a.lits ++ b.lits

/-- The literals of the real tree as reals, in the order of a walk. -/
def RealMapExpr.lits : RealMapExpr R K nvar nrparam ncparam → List R
  | .param _ => []
  | .lit c => [c]
  | .add a b | .sub a b | .mul a b | .div a b | .min a b | .max a b => a.lits ++ b.lits
  | .neg a | .abs a | .sqrt a | .exp a | .log a | .sin a | .cos a | .npow _ a => a.lits
  | .re a | .im a | .cabs a => a.lits

end

mutual

/-- The number of the real literals of the complex tree (the length of `lits`), without its values. -/
def ComplexMapExpr.nlits : ComplexMapExpr R K nvar nrparam ncparam → Nat
  | .var _ | .param _ => 0
  | .lit _ => 2
  | .add a b | .sub a b | .mul a b | .div a b => a.nlits + b.nlits
  | .neg a | .conj a => a.nlits
  | .make a b => a.nlits + b.nlits

/-- The number of the real literals of the real tree. -/
def RealMapExpr.nlits : RealMapExpr R K nvar nrparam ncparam → Nat
  | .param _ => 0
  | .lit _ => 1
  | .add a b | .sub a b | .mul a b | .div a b | .min a b | .max a b => a.nlits + b.nlits
  | .neg a | .abs a | .sqrt a | .exp a | .log a | .sin a | .cos a | .npow _ a => a.nlits
  | .re a | .im a | .cabs a => a.nlits

end

end NumLean

namespace NumLean.KernelLang.CMap

open NumLean.Tensor

/-! ### The body of a tree -/

/-- A renaming of the locals `Γ` into the locals `Δ` (the locals of a body grow as it binds). -/
abbrev Ren (Γ Δ : List Ty) : Type := ∀ ⦃τ : Ty⦄, Var Γ τ → Var Δ τ

/-- **The leaves of the body of a tree**: the complex input `i` as a pair, and the real parameter `j` of the kernel
(the parameters of the tree, the parts of its complex parameters, its literals), in any locals. -/
structure Leaves (S : Sig) (nvar : Nat) where
  /-- The input `i`. -/
  input : Fin nvar → {Γ : List Ty} → Expr S Γ (.vec 2)
  /-- The real parameter `j`. -/
  par : Nat → {Γ : List Ty} → Expr S Γ .real

/-- The number of the real parameters of the kernel of a tree before its literals: the real parameters, then the two
parts of every complex parameter. -/
@[reducible] def nfront (nrparam ncparam : Nat) : Nat := nrparam + 2 * ncparam

variable {S : Sig}

/-- `isnan(a)`. -/
def eIsNaN {Γ : List Ty} (a : Expr S Γ .real) : Expr S Γ .bool := isNaNPrim.call (a, ⟨⟩)

/-- `isinf(a)`. -/
def eIsInf {Γ : List Ty} (a : Expr S Γ .real) : Expr S Γ .bool := isInfPrim.call (a, ⟨⟩)

/-- `hmax a b` as an expression. -/
def eHmax {Γ : List Ty} (a b : Expr S Γ .real) : Expr S Γ .real := .select (.rcmp .lt a b) b a

/-- `hmin a b` as an expression. -/
def eHmin {Γ : List Ty} (a b : Expr S Γ .real) : Expr S Γ .real := .select (.rcmp .lt a b) a b

/-- `hfin a b` as an expression (pass variables: each operand occurs several times). -/
def eHfin {Γ : List Ty} (a b : Expr S Γ .real) : Expr S Γ .real :=
  .select (.rcmp .eq (eHmax a b) (.litNat 0)) (.litNat 0)
    (.rbin .mul (eHmax a b) (.runa .sqrt (.rbin .add (.litNat 1)
      (.rbin .mul (.rbin .div (eHmin a b) (eHmax a b)) (.rbin .div (eHmin a b) (eHmax a b))))))

/-- `absAB a b` as an expression (pass variables). -/
def eAbsAB {Γ : List Ty} (a b : Expr S Γ .real) : Expr S Γ .real :=
  .select (.or (eIsInf a) (eIsInf b)) (.rbin .div (.litNat 1) (.litNat 0))
    (.select (.or (eIsNaN a) (eIsNaN b)) (.rbin .add a b) (eHfin a b))

/-- `CMap.inv p` as an expression (pass a variable). -/
def eInv {Γ : List Ty} (p : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  Expr.cmk (.rbin .div (Expr.cre p) (.rbin .add (.rbin .mul (Expr.cre p) (Expr.cre p))
      (.rbin .mul (Expr.cim p) (Expr.cim p))))
    (.rbin .div (.runa .neg (Expr.cim p)) (.rbin .add (.rbin .mul (Expr.cre p) (Expr.cre p))
      (.rbin .mul (Expr.cim p) (Expr.cim p))))

/-- `CMap.neg p` as an expression. -/
def eNeg {Γ : List Ty} (p : Expr S Γ (.vec 2)) : Expr S Γ (.vec 2) :=
  Expr.cmk (.runa .neg (Expr.cre p)) (.runa .neg (Expr.cim p))

/-- The renaming behind one more local. -/
def Ren.there {Γ Δ : List Ty} {σ : Ty} (r : Ren Γ Δ) : Ren Γ (σ :: Δ) := fun _ v => .there (r v)

/-- The renaming of `Γ` into `Γ` behind one local. -/
def Ren.wk {Γ : List Ty} {σ : Ty} : Ren Γ (σ :: Γ) := fun _ v => .there v

/-- The composition of two renamings. -/
def Ren.comp {Γ Δ Θ : List Ty} (r₁ : Ren Γ Δ) (r₂ : Ren Δ Θ) : Ren Γ Θ := fun _ v => r₂ (r₁ v)

end NumLean.KernelLang.CMap

namespace NumLean

open NumLean.KernelLang NumLean.KernelLang.CMap NumLean.Tensor

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat} {S : Sig}

mutual

/-- **The body of the complex tree `k`**: one local per node, the value of the tree in the last one, which the
continuation `ret` receives (with the renaming of the locals it started from). Literals start at the real
parameter `nfront nrparam ncparam + off`. -/
def ComplexMapExpr.body (L : Leaves S nvar) (k : ComplexMapExpr R K nvar nrparam ncparam) (off : Nat)
    {Γ : List Ty} {τ : Ty} (ret : (Δ : List Ty) → Ren Γ Δ → Var Δ (.vec 2) → Body S Δ τ) : Body S Γ τ :=
  match k with
  | .var i => .letMut (L.input i) (ret _ Ren.wk .here)
  | .param i =>
    .letMut (Expr.cmk (L.par (nrparam + 2 * i.val)) (L.par (nrparam + 2 * i.val + 1))) (ret _ Ren.wk .here)
  | .lit _ =>
    .letMut (Expr.cmk (L.par (nfront nrparam ncparam + off)) (L.par (nfront nrparam ncparam + off + 1)))
      (ret _ Ren.wk .here)
  | .add a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (Expr.cadd (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .sub a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (Expr.csub (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .mul a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (Expr.cmul (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .div a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (eInv (.var vb)) <|
      .letMut (Expr.cmul (.var (.there (r₂ va))) (.var .here)) (ret _ ((r₁.comp r₂).there.there) .here)
  | .neg a => a.body L off fun _ r₁ va => .letMut (eNeg (.var va)) (ret _ r₁.there .here)
  | .conj a => a.body L off fun _ r₁ va => .letMut (Expr.cconj (.var va)) (ret _ r₁.there .here)
  | .make a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (Expr.cmk (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)

/-- **The body of the real tree `k`**: as `ComplexMapExpr.body`, the value in a local of type `real`. -/
def RealMapExpr.body (L : Leaves S nvar) (k : RealMapExpr R K nvar nrparam ncparam) (off : Nat)
    {Γ : List Ty} {τ : Ty} (ret : (Δ : List Ty) → Ren Γ Δ → Var Δ .real → Body S Δ τ) : Body S Γ τ :=
  match k with
  | .param i => .letMut (L.par i.val) (ret _ Ren.wk .here)
  | .lit _ => .letMut (L.par (nfront nrparam ncparam + off)) (ret _ Ren.wk .here)
  | .add a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (.rbin .add (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .sub a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (.rbin .sub (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .mul a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (.rbin .mul (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .div a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (.rbin .div (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .min a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (.rbin .min (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .max a b => a.body L off fun _ r₁ va => b.body L (off + a.nlits) fun _ r₂ vb =>
      .letMut (.rbin .max (.var (r₂ va)) (.var vb)) (ret _ ((r₁.comp r₂).there) .here)
  | .neg a => a.body L off fun _ r₁ va => .letMut (.runa .neg (.var va)) (ret _ r₁.there .here)
  | .abs a => a.body L off fun _ r₁ va => .letMut (.runa .abs (.var va)) (ret _ r₁.there .here)
  | .sqrt a => a.body L off fun _ r₁ va => .letMut (.runa .sqrt (.var va)) (ret _ r₁.there .here)
  | .exp a => a.body L off fun _ r₁ va => .letMut (.runa .exp (.var va)) (ret _ r₁.there .here)
  | .log a => a.body L off fun _ r₁ va => .letMut (.runa .log (.var va)) (ret _ r₁.there .here)
  | .sin a => a.body L off fun _ r₁ va => .letMut (.runa .sin (.var va)) (ret _ r₁.there .here)
  | .cos a => a.body L off fun _ r₁ va => .letMut (.runa .cos (.var va)) (ret _ r₁.there .here)
  | .npow n a => a.body L off fun _ r₁ va => .letMut (.runa (.npow n) (.var va)) (ret _ r₁.there .here)
  | .re a => a.body L off fun _ r₁ va => .letMut (Expr.cre (.var va)) (ret _ r₁.there .here)
  | .im a => a.body L off fun _ r₁ va => .letMut (Expr.cim (.var va)) (ret _ r₁.there .here)
  | .cabs a => a.body L off fun _ r₁ va =>
      .letMut (.runa .abs (Expr.cre (.var va))) <|
      .letMut (.runa .abs (Expr.cim (.var (.there va)))) <|
      .letMut (eAbsAB (.var (.there .here)) (.var .here)) (ret _ r₁.there.there.there .here)

end

end NumLean

namespace NumLean.KernelLang.CMap

open NumLean.Tensor

/-! ### The parameters of `cmapN` and `rgmapN`

The signature of the kernels `ComplexMapExpr.cmapN` and `RealMapExpr.rgmapN` below, and how their bodies reach
their parameters and their inputs. -/

/-- **The signature of the kernels of a tree through layouts of `r` axes**: the integers of the layouts of the
`nvar` inputs (`r + 1` each: the offset and the strides), then `nreal` real parameters (the parameters of the tree,
the parts of its complex parameters, its literals); the flat storages of the inputs as buffers of reals. -/
@[reducible] def sig (nvar r nreal : Nat) : Sig :=
  { params := List.replicate (MapExpr.nInts nvar r) Ty.int ++ List.replicate nreal Ty.real,
    bufs := List.replicate nvar Ty.real }

/-- An integer parameter, as the bodies see it (behind the slot and the destination). -/
def liftInt (nvar r nreal : Nat) (v : Var (List.replicate (MapExpr.nInts nvar r) Ty.int) .int) :
    Var (ssig (sig nvar r nreal)).params .int :=
  .there (.there (Var.inl v))

/-- A real parameter, as the bodies see it. -/
def liftReal (nvar r nreal : Nat) (v : Var (List.replicate nreal Ty.real) .real) :
    Var (ssig (sig nvar r nreal)).params .real :=
  .there (.there (Var.inr _ v))

/-- The position of the work item in the layout of the input `i`. -/
def posOf (nvar r nreal : Nat) (i : Fin nvar) {Γ : List Ty} : Expr (ssig (sig nvar r nreal)) Γ .int :=
  Expr.layoutPos r (MapExpr.nInts nvar r) (i.val * (r + 1)) (MapExpr.Lemmas.posOf_lt r i) (liftInt nvar r nreal)

/-- The real parameter `j` (`0` beyond them). -/
def parOf (nvar r nreal : Nat) (j : Nat) {Γ : List Ty} : Expr (ssig (sig nvar r nreal)) Γ .real :=
  if h : j < nreal then .param (liftReal nvar r nreal (rvar nreal j h)) else .litNat 0

/-- **The complex input `i` of an update in place**: the vector load of the two scalars of its entry at the position
of the work item in its layout; for the first input, at the destination of the slot (that position). -/
def inputIn (nvar r nreal : Nat) (i : Fin (nvar + 1)) {Γ : List Ty} : Expr (ssig (sig (nvar + 1) r nreal)) Γ (.vec 2) :=
  if i.val = 0 then .loadv (rvar (nvar + 1) i.val i.isLt) 2 (.param (.there .here))
  else .loadv (rvar (nvar + 1) i.val i.isLt) 2 (posOf (nvar + 1) r nreal i)

/-- The complex input `i` read at the position of the work item in its layout. -/
def inputAt (nvar r nreal : Nat) (i : Fin nvar) {Γ : List Ty} : Expr (ssig (sig nvar r nreal)) Γ (.vec 2) :=
  .loadv (rvar nvar i.val i.isLt) 2 (posOf nvar r nreal i)

/-- The leaves of an update in place (`inputIn`, `parOf`). -/
def leavesIn (nvar r nreal : Nat) : Leaves (ssig (sig (nvar + 1) r nreal)) (nvar + 1) :=
  ⟨fun i => inputIn nvar r nreal i, fun j => parOf (nvar + 1) r nreal j⟩

/-- The leaves of a gather (`inputAt`, `parOf`). -/
def leavesAt (nvar r nreal : Nat) : Leaves (ssig (sig nvar r nreal)) nvar :=
  ⟨fun i => inputAt nvar r nreal i, fun j => parOf nvar r nreal j⟩

end NumLean.KernelLang.CMap

namespace NumLean

open NumLean.KernelLang NumLean.KernelLang.CMap NumLean.Tensor

variable {R K : Type} [ROps R] [RCOps R K] {nvar nrparam ncparam : Nat}

/-! ### The kernels `cmapN` and `rgmapN` -/

/-- The number of the real parameters of the kernel of a complex tree. -/
@[reducible] def ComplexMapExpr.nreal (k : ComplexMapExpr R K nvar nrparam ncparam) : Nat :=
  nfront nrparam ncparam + k.nlits

/-- The number of the real parameters of the kernel of a real tree of complex entries. -/
@[reducible] def RealMapExpr.nreal (k : RealMapExpr R K nvar nrparam ncparam) : Nat :=
  nfront nrparam ncparam + k.nlits

/-- **The kernel of the complex tree `k` through layouts of `r` axes**: the work item updates the complex entry of
the first input at its position in the first layout with the tree at the entries of the inputs, each at its
position in its own layout. In place: the first input is the output, a buffer of `real[2]` on its storage. -/
def ComplexMapExpr.cmapN (k : ComplexMapExpr R K (nvar + 1) nrparam ncparam) (r : Nat) : StoreKernel (.vec 2) where
  sig := CMap.sig (nvar + 1) r k.nreal
  count := .ret (.litInt 1)
  dest := .ret (CMap.posOf (nvar + 1) r k.nreal 0)
  val := k.body (CMap.leavesIn nvar r k.nreal) 0 fun _ _ v => .ret (.var v)

/-- **The kernel of the real tree `k` of complex entries through layouts of `r` axes, into a fresh output**: the
work item `g` stores the tree at the entries of the inputs, each at the position of the work item in its layout,
at the entry `g` of the output (a buffer of reals). -/
def RealMapExpr.rgmapN (k : RealMapExpr R K nvar nrparam ncparam) (r : Nat) : StoreKernel .real where
  sig := CMap.sig nvar r k.nreal
  count := .ret (.litInt 1)
  dest := .ret .gid
  val := k.body (CMap.leavesAt nvar r k.nreal) 0 fun _ _ v => .ret (.var v)

/-! ### The values of the parameters -/

section Params

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The real parameter `j` of the kernel of a tree before its literals: the real parameter `j`, or a part of a
complex parameter (`nrparam + 2 i` its real part, `nrparam + 2 i + 1` its imaginary part). -/
def KernelLang.CMap.frontVal (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) (j : Nat) : R :=
  if h : j < nrparam then rparams ⟨j, h⟩
  else if h' : (j - nrparam) / 2 < ncparam then
    (if (j - nrparam) % 2 = 0 then RCOps.re (cparams ⟨_, h'⟩) else RCOps.im (cparams ⟨_, h'⟩))
  else 0

/-- **The values of the real parameters of the kernel of a complex tree**: the real parameters, the parts of the
complex ones, then the literals. -/
def ComplexMapExpr.kernelParams (k : ComplexMapExpr R K nvar nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) : Env R (List.replicate k.nreal Ty.real) :=
  Env.reals (fun j => if j < nfront nrparam ncparam then CMap.frontVal rparams cparams j
    else k.lits.getD (j - nfront nrparam ncparam) 0) _

/-- The values of the real parameters of the kernel of a real tree of complex entries. -/
def RealMapExpr.kernelParams (k : RealMapExpr R K nvar nrparam ncparam) (rparams : Fin nrparam → R)
    (cparams : Fin ncparam → K) : Env R (List.replicate k.nreal Ty.real) :=
  Env.reals (fun j => if j < nfront nrparam ncparam then CMap.frontVal rparams cparams j
    else k.lits.getD (j - nfront nrparam ncparam) 0) _

/-- The parameters of `cmapN k r`: the integers `f` of the layouts, then the real parameters. -/
def ComplexMapExpr.layoutParams (k : ComplexMapExpr R K nvar nrparam ncparam) (r : Nat) (f : Nat → Int)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) : Env R (CMap.sig nvar r k.nreal).params :=
  Env.append (Env.ints f (MapExpr.nInts nvar r)) (k.kernelParams rparams cparams)

/-- The parameters of `rgmapN k r`. -/
def RealMapExpr.layoutParams (k : RealMapExpr R K nvar nrparam ncparam) (r : Nat) (f : Nat → Int)
    (rparams : Fin nrparam → R) (cparams : Fin ncparam → K) : Env R (CMap.sig nvar r k.nreal).params :=
  Env.append (Env.ints f (MapExpr.nInts nvar r)) (k.kernelParams rparams cparams)

end Params

/-! ### The families of the kernels -/

/-- The kernels `(cmapN k r).toKernel` of a tree, a family indexed by the number of axes: what the registry of
compiled code holds for a complex tree (`Host.HasFamilyCode`). -/
def ComplexMapExpr.cmapFam (k : ComplexMapExpr R K (nvar + 1) nrparam ncparam) (r : Nat) : Kernel :=
  (k.cmapN r).toKernel

/-- The kernels `cmapFam k 0, …, cmapFam k 4`, each built when it is first read. -/
def ComplexMapExpr.cmapFamTable (k : ComplexMapExpr R K (nvar + 1) nrparam ncparam) : Array (Thunk Kernel) :=
  LazyCached.table 5 k.cmapFam

/-- `cmapFam k r` from its table: the kernel object a launch hands the backend. -/
@[inline] def ComplexMapExpr.cmapFamCached (k : ComplexMapExpr R K (nvar + 1) nrparam ncparam) (r : Nat) : Kernel :=
  LazyCached.get k.cmapFamTable k.cmapFam r

/-- The kernels `(rgmapN k r).toKernel` of a real tree of complex entries. -/
def RealMapExpr.rgmapFam (k : RealMapExpr R K nvar nrparam ncparam) (r : Nat) : Kernel := (k.rgmapN r).toKernel

/-- The kernels `rgmapFam k 0, …, rgmapFam k 4`, each built when it is first read. -/
def RealMapExpr.rgmapFamTable (k : RealMapExpr R K nvar nrparam ncparam) : Array (Thunk Kernel) :=
  LazyCached.table 5 k.rgmapFam

/-- `rgmapFam k r` from its table. -/
@[inline] def RealMapExpr.rgmapFamCached (k : RealMapExpr R K nvar nrparam ncparam) (r : Nat) : Kernel :=
  LazyCached.get k.rgmapFamTable k.rgmapFam r

end NumLean
