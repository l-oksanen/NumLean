module

public import NumLean.Data.Vector.LayoutMap
public import NumLean.Data.Tensor.Layout
public import NumLean.Interfaces.Fold.Lemmas
public import NumLean.Meta.ForAll

@[expose] public section

set_option backward.do.legacy false
set_option linter.unusedVariables false

namespace NumLean
namespace Vector

open Tensor


def tensorSum [Add K] [Zero K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n)) : K := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + xs[xmap i]
  return acc


def tensorAxpy [Add K] [Mul K] {m n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi + a * getElem xs (xmap i : Nat) (by
    simpa using xmap.eval_toScalar_lt i.val i.isLt)


def tensorAxpySelf [Add K] [Mul K] {n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (data : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (hdst : dstMap.Injective) (h : Disjoint srcMap.range dstMap.range) : Vector K n :=
  Layout.map₂ dstMap srcMap data fun _ x y => x + a * y


def tensorScal [Mul K] {n : Nat} {r : Rank} {shape : Shape r} (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => a * xi


/-- Sesquilinear dot product `∑ᵢ star xᵢ * yᵢ`: conjugate-linear in the **first** argument
(Mathlib's `Inner` convention), so on a complex scalar it is the Hermitian inner product. On a real
scalar `star` is the identity. -/
def tensorDot [Add K] [Mul K] [Zero K] [Star K] {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) : K := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + star xs[xmap i] * ys[ymap i]
  return acc


def tensorMul [Mul K] {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi * getElem xs (xmap i : Nat) (by
    simpa using xmap.eval_toScalar_lt i.val i.isLt)


def tensorProd [Mul K] [One K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n)) : K := Id.run do
  let mut acc := 1
  for_all i in 0...shape do
    acc := acc * xs[xmap i]
  return acc


def tensorDiv [Div K] {m n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi / getElem xs (xmap i : Nat) (by
    simpa using xmap.eval_toScalar_lt i.val i.isLt)


def tensorInv [Inv K] {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Vector K n) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => xi⁻¹


/-- Matrix vector multiplication. -/
def tensorGemv [Add K] [Mul K] [Zero K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (hymap : ymap.Injective) : Vector K yn :=
  Layout.map ymap y fun i yi =>
    alpha * (Fold.fold (0...cols) 0 fun j _hj acc =>
      acc + getElem A (amap (i.val.prod j) : Nat) (by
        apply amap.eval_toScalar_lt
        exact ⟨i.isLt, (HTuple.Range.mem_iff_le_lt.mp _hj).2⟩) *
        getElem x (xmap j : Nat) (by
          exact xmap.eval_toScalar_lt_of_mem j _hj))
    + beta * yi


/-- Add an outer product of two vectors to a matrix. -/
def tensorGer [Add K] [Mul K] {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Vector K xn) (xmap : Layout rows h(xn))
    (y : Vector K yn) (ymap : Layout cols h(yn))
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (hamap : amap.Injective) : Vector K an :=
  Layout.map amap A fun ij Aij =>
    match ij with
    | ⟨.prod i j, _hij⟩ =>
        Aij + alpha * getElem x (xmap i : Nat) (by
          exact xmap.eval_toScalar_lt i _hij.1) *
          getElem y (ymap j : Nat) (by
            exact ymap.eval_toScalar_lt j _hij.2)


/-- Matrix matrix multiplication -/
def tensorGemm [Add K] [Mul K] [Zero K] {an bn cn : Nat}
    {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Vector K an) (amap : Layout (.prod is ks) h(an))
    (B : Vector K bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod is js) h(cn))
    (hcmap : cmap.Injective) : Vector K cn :=
  Layout.map cmap C fun ij Cij =>
    match ij with
    | ⟨.prod i j, _hij⟩ =>
        alpha * (Fold.fold (0...ks) 0 fun k _hk acc =>
          acc + getElem A (amap (i.prod k) : Nat) (by
            apply amap.eval_toScalar_lt
            exact ⟨_hij.1, (HTuple.Range.mem_iff_le_lt.mp _hk).2⟩) *
            getElem B (bmap (k.prod j) : Nat) (by
              apply bmap.eval_toScalar_lt
              exact ⟨(HTuple.Range.mem_iff_le_lt.mp _hk).2, _hij.2⟩))
        + beta * Cij
