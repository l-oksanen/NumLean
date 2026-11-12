module

public import NumLean.Data.Vector.LayoutMap
public import NumLean.Data.Tensor.Layout
public import NumLean.Interfaces.Fold.Lemmas
public import NumLean.Meta.ForAll
public import NumLean.Mathlib.Algebra.Star.StarIf

@[expose] public section

set_option backward.do.legacy false

namespace NumLean
namespace Vector

open Tensor

variable {K : Type} {m n : Nat} {r : Rank} {shape : Shape r}


def tensorSum [Add K] [Zero K]
    (xs : Vector K n) (xmap : Layout shape h(n)) : K := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + xs[xmap i]
  return acc


def tensorAxpy [Add K] [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi + a * getElem xs (xmap i : Nat) (by
    simpa using xmap.eval_toScalar_lt i.val i.isLt)


def tensorAxpySelf [Add K] [Mul K] (a : K)
    (data : Vector K n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Vector K n :=
  Layout.map₂ dstMap srcMap data fun _ x y => x + a * y


def tensorScal [Mul K] (a : K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => a * xi


/-- Apply `f` to the entries of `xs` selected by the injective layout `xmap`; the other entries are
unchanged. -/
def tensorMap (f : K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => f xi


/-- Replace the entries of `xs` selected by the injective layout `xmap` by `f xᵢ yᵢ`, where `yᵢ` is
the entry of `ys` at the same logical index under `ymap`. The first operand is the destination, as
in `Buffer.zipWithInPlace`. -/
def tensorZip (f : K → K → K)
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective)
    (ys : Vector K m) (ymap : Layout shape h(m)) : Vector K n :=
  Layout.map xmap xs fun i xi => f xi (getElem ys (ymap i : Nat) (by
    simpa using ymap.eval_toScalar_lt i.val i.isLt))


/-- Sesquilinear dot product `∑ᵢ star xᵢ * yᵢ`: conjugate-linear in the **first** argument
(Mathlib's `Inner` convention), so on a complex scalar it is the Hermitian inner product. On a real
scalar `star` is the identity. -/
def tensorDot [Add K] [Mul K] [Zero K] [Star K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m)) : K := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + star xs[xmap i] * ys[ymap i]
  return acc


def tensorMul [Mul K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi * getElem xs (xmap i : Nat) (by
    simpa using xmap.eval_toScalar_lt i.val i.isLt)


def tensorProd [Mul K] [One K]
    (xs : Vector K n) (xmap : Layout shape h(n)) : K := Id.run do
  let mut acc := 1
  for_all i in 0...shape do
    acc := acc * xs[xmap i]
  return acc


def tensorDiv [Div K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (ys : Vector K m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Vector K m :=
  Layout.map ymap ys fun i yi => yi / getElem xs (xmap i : Nat) (by
    simpa using xmap.eval_toScalar_lt i.val i.isLt)


def tensorInv [Inv K]
    (xs : Vector K n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Vector K n :=
  Layout.map xmap xs fun _ xi => xi⁻¹


/-- Matrix vector multiplication `y ← alpha * op(A) x + beta * y`, where `op(A)` is `A` with every
entry replaced by `star a` when `conjA` is set. With `beta = none`, `y` is a destination only: it is
not read and every selected entry is overwritten with `alpha * op(A) x`. -/
def tensorGemv [Add K] [Mul K] [Zero K] [Star K] {an xn yn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn))
    (y : Vector K yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Vector K yn :=
  Layout.map ymap y fun i yi =>
    let s := alpha * (Fold.fold (0...cols) 0 fun j _hj acc =>
      acc + starIf conjA (getElem A (amap (i.val.prod j) : Nat) (by
        apply amap.eval_toScalar_lt
        exact ⟨i.isLt, (HTuple.Range.lt_of_mem_zero_range _hj)⟩)) *
        getElem x (xmap j : Nat) (by
          exact xmap.eval_toScalar_lt_of_mem j _hj))
    match beta with
    | some β => s + β * yi
    | none => s


/-- Add an outer product of two vectors to a matrix. -/
def tensorGer [Add K] [Mul K] {an xn yn : Nat}
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : K)
    (x : Vector K xn) (xmap : Layout rows h(xn))
    (y : Vector K yn) (ymap : Layout cols h(yn))
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Vector K an :=
  Layout.map amap A fun ij Aij =>
    match ij with
    | ⟨.prod i j, _hij⟩ =>
        Aij + alpha * getElem x (xmap i : Nat) (by
          exact xmap.eval_toScalar_lt i _hij.1) *
          getElem y (ymap j : Nat) (by
            exact ymap.eval_toScalar_lt j _hij.2)


/-- Batched matrix matrix multiplication
`C[b] ← alpha * op(A[b]) op(B[b]) + beta * C[b]` for every batch index `b` of `bs`.

The batch is the first factor of the source of all three layouts. A layout that ignores the batch
axis (batch stride `0`) marks an operand shared by all batch entries; `cmap` is injective. A
conjugation flag `conjA`, `conjB` reads `star a` for the entries of that operand. With
`beta = none`, `C` is a destination only: it is not read and every selected entry is overwritten
with `alpha * op(A[b]) op(B[b])`. Each entry is the same left fold over `ks` as in the unbatched
product. -/
def tensorGemm [Add K] [Mul K] [Zero K] [Star K] {an bn cn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Vector K cn) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (_hcmap : cmap.Injective) : Vector K cn :=
  Layout.map cmap C fun bij Cij =>
    match bij with
    | ⟨.prod b (.prod i j), _hij⟩ =>
        let s := alpha * (Fold.fold (0...ks) 0 fun k _hk acc =>
          acc + starIf conjA (getElem A (amap (b.prod (i.prod k)) : Nat) (by
            apply amap.eval_toScalar_lt
            exact ⟨_hij.1, _hij.2.1, (HTuple.Range.lt_of_mem_zero_range _hk)⟩)) *
            starIf conjB (getElem B (bmap (b.prod (k.prod j)) : Nat) (by
              apply bmap.eval_toScalar_lt
              exact ⟨_hij.1, (HTuple.Range.lt_of_mem_zero_range _hk), _hij.2.2⟩)))
        match beta with
        | some β => s + β * Cij
        | none => s


/-- Matrix vector multiplication into a fresh dense output: the result is the row-major tensor of
`alpha * op(A) x` over `rows`, where `op(A)` is `A` with every entry replaced by `star a` when `conjA`
is set. Entry `i` (in the row-major order of `i`) is `alpha * ∑ⱼ op(A)ᵢⱼ xⱼ`.

The `Vector.replicate _ 0` is a placeholder for the destination of `tensorGemv`: with `beta = none`
it is not read, and the row-major layout covers every entry, so every entry is overwritten. -/
def tensorGemvNew [Add K] [Mul K] [Zero K] [Star K] {an xn : Nat}
    {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (conjA : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod rows cols) h(an))
    (x : Vector K xn) (xmap : Layout cols h(xn)) : Vector K rows.numel :=
  tensorGemv conjA alpha none A amap x xmap (Vector.replicate _ 0)
    (FinHTupleMap.rowMajorMap rows) (FinHTupleMap.injective_rowMajorMap rows)


/-- Batched matrix matrix multiplication into a fresh dense output: the result is the row-major
tensor over `(b, i, j)` whose entry `b i j` is `alpha * ∑ₖ op(A[b])ᵢₖ op(B[b])ₖⱼ`, where `op` replaces
every entry by its `star` when the flag `conjA`, `conjB` of the operand is set.

The `Vector.replicate _ 0` is a placeholder for the destination of `tensorGemm`: with `beta = none`
it is not read, and the row-major layout covers every entry, so every entry is overwritten. -/
def tensorGemmNew [Add K] [Mul K] [Zero K] [Star K] {an bn : Nat}
    {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Vector K an) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Vector K bn) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Vector K (bs.prod (is.prod js)).numel :=
  tensorGemm conjA conjB alpha none A amap B bmap (Vector.replicate _ 0)
    (FinHTupleMap.rowMajorMap (bs.prod (is.prod js)))
    (FinHTupleMap.injective_rowMajorMap _)
