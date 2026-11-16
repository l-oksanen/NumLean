module

public import NumLean.Tensor.Algebra.Ops
public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.BufferOps
public import NumLean.Storage.BufferOpsLemmas
public import NumLean.Storage.Internal.BufferOps
public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Interface.Host.Internal.Buffer

/-! # The real action on complex tensors

The instances that complete the entry-wise operations of `Tensor/Algebra/Ops.lean` at complex
storages.

`SMul R`, `Axpy R` and `Inner R` on every tensor stored in `Buffer K`, for a complex pair `K` over
its real scalar `R` (`[RCOps R K] [ComplexPairOps R K]`: `Complex64` over `Float64`, `Complex32`
over `Float32`), generic in the element type `X` and the index type `I`. `ComplexPairOps` keeps the
instances off the real tensors (`K = R`), where the storage instances `Tensor.instSMul`, … are the
action. Logically they are `Buffer` loops over the `nI * nX` complex elements:

* `realScal a x`: `Buffer.mapInPlace` of `make (a * re z) (a * im z)`;
* `realAxpy a x y`: `Buffer.zipWithInPlace` of `make (re v + a * re w) (im v + a * im w)`, written
  at the bytes of `y`;
* `realInner x y`: `∑ₖ re xₖ * re yₖ + im xₖ * im yₖ`, summed in the four lanes of the native
  `Complex64` kernel (`Complex64.Native.realDot`).

At run time `realScal` and `realAxpy` are these loops (in place when the destination is exclusive),
and `realInner` is the `USize` loop `realInnerLoop` over `Buffer.uget` with four accumulators.
`Complex64` runs its native kernels instead: `Interface/Host/Internal/Complex64/RealAction.lean` attaches them with
`@[implemented_by]` to `Complex64.realScal`, `realAxpy` and `realInner`, whose logical bodies are
the ones here, and its instances take priority over the generic ones (`priority := low` here).

No generic instance derives one scalar's operations from another's (restriction of scalars, or a real action
through `algebraMap`/`re`): at `K = R` such an instance would duplicate the direct one without being
definitionally equal to it. So the real action on complex storage is given per storage type, where the storage
scalar is syntactically different from the real one: `Axpy Float64 Complex64`, `Inner Float64 Complex64`,
`Axpy Float32 Complex32` and `Inner Float32 Complex32` on the scalars; on tensors in `Buffer K` the generic
instances below, which need `ComplexPairOps R K` and so never apply at `K = R`, with the native `Complex64`
versions `Tensor.instSMulRealComplex64`, `instAxpyRealComplex64` and `instInnerRealComplex64` chosen first.
At `ℂ` the instances of Mathlib are used, never a second NumLean one: `SMul ℝ (ℂ^[n])` comes from
`NormedSpace.complexToReal`. `Inner ℝ (ℂ^[n])` is deliberately not an instance, because Mathlib makes
`InnerProductSpace.complexToReal` a `def` (as an instance it would be a diamond with
`PiLp.innerProductSpace`); activate it locally with
`attribute [local instance] InnerProductSpace.complexToReal` (`complexTensor_real_inner_eq_re` in
`Tests/Algebra/VectorSpaceDiamonds.lean`).

These operations have no rounding law yet (the rounding laws of the complex scalars are
`LawfulRoundingRCOps` in `Rounding/Instances.lean`); the agreement
with the route through the complex scalar is checked on finite data in
`Tests/Scalar/RealOnComplexEval.lean` and `Tests/Tensor/Complex32Tensor.lean`. -/

@[expose] public section

namespace NumLean.Tensor

variable {X : Type u} {I : Type v} {R K : Type} {nK nX nI : Nat} [ByteRepr K nK] [NeZero nK]
  [HasDefaultFlatRepr X (Buffer K)] [HasFlatRepr X (Buffer K) nX] [IndexType I nI]
  [FieldOps R] [RCOps R K] [ComplexPairOps R K]

/-- `a` times both components of every complex element. -/
@[inline] def realScal (a : R) (x : Tensor X I) : Tensor X I :=
  { data := Buffer.mapInPlace (fun z : K => RCOps.make (a * RCOps.re z) (a * RCOps.im z)) x.data
    size_data := (Buffer.size_mapInPlace ..).trans x.size_data }

/-- `y + a • x` componentwise, written at the bytes of `y`. -/
@[inline] def realAxpy (a : R) (x y : Tensor X I) : Tensor X I :=
  { data := Buffer.zipWithInPlace
      (fun v w : K => RCOps.make (RCOps.re v + a * RCOps.re w) (RCOps.im v + a * RCOps.im w))
      y.data x.data (x.size_data.trans y.size_data.symm)
    size_data := (Buffer.size_zipWithInPlace ..).trans y.size_data }

/-- The rest of `realInner` from element `i` on, with the lanes `l₀ … l₃` so far: two elements per
step (`i` even), the `re` and `im` products of element `i` into `l₀`, `l₁` and those of element
`i + 1` into `l₂`, `l₃`; a last odd element goes into `l₀`, `l₁`, and the result is
`(l₀ + l₁) + (l₂ + l₃)`. Elements are read with `Buffer.uget` below `n`; the bounds are `lcProof`
(the caller passes `n ≤` the sizes) and `i + 1` does not wrap since `i < n < USize.size`. -/
@[specialize] unsafe def realInnerLoop (x y : Buffer K) (n i : USize) (l₀ l₁ l₂ l₃ : R) : R :=
  if i + 1 < n then
    let a := x.uget i lcProof
    let b := y.uget i lcProof
    let c := x.uget (i + 1) lcProof
    let d := y.uget (i + 1) lcProof
    realInnerLoop x y n (i + 2) (l₀ + RCOps.re a * RCOps.re b) (l₁ + RCOps.im a * RCOps.im b)
      (l₂ + RCOps.re c * RCOps.re d) (l₃ + RCOps.im c * RCOps.im d)
  else if i < n then
    let a := x.uget i lcProof
    let b := y.uget i lcProof
    ((l₀ + RCOps.re a * RCOps.re b) + (l₁ + RCOps.im a * RCOps.im b)) + (l₂ + l₃)
  else
    (l₀ + l₁) + (l₂ + l₃)

/-- Run-time body of `realInner`, attached with `@[implemented_by]`: `realInnerLoop` over the
`nI * nX` complex elements from `0`, with the lanes starting at `0`. Sound because arrays have
fewer than `USize.size` elements, so `(nI * nX).toUSize` does not wrap, and both buffers hold
`nI * nX` elements (`size_data`), so the reads below it are in bounds. -/
@[inline] unsafe def realInnerImpl (x y : Tensor X I) : R :=
  let z : R := 0
  realInnerLoop x.data y.data (nI * nX).toUSize 0 z z z z

/-- `∑ₖ re xₖ * re yₖ + im xₖ * im yₖ` over the interleaved components `re₀, im₀, re₁, …`, summed
in the four lanes of the native `Complex64` kernel: lane `j` takes the components `k ≡ j (mod 4)`
in index order, and the result is `(l₀ + l₁) + (l₂ + l₃)`. Element `i` puts its `re` product in
lane `0` (`i` even) or `2` (`i` odd) and its `im` product in lane `1` or `3`. -/
@[implemented_by realInnerImpl]
def realInner (x y : Tensor X I) : R :=
  let lanes := Fin.foldl (nI * nX) (fun (l : R × R × R × R) k =>
      let a := x.data.get k.1 (Nat.lt_of_lt_of_eq k.2 x.size_data.symm)
      let b := y.data.get k.1 (Nat.lt_of_lt_of_eq k.2 y.size_data.symm)
      if k.1 % 2 = 0 then
        (l.1 + RCOps.re a * RCOps.re b, l.2.1 + RCOps.im a * RCOps.im b, l.2.2.1, l.2.2.2)
      else
        (l.1, l.2.1, l.2.2.1 + RCOps.re a * RCOps.re b, l.2.2.2 + RCOps.im a * RCOps.im b))
    (0, 0, 0, 0)
  (lanes.1 + lanes.2.1) + (lanes.2.2.1 + lanes.2.2.2)

/-- `r • x` scales every real component of the interleaved data by `r`. Low priority, so the
native `Complex64` instance (`instSMulRealComplex64`) is chosen at `Buffer Complex64`. Like
`Tensor.instSMul`, it updates `x` in place when its storage is exclusive; a shared `x` is copied
first (one allocation). -/
instance (priority := low) instSMulReal : SMul R (Tensor X I) :=
  ⟨realScal⟩

/-- `axpy a x y = y + a • x`; like `Tensor.instAxpy` it updates `y` in place when its storage is
exclusive (`x` is only read); a shared `y` is copied first (one allocation). -/
instance (priority := low) instAxpyReal : Axpy R (Tensor X I) :=
  ⟨realAxpy⟩

/-- The real part of the sesquilinear complex `dot`: `∑ re x * re y + im x * im y`. -/
instance (priority := low) instInnerReal : Inner R (Tensor X I) :=
  ⟨realInner⟩

end NumLean.Tensor
