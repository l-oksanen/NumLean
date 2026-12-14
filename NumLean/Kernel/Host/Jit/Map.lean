/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Ops.MapLemmas
public import NumLean.Interface.Host.BufferTensorKernel

/-!
# The element-wise maps of the host scalars by the JIT

The methods `tensorMap` and `tensorZip` of NumLean's instances of `TensorKernelOps` at `Float32` and `Float64`
(`Kernel/Host/MapAuto.lean`) receive the tree `k` of the map as a value: generic code calls them
(`Tensor.map` at a scalar that is a variable, whose `map_code` finds no compiled code). Logically they are
NumLean's loops (`Buffer.tensorMap f`, `Buffer.tensorZip f`), here `mapB`, `zipB`. Their compiled code (`@[csimp]`,
`Lemmas.mapB_eq_impl`, `zipB_eq_impl`) is the loop below `floor` entries and, from `floor` on, the kernel of the
tree through the layouts (`Ops.map`, `Ops.zip`) launched by the host at the host scalar `hs` (`kernelOpsAt`): the
kernel compiled at its first launch by the JIT. Both are `Vector.tensorMap f` (`Ops.Lemmas.toVector_map` and the
law of the loop), which proves the swap: nothing is assumed here beyond the launches of the JIT.

**Without the JIT** (`NUMLEAN_JIT=off`, no C compiler, a compilation that fails) the launch is not made: the JIT
launch is taken only when `kernelServed` says that the prepared kernel it launches (of the object `mapKernelOf`,
`zipKernelOf`) has a body; otherwise the loop of `f`. So a map runs the loop at every size, as the instance did
before the JIT, never the interpreter (which stops a launch above `semanticsSmall` entries). The two branches are
equal (`Lemmas.mapJit_eq`, `zipJit_eq`), so the answer of `kernelServed` changes no value. It is asked once per
kernel object (the resolution, and its failure, are kept in the cell of the prepared kernel); the caller's path
has the comparison with the floor inline (the floor a constant, `mapFloor64` …), then, from the floor on, calls
(`mapServed`, `mapJit`, and the loop out of line `mapLoopFar` when the JIT has no body: not inlined): below the
floor the loop and one comparison, nothing of the JIT built or called (`Tests/IR/TensorKernelIR.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

open NumLean NumLean.Tensor

variable {K : Type} {nb : Nat} [ByteRepr K nb] [NeZero nb] [ROps K] [HasDefaultFlatRepr K (Buffer K)]

/-- **The map of a host scalar**: logically NumLean's loop `Buffer.tensorMap f`; its compiled code is `mapBImpl`. -/
def mapB {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (_hs : HostScalar K (Buffer K)) (_floor : Nat) {nparam : Nat} (f : K → K) (_k : MapExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsMap₁ _k _params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor K (Fin n) :=
  Buffer.tensorMap f xs xmap hx

-- the kernel is that of the tree of the map, known at run time only
set_option linter.numlean.jitSites false in
/-- The map by the kernel of the tree, launched by the host at the host scalar `hs` (the JIT). Neither inlined nor
specialized: a caller of `mapBImpl` keeps the loop of `f` specialized and calls this function for the rest (one
copy of the launch, not one per call site). -/
@[noinline, nospecialize] def mapJit {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) {nparam : Nat} (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor K (Fin n) :=
  letI : KernelOps K := kernelOpsAt (some hs)
  Ops.map k params xs xmap hx

/-- **The kernel object that `mapJit` launches** (`Ops.map`: the family of the tree at the rank of the normalised
axes of the layout): the prepared kernel of this object is the one whose body the launch takes. -/
@[noinline] def mapKernelOf {nparam : Nat} (k : MapExpr K 1 nparam) {r : Rank} {n : Nat} {shape : Shape r}
    (xmap : Layout shape h(n)) : Kernel :=
  MapExpr.mapFamCached k (Layout.grid1 xmap).dims.length

/-- **The loop is the map by the JIT** (both are `Vector.tensorMap f`). -/
theorem Lemmas.mapJit_eq {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K))
    {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam) (params : Fin nparam → K) (hk : IsMap₁ k params f)
    {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    Buffer.tensorMap f xs xmap hx = mapJit hs k params xs xmap hx := by
  unfold mapJit
  let _ : KernelOps K := kernelOpsAt (some hs)
  apply Tensor.Lemmas.toVector_injective
  rw [Ops.Lemmas.toVector_map k params f hk xs xmap hx]
  exact Tensor.Lemmas.toVector_ofVector _

/-- NumLean's loop of `f` out of line (specialized on `f` at the call site, not inlined): the map from the floor on
when the JIT has no body, so that the call site has one copy of the loop, the one below the floor. -/
@[noinline, specialize] def mapLoopFar (f : K → K) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor K (Fin n) :=
  Buffer.tensorMap f xs xmap hx

/-- Whether the JIT has the body of the kernel that `mapJit` launches (`kernelServed` of `mapKernelOf`). Not
inlined: asked by `mapBImpl` from `floor` entries on only, so that nothing of the JIT is on the path of a small map. -/
@[noinline] def mapServed (hs : HostScalar K (Buffer K)) {nparam : Nat} (k : MapExpr K 1 nparam)
    {r : Rank} {n : Nat} {shape : Shape r} (xmap : Layout shape h(n)) : Bool :=
  kernelServed hs (mapKernelOf k xmap)

/-- The compiled code of `mapB`: the loop below `floor` entries; from `floor` on the kernel of the tree by the JIT
when the JIT has its body, else the loop. **Below the floor a map costs the loop and one comparison**: the test
`shape.numel < floor` is inline and first, and the tree, the parameters and every call of the JIT (`mapServed`,
`mapJit`) are in the other branch only (`Tests/IR/TensorKernelIR.lean`). After `map_code`'s own test of the same
floor (`mapRunFn₁`), the compiler shares the lookup and knows the answer, so that branch is the loop alone. -/
@[inline] def mapBImpl {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) (floor : Nat) {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) (_hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor K (Fin n) :=
  if shape.numel < floor then Buffer.tensorMap f xs xmap hx
  else if mapServed hs k xmap then mapJit hs k params xs xmap hx
  else mapLoopFar f xs xmap hx

/-- **The zip of a host scalar**: logically NumLean's loop `Buffer.tensorZip f`; its compiled code is `zipBImpl`. -/
def zipB {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (_hs : HostScalar K (Buffer K)) (_floor : Nat) {nparam : Nat} (f : K → K → K) (_k : MapExpr K 2 nparam)
    (_params : Fin nparam → K) (_hk : IsMap₂ _k _params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  Buffer.tensorZip f xs xmap hx ys ymap

-- the kernel is that of the tree of the map, known at run time only
set_option linter.numlean.jitSites false in
/-- The zip by the kernel of the tree, launched by the host at the host scalar `hs` (the JIT); see `mapJit`. -/
@[noinline, nospecialize] def zipJit {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) {nparam : Nat} (k : MapExpr K 2 nparam)
    (params : Fin nparam → K) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  letI : KernelOps K := kernelOpsAt (some hs)
  Ops.zip k params xs xmap hx ys ymap

/-- **The kernel object that `zipJit` launches** (`Ops.zip`), as `mapKernelOf`. -/
@[noinline] def zipKernelOf {nparam : Nat} (k : MapExpr K 2 nparam) {r : Rank} {m n : Nat} {shape : Shape r}
    (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Kernel :=
  MapExpr.mapFamCached k (Layout.grid2 xmap ymap).dims.length

/-- **The loop is the zip by the JIT** (both are `Vector.tensorZip f`). -/
theorem Lemmas.zipJit_eq {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K))
    {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam) (params : Fin nparam → K) (hk : IsMap₂ k params f)
    {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Buffer.tensorZip f xs xmap hx ys ymap = zipJit hs k params xs xmap hx ys ymap := by
  unfold zipJit
  let _ : KernelOps K := kernelOpsAt (some hs)
  apply Tensor.Lemmas.toVector_injective
  rw [Ops.Lemmas.toVector_zip k params f hk xs xmap hx ys ymap]
  exact Tensor.Lemmas.toVector_ofVector _

/-- NumLean's loop of `f` out of line, as `mapLoopFar`. -/
@[noinline, specialize] def zipLoopFar (f : K → K → K) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  Buffer.tensorZip f xs xmap hx ys ymap

/-- Whether the JIT has the body of the kernel that `zipJit` launches, as `mapServed`. -/
@[noinline] def zipServed (hs : HostScalar K (Buffer K)) {nparam : Nat} (k : MapExpr K 2 nparam)
    {r : Rank} {m n : Nat} {shape : Shape r} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Bool :=
  kernelServed hs (zipKernelOf k xmap ymap)

/-- The compiled code of `zipB`: the loop below `floor` entries; from `floor` on the kernel of the tree by the JIT
when the JIT has its body, else the loop. Below the floor the loop and one comparison, as `mapBImpl`. -/
@[inline] def zipBImpl {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) (floor : Nat) {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam)
    (params : Fin nparam → K) (_hk : IsMap₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  if shape.numel < floor then Buffer.tensorZip f xs xmap hx ys ymap
  else if zipServed hs k xmap ymap then zipJit hs k params xs xmap hx ys ymap
  else zipLoopFar f xs xmap hx ys ymap

/-- **The compiled map of a host scalar is its map** (`@[csimp]`): both are `Vector.tensorMap f`. -/
@[csimp] theorem Lemmas.mapB_eq_impl : @mapB = @mapBImpl := by
  funext K nb _ _ _ _ Rt _ hs floor nparam f k params hk r n shape xs xmap hx
  unfold mapB mapBImpl
  split
  · rfl
  split
  · exact Lemmas.mapJit_eq hs f k params hk xs xmap hx
  · rfl

/-- **The compiled zip of a host scalar is its zip** (`@[csimp]`): both are `Vector.tensorZip f`. -/
@[csimp] theorem Lemmas.zipB_eq_impl : @zipB = @zipBImpl := by
  funext K nb _ _ _ _ Rt _ hs floor nparam f k params hk r m n shape xs xmap hx ys ymap
  unfold zipB zipBImpl
  split
  · rfl
  split
  · exact Lemmas.zipJit_eq hs f k params hk xs xmap hx ys ymap
  · rfl

end NumLean.KernelLang.Host.Jit
