module

public import NumLean.Kernel.Host.Jit.KernelOps
public import NumLean.Kernel.Ops.MapLemmas
public import NumLean.Interface.Host.BufferTensorKernel

/-!
# The element-wise maps of the host scalars by the JIT

The methods `tensorMap` and `tensorZip` of NumLean's instances of `TensorKernelOps` at `Float32` and `Float64`
(`Kernel/Host/Ops/MapMax.lean`) receive the tree `k` of the map as a value: generic code calls them
(`Tensor.map` at a scalar that is a variable, whose `map_code` finds no compiled code). Logically they are
NumLean's loops (`Buffer.tensorMap f`, `Buffer.tensorZip f`), here `mapB`, `zipB`. Their compiled code (`@[csimp]`,
`Lemmas.mapB_eq_impl`, `zipB_eq_impl`) is the loop below `floor` entries and, from `floor` on, the kernel of the
tree through the layouts (`Ops.map`, `Ops.zip`) launched by the host at the host scalar `hs` (`kernelOpsAt`): the
kernel compiled at its first launch by the JIT, the loop where there is no compiled code. Both are
`Vector.tensorMap f` (`Ops.Lemmas.toVector_map` and the law of the loop), which proves the swap: nothing is
assumed here beyond the launches of the JIT.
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

/-- The map by the kernel of the tree, launched by the host at the host scalar `hs` (the JIT). Neither inlined nor
specialized: a caller of `mapBImpl` keeps the loop of `f` specialized and calls this function for the rest (one
copy of the launch, not one per call site). -/
@[noinline, nospecialize] def mapJit {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) {nparam : Nat} (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) {r : Rank} {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor K (Fin n) :=
  letI : KernelOps K := kernelOpsAt (some hs)
  Ops.map k params xs xmap hx

/-- The compiled code of `mapB`: the loop below `floor` entries, the kernel of the tree by the JIT from `floor` on. -/
@[inline] def mapBImpl {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) (floor : Nat) {nparam : Nat} (f : K → K) (k : MapExpr K 1 nparam)
    (params : Fin nparam → K) (_hk : IsMap₁ k params f) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) : Tensor K (Fin n) :=
  if shape.numel < floor then Buffer.tensorMap f xs xmap hx else mapJit hs k params xs xmap hx

/-- **The zip of a host scalar**: logically NumLean's loop `Buffer.tensorZip f`; its compiled code is `zipBImpl`. -/
def zipB {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (_hs : HostScalar K (Buffer K)) (_floor : Nat) {nparam : Nat} (f : K → K → K) (_k : MapExpr K 2 nparam)
    (_params : Fin nparam → K) (_hk : IsMap₂ _k _params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  Buffer.tensorZip f xs xmap hx ys ymap

/-- The zip by the kernel of the tree, launched by the host at the host scalar `hs` (the JIT); see `mapJit`. -/
@[noinline, nospecialize] def zipJit {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) {nparam : Nat} (k : MapExpr K 2 nparam)
    (params : Fin nparam → K) {r : Rank} {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n))
    (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  letI : KernelOps K := kernelOpsAt (some hs)
  Ops.zip k params xs xmap hx ys ymap

/-- The compiled code of `zipB`: the loop below `floor` entries, the kernel of the tree by the JIT from `floor` on. -/
@[inline] def zipBImpl {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps K Rt] (hs : HostScalar K (Buffer K)) (floor : Nat) {nparam : Nat} (f : K → K → K) (k : MapExpr K 2 nparam)
    (params : Fin nparam → K) (_hk : IsMap₂ k params f) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (hx : xmap.Injective) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  if shape.numel < floor then Buffer.tensorZip f xs xmap hx ys ymap else zipJit hs k params xs xmap hx ys ymap

/-- **The compiled map of a host scalar is its map** (`@[csimp]`): both are `Vector.tensorMap f`. -/
@[csimp] theorem Lemmas.mapB_eq_impl : @mapB = @mapBImpl := by
  funext K nb _ _ _ _ Rt _ hs floor nparam f k params hk r n shape xs xmap hx
  unfold mapB mapBImpl mapJit
  split
  · rfl
  · let _ : KernelOps K := kernelOpsAt (some hs)
    apply Tensor.Lemmas.toVector_injective
    rw [Ops.Lemmas.toVector_map k params f hk xs xmap hx]
    exact Tensor.Lemmas.toVector_ofVector _

/-- **The compiled zip of a host scalar is its zip** (`@[csimp]`): both are `Vector.tensorZip f`. -/
@[csimp] theorem Lemmas.zipB_eq_impl : @zipB = @zipBImpl := by
  funext K nb _ _ _ _ Rt _ hs floor nparam f k params hk r m n shape xs xmap hx ys ymap
  unfold zipB zipBImpl zipJit
  split
  · rfl
  · let _ : KernelOps K := kernelOpsAt (some hs)
    apply Tensor.Lemmas.toVector_injective
    rw [Ops.Lemmas.toVector_zip k params f hk xs xmap hx ys ymap]
    exact Tensor.Lemmas.toVector_ofVector _

end NumLean.KernelLang.Host.Jit
