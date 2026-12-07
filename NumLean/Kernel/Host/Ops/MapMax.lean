module

public import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Host.Compiled.Registry
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Ops.MapReduce
public meta import NumLean.Kernel.Lib.MapReduce
public import NumLean.Interface.Host.BufferTensorKernel
public import NumLean.Kernel.Host.Jit.Map

/-!
# The compiled fold of the maximum of `maxEntry` and `minEntry` at `Float32` and `Float64`

`Tensor.maxEntry` is `x.mapMax fun v => v` and `Tensor.minEntry` is `-(x.mapMax fun v => -v)`: they are written once,
generic in the scalar, so `map_code` at their call site finds no code (`Host/Compiled/Registry.lean`, the known gap). Their
trees are fixed: `var 0` and `neg (var 0)`. Here the library compiles the folds of these two trees once
(`Host.maxVar64`, `maxNeg64`, `maxVar32`, `maxNeg32`: `MapExpr.maxN`, members `0` and `1`), and the instances
`TensorKernelOps (Buffer Float64) Float64`, `… Float32` (`instTensorKernelOpsF64`, `…F32`) recognise the tree of a call
of `tensorMapMax` at run time (`MapExpr.isVar0`, `isNegVar0`, one test of a constructor): from the floor of the
tuning key `mapMax` on, the compiled fold of the library; otherwise NumLean's loop. The instance is resolved where the
scalar is concrete, so a generic `maxEntry`, `softmax`, `logSumExp` called at `Float64` runs the compiled fold.

The compiled fold is the left fold of `ROps.max` of the law (`Ops.Lemmas.mapMaxR_eq_foldl`), operation by operation,
so the instances are lawful with the laws of the generic loops (`instLawfulTensorKernelOpsF64`): no bit changes.
The maps and the zips are logically those of `instTensorKernelOpsBuffer`; their compiled code runs the kernel of
the tree by the JIT from the floor of the tuning keys `map` and `zip` on (`Host.Jit.mapB`, `zipB`,
`Kernel/Host/Jit/Map.lean`): generic code that maps at these scalars reaches compiled code. The instances carry the
certificate of their host scalar (`hostScalar64`, `hostScalar32`, `TensorKernelOps.hostScalar`).

Measured (`Benchmarks/Kernel/Host/MapBench.lean`, `ai/notes/kernel_host_benchmarks.md`): the compiled fold costs
`0.3` ns an entry against `2` ns for NumLean's loop of `ROps.max`.
-/

@[expose] public section

namespace NumLean.MapExpr

variable {K : Type} {nparam : Nat}

/-- The tree is the input: `var 0`. -/
def isVar0 : MapExpr K 1 nparam → Bool
  | .var _ => true
  | _ => false

/-- The tree is the negated input: `neg (var 0)`. -/
def isNegVar0 : MapExpr K 1 nparam → Bool
  | .neg (.var _) => true
  | _ => false

end NumLean.MapExpr

namespace NumLean.KernelLang.Host

open NumLean.Tensor

/-- The fold of the maximum of the tree `var 0` (the entries) at `Float64`, members `0` and `1`. -/
@[kernel_extern (members := 1)] def maxVar64 (r : Nat) : Kernel := ((.var 0 : MapExpr Float 1 0).maxN r).toKernel

/-- The fold of the maximum of the tree `neg (var 0)` (the negated entries) at `Float64`. -/
@[kernel_extern (members := 1)] def maxNeg64 (r : Nat) : Kernel :=
  ((.neg (.var 0) : MapExpr Float 1 0).maxN r).toKernel

/-- The fold of the maximum of the tree `var 0` at `Float32`. -/
@[kernel_extern (members := 1)] def maxVar32 (r : Nat) : Kernel := ((.var 0 : MapExpr Float32 1 0).maxN r).toKernel

/-- The fold of the maximum of the tree `neg (var 0)` at `Float32`. -/
@[kernel_extern (members := 1)] def maxNeg32 (r : Nat) : Kernel :=
  ((.neg (.var 0) : MapExpr Float32 1 0).maxN r).toKernel

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **The fold of the maximum of the tree `t` through a layout by its compiled member**, `none` when the family has
no member for the normalised axes of the layout. -/
@[inline] def mapMaxCompiled (t : MapExpr R 1 0) (F : Family (MapExpr.maxFam t) R) {n : Nat}
    {q : Rank} {shape : Shape q} (xs : R^[n]) (xmap : Layout shape h(n)) : Option R :=
  let L := Ops.layoutList ((Layout.axes1 xmap).map (·.1)) (Layout.offZ xmap) (Axes.strides (Layout.axes1 xmap) 0)
  let r := (Layout.dims1 xmap).length
  match F r with
  | some c => some (((t.maxN r).runHost c (t.foldParams r (fun j => L.getD j 0) (shape.numel : Int) ![])
      (AnyBuf.ofTensor xs, ()) (1 : Nat) (Tensor.replicate 0 : R^[1])
      (MapExpr.Lemmas.maxN_independent t _ _ _ ![] _ 1))[(0 : Fin 1)])
  | none => none

/-- **`tensorMapMax` with the compiled folds of the library**: from `floor` entries on, the compiled fold of
`maxVarFam` (`maxNegFam`) when the tree is `var 0` (`neg (var 0)`); NumLean's loop otherwise. -/
@[inline] def mapMaxAuto (FV : Family (MapExpr.maxFam (.var 0 : MapExpr R 1 0)) R)
    (FN : Family (MapExpr.maxFam (.neg (.var 0) : MapExpr R 1 0)) R) (floor : Nat) (f : R → R)
    {nparam : Nat} (k : MapExpr R 1 nparam) {m n : Nat} (xs : R^[n]) (xmap : Layout h(m + 1) h(n)) : R :=
  if m + 1 < floor then ArrayType.tensorMapMax f xs xmap
  else if k.isVar0 then (mapMaxCompiled (.var 0) FV xs xmap).getD (ArrayType.tensorMapMax f xs xmap)
  else if k.isNegVar0 then (mapMaxCompiled (.neg (.var 0)) FN xs xmap).getD (ArrayType.tensorMapMax f xs xmap)
  else ArrayType.tensorMapMax f xs xmap

end NumLean.KernelLang.Host

namespace NumLean.KernelLang.Host

/-- **The floor of the tuning key `map` at `Float64`**, a constant: the table is a literal of the build
(`Tuning.current`), so the floor is read once, at initialization, and a map compares its size with a value it
loads (`Host.Jit.mapBImpl`, and `map_code`'s `mapRunFn₁`, which compare with the same constant: the compiler shares
the comparison). Not inlined: a constant, not a lookup at every call. -/
@[noinline] def mapFloor64 : Nat := Tuning.current.f64.floor .map

/-- The floor of the tuning key `zip` at `Float64`, a constant (see `mapFloor64`). -/
@[noinline] def zipFloor64 : Nat := Tuning.current.f64.floor .zip

/-- The floor of the tuning key `map` at `Float32`, a constant (see `mapFloor64`). -/
@[noinline] def mapFloor32 : Nat := Tuning.current.f32.floor .map

/-- The floor of the tuning key `zip` at `Float32`, a constant (see `mapFloor64`). -/
@[noinline] def zipFloor32 : Nat := Tuning.current.f32.floor .zip

/-- The construction of the instance `TensorKernelOps (Buffer Float64) Float64`: the maps of the `Buffer` instance,
`tensorMapMax` with the compiled folds of the library (`mapMaxAuto`), and the certificate of the host scalar
(`hostScalar64`). -/
@[instance_reducible] def Internal.tensorKernelOpsF64 : TensorKernelOps (Buffer Float64) Float64 where
  tensorMap f k params hk := Jit.mapB hostScalar64 mapFloor64 f k params hk
  tensorZip f k params hk := Jit.zipB hostScalar64 zipFloor64 f k params hk
  tensorMapMax f k _ _ := mapMaxAuto (HasFamilyCode.family (fam := maxVar64) (R := Float64))
    (HasFamilyCode.family (fam := maxNeg64) (R := Float64)) (Tuning.current.f64.floor .mapMax) f k
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f
  hostScalar := some hostScalar64

/-- The construction of the instance `TensorKernelOps (Buffer Float32) Float32`. -/
@[instance_reducible] def Internal.tensorKernelOpsF32 : TensorKernelOps (Buffer Float32) Float32 where
  tensorMap f k params hk := Jit.mapB hostScalar32 mapFloor32 f k params hk
  tensorZip f k params hk := Jit.zipB hostScalar32 zipFloor32 f k params hk
  tensorMapMax f k _ _ := mapMaxAuto (HasFamilyCode.family (fam := maxVar32) (R := Float32))
    (HasFamilyCode.family (fam := maxNeg32) (R := Float32)) (Tuning.current.f32.floor .mapMax) f k
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f
  hostScalar := some hostScalar32

/-- **The element-wise maps of `Float64` on the host, with the compiled folds of the maximum of the library**: the
one instance of `TensorKernelOps (Buffer Float64) Float64`. -/
instance instTensorKernelOpsF64 : TensorKernelOps (Buffer Float64) Float64 :=
  Internal.tensorKernelOpsF64

/-- **The element-wise maps of `Float32` on the host, with the compiled folds of the maximum of the library**: the
one instance of `TensorKernelOps (Buffer Float32) Float32`. -/
instance instTensorKernelOpsF32 : TensorKernelOps (Buffer Float32) Float32 :=
  Internal.tensorKernelOpsF32

end NumLean.KernelLang.Host
