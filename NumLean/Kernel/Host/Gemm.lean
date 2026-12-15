/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Quot
public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Host.Jit.System
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Ops.GemmTilesLemmas

/-!
# The matrix product on the machine that runs: `Host.gemmNew`, `Host.gemm`

`Ops.gemmNewByTiles` and `Ops.gemmByTiles` (`Ops/GemmTiles.lean`) take the tiles and the tuning of their scalar (`Ops.GemmTune`) and
what they ask of the machine (`Ops.GemmMachine`) as arguments. Here are both:

* `Host.gemmTune32`, `Host.gemmTune64`: the tiles of `Float32` and `Float64` with the numbers of the tuning table of the build
  (`Host.Tuning.current`);
* **`Host.machine : Trunc Ops.GemmMachine`**: the machine that runs the process. All values of a `Trunc` are equal, so no statement
  depends on the answer, and using it takes a proof that the result does not;
* **`Host.gemmNew t`, `Host.gemm t`**: the product by the tiles of the machine (`Trunc.lift`, with `Ops.Lemmas.gemmNewByTiles_eq`,
  `gemmByTiles_eq`: for every machine it is the plain product).

Theorems kept here: `Host.Lemmas.gemmNew_eq`, `Host.Lemmas.gemm_eq`: they are `Ops.gemmNew` and `Ops.gemm`, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

/-! ### The machine -/

/-- The run-time body of `machine`. -/
unsafe def machineImpl (_ : Unit) : Trunc Ops.GemmMachine :=
  Trunc.mk (unsafeBaseIO (do
    return { wide := (← Jit.theTarget) == "avx512f", several := 1 < (← Par.threads), l3 := (Par.l3Bytes ()).toNat }))

/-- **The machine that runs this process**, as the matrix product asks for it. **Trusted:** that the compiled code returns an
`Ops.GemmMachine`, which is all that its type says: every process has its own answer, and all values of a `Trunc` are equal, so no
statement depends on it. -/
@[implemented_by machineImpl]
opaque machineOf (_ : Unit) : Trunc Ops.GemmMachine

/-- The machine, asked once. -/
def machine : Trunc Ops.GemmMachine := machineOf ()

/-! ### The tuning of the two scalars -/

/-- The numbers of the product in a tuning table `t` of a scalar of `bytes` bytes, with its tiles. -/
def gemmTuneOf (t : Tuning.Table) (bytes : Nat) (big small narrow : GemmTile) : Ops.GemmTune where
  big := big
  small := small
  narrow := narrow
  bytes := bytes
  packFrom := t.floor .gemmPack
  rowBlock := t.floor .gemmRowBlock
  parFloor := (t.schedOf .gemm .fast).compute.floor
  packParPct := if t.floor .gemmPackPar < Tuning.never then some (t.floor .gemmPackPar) else none
  rowBlockPar := t.floor .gemmRowBlockPar

/-- **The tiles and the tuning of `Float32`**: tiles of `8 x 48` and `4 x 16` for a CPU with AVX-512, of `6 x 16` otherwise. -/
def gemmTune32 : Ops.GemmTune := gemmTuneOf Tuning.current.f32 4 .t8x48 .t4x16 .t6x16

/-- **The tiles and the tuning of `Float64`**: tiles of `8 x 24` and `4 x 8` for a CPU with AVX-512, of `6 x 8` otherwise. -/
def gemmTune64 : Ops.GemmTune := gemmTuneOf Tuning.current.f64 8 .t8x24 .t4x8 .t6x8

/-! ### The products -/

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]
variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The batched product through layouts of any rank**, by the tiles of the machine that runs. It is `Ops.gemmNew`
(`Host.Lemmas.gemmNew_eq`). -/
@[jit_unfold]
def gemmNew (t : Ops.GemmTune) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    R^[(bs.prod (is.prod js)).numel] :=
  machine.lift (fun m => Ops.gemmNewByTiles t m alpha A amap B bmap) fun m m' =>
    (Ops.Lemmas.gemmNewByTiles_eq t m alpha A amap B bmap).trans (Ops.Lemmas.gemmNewByTiles_eq t m' alpha A amap B bmap).symm

/-- **The batched product into a destination layout**, by the tiles of the machine that runs. It is `Ops.gemm`
(`Host.Lemmas.gemm_eq`). -/
@[jit_unfold]
def gemm (t : Ops.GemmTune) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) : R^[cn] :=
  machine.lift (fun m => Ops.gemmByTiles t m alpha beta A amap B bmap C cmap hc) fun m m' =>
    (Ops.Lemmas.gemmByTiles_eq t m alpha beta A amap B bmap C cmap hc).trans
      (Ops.Lemmas.gemmByTiles_eq t m' alpha beta A amap B bmap C cmap hc).symm

/-- The product of the host is the plain product. -/
theorem Lemmas.gemmNew_eq (t : Ops.GemmTune) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNew t alpha A amap B bmap = Ops.gemmNew alpha A amap B bmap := by
  unfold gemmNew
  induction machine using Trunc.induction_on with
  | _ m => exact Ops.Lemmas.gemmNewByTiles_eq t m alpha A amap B bmap

/-- The product of the host into a destination layout is the plain one. -/
theorem Lemmas.gemm_eq (t : Ops.GemmTune) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    gemm t alpha beta A amap B bmap C cmap hc = Ops.gemm alpha beta A amap B bmap C cmap hc := by
  unfold gemm
  induction machine using Trunc.induction_on with
  | _ m => exact Ops.Lemmas.gemmByTiles_eq t m alpha beta A amap B bmap C cmap hc

end NumLean.KernelLang.Host
