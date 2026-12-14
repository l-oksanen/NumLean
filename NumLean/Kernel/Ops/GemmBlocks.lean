/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Ops.DeviceTune
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Gemm.RegBLemmas
public import NumLean.Kernel.Lib.Gemm.PipeLemmas
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.Launch

/-!
# The matrix product by register-blocked tiles, for a device: `gemmNewByBlocks`, `gemmByBlocks`

The driver of the matrix product on a device. It computes the same tensor as the plain product `Ops.gemmNew`,
`Ops.gemm` (`Ops/Gemm.lean`) in every model, for every tile and every kind of loads
(`Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`, `gemmByBlocks_eq_gemm`). The device structure `tensorRingOpsByLanes`
(`Ring/TensorRingOps.lean`) has the two as its methods.

* `gemmNewByBlocks alpha A amap B bmap tune`: the batched product `alpha * A[b] B[b]` of two operands given by
  layouts over `bs x (is x ks)` and `bs x (ks x js)`, the four groups of axes shapes of any rank, into a fresh
  row-major tensor over `bs x (is x js)`. **One launch** of a register-blocked kernel on a grid of
  `bs.numel * ⌈I / b⌉ x ⌈J / b⌉` groups of blocks of `b x b`, `alpha` in the kernel. An operand whose layout is
  row-major from position `0` (`Layout.plain`) is passed as it is; another one is gathered first (`operandD`, one
  more launch).
* `gemmByBlocks alpha beta A amap B bmap C cmap hc tune`: that product, then one launch that puts it into `C`
  through `cmap` (`scatterOpt`, `Ops/Update.lean`).

From the kernel to the operation:

* The kernels are constants, because the driver of a device keeps the compiled code per kernel object:
  `gemmRegB128`, `gemmRegB64`, `gemmRegB32`, `gemmRegB16` (`gemmRegB`, `Lib/Gemm/RegB.lean`, with aligned vector
  loads), their variants `…e` (loads element by element at the edges) and `…x` (exact loads), and the pipelined
  `gemmPipe128`, `gemmPipe64` (`gemmPipe`, `Lib/Gemm/Pipe.lean`).
* The tile `GemmTileD` (`128`, `64`, `32` or `16`) is chosen by `gemmTileD` from the size of the product and
  the device tuning `tune : DeviceTune` (`Ops/DeviceTune.lean`).
* The loads of the tile are chosen by `gemmPickD`, `gemmPickPD`:
  * the exact loads when every tile of every group is inside its matrices (`Gemm.ExactOK`: `I`, `J` and `K`
    multiples of the block and of the depth of a tile): vector loads without any condition. For blocks of `128`
    and `64` the kernel is then the pipelined product, for blocks of `32` and `16` the variant `…x`;
  * else the aligned loads when `K` and `J` are multiples of `4`;
  * else the loads element by element at the edges.
* The launch is `gemmLaunchD` (`gemmLaunchPD` for a pipelined kernel), into a fresh output that the launch
  stores entirely (`gemmCoversD`); `gemmRunD` is the launch of a tile on its grid.

Why these tiles and loads: `docs/performance/device.md`.

The theorems are in `Ops/GemmLemmas.lean`, proved in `Ops/Internal/Gemm.lean`: every entry of `gemmNewByBlocks` is
`alpha` times the fold over `k` in order, every term added by one fused multiply-add, in every model
(`Ops.Lemmas.getElem_gemmNewByBlocks`); over `ℝ` the two are NumLean's `tensorGemmNew` and `tensorGemm`. No proof
obligation is kept here.

No compiled counterpart on the host: a device backend runs it. The host compiles tiles of its own
(`Host.gemmNewByTiles`, `Host/Ops/Gemm.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-! ### The kernels and the tiles -/

/-- `gemmRegB` with blocks of `128 x 128`, `8 x 8` entries per work item, steps of `16` in `k`, vectors of `4`,
aligned loads (for `K` and `J` multiples of `4`). -/
def gemmRegB128 : Kernel := gemmRegB 16 16 2 2 4 4 true
/-- `gemmRegB128` with the loads element by element where a vector is not whole inside the matrix. -/
def gemmRegB128e : Kernel := gemmRegB 16 16 2 2 4 4 false
/-- **The pipelined product with blocks of `128 x 128`** (`gemmPipe`, `Lib/Gemm/Pipe.lean`): `8 x 8` entries per
work item, steps of `8` in `k`, vectors of `4`, the exact loads (`Gemm.ExactOK`). -/
def gemmPipe128 : Kernel := gemmPipe 16 16 2 2 2
/-- `gemmRegB` with blocks of `64 x 64`, `4 x 4` entries per work item, steps of `16` in `k`, vectors of `4`,
aligned loads. -/
def gemmRegB64 : Kernel := gemmRegB 16 16 1 1 4 4 true
/-- `gemmRegB64` with the loads element by element. -/
def gemmRegB64e : Kernel := gemmRegB 16 16 1 1 4 4 false
/-- The pipelined product with blocks of `64 x 64`: `4 x 4` entries per work item, steps of `16` in `k`. -/
def gemmPipe64 : Kernel := gemmPipe 16 16 1 1 4
/-- `gemmRegB` with blocks of `32 x 32`, `2 x 2` entries per work item, steps of `16` in `k`, vectors of `2`,
aligned loads. -/
def gemmRegB32 : Kernel := gemmRegB 16 16 1 1 8 2 true
/-- `gemmRegB32` with the loads element by element. -/
def gemmRegB32e : Kernel := gemmRegB 16 16 1 1 8 2 false
/-- `gemmRegB32` with the exact loads. -/
def gemmRegB32x : Kernel := gemmRegB 16 16 1 1 8 2 false true
/-- `gemmRegB` with blocks of `16 x 16`, one entry per work item, steps of `16` in `k`, no vectors (with vectors
of `1` the aligned loads change nothing, so there is one kernel). -/
def gemmRegB16 : Kernel := gemmRegB 16 16 1 1 16 1 false
/-- `gemmRegB16` with the exact loads. -/
def gemmRegB16x : Kernel := gemmRegB 16 16 1 1 16 1 false true

/-- The tiles of `gemmNewByBlocks`. -/
inductive GemmTileD where
  /-- Blocks of `128 x 128` (`gemmRegB128`). -/
  | t128
  /-- Blocks of `64 x 64` (`gemmRegB64`). -/
  | t64
  /-- Blocks of `32 x 32` (`gemmRegB32`). -/
  | t32
  /-- Blocks of `16 x 16` (`gemmRegB16`). -/
  | t16
  deriving DecidableEq, Repr

/-- The rows (and columns) of a block of the tile. -/
def GemmTileD.size : GemmTileD → Nat
  | .t128 => 128
  | .t64 => 64
  | .t32 => 32
  | .t16 => 16

/-- **The tile of a product of `nb` matrices of `I x J`**, by the device tuning `tune` (`DeviceTune`). With
`G b = ⌈I / b⌉ ⌈J / b⌉ nb` the number of groups of blocks of `b x b`: the largest block of at most
`tune.gemmMaxTile` that leaves at least `tune.gemmMinGroups` groups, else `16`. A device needs enough groups to
be busy, and a scalar of 8 bytes wants smaller blocks (`DeviceTune.f64`); the measurements are in
`docs/performance/device.md`. Every tile is lawful. -/
def gemmTileD (I J nb : Nat) (tune : DeviceTune) : GemmTileD :=
  let G (b : Nat) : Nat := (I + b - 1) / b * ((J + b - 1) / b) * nb
  if 128 ≤ tune.gemmMaxTile ∧ tune.gemmMinGroups ≤ G 128 then .t128
  else if 64 ≤ tune.gemmMaxTile ∧ tune.gemmMinGroups ≤ G 64 then .t64
  else if 32 ≤ tune.gemmMaxTile ∧ tune.gemmMinGroups ≤ G 32 then .t32
  else .t16

/-! ### The launch -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The grid `gyn x gxn` of a launch of `gemmRegB wy wx gm gn kv v` covers an output of `m` entries: `gyn` is
`NB` rows of `GY` rows of groups, `m = NB I J`, and the groups of a batch element cover its `I x J` entries. Then
the launch stores to every position of the output (`Gemm.Lemmas.regB_covers`). -/
def gemmCoversD (wy wx gm gn v I J GY gyn gxn m : Nat) : Prop :=
  0 < GY ∧ gyn % GY = 0 ∧ m = gyn / GY * (I * J) ∧ I ≤ GY * (wy * (gm * v)) ∧ J ≤ gxn * (wx * (gn * v))

/-- `gemmCoversD` is decided by the numbers. -/
instance instDecidableGemmCoversD (wy wx gm gn v I J GY gyn gxn m : Nat) : Decidable (gemmCoversD wy wx gm gn v I J GY gyn gxn m) := by
  unfold gemmCoversD; exact inferInstance

/-- **One launch of the constant kernel `k`, which is `gemmRegB wy wx gm gn kv v al ex`**, into a fresh output of
`m` entries, on the grid `gyn x gxn`: the parameters `I`, `J`, `K`, `GY`, `alpha` and the buffers `bA`, `bB`. The
launch is of `k` itself (the object the driver keeps the code of). When the grid covers the output
(`gemmCoversD`, which `gemmRunD` always satisfies) the launch carries the proof that it stores every entry
(`Kernel.runNewCovered`: a device never fills the output). -/
@[jit_unfold]
def gemmLaunchD (k : Kernel) (wy wx gm gn kv v : Nat) (al ex : Bool) (hk : k = gemmRegB wy wx gm gn kv v al ex)
    (hv : 0 < v) (hkv : 0 < kv) (I J K GY gyn gxn : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0)
    (hex : ex = true → Gemm.ExactOK wy wx gm gn kv v I J K GY gxn) (alpha : R)
    (bA bB : AnyBuf R .real) (m : Nat) : R^[m] :=
  if hc : gemmCoversD wy wx gm gn v I J GY gyn gxn m then
    k.runNewCovered (hk ▸ (((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) :
        Env R Gemm.regSig.params))
      (hk ▸ ((bA, (bB, ())) : Ins R Gemm.regSig.bufs)) [gyn, gxn] m
      (by
        subst hk
        exact Gemm.Lemmas.regB_independent wy wx gm gn kv v al ex hv hkv I J K GY alpha gyn gxn hal hex _ _ m)
      (by
        subst hk
        obtain ⟨hGY, hmod, hm, hI, hJ⟩ := hc
        obtain ⟨NB, rfl⟩ : ∃ NB, gyn = NB * GY :=
          ⟨gyn / GY, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
        rw [Nat.mul_div_cancel _ hGY] at hm
        subst hm
        exact Gemm.Lemmas.regB_covers wy wx gm gn kv v al ex hv hkv I J K GY NB gxn hal hex alpha _ _ hI hJ)
  else
    k.runNew (hk ▸ (((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) : Env R Gemm.regSig.params))
      (hk ▸ ((bA, (bB, ())) : Ins R Gemm.regSig.bufs)) [gyn, gxn] m
      (by
        subst hk
        exact Gemm.Lemmas.regB_independent wy wx gm gn kv v al ex hv hkv I J K GY alpha gyn gxn hal hex _ _ m)

/-- **The launch of a tile in one of its two forms**: the kernel `kx` with the exact loads when `exact` and the
numbers of the launch allow it (`Gemm.ExactOK`: every tile inside its matrices), else the kernel `k` (aligned
loads when `al`). -/
@[jit_unfold]
def gemmPickD (kx k : Kernel) (wy wx gm gn kv v : Nat) (al : Bool)
    (hkx : kx = gemmRegB wy wx gm gn kv v false true) (hk : k = gemmRegB wy wx gm gn kv v al) (hv : 0 < v)
    (hkv : 0 < kv) (exact : Bool) (I J K GY gyn gxn : Nat) (hal : al = true → K % v = 0 ∧ J % v = 0) (alpha : R)
    (bA bB : AnyBuf R .real) (m : Nat) : R^[m] :=
  if hx : exact = true ∧ Gemm.ExactOK wy wx gm gn kv v I J K GY gxn then
    gemmLaunchD kx wy wx gm gn kv v false true hkx hv hkv I J K GY gyn gxn (fun h => absurd h Bool.false_ne_true)
      (fun _ => hx.2) alpha bA bB m
  else
    gemmLaunchD k wy wx gm gn kv v al false hk hv hkv I J K GY gyn gxn hal (fun h => absurd h Bool.false_ne_true)
      alpha bA bB m

/-- **One launch of the constant kernel `k`, which is `gemmPipe wy wx gm gn kv v`**, into a fresh output of `m`
entries, on the grid `gyn x gxn`, for numbers of `Gemm.ExactOK`: as `gemmLaunchD`. -/
@[jit_unfold]
def gemmLaunchPD (k : Kernel) (wy wx gm gn kv v : Nat) (hk : k = gemmPipe wy wx gm gn kv v) (hv : 0 < v)
    (hkv : 0 < kv) (hL : 0 < wy * wx) (I J K GY gyn gxn : Nat) (hex : Gemm.ExactOK wy wx gm gn kv v I J K GY gxn)
    (alpha : R) (bA bB : AnyBuf R .real) (m : Nat) : R^[m] :=
  if hc : gemmCoversD wy wx gm gn v I J GY gyn gxn m then
    k.runNewCovered (hk ▸ (((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) :
        Env R Gemm.regSig.params))
      (hk ▸ ((bA, (bB, ())) : Ins R Gemm.regSig.bufs)) [gyn, gxn] m
      (by
        subst hk
        exact Gemm.Lemmas.pipe_independent wy wx gm gn kv v hv hkv hL I J K GY alpha gyn gxn hex _ _ m)
      (by
        subst hk
        obtain ⟨hGY, hmod, hm, hI, hJ⟩ := hc
        obtain ⟨NB, rfl⟩ : ∃ NB, gyn = NB * GY :=
          ⟨gyn / GY, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
        rw [Nat.mul_div_cancel _ hGY] at hm
        subst hm
        exact Gemm.Lemmas.pipe_covers wy wx gm gn kv v hv hkv hL I J K GY NB gxn hex alpha _ _ hI hJ)
  else
    k.runNew (hk ▸ (((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) : Env R Gemm.regSig.params))
      (hk ▸ ((bA, (bB, ())) : Ins R Gemm.regSig.bufs)) [gyn, gxn] m
      (by
        subst hk
        exact Gemm.Lemmas.pipe_independent wy wx gm gn kv v hv hkv hL I J K GY alpha gyn gxn hex _ _ m)

/-- **The launch of a tile with the pipelined product**: the pipelined kernel `kx` (steps of `kvx` vectors in `k`)
when `exact` and the numbers of the launch allow its exact loads (`Gemm.ExactOK`), else the register-blocked kernel
`k` (aligned loads when `al`). -/
@[jit_unfold]
def gemmPickPD (kx k : Kernel) (wy wx gm gn kvx kv v : Nat) (al : Bool)
    (hkx : kx = gemmPipe wy wx gm gn kvx v) (hk : k = gemmRegB wy wx gm gn kv v al) (hv : 0 < v)
    (hkvx : 0 < kvx) (hkv : 0 < kv) (hL : 0 < wy * wx) (exact : Bool) (I J K GY gyn gxn : Nat)
    (hal : al = true → K % v = 0 ∧ J % v = 0) (alpha : R) (bA bB : AnyBuf R .real) (m : Nat) : R^[m] :=
  if hx : exact = true ∧ Gemm.ExactOK wy wx gm gn kvx v I J K GY gxn then
    gemmLaunchPD kx wy wx gm gn kvx v hkx hv hkvx hL I J K GY gyn gxn hx.2 alpha bA bB m
  else
    gemmLaunchD k wy wx gm gn kv v al false hk hv hkv I J K GY gyn gxn hal (fun h => absurd h Bool.false_ne_true)
      alpha bA bB m

/-- **The product of `nb` matrices by the tile `t`**, one launch into a fresh output of `m` entries: the kernel of
the tile with the exact loads when `exact` and every tile of the launch is inside its matrices (`Gemm.ExactOK`),
else with the aligned loads when `al` (then `K` and `J` are multiples of `4`), on the grid of
`nb ⌈I / b⌉ x ⌈J / b⌉` groups for blocks of `b x b`. -/
@[jit_unfold]
def gemmRunD (t : GemmTileD) (al : Bool) (I J K nb : Nat) (hal : al = true → K % 4 = 0 ∧ J % 4 = 0) (alpha : R)
    (bA bB : AnyBuf R .real) (m : Nat) (exact : Bool := true) : R^[m] :=
  let GY := (I + t.size - 1) / t.size
  let gx := (J + t.size - 1) / t.size
  match t, al with
  | .t128, true => gemmPickPD gemmPipe128 gemmRegB128 16 16 2 2 2 4 4 true rfl rfl (by decide) (by decide)
      (by decide) (by decide) exact I J K GY (nb * GY) gx (fun h => hal h) alpha bA bB m
  | .t128, false => gemmPickPD gemmPipe128 gemmRegB128e 16 16 2 2 2 4 4 false rfl rfl (by decide) (by decide)
      (by decide) (by decide) exact I J K GY (nb * GY) gx (fun h => absurd h Bool.false_ne_true) alpha bA bB m
  | .t64, true => gemmPickPD gemmPipe64 gemmRegB64 16 16 1 1 4 4 4 true rfl rfl (by decide) (by decide)
      (by decide) (by decide) exact I J K GY (nb * GY) gx (fun h => hal h) alpha bA bB m
  | .t64, false => gemmPickPD gemmPipe64 gemmRegB64e 16 16 1 1 4 4 4 false rfl rfl (by decide) (by decide)
      (by decide) (by decide) exact I J K GY (nb * GY) gx (fun h => absurd h Bool.false_ne_true) alpha bA bB m
  | .t32, true => gemmPickD gemmRegB32x gemmRegB32 16 16 1 1 8 2 true rfl rfl (by decide) (by decide) exact
      I J K GY (nb * GY) gx (fun h => by have := hal h; omega) alpha bA bB m
  | .t32, false => gemmPickD gemmRegB32x gemmRegB32e 16 16 1 1 8 2 false rfl rfl (by decide) (by decide) exact
      I J K GY (nb * GY) gx (fun h => absurd h Bool.false_ne_true) alpha bA bB m
  | .t16, _ => gemmPickD gemmRegB16x gemmRegB16 16 16 1 1 16 1 false rfl rfl (by decide) (by decide) exact
      I J K GY (nb * GY) gx (fun h => absurd h Bool.false_ne_true) alpha bA bB m

end

/-! ### The operands and the two operations -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An operand of the product as a row-major buffer**: the tensor itself when its layout is plain (`Layout.plain`,
no launch), else its entries gathered through the layout (one launch). Read inside the shape, both are the
gathered tensor (`Ops.Lemmas.read_operandD`). -/
@[jit_unfold]
def operandD {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : AnyBuf R .real :=
  if Layout.plain xmap then AnyBuf.ofTensor xs else AnyBuf.ofTensor (Layout.gather xs xmap)

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The batched product through layouts of any rank by register-blocked tiles**, into a fresh row-major
tensor: the arguments of `Ops.gemmNew` and the device tuning `tune`. One launch for every batch size (the tile:
`gemmTileD`), `alpha` in the kernel, an operand gathered only when its layout is not plain. The same tensor as
`Ops.gemmNew` for every tile (`Ops.Lemmas.gemmNewByBlocks_eq_gemmNew`). -/
@[jit_unfold]
def gemmNewByBlocks {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    R^[(bs.prod (is.prod js)).numel] :=
  let t := gemmTileD is.numel js.numel bs.numel tune
  if h : ks.numel % 4 = 0 ∧ js.numel % 4 = 0 then
    gemmRunD t true is.numel js.numel ks.numel bs.numel (fun _ => h) alpha (operandD A amap) (operandD B bmap) _
  else
    gemmRunD t false is.numel js.numel ks.numel bs.numel (fun h => absurd h Bool.false_ne_true) alpha
      (operandD A amap) (operandD B bmap) _

/-- **The batched product into a destination layout, by register-blocked tiles**: the arguments of `Ops.gemm`
and the device tuning. The fresh product by one launch (`gemmNewByBlocks`), then one launch that puts it into `C`
through `cmap` (`scatterOpt`): overwriting for `beta = none` (`C` is not read), `β * C + product` (fused, in
place) for `beta = some β`. The same tensor as `Ops.gemm` (`Ops.Lemmas.gemmByBlocks_eq_gemm`). -/
@[jit_unfold]
def gemmByBlocks {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) : R^[cn] :=
  scatterOpt beta (gemmNewByBlocks alpha A amap B bmap tune) C cmap hc

end

end NumLean.KernelLang.Ops
