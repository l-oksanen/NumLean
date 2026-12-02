module

public import NumLean.Kernel.DeviceTune
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Gemm.RegBLemmas
public import NumLean.Kernel.Lib.Gemm.PipeLemmas
public import NumLean.Kernel.Lib.UpdateLemmas
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.StoreKernel.Run
public import NumLean.Kernel.Run.Tensor

/-!
# `tensorGemmNew` and `tensorGemm` through NumLean's layouts of any rank

* `gemmNew alpha A amap B bmap tune`: the arguments of NumLean's `tensorGemmNew` (without the conjugation flags,
  which change nothing on a real scalar): the batched product `alpha * A[b] B[b]` of two operands given by layouts
  over `bs x (is x ks)` and `bs x (ks x js)`, the four groups of axes being shapes of **any rank**, into a fresh
  row-major tensor over `bs x (is x js)`. **One launch of the register-blocked product of a batch** (`gemmRegB`,
  `Lib/Gemm/RegB.lean`) on a grid of `bs.numel * ⌈I / b⌉ x ⌈J / b⌉` groups, `alpha` in the kernel; an operand whose
  layout is row-major from position `0` (`Layout.plain`, a walk over the strides that builds no list) is passed as
  it is, another one is gathered first (`operandD`, one more launch);
* `gemm alpha beta A amap B bmap C cmap hc tune`: the arguments of `tensorGemm`: the fresh product, then one launch
  that puts it into `C` through `cmap` (`scatterOpt`): overwriting for `beta = none`, `β * C + product` (fused, in
  place) for `beta = some β`;
* `scalAll a y`: `y := a * y`, every entry, in place.

The tile of the launch is chosen by the size and the scalar (`gemmTileD`, `tune`: the device tuning, `DeviceTune`),
among constant kernels (`gemmRegB128`, `gemmRegB64`, `gemmRegB32`, `gemmRegB16`, the variants `…e` with the
element-by-element loads and `…x` with the exact loads; `gemmPipe128`, `gemmPipe64`): the driver of a device keeps
the compiled code per kernel object, so a launch uses the same object every time. Of the loads of a tile
(`gemmPickD`, `gemmPickPD`):

* **the exact loads** when every tile of every group is inside its matrices (`Gemm.ExactOK`: `I`, `J` and `K`
  multiples of the block and of the depth of a tile): the text has vector loads without any condition. For blocks
  of `128` and `64` the kernel is then **the pipelined product** `gemmPipe` (two pairs of shared tiles, one barrier
  per tile, the next tile loaded while the terms of this one are added; on the RTX 5070 Ti `Float32`: `4096³`
  4.47 against 4.95 ms for `gemmRegB` with the exact loads, `512³` with `64²` blocks 22.6 against 27.2 µs); for blocks of `32` and
  `16` it is `gemmRegB … false true` (`…x`);
* else the aligned loads (`al = true`) when `K` and `J` are multiples of `4`;
* else the loads element by element at the edges.

The host runs the same operations by tiles of its own (`Host/Ops/Gemm.lean`, `Host.Lemmas.gemmNewByTiles_eq`).

The theorems are in `Ops/GemmLemmas.lean`, proved in `Ops/Internal/Gemm.lean`: every entry of `gemmNew` is
`alpha` times the fold over `k` in order, every term added by one fused multiply-add, in every model; over `ℝ`
`gemmNew` and `gemm` are NumLean's `tensorGemmNew` and `tensorGemm`.

No proof obligation is kept here. The proofs the launches take are `Gemm.Lemmas.regB_independent`
(`Lib/Gemm/RegBLemmas.lean`), `Gemm.Lemmas.pipe_independent` (`Lib/Gemm/PipeLemmas.lean`), `Update.Lemmas.scalS_independent` and `Update.Lemmas.scalS_inPlace`
(`Lib/UpdateLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

/-! ### Scaling in place -/

/-- `y := a * y`, every entry, in place: one launch of `scalS`. -/
def scalAll {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] [KernelOps R] {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlace (K := scalS.built) (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-! ### The tiles -/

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
/-- `gemmRegB` with blocks of `16 x 16`, one entry per work item, steps of `16` in `k`, no vectors: the shape of
the hand-written tiled product (with vectors of `1` the aligned loads change nothing, so there is one kernel). -/
def gemmRegB16 : Kernel := gemmRegB 16 16 1 1 16 1 false
/-- `gemmRegB16` with the exact loads. -/
def gemmRegB16x : Kernel := gemmRegB 16 16 1 1 16 1 false true

/-- The tiles of `gemmNew`. -/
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

/-- **The tile of a product of `nb` matrices of `I x J`** (`tune`: the device tuning, `DeviceTune`), measured on
the RTX 5070 Ti (70 compute units; `lake exe ringBenchmark --gemm-tiles` in NumLeanOpenCL,
`ai/notes/kernel_device_parity.md`). With `G b = ⌈I / b⌉ ⌈J / b⌉ nb` the number of groups of blocks of `b x b`: for a
scalar of 4 bytes **the largest block that leaves at least `64` groups** (square `Float32`: `16` at `64` and `128`,
`32` at `256`, `64` at `512`, `128` from `1024`, each the fastest of the four there); for a scalar of 8 bytes, which
the device multiplies at a small fraction of the rate, blocks of `16`, and of `32` from `4096` groups of them
(`2048²`: 1 to 2 % faster).

The rule reads the device tuning `tune`: the largest block of at most `tune.gemmMaxTile` with at least
`tune.gemmMinGroups` groups, else `16`. The defaults (`64`, `128`) are the rule of a 4-byte scalar above;
`DeviceTune.f64` (`4096`, `32`) that of an 8-byte scalar. Every tile is lawful. -/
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

/-! ### The operands -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **An operand of the product as a row-major buffer**: the tensor itself when its layout is plain (`Layout.plain`,
no launch), else its entries gathered through the layout (one launch). Read inside the shape, both are the
gathered tensor (`Ops.Lemmas.read_operandD`). -/
def operandD {q : Rank} {shape : Shape q} {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : AnyBuf R .real :=
  if Layout.plain xmap then AnyBuf.ofTensor xs else AnyBuf.ofTensor (Layout.gather xs xmap)

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **The batched product through layouts of any rank as one launch**, into a fresh row-major tensor: what
NumLean's `tensorGemmNew` takes. One launch of `gemmRegB` for every batch size (with the tile of `gemmTileD`;
`tune`: the device tuning, `DeviceTune`), `alpha` in the kernel, an operand gathered only when its layout is not
plain. Its entries do not depend on the tile (`Ops.Lemmas.getElem_gemmNew`). -/
def gemmNew {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    R^[(bs.prod (is.prod js)).numel] :=
  let t := gemmTileD is.numel js.numel bs.numel tune
  if h : ks.numel % 4 = 0 ∧ js.numel % 4 = 0 then
    gemmRunD t true is.numel js.numel ks.numel bs.numel (fun _ => h) alpha (operandD A amap) (operandD B bmap) _
  else
    gemmRunD t false is.numel js.numel ks.numel bs.numel (fun h => absurd h Bool.false_ne_true) alpha
      (operandD A amap) (operandD B bmap) _

/-- **The batched product into a destination layout**: what NumLean's `tensorGemm` takes. The fresh product by
one launch (`gemmNew`), then one launch that puts it into `C` through `cmap` (`scatterOpt`): overwriting for
`beta = none` (`C` is not read), `β * C + product` (fused, in place) for `beta = some β`. -/
def gemm {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn])
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) : R^[cn] :=
  scatterOpt beta (gemmNew alpha A amap B bmap tune) C cmap hc

end

end NumLean.KernelLang.Ops
