module

public import NumLean.Kernel.Lib.Gemm

/-!
# The register-blocked matrix product of a batch, with `alpha` in the kernel

`gemmRegB wy wx gm gn kv v al`: **the register-blocked product** of a batch, the launch that is the whole of
`tensorGemmNew` on a device. A work-group of `wy x wx` work items computes a `bm x bn` tile of a product `C = A B`;
every work item owns `tm x tn` entries, kept in a private matrix, in `gm x gn` contiguous groups of `v` rows and `v`
columns (`tm = gm v`, `tn = gn v`, `bm = wy tm`, `bn = wx tn`), and the group stages `bk = kv v` values of `k` of
the tiles of `A` and `B` in shared memory. The sizes are given by their factors, so that every division is exact
for every choice of them; the tiles are loaded in vectors of `v`, a work item loading `⌈vectors / group size⌉` of
them and skipping those beyond the tile. Every entry is the fold over `k` in order, every term added by one fused
multiply-add (`fma`, `Lib/Fma.lean`). Besides:

* **a batch of products in one launch**: the buffers hold the matrices of the batch elements one after the other
  (`A`: `I x K` each, `B`: `K x J`, `C`: `I x J`), and the rows of groups of the launch are those of the batch
  elements one after the other, `GY` rows of groups each: the group in the row `gy` works on the batch element
  `gy / GY`, on its row of groups `gy % GY`. One product is a launch of `GY` rows of groups;
* **`alpha` in the kernel**: the entry stored is `alpha * acc`, one product after the fold;
* **aligned loads** (`al = true`): the vector of `v` consecutive entries of a row of `A` (of `B`) is one vector
  load when it is inside the matrix, and zero otherwise, with no element-by-element path. That is the value of the
  loads of `al = false` when `K` and `J` are multiples of `v` (then a vector starts at a multiple of `v` and is
  inside the matrix entirely or not at all), and the launch is only made then (`Ops.gemmNewD`). The element-by-element
  path of the loads costs a third of the speed of the product on the RTX 5070 Ti even where it is never taken (it
  is code, registers and branches the device compiler cannot drop: 20.2 against 28.3 TFLOP/s at `4096³` in
  `Float32`). The test of the vector is the one of `al = false` (`k0 + (v - 1) < K`), which NumLean's analysis of
  the bounds of a launch (`Kernel.launchInBounds`) uses to run the copy of the code without bounds tests; a test of
  the first entry only, equivalent for `K` a multiple of `v`, leaves that analysis without the bound of the vector,
  and the launch runs the copy with bounds tests (`5870` against `4923` µs at `4096³`). The flag is written with literals (`↑(a1) == 1`), which the code generator decides: the text of
  `al = true` has no element-by-element path, and the text of `al = false` loads a vector that is not whole inside
  the matrix element by element.

Parameters: `I`, `J`, `K`, `GY`, `alpha`. Buffers: `A`, `B`. Output: `C`.

The specification side is in the namespace `GemmB` (the functions of `Gemm` that do not change are used as
they are). The theorems are in `Lib/GemmRegBLemmas.lean`, proved in `Lib/Internal/GemmRegB.lean`.

No proof obligation is kept here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The register-blocked product of a batch, `alpha` in the kernel**: work-groups of `wy x wx` work items,
`gm x gn` groups of `v x v` entries per work item, `kv` vectors of `k` per tile, for the batch elements one after
the other (`GY` rows of groups each), every entry stored as `alpha` times its fold; with `al = true` the loads of
the tiles are vector loads only (for `K` and `J` multiples of `v`). Launch it over a grid of
`NB GY x ⌈J / bn⌉` groups. -/
def gemmRegB (wy wx gm gn kv : Nat) (v : Nat := 1) (al : Bool := false) : Kernel :=
  let tm := gm * v
  let tn := gn * v
  let bm := wy * tm
  let bn := wx * tn
  let bk := kv * v
  -- the flag of the aligned loads, as literals the code generator decides
  let a1 : Nat := if al then 1 else 0
  kernel% (I J K GY : int) (alpha : real) [A, B] -> [C] shared [As[bk * bm], Bs[bk * bn]]
      items [ty < wy, tx < wx] groups [gy, gx] =>
    -- the batch element of the group, and its row of groups inside the batch element
    let bat := gy / GY
    let row0 := (gy % GY) * ↑(bm)
    let col0 := gx * ↑(bn)
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for t in [0 : (K + ↑(bk) - 1) / ↑(bk)] do
      -- The tile of `A`, `bm x bk`, in `bm * kv` vectors of `v` consecutive `k` of a row (the contiguous axis of
      -- `A`); their entries are stored to `As[k, row]`.
      for% e in group [0:(bm * kv)] do
        let r := e / ↑(kv)
        let k0 := t * ↑(bk) + (e % ↑(kv)) * ↑(v)
        let va : real[v] := select(row0 + r < I && k0 + ↑(v - 1) < K && (↑(a1) == 1 || K % ↑(v) == 0),
          vload(A, ↑(v), bat * (I * (K / ↑(v))) + (row0 + r) * (K / ↑(v)) + k0 / ↑(v)),
          vec% c in [0:v] => select(↑(a1) == 0 && row0 + r < I && k0 + c < K,
            A[bat * (I * K) + (row0 + r) * K + (k0 + c)], 0.0))
        for% c in [0:v] do
          As[((e % ↑(kv)) * ↑(v) + c) * ↑(bm) + r] := va[c]
      -- The tile of `B`, `bk x bn`, in `bk * (wx * gn)` vectors of `v` consecutive `j` of a row of `B`.
      for% e in group [0:(bk * (wx * gn))] do
        let kr := t * ↑(bk) + e / ↑(wx * gn)
        let j0 := col0 + (e % ↑(wx * gn)) * ↑(v)
        let vb : real[v] := select(kr < K && j0 + ↑(v - 1) < J && (↑(a1) == 1 || J % ↑(v) == 0),
          vload(B, ↑(v), bat * (K * (J / ↑(v))) + kr * (J / ↑(v)) + j0 / ↑(v)),
          vec% c in [0:v] => select(↑(a1) == 0 && kr < K && j0 + c < J,
            B[bat * (K * J) + kr * J + (j0 + c)], 0.0))
        for% c in [0:v] do
          Bs[e * ↑(v) + c] := vb[c]
      syncgroup
      if K - t * ↑(bk) >= ↑(bk) then
        -- a full slice: the `bk` values of `k` unrolled
        for% kk in [0:bk] do
          let ar : real[tm] := vec% m in [0:tm] => vload(As, ↑(v), kk * ↑(wy * gm) + ty + ↑((m / v) * wy))[↑(m % v)]
          let br : real[tn] := vec% n in [0:tn] => vload(Bs, ↑(v), kk * ↑(wx * gn) + tx + ↑((n / v) * wx))[↑(n % v)]
          acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
      else
        -- the last slice: only the `k` below `K`, in increasing order
        for kk in [0 : K - t * ↑(bk)] do
          let ar : real[tm] := vec% m in [0:tm] => As[kk * ↑(bm) + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)]
          let br : real[tn] := vec% n in [0:tn] => Bs[kk * ↑(bn) + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v)]
          acc := mat% m in [0:tm], n in [0:tn] => fma(ar[m], br[n], acc[m, n])
    for% m in [0:tm] do
      for% n in [0:tn] do
        if row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v) < I && col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v) < J then
          C[bat * (I * J) + (row0 + ty * ↑(v) + ↑((m / v) * (v * wy) + m % v)) * J + (col0 + tx * ↑(v) + ↑((n / v) * (v * wx) + n % v))] := alpha * acc[m, n]

derive_steps gemmRegB

/-! ### The specification side -/

namespace GemmB

open Gemm

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The view without its first `off` elements: the element `i` is the element `off + i`. The part of a buffer
that a kernel reads at an offset (a batch element of a batch of matrices). -/
def drop {τ : Ty} (b : BufView R τ) (off : Nat) : BufView R τ :=
  { size := b.size - off, get := fun i => b.get (off + i) }

/-- The row of the group `g` inside its batch element, when a batch element has `GY` rows of groups: the rows of
groups of the launch are those of the batch elements one after the other. -/
def gyr (GY gyn gxn g : Nat) : Nat := gy gyn gxn g % GY
/-- The batch element of the group `g`. -/
def gyb (GY gyn gxn g : Nat) : Nat := gy gyn gxn g / GY
/-- The matrix `A` of the batch element of the group `g`: the buffer from the offset of that matrix. -/
def batA (GY I K gyn gxn g : Nat) (A : BufView R .real) : BufView R .real := drop A (gyb GY gyn gxn g * (I * K))
/-- The matrix `B` of the batch element of the group `g`. -/
def batB (GY J K gyn gxn g : Nat) (B : BufView R .real) : BufView R .real := drop B (gyb GY gyn gxn g * (K * J))

/-- The private variables of a work item of `gemmRegB`: `(acc, col0, row0, bat, ty, tx)`. -/
abbrev RegPriv (gm gn v : Nat) : List Ty := [.mat (gm * v) (gn * v), .int, .int, .int, .int, .int]

/-- The row of the output of the entry `m` of the work item `lid` of the group `g`, inside its batch element. -/
def rrow (wy wx gm v GY gyn gxn g lid m : Nat) : Nat :=
  gyr GY gyn gxn g * (wy * (gm * v)) + regRow wy v (wty wy wx lid) m
/-- The column of the output of the entry `n` of the work item. -/
def rcol (wx gn v gxn g lid n : Nat) : Nat :=
  gx gxn g * (wx * (gn * v)) + regCol wx v (wtx wx lid) n

/-- The signature of `gemmRegB`: `I`, `J`, `K`, `GY`, `alpha`; `A` and `B`; `C`. -/
abbrev regSig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.int, Ty.real], bufs := [Ty.real, Ty.real], outs := [Ty.real] }

/-- The context of the work item `lid` of the group `g` of a grid of `gyn x gxn` groups of `gemmRegB`, in the
tile `t` of `k`. -/
abbrev regCtx (I J K GY : Nat) (alpha : R) (gyn gxn g : Nat) (A B : BufView R .real) (t : Int)
    (sh : Bufs R [Ty.real, Ty.real]) (lid : Nat) : Ctx R (wsig regSig [Ty.real, Ty.real] 1) :=
  wctx [gyn, gxn] ((I : Int), ((J : Int), ((K : Int), ((GY : Int), (alpha, ()))))) (A, (B, ())) g (t, ()) sh lid

/-- The locals of a work item of `gemmRegB` with the sums `acc`. -/
abbrev regLocals (wy wx gm gn v GY gyn gxn g lid : Nat) (acc : SmallTensor R h(gm * v, gn * v)) :
    Env R (RegPriv gm gn v) :=
  (acc, ((gx gxn g * (wx * (gn * v)) : Nat) : Int), ((gyr GY gyn gxn g * (wy * (gm * v)) : Nat) : Int),
    ((gyb GY gyn gxn g : Nat) : Int), ((wty wy wx lid : Nat) : Int), ((wtx wx lid : Nat) : Int), ())

/-- The store of the component `c` of the vector `e` of the tile of `A`, in the tile `t` of `k`. -/
def tileAStore (wy gm kv v GY I K gyn gxn g : Nat) (A : BufView R .real) (t e c : Nat) :
    Write R ([Ty.real, Ty.real] ++ [Ty.real]) :=
  { τ := .real, target := .here, idx := (((e % kv * v + c) * (wy * (gm * v)) + e / kv : Nat) : Int),
    val := padRead (batA GY I K gyn gxn g A) I K (gyr GY gyn gxn g * (wy * (gm * v)) + e / kv)
      (t * (kv * v) + (e % kv * v + c)) }

/-- The store of the component `c` of the vector `e` of the tile of `B`. -/
def tileBStore (wx gn kv v GY J K gyn gxn g : Nat) (B : BufView R .real) (t e c : Nat) :
    Write R ([Ty.real, Ty.real] ++ [Ty.real]) :=
  { τ := .real, target := .there .here, idx := ((e * v + c : Nat) : Int),
    val := padRead (batB GY J K gyn gxn g B) K J (t * (kv * v) + e / (wx * gn))
      (gx gxn g * (wx * (gn * v)) + (e % (wx * gn) * v + c)) }

/-- The sums of a work item after `n` terms: for every entry inside the product, the fold of the first `n` terms
of the product of its batch element. -/
def RegAcc (wy wx gm gn v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g lid : Nat) (n : Nat)
    (acc : SmallTensor R h(gm * v, gn * v)) : Prop :=
  ∀ (m : Fin (gm * v)) (c : Fin (gn * v)),
    rrow wy wx gm v GY gyn gxn g lid m.val < I → rcol wx gn v gxn g lid c.val < J →
      acc[(m, c)] = entry (batA GY I K gyn gxn g A) (batB GY J K gyn gxn g B) J K
        (rrow wy wx gm v GY gyn gxn g lid m.val) (rcol wx gn v gxn g lid c.val) n

/-- The state of a group of `gemmRegB` after `t` tiles of `k`: nothing stored to the output, the shared tiles
have their sizes, and every work item holds its position and the folds of the first `min (t bk) K` terms. -/
def RegInv (wy wx gm gn kv v I J K GY : Nat) (A B : BufView R .real) (gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.real, .real] [.real] (wy * wx) (RegPriv gm gn v)) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wy * (gm * v)) ∧
  (Bufs.get (Var.there .here : Var [Ty.real, Ty.real] .real) st.sh).size = kv * v * (wx * (gn * v)) ∧
  ∀ (lid : Nat) (h : lid < wy * wx), ∃ acc, st.pv[lid] = regLocals wy wx gm gn v GY gyn gxn g lid acc ∧
    RegAcc wy wx gm gn v I J K GY A B gyn gxn g lid (min (t * (kv * v)) K) acc

end GemmB

end NumLean.KernelLang
