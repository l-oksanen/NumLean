/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Expr
public import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Complex.Pair
public import NumLean.Kernel.Lib.Gemm.Tiled

/-!
# The batched complex matrix product as a work-group program

`cgemmTiled conjA conjB ts`, for a device backend: the batched product `C[b] = alpha * op(A[b]) op(B[b])` of
row-major complex operands of `nb x I x K` and `nb x K x J` entries (buffers of `real[2]`), computed by work-groups
of `ts x ts` work items that each own one entry of a `ts x ts` tile of one `C[b]`: the complex counterpart of
`gemmTiled` (`Lib/Gemm/Tiled.lean`), with the batch as a third axis of the grid of groups.

For every tile of `ts` values of `k`, the group first stores the tiles of `op(A[b])` and `op(B[b])` it needs in
two shared arrays of `real[2]` (zero outside the matrices; the conjugation is done once, when the tile is
staged), then every work item adds `As[ty, kk] * Bs[kk, tx]` for the `kk` of the tile that are below `K`, in
order, to its private sum, by `Cx.muladd`. At the end the work item stores `alpha` times its sum (`Cx.mul`). So
**every entry is the value the work item of `cgemmK` computes**: `alpha` times the left fold `Cx.mulSum` of
`op(A[b, i, k]) * op(B[b, k, j])` over `k` in order, in every model; what differs is that an entry of an operand
is loaded from the buffer once per group and not once per entry of the product.

A work-group is a `ts x ts` square of work items and the launch is a grid of `nb x ⌈I / ts⌉ x ⌈J / ts⌉` groups.
A work item owns one entry; the register-blocked product, in which a work item owns `tm x tn` entries kept in two
private matrices of reals, is `cgemmRegB` (`Complex/Lib/GemmRegB.lean`).

* `Cx.Tile.sig`, `Cx.Tile.Priv`, `Cx.Tile.step0`, …, `Cx.Tile.step3`, `Cx.Tile.tiles`: the signature, the private
  variables and the steps of the kernel;
* `cgemmTiled conjA conjB ts`: the kernel; the conjugation flags choose it (`Complex/Pair.lean`);
* `Cx.Tile.entry`, `Cx.Tile.gb`, `Cx.Tile.gy`, `Cx.Tile.gx`, `Cx.Tile.row`, `Cx.Tile.col`, `Cx.Tile.Inv`: the
  specification side (the fold of an entry, the group and the entry of a work item, the invariant of the loop
  over the tiles);
* `cgemmTiled16 conjA conjB`: the kernel with tiles of `16` (groups of `256` work items), the same object at
  every call.

The theorems are listed in `Complex/Lib/GemmTiledLemmas.lean` and proved in `Complex/Internal/GemmTiled.lean`.
Proof obligation kept here: `cgemmTiled16.Lemmas.eq_cached` (the `@[csimp]` equation).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The signature of `cgemmTiled`: `I`, `J`, `K`, `alpha`; `A` and `B`; `C`, all of `real[2]`. -/
abbrev Cx.Tile.sig : Sig :=
  { params := [Ty.int, Ty.int, Ty.int, Ty.vec 2], bufs := [Ty.vec 2, Ty.vec 2], outs := [Ty.vec 2] }

namespace Cx.Tile

/-- The private variables of a work item: `(acc, j, i, ty, tx)`. -/
abbrev Priv : List Ty := [.vec 2, .int, .int, .int, .int]

/-- The first step: the work item computes its row `i = gy ts + ty` and its column `j = gx ts + tx`, and starts
its sum at `0`. -/
def step0 (ts : Nat) : Stmt (stepSig sig [Ty.vec 2, Ty.vec 2] 0) Priv :=
  (Stmt.assign (.there (.there .here))
      (.ibin .add (.ibin .mul (.gaxis 3 1) (.litInt ts)) (.var (.there (.there (.there .here)))))).seq
    ((Stmt.assign (.there .here)
        (.ibin .add (.ibin .mul (.gaxis 3 2) (.litInt ts)) (.var (.there (.there (.there (.there .here))))))).seq
      (Stmt.assign .here (.vconst (.litNat 0))))

/-- The number of tiles of `k`: `(K + ts - 1) / ts`. -/
def tiles (ts : Nat) : Expr (uniformSig sig 0) [] .int :=
  .ibin .div (.ibin .sub (.ibin .add (.param (.there (.there .here))) (.litInt ts)) (.litInt 1)) (.litInt ts)

/-- The step that stages the tiles, in the tile `t` of `k`: the work item `(ty, tx)` stores
`As[lid] := op(A[b, i, t ts + tx])` and `Bs[lid] := op(B[b, t ts + ty, j])`, zero outside the matrices. -/
def step1 (conjA conjB : Bool) (ts : Nat) : Stmt (stepSig sig [Ty.vec 2, Ty.vec 2] 1) Priv :=
  (Stmt.store .here (.param .here)
      (.select
        (.and (.icmp .lt (.var (.there (.there .here))) (.param (.there (.there .here))))
          (.icmp .lt
            (.ibin .add (.ibin .mul (.param (.there .here)) (.litInt ts))
              (.var (.there (.there (.there (.there .here))))))
            (.param (.there (.there (.there (.there .here)))))))
        (Expr.cconjIf conjA (.load (.there (.there .here))
          (.ibin .add
            (.ibin .add
              (.ibin .mul (.gaxis 3 0)
                (.ibin .mul (.param (.there (.there .here))) (.param (.there (.there (.there (.there .here)))))))
              (.ibin .mul (.var (.there (.there .here))) (.param (.there (.there (.there (.there .here)))))))
            (.ibin .add (.ibin .mul (.param (.there .here)) (.litInt ts))
              (.var (.there (.there (.there (.there .here)))))))))
        (.vconst (.litNat 0)))).seq
    (Stmt.store (.there .here) (.param .here)
      (.select
        (.and
          (.icmp .lt
            (.ibin .add (.ibin .mul (.param (.there .here)) (.litInt ts)) (.var (.there (.there (.there .here)))))
            (.param (.there (.there (.there (.there .here))))))
          (.icmp .lt (.var (.there .here)) (.param (.there (.there (.there .here))))))
        (Expr.cconjIf conjB (.load (.there (.there (.there .here)))
          (.ibin .add
            (.ibin .add
              (.ibin .mul (.gaxis 3 0)
                (.ibin .mul (.param (.there (.there (.there (.there .here)))))
                  (.param (.there (.there (.there .here))))))
              (.ibin .mul
                (.ibin .add (.ibin .mul (.param (.there .here)) (.litInt ts)) (.var (.there (.there (.there .here)))))
                (.param (.there (.there (.there .here))))))
            (.var (.there .here)))))
        (.vconst (.litNat 0))))

/-- The step that adds the terms of the tile `t`: for `kk < ts` with `t ts + kk < K`, in order,
`acc := acc + As[ty, kk] * Bs[kk, tx]` (`Cx.muladd`). -/
def step2 (ts : Nat) : Stmt (stepSig sig [Ty.vec 2, Ty.vec 2] 1) Priv :=
  Stmt.forRange (.litInt 0) (.litInt ts)
    (Stmt.ite
      (.icmp .lt (.ibin .add (.ibin .mul (.param (.there .here)) (.litInt ts)) (.var .here))
        (.param (.there (.there (.there (.there .here))))))
      (Stmt.assign (.there .here)
        (Expr.cmuladd (.var (.there .here))
          (.load .here
            (.ibin .add (.ibin .mul (.var (.there (.there (.there (.there .here))))) (.litInt ts)) (.var .here)))
          (.load (.there .here)
            (.ibin .add (.ibin .mul (.var .here) (.litInt ts))
              (.var (.there (.there (.there (.there (.there .here))))))))))
      Stmt.skip)

/-- The last step: a work item whose entry is inside the product stores `alpha * acc` at `(b I + i) J + j`. -/
def step3 : Stmt (stepSig sig [Ty.vec 2, Ty.vec 2] 0) Priv :=
  Stmt.ite
    (.and (.icmp .lt (.var (.there (.there .here))) (.param (.there .here)))
      (.icmp .lt (.var (.there .here)) (.param (.there (.there .here)))))
    (Stmt.store (.there (.there .here))
      (.ibin .add
        (.ibin .mul
          (.ibin .add (.ibin .mul (.gaxis 3 0) (.param (.there .here))) (.var (.there (.there .here))))
          (.param (.there (.there .here))))
        (.var (.there .here)))
      (Expr.cmul (.param (.there (.there (.there (.there .here))))) (.var .here)))
    Stmt.skip

end Cx.Tile

/-- The batched complex matrix product by tiles of `ts`: `I`, `J`, `K` are the extents, `A` is
`nb x I x K` and `B` is `nb x K x J`, row-major, `alpha` the complex factor. A work-group is a `ts x ts` square of
work items; the work item `(ty, tx)` of the group `(b, gy, gx)` owns the entry `(i, j) = (gy ts + ty, gx ts + tx)`
of `C[b]` and stores, at `(b I + i) J + j`, `alpha` times the fold of `op(A[b, i, k]) * op(B[b, k, j])` over `k`
in order (`op` conjugates the entries of the operand whose flag is set). Launch it over a grid of
`nb x ⌈I / ts⌉ x ⌈J / ts⌉` groups. The private variables are `(acc, j, i, ty, tx)`. -/
def cgemmTiled (conjA conjB : Bool) (ts : Nat) : Kernel where
  sig := Cx.Tile.sig
  shared := [.vec 2, .vec 2]
  sharedSizes := [ts * ts, ts * ts]
  groupAxes := [ts, ts]
  body :=
    Prog.letMut (Expr.zeroOf Ty.int)
      (Prog.letMut (Expr.zeroOf Ty.int)
        (Prog.letMut (Expr.zeroOf (Ty.vec 2))
          ((Prog.step (Cx.Tile.step0 ts)).seq
            ((Prog.forRange (.litInt 0) (Cx.Tile.tiles ts)
                ((Prog.step (Cx.Tile.step1 conjA conjB ts)).seq ((Prog.step (Cx.Tile.step2 ts)).seq Prog.skip))).seq
              ((Prog.step Cx.Tile.step3).seq Prog.skip)))))

namespace Cx.Tile

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The batch element of the group `g` of a grid of `nb x gyn x gxn` groups: what the kernel reads
(`Expr.gaxis 3 0`), which is `g / (gyn * gxn)` (`Cx.Tile.Internal.gb_eq`). -/
def gb (nb gyn gxn g : Nat) : Nat := axisIndex [nb, gyn, gxn] g 3 0
/-- The row of the group `g` in its batch element (`Expr.gaxis 3 1`): `g / gxn % gyn`. -/
def gy (nb gyn gxn g : Nat) : Nat := axisIndex [nb, gyn, gxn] g 3 1
/-- The column of the group `g` (`Expr.gaxis 3 2`): `g % gxn`. -/
def gx (nb gyn gxn g : Nat) : Nat := axisIndex [nb, gyn, gxn] g 3 2
/-- The row, in its matrix, of the entry of the work item `lid` of the group `g`. -/
def row (ts nb gyn gxn g lid : Nat) : Nat := gy nb gyn gxn g * ts + Gemm.ty ts lid
/-- The column of the entry of the work item `lid` of the group `g`. -/
def col (ts nb gyn gxn g lid : Nat) : Nat := gx nb gyn gxn g * ts + Gemm.tx ts lid

/-- The fold of the first `n` terms of the entry `(b, i, j)` of the batched product, in the order of `k`,
from `0`, on pairs: every term `op(A[b, i, k]) * op(B[b, k, j])` is added by `Cx.muladd`. It is
`Cx.mulSum` of these terms: the fold of `cgemmK`. -/
def entry (conjA conjB : Bool) (A B : BufView R (.vec 2)) (I J K : Nat) (b i j : Nat) (n : Nat) :
    SmallTensor R h(2) :=
  Cx.mulSum (fun k => Cx.conjIf conjA (A.read (((b * (I * K) + i * K + k : Nat) : Int))))
    (fun k => Cx.conjIf conjB (B.read (((b * (K * J) + k * J + j : Nat) : Int)))) n

/-- The state of a group after `t` tiles of `k`: nothing stored to the output yet, the shared tiles have their
sizes, and every work item holds its indices and, when its entry is inside the product, the fold of the first
`min (t ts) K` terms of its entry. -/
def Inv (conjA conjB : Bool) (ts I J K : Nat) (A B : BufView R (.vec 2)) (nb gyn gxn g : Nat) (t : Nat)
    (st : GroupState R [.vec 2, .vec 2] [.vec 2] (ts * ts) Priv) : Prop :=
  st.out = [] ∧ (Bufs.get (Var.here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = ts * ts ∧
  (Bufs.get (Var.there .here : Var [Ty.vec 2, Ty.vec 2] (.vec 2)) st.sh).size = ts * ts ∧
  ∀ (lid : Nat) (h : lid < ts * ts), ∃ acc : SmallTensor R h(2),
    st.pv[lid] = (acc, ((col ts nb gyn gxn g lid : Nat) : Int), ((row ts nb gyn gxn g lid : Nat) : Int),
      ((Gemm.ty ts lid : Nat) : Int), ((Gemm.tx ts lid : Nat) : Int), ()) ∧
    (row ts nb gyn gxn g lid < I → col ts nb gyn gxn g lid < J →
      acc = entry conjA conjB A B I J K (gb nb gyn gxn g) (row ts nb gyn gxn g lid) (col ts nb gyn gxn g lid)
        (min (t * ts) K))

end Cx.Tile

/-! ### The kernels with tiles of `16`, built once -/

/-- The batched complex product by tiles of `16` (work-groups of `256` work items): what `Cx.tiled`
(`Complex/Ops/GemmTiled.lean`) launches. -/
def cgemmTiled16 (conjA conjB : Bool) : Kernel := cgemmTiled conjA conjB 16

/-- `cgemmTiled16 false false`, built once. -/
def cgemmTiled16.builtNN : Kernel := cgemmTiled false false 16
/-- `cgemmTiled16 true false`, built once. -/
def cgemmTiled16.builtCN : Kernel := cgemmTiled true false 16
/-- `cgemmTiled16 false true`, built once. -/
def cgemmTiled16.builtNC : Kernel := cgemmTiled false true 16
/-- `cgemmTiled16 true true`, built once. -/
def cgemmTiled16.builtCC : Kernel := cgemmTiled true true 16

/-- `cgemmTiled16 conjA conjB` from the four constants. -/
def cgemmTiled16.cached (conjA conjB : Bool) : Kernel :=
  match conjA, conjB with
  | false, false => cgemmTiled16.builtNN
  | true, false => cgemmTiled16.builtCN
  | false, true => cgemmTiled16.builtNC
  | true, true => cgemmTiled16.builtCC

/-- The compiled `cgemmTiled16` takes the kernel from the four constants. -/
@[csimp] theorem cgemmTiled16.Lemmas.eq_cached : @cgemmTiled16 = @cgemmTiled16.cached := by
  funext conjA conjB
  cases conjA <;> cases conjB <;> rfl

end NumLean.KernelLang
