module

public import NumLean
public import NumLean.Kernel.Host.Front
public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Host.MapLemmas
public meta import NumLean.Kernel.Lib.Map
public import Tests.Kernel.Host.AxpySelfGerUtil

/-!
# Timings of element-wise maps: the kernel of the tree against NumLean's loop

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.MapBench [REPS]` builds and runs it. One thread. For two
maps of `Float32` and `Float64` whose trees are constants here, `x ↦ 2.5 x + 1` (`aff`) and `x ↦ exp x` (`exp`),
and the zip `(x, y) ↦ x y + x` (`zip`):

* **kernel**: `MapExpr.elemKernel` of the tree, compiled by `@[kernel_extern]` on the constant, launched in place
  over the whole tensor (`Host.mapK`, `Host.zipK`);
* **NumLean**: `TensorKernelOps.tensorMap` / `tensorZip` of the instance of `Buffer K` (`Buffer.mapInPlace` and
  `Buffer.zipWithInPlace` of the Lean function: NumLean's loop, natively compiled).

The results are compared bit for bit (they are equal: `Ops.Lemmas.toVector_mapK`, and the C of the kernel calls the
same C functions as the Lean scalar operations).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.MapBench

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Host.SelfGer

/-- `x ↦ 2.5 x + 1` at `Float64`. -/
def aff64 : MapExpr Float64 1 0 := .add (.mul (.var 0) (.lit 2.5)) (.lit 1.0)
/-- `x ↦ 2.5 x + 1` at `Float32`. -/
def aff32 : MapExpr Float32 1 0 := .add (.mul (.var 0) (.lit 2.5)) (.lit 1.0)
/-- `x ↦ exp x`. -/
def exp64 : MapExpr Float64 1 0 := .exp (.var 0)
/-- `x ↦ exp x`. -/
def exp32 : MapExpr Float32 1 0 := .exp (.var 0)
/-- `(x, y) ↦ x y + x`. -/
def zip64 : MapExpr Float64 2 0 := .add (.mul (.var 0) (.var 1)) (.var 0)
/-- `(x, y) ↦ x y + x`. -/
def zip32 : MapExpr Float32 2 0 := .add (.mul (.var 0) (.var 1)) (.var 0)

/-- The kernel of `aff64`. -/
@[kernel_extern] def affK64 : ElemKernel .real := aff64.elemKernel
/-- The kernel of `aff32`. -/
@[kernel_extern] def affK32 : ElemKernel .real := aff32.elemKernel
/-- The kernel of `exp64`. -/
@[kernel_extern] def expK64 : ElemKernel .real := exp64.elemKernel
/-- The kernel of `exp32`. -/
@[kernel_extern] def expK32 : ElemKernel .real := exp32.elemKernel
/-- The kernel of `zip64`. -/
@[kernel_extern] def zipK64 : ElemKernel .real := zip64.elemKernel
/-- The kernel of `zip32`. -/
@[kernel_extern] def zipK32 : ElemKernel .real := zip32.elemKernel

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- One row of timings. -/
@[specialize] def row {n : Nat} (op name : String) (reps : Nat) (bits : R → UInt64) (toFloat : R → Float) (x0 : R^[n])
    (fk fl : R^[n] → R^[n]) : IO Unit := do
  let it := itersFor n
  let sink (y : R^[n]) : Float := if h : 0 < n then toFloat y[(⟨n - 1, by omega⟩ : Fin n)] else 0
  let (tk, s1) ← timeLoop reps it x0 fk sink
  let (tl, s2) ← timeLoop reps it x0 fl sink
  let same := (fk x0).toVector.toList.map bits == (fl x0).toVector.toList.map bits
  IO.println s!"{op} {name} {n}: kernel {showNs tk}, NumLean {showNs tl}, NumLean/kernel {showG (tl / tk)}, equal {same}   ({s1} {s2})"

/-- The maps at one size, at one precision. -/
@[specialize] def sizes [TensorKernelOps Rs R] (name : String) (ofFloat : Float → R) (bits : R → UInt64)
    (toFloat : R → Float) (aff ex : MapExpr R 1 0) (zp : MapExpr R 2 0)
    (affC : Host.Code aff.elemKernel.toKernel R) (exC : Host.Code ex.elemKernel.toKernel R)
    (zpC : Host.Code zp.elemKernel.toKernel R) (faff fex : R → R) (fzp : R → R → R)
    (haff : IsMap₁ aff (fun i => nomatch i) faff) (hex : IsMap₁ ex (fun i => nomatch i) fex)
    (hzp : IsMap₂ zp (fun i => nomatch i) fzp) (reps n : Nat) : IO Unit := do
  let n := n + (← IO.rand 0 0)
  let x0 : R^[n] := mk ofFloat n 3
  let y0 : R^[n] := mk ofFloat n 5
  have hid : (Layout.id h(n)).Injective := Layout.Lemmas.injective_id _
  row "aff" name reps bits toFloat x0 (Host.mapK aff (fun i => nomatch i) affC)
    (fun x => TensorKernelOps.tensorMap (Ks := Rs) faff aff (fun i => nomatch i) haff
      x (Layout.id h(n)) hid)
  row "exp" name reps bits toFloat x0 (Host.mapK ex (fun i => nomatch i) exC)
    (fun x => TensorKernelOps.tensorMap (Ks := Rs) fex ex (fun i => nomatch i) hex
      x (Layout.id h(n)) hid)
  row "zip" name reps bits toFloat x0 (fun x => Host.zipK zp (fun i => nomatch i) zpC x y0)
    (fun x => TensorKernelOps.tensorZip (Ks := Rs) fzp zp (fun i => nomatch i) hzp
      x (Layout.id h(n)) hid y0 (Layout.id h(n)))

def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 5
  for n in [16, 64, 256, 1000, 10000, 100000, 1000000, 10000000] do
    sizes (Rs := Buffer Float32) "f32" Float.toFloat32 (fun x => x.toBits.toUInt64) Float32.toFloat aff32 exp32 zip32
      affK32.host32 expK32.host32 zipK32.host32 (fun v => v * 2.5 + 1.0) ROps.exp (fun u v => u * v + u)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) reps n
    sizes (Rs := Buffer Float64) "f64" id Float.toBits id aff64 exp64 zip64 affK64.host64 expK64.host64 zipK64.host64
      (fun v => v * 2.5 + 1.0) ROps.exp (fun u v => u * v + u) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) reps n

end NumLean.Tests.KernelLang.Host.MapBench

def main (args : List String) : IO Unit := NumLean.Tests.KernelLang.Host.MapBench.main args
