/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.Machine.CallsPre
public import NumLean.Kernel.Machine.Internal.BoundProg
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.StoreKernelLemmas

/-!
# The test of a launch is sound: machine integers compute the semantics

For a kernel `k` with the polynomial `Kernel.bound k = some p` (`Machine/Bound.lean`), and the semantics on
machine integers of `Machine/Int.lean`:

* **`Kernel.Lemmas.evalGroupW_eq_evalGroup`**: when `Kernel.width` gives the width `w` for a launch, every group
  of the launch issues on machine integers of the width `w` exactly the stores of the semantics;
* `Kernel.Lemmas.storesW_eq_stores`: so the stores of the whole launch are the same;
* `Kernel.Lemmas.evalGroupW_eq_evalGroup_of_bound`: the general form: for any normalisation `nrm` of the integers
  that is the identity on the magnitudes up to `M`, when `p` at the numbers of the launch is at most `M`;
* `Kernel.Lemmas.evalGroupW_eq_evalGroup_of_launchWidth`, `Kernel.Lemmas.storesW_eq_stores_of_launchWidth`: for a
  launch on tensors (`Kernel.launchWidth`), with no hypothesis on the buffers: a buffer of integers carries the
  proof of its range (`Ins.Lemmas.natAbs_read_le_emags`);
* `Kernel.Lemmas.evalGroupW_eq_evalGroup_of_widthAt`, `storesW_eq_stores_of_widthAt`, and
  `…_of_launchWidthAt` on tensors (`Ins.Lemmas.read_mem_eranges`): the same for the analysis of one launch
  (`Kernel.widthAt`, `Kernel.boundAt`), with `evalGroupW_eq_evalGroup_of_boundAt` and the form for any description
  of the launch, `evalGroupW_eq_evalGroup_of_boundIn`;
* `Kernel.Lemmas.bound_isSome_of_width`, `Kernel.Lemmas.eval_lt_limit_of_width`: what the test says;
* `ElemKernel.Lemmas.evalGroupW_toKernel`, `StoreKernel.Lemmas.storesW_toKernel`: per-element kernels and store
  kernels. On machine integers of a width that the test accepts, a work item of the kernel of a per-element
  kernel stores its element (`ElemKernel.itemStores`, which is `ElemKernel.evalAt` at its position), and the
  kernel of a store kernel stores `StoreKernel.stores`. Whether such a kernel has a polynomial is decided by
  computing `Kernel.bound` of its `toKernel`, once; the kernels of `Lib/` all have one
  (`Tests/Kernel/Machine/Bound.lean`).

The launch is any grid `gdims` of groups; the hypotheses are that `g` is a group of the grid, that the
elements of the buffers of integers are within the magnitudes `eranges` the test was given, and that every call of
the launch satisfies its precondition (`hpre : k.CallsPre …`, `Machine/CallsPre.lean`; for a kernel without a
primitive with a precondition, `Kernel.Lemmas.callsPre_of_hasPre`): the range rule of a primitive holds only under
its precondition. Per-element kernels and store kernels are kernels (`ElemKernel.toKernel`,
`StoreKernel.toKernel`), so the theorems hold for them.

The proofs are in `Machine/Internal/BoundProg.lean` (programs and the launch), `BoundStmt.lean`, `BoundExpr.lean`
and `BoundValues.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Kernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **Soundness of `Kernel.bound`.** Let `p` be the polynomial of the kernel, and take any launch over a grid of
`gdims` groups. If `p` at the numbers of the launch (`Kernel.atoms`) is at most `M`, and the machine integers hold
every integer of magnitude at most `M` (`nrm` is the identity on them), then every group issues on the machine
exactly the stores of the semantics with unbounded integers. The elements of the integer buffers must be within
the magnitudes the launch was given (`he`), and every call of the launch must satisfy its precondition (`hpre`). -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup_of_bound (k : Kernel) (p : Bound.Poly)
    (hp : k.bound = some p) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims osizes eranges : List Nat) (nrm : Int → Int) (M : Nat)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hM : p.eval (k.atoms params bufs gdims osizes eranges) ≤ M) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)
    (hpre : k.CallsPre params bufs gdims) (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW nrm params bufs gdims g = k.evalGroup params bufs gdims g :=
  Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_bound k p hp params bufs gdims osizes eranges nrm M he hM hn hpre
    g hg

/-- **The test of a launch is sound**: when `Kernel.width` gives the width `w` for a launch, every group of the
launch issues with machine integers of that width exactly the stores of the semantics. One inequality at the
launch; the analysis once per kernel. -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hw : k.width params bufs gdims osizes eranges = some w) (hpre : k.CallsPre params bufs gdims) (g : Nat)
    (hg : g < axesSize gdims) :
    k.evalGroupW w.wrap params bufs gdims g = k.evalGroup params bufs gdims g :=
  Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup k params bufs gdims osizes eranges w he hw hpre g hg

/-- **The stores of a launch that the test accepts**: on machine integers of the width that `Kernel.width` gives,
the launch issues the stores of the semantics, in the same order. -/
theorem Kernel.Lemmas.storesW_eq_stores (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hw : k.width params bufs gdims osizes eranges = some w) (hpre : k.CallsPre params bufs gdims) :
    k.storesW w.wrap params bufs gdims = k.stores params bufs gdims := by
  unfold Kernel.storesW Kernel.stores
  refine List.flatMap_congr fun g hg => ?_
  exact Kernel.Lemmas.evalGroupW_eq_evalGroup k params bufs gdims osizes eranges w he hw hpre g
    (List.mem_range.mp hg)

/-- **Soundness of the analysis for any description of the launch** (`Kernel.boundIn`): the general form of the
theorems for `Kernel.bound` (symbols) and `Kernel.boundAt` (the numbers of one launch). The launch must be within
what the description `c` stands for at the numbers `ν` (`Bound.LaunchOK`, `Machine/Internal/BoundProg.lean`), and
every call of the group must satisfy its precondition (`hpre`). -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup_of_boundIn (k : Kernel) (c : Bound.Launch)
    (scalars : List Bound.Poly) (p : Bound.Poly) (hp : k.boundIn c scalars = some p) (ν : Bound.Atom → Nat)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (nrm : Int → Int) (M : Nat)
    (g : Nat) (hL : Bound.LaunchOK ν c gdims params bufs g)
    (hM : p.eval ν ≤ M) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x)
    (hpre : k.body.CallsPre k.groupSize gdims params bufs g () k.initState) :
    k.evalGroupW nrm params bufs gdims g = k.evalGroup params bufs gdims g :=
  Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundIn k c scalars p hp ν params bufs gdims nrm M g hL hM hn
    hpre

/-- **Soundness of `Kernel.boundAt`**, the analysis of one launch: when the bound `m` of the launch is at most
`M`, and the machine integers hold every integer of magnitude at most `M`, every group of the launch issues on the
machine exactly the stores of the semantics. The elements of the buffers of integers must be in the intervals the
analysis was given (`he`). -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup_of_boundAt (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes : List Nat) (eitvs : List (Option Range.Itv)) (m : Nat)
    (hm : k.boundAt params bufs gdims osizes eitvs = some m) (nrm : Int → Int) (M : Nat)
    (he : ∀ (b : Var k.sig.bufs .int) (i : Range.Itv), eitvs.getD b.idx none = some i →
      ∀ x : Int, Range.Itv.Mem ((bufs.get b).read x : Int) i)
    (hM : m ≤ M) (hn : ∀ x : Int, x.natAbs ≤ M → nrm x = x) (hpre : k.CallsPre params bufs gdims) (g : Nat)
    (hg : g < axesSize gdims) :
    k.evalGroupW nrm params bufs gdims g = k.evalGroup params bufs gdims g :=
  Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_boundAt k params bufs gdims osizes eitvs m hm nrm M he hM hn hpre
    g hg

/-- **The test of one launch is sound**: when `Kernel.widthAt` gives the width `w` for a launch, every group of
the launch issues with machine integers of that width exactly the stores of the semantics. -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup_of_widthAt (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes : List Nat) (eitvs : List (Option Range.Itv)) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (i : Range.Itv), eitvs.getD b.idx none = some i →
      ∀ x : Int, Range.Itv.Mem ((bufs.get b).read x : Int) i)
    (hw : k.widthAt params bufs gdims osizes eitvs = some w) (hpre : k.CallsPre params bufs gdims) (g : Nat)
    (hg : g < axesSize gdims) :
    k.evalGroupW w.wrap params bufs gdims g = k.evalGroup params bufs gdims g :=
  Kernel.Lemmas.Internal.evalGroupW_eq_evalGroup_of_widthAt k params bufs gdims osizes eitvs w he hw hpre g hg

/-- **The stores of a launch that the test of one launch accepts** are the stores of the semantics, in the same
order. -/
theorem Kernel.Lemmas.storesW_eq_stores_of_widthAt (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes : List Nat) (eitvs : List (Option Range.Itv)) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (i : Range.Itv), eitvs.getD b.idx none = some i →
      ∀ x : Int, Range.Itv.Mem ((bufs.get b).read x : Int) i)
    (hw : k.widthAt params bufs gdims osizes eitvs = some w) (hpre : k.CallsPre params bufs gdims) :
    k.storesW w.wrap params bufs gdims = k.stores params bufs gdims := by
  unfold Kernel.storesW Kernel.stores
  refine List.flatMap_congr fun g hg => ?_
  exact Kernel.Lemmas.evalGroupW_eq_evalGroup_of_widthAt k params bufs gdims osizes eitvs w he hw hpre g
    (List.mem_range.mp hg)

omit [ROps R] in
/-- A kernel whose launch the test accepts has a polynomial. -/
theorem Kernel.Lemmas.bound_isSome_of_width (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (w : IntW)
    (hw : k.width params bufs gdims osizes eranges = some w) : k.bound.isSome = true := by
  unfold Kernel.width at hw
  cases hb : k.bound with
  | none => rw [hb] at hw; exact absurd hw (by simp)
  | some p => rfl

omit [ROps R] in
/-- **What the test says**: the polynomial of the kernel at the numbers of the launch is below the limit of the
width (`2 ^ 31` for `i32`, `2 ^ 63` for `i64`). -/
theorem Kernel.Lemmas.eval_lt_limit_of_width (k : Kernel) (p : Bound.Poly) (hp : k.bound = some p)
    (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (w : IntW)
    (hw : k.width params bufs gdims osizes eranges = some w) :
    p.eval (k.atoms params bufs gdims osizes eranges) < w.limit := by
  unfold Kernel.width at hw
  rw [hp] at hw
  exact Bound.Lemmas.lt_limit_of_width _ hw

end Kernel

section Ins

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- **An element read from a buffer of integers is within the magnitude of its proved range**, in bounds or
not. -/
theorem Ins.Lemmas.natAbs_read_le_emags : {Γ : List Ty} → (ins : Ins R Γ) → (b : Var Γ .int) → (x : Int) →
    (((Ins.views Γ ins).get b).read x : Int).natAbs ≤ (Ins.emags Γ ins).getD b.idx 0
  | _ :: Γ, ins, .here, x => by
    obtain ⟨buf, rest⟩ := ins
    cases buf with
    | ints st d r mem zero =>
      show ((if 0 ≤ x ∧ x.toNat < st.size then st.get x.toNat else (0 : Int)) : Int).natAbs ≤ max r.lo.natAbs r.hi.natAbs
      have := mem x.toNat
      split <;> omega
  | _ :: Γ, ins, .there b, x => by
    have ih := Ins.Lemmas.natAbs_read_le_emags ins.2 b x
    simpa [Ins.emags, Ins.eranges, Ins.views, Bufs.get, Var.idx] using ih

/-- **An element read from a buffer of integers is in its proved range**, in bounds or not. -/
theorem Ins.Lemmas.read_mem_eranges : {Γ : List Ty} → (ins : Ins R Γ) → (b : Var Γ .int) → (i : Range.Itv) →
    (Ins.eranges Γ ins).getD b.idx none = some i → ∀ x : Int, Range.Itv.Mem (((Ins.views Γ ins).get b).read x : Int) i
  | _ :: Γ, ins, .here, i, hi, x => by
    obtain ⟨buf, rest⟩ := ins
    cases buf with
    | ints st d r mem zero =>
      have hi' : some r = some i := hi
      simp only [Option.some.injEq] at hi'
      subst hi'
      show Range.Itv.Mem ((if 0 ≤ x ∧ x.toNat < st.size then st.get x.toNat else (0 : Int)) : Int) r
      split
      · exact mem x.toNat
      · exact zero
  | _ :: Γ, ins, .there b, i, hi, x => Ins.Lemmas.read_mem_eranges ins.2 b i hi x

/-- **The test of one launch on tensors is sound**: when `Kernel.launchWidthAt` gives the width `w`, every group
of the launch issues with machine integers of that width exactly the stores of the semantics. -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup_of_launchWidthAt (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (w : IntW)
    (hw : k.launchWidthAt params ins gdims osizes = some w) (hpre : k.CallsPre params (Ins.views k.sig.bufs ins) gdims)
    (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW w.wrap params (Ins.views k.sig.bufs ins) gdims g
      = k.evalGroup params (Ins.views k.sig.bufs ins) gdims g :=
  Kernel.Lemmas.evalGroupW_eq_evalGroup_of_widthAt k params _ gdims osizes _ w (Ins.Lemmas.read_mem_eranges ins) hw
    hpre g hg

/-- **The stores of a launch on tensors that the test of one launch accepts** are the stores of the semantics. -/
theorem Kernel.Lemmas.storesW_eq_stores_of_launchWidthAt (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (w : IntW)
    (hw : k.launchWidthAt params ins gdims osizes = some w) (hpre : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    k.storesW w.wrap params (Ins.views k.sig.bufs ins) gdims = k.stores params (Ins.views k.sig.bufs ins) gdims :=
  Kernel.Lemmas.storesW_eq_stores_of_widthAt k params _ gdims osizes _ w (Ins.Lemmas.read_mem_eranges ins) hw hpre

/-- **The test of a launch on tensors is sound**: when `Kernel.launchWidth` gives the width `w`, every group of
the launch issues with machine integers of that width exactly the stores of the semantics. -/
theorem Kernel.Lemmas.evalGroupW_eq_evalGroup_of_launchWidth (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (w : IntW)
    (hw : k.launchWidth params ins gdims osizes = some w) (hpre : k.CallsPre params (Ins.views k.sig.bufs ins) gdims)
    (g : Nat) (hg : g < axesSize gdims) :
    k.evalGroupW w.wrap params (Ins.views k.sig.bufs ins) gdims g
      = k.evalGroup params (Ins.views k.sig.bufs ins) gdims g :=
  Kernel.Lemmas.evalGroupW_eq_evalGroup k params _ gdims osizes _ w (Ins.Lemmas.natAbs_read_le_emags ins) hw hpre g hg

/-- **The stores of a launch on tensors that the test accepts** are the stores of the semantics. -/
theorem Kernel.Lemmas.storesW_eq_stores_of_launchWidth (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims osizes : List Nat) (w : IntW)
    (hw : k.launchWidth params ins gdims osizes = some w) (hpre : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    k.storesW w.wrap params (Ins.views k.sig.bufs ins) gdims = k.stores params (Ins.views k.sig.bufs ins) gdims :=
  Kernel.Lemmas.storesW_eq_stores k params _ gdims osizes _ w (Ins.Lemmas.natAbs_read_le_emags ins) hw hpre

end Ins

/-! ### Per-element kernels and store kernels -/

section Front

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **A per-element kernel on machine integers**: when the test accepts a launch of its kernel at the width `w`,
the work item `g` stores, on machine integers of that width, the stores of its body and its element
`ElemKernel.evalAt` at its position (`ElemKernel.itemStores`). -/
theorem ElemKernel.Lemmas.evalGroupW_toKernel {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims osizes eranges : List Nat) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hw : k.toKernel.width params bufs gdims osizes eranges = some w) (hpre : k.toKernel.CallsPre params bufs gdims)
    (g : Nat) (hg : g < axesSize gdims) :
    k.toKernel.evalGroupW w.wrap params bufs gdims g = k.itemStores params bufs gdims g := by
  rw [Kernel.Lemmas.evalGroupW_eq_evalGroup k.toKernel params bufs gdims osizes eranges w he hw hpre g hg]
  exact ElemKernel.Lemmas.evalGroup_toKernel k params bufs gdims g

/-- **A store kernel on machine integers**: when the test accepts a launch of its kernel at the width `w`, the
launch stores, on machine integers of that width, the stores of the store kernel (`StoreKernel.stores`: for every
work item and slot, the scalars of the value at the destination), in the same order. -/
theorem StoreKernel.Lemmas.storesW_toKernel {out : Ty} {P : Option Ty} (k : StoreKernel out P)
    (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (n : Grid) (osizes eranges : List Nat) (w : IntW)
    (he : ∀ (b : Var k.sig.bufs .int) (x : Int), ((bufs.get b).read x : Int).natAbs ≤ eranges.getD b.idx 0)
    (hw : k.toKernel.width params bufs n.dims osizes eranges = some w)
    (hpre : k.toKernel.CallsPre params bufs n.dims) :
    (k.toKernel.storesW w.wrap params bufs n.dims).flatMap (Write.scalarsAt 0) = k.stores params bufs n := by
  rw [Kernel.Lemmas.storesW_eq_stores k.toKernel params bufs n.dims osizes eranges w he hw hpre]
  exact StoreKernel.Lemmas.outStores_toKernel k params bufs n

end Front

end NumLean.KernelLang
