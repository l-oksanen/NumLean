/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Launches with the kernel object built once

`StoreKernel.toKernel` and `ElemKernel.toKernel` build a new kernel at every call; a backend that keeps its
tables by the kernel object needs the same object at every launch. Every launch takes it as its optional last
argument `K`: `X.built` for a constant, `X.built r` for a member of a family (from a table).

* `axpyBuilt`: `Ops.axpy` with `StoreKernel.runInPlace (K := updN.built .axpy _)`; `axpyBuilt_eq`: it is
  `Ops.axpy` by `rfl`, and `getElem_axpyBuilt_dest`: the theorem about `runInPlace` applies for every object
  `K`, with the same placeholders;
* `scalBuilt`, `gatherBuilt`: a constant store kernel, a family of per-element kernels; `Ops.gemmNew`: a constant
  per-element kernel (`gemmBatch.built`); `Ops.Internal.updateWith`: the family `updN` in place (`Ops.scatterSet`, …);
* on the IR: the launches build no kernel (no `toKernel`, no constructor of `Kernel`), and neither does the
  launch itself (`StoreKernel.runInPlace`); a launch without the object builds the kernel where it is called, the
  default argument `k.toKernel` (`axpyPlain`);
* the complex kernels of `Kernel/Complex/` (`cupdN`, `cgatherN`, `couterK`, …) likewise;
* `sameObject`: at run time the kernel of a member of a family and of a constant is one object;
* `run`: on host tensors, against the launches without the object.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Built

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang NumLean.CodegenCheck
open NumLean.KernelLang.Ops

section Generic

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- `Ops.axpy`, launched with the kernel object of the table. -/
@[noinline] def axpyBuilt {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  (updN .axpy (Layout.grid2 xmap ymap).dims.length).runInPlace (K := updN.built .axpy (Layout.grid2 xmap ymap).dims.length)
    (a, Env.ints (Layout.ints2 xmap ymap) _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap) .here
    (Update.Lemmas.updN_independent .axpy _ a _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace .axpy _ a _ _ _ _ m)

/-- The same launch without the object: the kernel is built by the launch. -/
@[noinline] def axpyPlain {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  (updN .axpy (Layout.grid2 xmap ymap).dims.length).runInPlace (a, Env.ints (Layout.ints2 xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap) .here
    (Update.Lemmas.updN_independent .axpy _ a _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace .axpy _ a _ _ _ _ m)

/-- **The launch with the kernel object is the launch**, by definition. -/
theorem axpyBuilt_eq {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyBuilt a xs xmap ys ymap hymap = axpy a xs xmap ys ymap hymap := rfl

/-- **The entry at the position of a work item**, proved as for `Ops.axpy` (`Ops/Internal/Update.lean`): the
theorem about `StoreKernel.runInPlace` holds for every kernel object, with placeholders for the two proofs. -/
theorem getElem_axpyBuilt_dest {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m) :
    (axpyBuilt a xs xmap ys ymap hymap)[j]
      = (updN .axpy (Layout.grid2 xmap ymap).dims.length).evalSeq (a, Env.ints (Layout.ints2 xmap ymap) _)
          ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) (Layout.grid2 xmap ymap) m (initFn ys) j.val := by
  unfold axpyBuilt
  exact StoreKernel.Lemmas.getElem_runInPlace (updN .axpy (Layout.grid2 xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (Layout.grid2 xmap ymap) .here _ _ j

/-- A constant store kernel in place, with its kernel object: `y := a y`. -/
@[noinline] def scalBuilt {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlace (K := scalS.built) (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-- A member of a family of per-element kernels, with its kernel object. -/
@[noinline] def gatherBuilt {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  Layout.gather xs xmap

/-- A store kernel into a fresh output, with its kernel object. -/
@[noinline] def scatterBuilt (r : Nat) (params : Env R (updN .set r).sig.params) (ins : Ins R (updN .set r).sig.bufs)
    (n : Grid) (m : Nat) (h : (updN .set r).Independent params (Ins.views _ ins) n m) : R^[m] :=
  (updN .set r).runNew (K := updN.built .set r) params ins n m h

end Generic

/--
info: 'NumLean.Tests.KernelLang.Built.getElem_axpyBuilt_dest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms getElem_axpyBuilt_dest

/-! ### No kernel is built by a launch -/

run_meta do
  let built := ["toKernel", "Kernel.mk", "stepStmt", "StoreKernel.ksig", "Update.Op.expr", "Cached.table"]
  -- a member of a family of store kernels, in place
  assertIRHas ``axpyBuilt ["updN.built"] (family := true)
  assertIRLacks ``axpyBuilt built (family := true)
  -- the launch itself builds no kernel: it launches the object it is given; without the object, the caller
  -- builds the kernel (the default argument `k.toKernel`)
  assertIRLacks (``StoreKernel.runInPlace ++ `_redArg) built
  assertIRHas ``axpyPlain ["StoreKernel.toKernel"] (family := true)
  -- a constant store kernel, in place
  assertIRHas ``scalBuilt ["scalS.built"] (family := true)
  assertIRLacks ``scalBuilt built (family := true)
  -- a store kernel into a fresh output
  assertIRHas ``scatterBuilt ["updN.built", "runNew"] (family := true)
  assertIRLacks ``scatterBuilt built (family := true)
  -- per-element kernels: a family (`Layout.gather`) and a constant (`gemmBatch` in `Ops.gemmNew`), into fresh
  -- outputs
  assertIRHas (``Layout.gather ++ `_redArg) ["gatherN.built", "runNew"]
  assertIRLacks (``Layout.gather ++ `_redArg) (built ++ ["ofFn", "replicate"])
  assertIRHas (``Ops.gemmNew ++ `_redArg) ["gemmBatch.built", "runNew"]
  assertIRLacks (``Ops.gemmNew ++ `_redArg) (built ++ ["ofFn", "replicate"])
  -- a family of store kernels in place, the one launch of every update (`Ops.scatterSet` is `Ops.update`)
  assertIRHas (``Ops.Internal.updateWith ++ `_redArg) ["updN.built"]
  assertIRLacks (``Ops.Internal.updateWith ++ `_redArg) built
  assertIRLacks (``Ops.scatterSet ++ `_redArg) built
  -- the kernel of a member of a family is read from a table, a closed constant computed once: the cached form
  -- reads it and builds nothing (`Run/Cached.lean`)
  for (d, t) in [(``updN.built.cached, "updN.table"), (``scalN.built.cached, "scalN.table"),
      (``gerN.built.cached, "gerN.table"), (``gatherN.built.cached, "gatherN.table"),
      (``sumChunkN4.cached, "sumChunkN4.table"), (``gemvLanesAN8.cached, "gemvLanesAN8.table"),
      (``cupdN.built.cached, "cupdN.table")] do
    assertIRHas d [t]
    assertIRLacks d ["Array.ofFn", "Cached.table"]
  -- the complex kernels: the update in place and the per-element products
  assertIRHas (``Ops.cupdFlat ++ `_redArg) ["cupdN.built"]
  assertIRLacks (``Ops.cupdFlat ++ `_redArg) built
  assertIRHas (``Cx.gather ++ `_redArg) ["cgatherN.built", "runNew"]
  assertIRLacks (``Cx.gather ++ `_redArg) built
  assertIRHas (``Cx.outer ++ `_redArg) ["couterK.built", "runNew"]
  assertIRLacks (``Cx.outer ++ `_redArg) built

/-! ### One object at run time -/

/-- **The kernel of a member of a family, and of a constant, is one object**: two calls give the same address.
-/
unsafe def sameObject : IO Unit := do
  for r in [0 : 9] do
    check (ptrAddrUnsafe (gatherN.built r) == ptrAddrUnsafe (gatherN.built r)) s!"Built: gatherN.built {r}"
    check (ptrAddrUnsafe (gerN.built r) == ptrAddrUnsafe (gerN.built r)) s!"Built: gerN.built {r}"
    check (ptrAddrUnsafe (scalN.built r) == ptrAddrUnsafe (scalN.built r)) s!"Built: scalN.built {r}"
    check (ptrAddrUnsafe (axpySelfN.built r) == ptrAddrUnsafe (axpySelfN.built r)) s!"Built: axpySelfN.built {r}"
    check (ptrAddrUnsafe (scatterRedN.built r) == ptrAddrUnsafe (scatterRedN.built r))
      s!"Built: scatterRedN.built {r}"
    for op in [Update.Op.axpy, .mul, .set, .xpby] do
      for rm in [false, true] do
        check (ptrAddrUnsafe (updN.built op r rm) == ptrAddrUnsafe (updN.built op r rm)) s!"Built: updN.built {r}"
    check (ptrAddrUnsafe (cgatherN.built r) == ptrAddrUnsafe (cgatherN.built r)) s!"Built: cgatherN.built {r}"
    for op in [Cx.Op.axpy, .mul, .scal, .set, .add, .xpby] do
      check (ptrAddrUnsafe (cupdN.built op r) == ptrAddrUnsafe (cupdN.built op r)) s!"Built: cupdN.built {r}"
  for c in [false, true] do
    check (ptrAddrUnsafe (cgemvK.built c) == ptrAddrUnsafe (cgemvK.built c)) "Built: cgemvK.built"
    for c' in [false, true] do
      check (ptrAddrUnsafe (cgemmK.built c c') == ptrAddrUnsafe (cgemmK.built c c')) "Built: cgemmK.built"
  check (ptrAddrUnsafe scalS.built == ptrAddrUnsafe scalS.built) "Built: scalS.built"
  check (ptrAddrUnsafe gemmBatch.built == ptrAddrUnsafe gemmBatch.built) "Built: gemmBatch.built"

#eval sameObject

/-! ### On host tensors -/

def run : IO Unit := do
  let shape : Shape _ := h(4, 6)
  let n := shape.numel
  let row : Layout shape h(n) := Layout.rowMajor shape
  let col : Layout shape h(n) := Layout.colMajor shape
  have hcol : col.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap shape).1
  let x : Float64^[n] := Tensor.ofFn fun i => Util.g64 1 i.val
  let y : Float64^[n] := Tensor.ofFn fun i => Util.g64 2 i.val
  let a : Float64 := 0.375
  let z : Float64^[n] := axpyBuilt a x row y col hcol
  let z' : Float64^[n] := axpyPlain a x row y col hcol
  check (mism64 z.data.toArray z'.data.toArray == 0) "Built: axpyBuilt differs from the launch without the object"
  let xa := x.data.toArray
  let ya := y.data.toArray
  -- the column-major position of the row-major index `i = 6 r + c` of `h(4, 6)` is `r + 4 c`
  for i in List.finRange n do
    let d := i.val / 6 + 4 * (i.val % 6)
    let ref := Float.fma a xa[i.val]! ya[d]!
    check (z.data.toArray[d]!.toBits == ref.toBits) s!"Built: axpyBuilt at {i}"
  let s : Float64^[n] := scalBuilt a y
  for i in List.finRange n do
    check (s[i].toBits == (a * ya[i.val]!).toBits) s!"Built: scalBuilt at {i}"
  let g : Float64^[n] := gatherBuilt x row
  check (mism64 g.data.toArray xa == 0) "Built: gatherBuilt"

#eval run

end NumLean.Tests.KernelLang.Built
