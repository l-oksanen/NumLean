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
tables by the kernel object needs the same object at every launch. The launches `…With` take it: `X.built` for a
constant, `X.built r` for a member of a family (from a table).

* `axpyBuilt`: `Ops.axpyR` with `StoreKernel.runInPlaceWith` and `axpyN.built`; `axpyBuilt_eq`: it is `Ops.axpyR`
  by `rfl`, and `getElem_axpyBuilt_dest`: the proof of the entry is the proof for `runInPlace`, with the same
  placeholders (the unifier unfolds `runInPlaceWith`);
* `scalBuilt`, `gatherBuilt`, `sliceBuilt`: a constant store kernel, a family of per-element kernels, a constant
  per-element kernel;
* on the IR: the launches build no kernel (no `toKernel`, no constructor of `Kernel`), in contrast to the
  launches without the object (`axpyPlain`);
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

/-- `Ops.axpyR`, launched with the kernel object of the table. -/
@[noinline] def axpyBuilt {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  (axpyN (axpyGrid xmap ymap).dims.length).runInPlaceWith (axpyN.built (axpyGrid xmap ymap).dims.length) rfl
    (a, Env.ints (axpyInts xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (Ops.Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- The same launch without the object: the kernel is built by the launch. -/
@[noinline] def axpyPlain {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  (axpyN (axpyGrid xmap ymap).dims.length).runInPlace (a, Env.ints (axpyInts xmap ymap) _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (Ops.Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- **The launch with the kernel object is the launch**, by definition. -/
theorem axpyBuilt_eq {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyBuilt a xs xmap ys ymap hymap = axpyR a xs xmap ys ymap hymap := rfl

/-- **The entry at the position of a work item**, proved as for `Ops.axpyR` (`Ops/Internal/Axpy.lean`): the
theorem about `StoreKernel.runInPlace` applies to the launch with the kernel object as it is, with placeholders
for the two proofs. -/
theorem getElem_axpyBuilt_dest {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (j : Fin m) :
    (axpyBuilt a xs xmap ys ymap hymap)[j]
      = (axpyN (axpyGrid xmap ymap).dims.length).evalSeq (a, Env.ints (axpyInts xmap ymap) _)
          ((AnyBuf.ofTensor ys).view, ((AnyBuf.ofTensor xs).view, ())) (axpyGrid xmap ymap) m (initFn ys) j.val := by
  unfold axpyBuilt
  exact StoreKernel.Lemmas.getElem_runInPlace (axpyN (axpyGrid xmap ymap).dims.length) _
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) (axpyGrid xmap ymap) .here _ _ j

/-- A constant store kernel in place, with its kernel object: `y := a y`. -/
@[noinline] def scalBuilt {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlaceWith scalS.built rfl (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-- A member of a family of per-element kernels, with its kernel object. -/
@[noinline] def gatherBuilt {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  Layout.gather xs xmap

/-- A constant per-element kernel, with its kernel object. -/
@[noinline] def sliceBuilt {n : Nat} (off len : Nat) (x : R^[n]) : R^[len] := sliceT off len x

/-- A store kernel into a fresh output, with its kernel object. -/
@[noinline] def scatterBuilt (r : Nat) (params : Env R (scatterK r).sig.params) (ins : Ins R (scatterK r).sig.bufs)
    (n : Grid) (m : Nat) (h : (scatterK r).Independent params (Ins.views _ ins) n m) : R^[m] :=
  (scatterK r).runNewWith (scatterK.built r) rfl params ins n m h

end Generic

/--
info: 'NumLean.Tests.KernelLang.Built.getElem_axpyBuilt_dest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms getElem_axpyBuilt_dest

/-! ### No kernel is built by a launch -/

run_meta do
  let built := ["toKernel", "Kernel.mk", "stepStmt", "StoreKernel.ksig", "axpyN.build"]
  -- a member of a family of store kernels, in place
  assertIRHas ``axpyBuilt ["axpyN.built"] (family := true)
  assertIRLacks ``axpyBuilt built (family := true)
  -- the launch without the object builds the kernel
  assertIRHas ``axpyPlain ["StoreKernel.runInPlace"] (family := true)
  assertIRHas (``StoreKernel.runInPlace ++ `_redArg) ["StoreKernel.toKernel"]
  -- a constant store kernel, in place
  assertIRHas ``scalBuilt ["scalS.built"] (family := true)
  assertIRLacks ``scalBuilt built (family := true)
  -- a store kernel into a fresh output
  assertIRHas ``scatterBuilt ["scatterK.built", "runNew"] (family := true)
  assertIRLacks ``scatterBuilt built (family := true)
  -- per-element kernels: a family (`Layout.gather`) and a constant (`sliceT`), into fresh outputs
  assertIRHas (``Layout.gather ++ `_redArg) ["gatherK.built", "runNew"]
  assertIRLacks (``Layout.gather ++ `_redArg) (built ++ ["ofFn", "replicate"])
  assertIRHas (``sliceT ++ `_redArg) ["sliceK.built", "runNew"]
  assertIRLacks (``sliceT ++ `_redArg) (built ++ ["ofFn", "replicate"])
  assertIRHas (``placeT ++ `_redArg) ["placeS.built"]
  assertIRLacks (``placeT ++ `_redArg) built
  -- the kernel of a member of a family is read from a table
  assertIRHas ``axpyN.built.cached ["axpyN.builtTable"]
  -- the complex kernels: the update in place and the per-element products
  assertIRHas (``Ops.cupdFlat ++ `_redArg) ["cupdN.built"]
  assertIRLacks (``Ops.cupdFlat ++ `_redArg) (built ++ ["VUpdate"])
  assertIRHas (``Cx.gather ++ `_redArg) ["cgatherN.built", "runNew"]
  assertIRLacks (``Cx.gather ++ `_redArg) built
  assertIRHas (``Cx.outer ++ `_redArg) ["couterK.built", "runNew"]
  assertIRLacks (``Cx.outer ++ `_redArg) built

/-! ### One object at run time -/

/-- **The kernel of a member of a family, and of a constant, is one object**: two calls give the same address.
-/
unsafe def sameObject : IO Unit := do
  for r in [0 : 9] do
    check (ptrAddrUnsafe (axpyN.built r) == ptrAddrUnsafe (axpyN.built r)) s!"Built: axpyN.built {r}"
    check (ptrAddrUnsafe (gatherK.built r) == ptrAddrUnsafe (gatherK.built r)) s!"Built: gatherK.built {r}"
    check (ptrAddrUnsafe (scatterK.built r) == ptrAddrUnsafe (scatterK.built r)) s!"Built: scatterK.built {r}"
    check (ptrAddrUnsafe (scatterAddK.built r) == ptrAddrUnsafe (scatterAddK.built r))
      s!"Built: scatterAddK.built {r}"
    check (ptrAddrUnsafe (gerK.built r) == ptrAddrUnsafe (gerK.built r)) s!"Built: gerK.built {r}"
    check (ptrAddrUnsafe (mulK.built r) == ptrAddrUnsafe (mulK.built r)) s!"Built: mulK.built {r}"
    for op in [Update.Op.axpy, .mul, .scal] do
      check (ptrAddrUnsafe (scatterOpK.built op r) == ptrAddrUnsafe (scatterOpK.built op r))
        s!"Built: scatterOpK.built {r}"
    check (ptrAddrUnsafe (cgatherN.built r) == ptrAddrUnsafe (cgatherN.built r)) s!"Built: cgatherN.built {r}"
    for op in [Cx.Op.axpy, .mul, .scal, .set, .add, .xpby] do
      check (ptrAddrUnsafe (cupdN.built op r) == ptrAddrUnsafe (cupdN.built op r)) s!"Built: cupdN.built {r}"
  for c in [false, true] do
    check (ptrAddrUnsafe (cgemvK.built c) == ptrAddrUnsafe (cgemvK.built c)) "Built: cgemvK.built"
    for c' in [false, true] do
      check (ptrAddrUnsafe (cgemmK.built c c') == ptrAddrUnsafe (cgemmK.built c c')) "Built: cgemmK.built"
  check (ptrAddrUnsafe scalS.built == ptrAddrUnsafe scalS.built) "Built: scalS.built"
  check (ptrAddrUnsafe gemmBatch.built == ptrAddrUnsafe gemmBatch.built) "Built: gemmBatch.built"
  check (ptrAddrUnsafe sliceK.built == ptrAddrUnsafe sliceK.built) "Built: sliceK.built"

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
  let t : Float64^[5] := sliceBuilt 3 5 x
  for i in List.finRange 5 do
    check (t[i].toBits == xa[3 + i.val]!.toBits) s!"Built: sliceBuilt at {i}"

#eval run

end NumLean.Tests.KernelLang.Built
