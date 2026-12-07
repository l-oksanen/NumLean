/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Complex.Auto
public import Tests.Kernel.Host.Util

/-!
# The compiled complex kernels: launches, operations and `TensorRingOps`, bit for bit

`runComplex`, at `Float32` (for `Complex32`) and at `Float64` (for `Complex64`), with data that is not exactly
representable (the equalities are of bits, with every rounding):

* **every complex kernel, launched and checked** (`check`, `Tests/Kernel/Host/Util.lean`): the compiled launch
  against the reference semantics, then every other compiled code that is valid for the launch (64-bit integers,
  with and without bounds tests), with the verdict of the test of the launch pinned: `cupdN op r` for the six
  operations (one axis, two axes with a transposed destination, a launch with loads outside, a launch that needs
  64-bit integers), `cgatherN r`, `couterK`, `cgemvK`, `cgemmK` for every conjugation flag (with a batch),
  `cgemmStrip` for every width of strip and every conjugation flag (a batch, a last strip moved inward),
  `cuntile`, `cgemvStrip`, `cuntileV`, `cdotK`, `csumK`; and the tables of the families have the members `0, …, 6`;
* **every method of `Host.Cx.tensorRingOps32` and `Host.Cx.tensorRingOps64`** (the eleven methods of
  `TensorRingOps`, each a compiled operation of `Host/Complex/Ops.lean`)
  * against **the interpreter** (`Cx.tensorRingOps` through the default `KernelOps`), and
  * against **NumLean's generic loops** (`instTensorRingOpsOfArrayType`, which the instances of `Complex32` and
    `Complex64` are for the logic),

  through contiguous layouts (row-major, a contiguous slice) and strided ones (column-major, a slice with a
  stride), with every conjugation flag, with and without `beta`, without a batch and with one, with
  products that have the columns of a strip and products that have not; and against the
  instance alone on larger operands (the interpreter is slow);
* `runComplexAuto`: every method of `Host.Cx.tensorRingOpsAuto32` and `Host.Cx.tensorRingOpsAuto64` (the dispatch
  by size of `Host/Complex/Auto.lean`) against the instance of the scalar, on operands below and above the
  cutoffs;
* `runComplexInPlace` (unsafe: it reads addresses): an update in place of a complex tensor that nothing else
  holds stores into its buffer, and one that is still held is not changed.

`lake test` runs it (`runComplex`, `runComplexAuto`, `runComplexInPlace`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

/-- A deterministic complex scalar with parts in `[-2, 2]`. -/
def cg (X : PrecOps R) (seed i : Nat) : K := RCOps.make (g X seed (2 * i)) (g X (seed + 31) (2 * i + 1))

/-- Deterministic complex data. -/
def cdat (X : PrecOps R) (n seed : Nat) : Tensor K (Fin n) := Tensor.ofFn fun i => cg X seed i.val

/-- A deterministic pair. -/
def pg (X : PrecOps R) (seed i : Nat) : SmallTensor R h(2) :=
  SmallTensor.ofFlat fun c => g X (seed + 31 * c.val) (2 * i + c.val)

/-- Deterministic pairs. -/
def pdat (X : PrecOps R) (n seed : Nat) : Tensor (SmallTensor R h(2)) (Fin n) := Tensor.ofFn fun i => pg X seed i.val

/-- Fail unless two complex tensors have the same bits in both parts of every entry. -/
def csame (X : PrecOps R) (what : String) {m : Nat} (got want : Tensor K (Fin m)) : IO Unit :=
  same X what (Cx.flatPairs (R := R) got) (Cx.flatPairs (R := R) want)

/-- Fail unless two complex scalars have the same bits in both parts. -/
def csameBits (X : PrecOps R) (what : String) (got want : K) : IO Unit := do
  let ok (u v : UInt64) : Bool := u == v || (X.isNaN u && X.isNaN v)
  unless ok (X.bits (RCOps.re got)) (X.bits (RCOps.re want)) && ok (X.bits (RCOps.im got)) (X.bits (RCOps.im want)) do
    throw <| IO.userError
      (s!"host backend test failed: {what} ({X.name}): got bits ({X.bits (RCOps.re got)}, {X.bits (RCOps.im got)}), " ++
        s!"want ({X.bits (RCOps.re want)}, {X.bits (RCOps.im want)})")

/-! ### The kernels -/

/-- The member `r` of a family, which the table must have. -/
def member {fam : Nat → Kernel} (F : Host.Family fam R) (r : Nat) (name : String)
    (f : Host.Code (fam r) R → IO Unit) : IO Unit :=
  match F r with
  | some c => f c
  | none => throw <| IO.userError s!"host backend test failed: the member {r} of {name} is not compiled"

/-- The launches of the update kernel `cupdN op r` for `r = 0, 1, 2`: one axis with strides, contiguous, with
loads outside, with an offset that needs 64-bit integers, with one that no machine integer holds; two axes with a
transposed destination; no axis. -/
def cxUpd (T : Tally) (X : PrecOps R) (L : Host.CxCodes R) (op : Cx.Op) (oname : String) : IO Unit := do
  let alpha : SmallTensor R h(2) := pg X 3 5
  let ys : Tensor R (Fin (13 * 2)) := vec _ (g X 101)
  let P := pdat X 12 102
  member (L.cupdN op) 1 s!"cupdN {oname}" fun c => do
    let p1 (xo xs yo ys : Int) : Env R (cupdN op 1).toKernel.sig.params :=
      (alpha, Env.ints (fun j => [xo, xs, yo, ys].getD j 0) _)
    check T X s!"cupdN {oname} 1" c (p1 1 2 0 3) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) [4] ys true
      (expect := some .i32In)
    check T X s!"cupdN {oname} 1, contiguous" c (p1 0 1 1 1) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) [12] ys
      true (expect := some .i32In)
    check T X s!"cupdN {oname} 1, outside" c (p1 1 2 0 3) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) [7] ys false
      (expect := some .i32)
    check T X s!"cupdN {oname} 1, 64-bit" c (p1 3000000000 1 0 1) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) [4]
      ys (!op.usesX) (expect := some (if op.usesX then .i64 else .i64In))
    check T X s!"cupdN {oname} 1, too big" c (p1 (10 ^ 30) 1 0 1) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) [4]
      ys false (expect := some .semantics)
  -- two axes: `x` through the strides (5, 1) from 0, `y` through (1, 6) from 2 (a transposed destination)
  let y2 : Tensor R (Fin (30 * 2)) := vec _ (g X 103)
  let P2 := pdat X 20 104
  member (L.cupdN op) 2 s!"cupdN {oname}" fun c2 => do
    let p2 (f : List Int) : Env R (cupdN op 2).toKernel.sig.params := (alpha, Env.ints (fun j => f.getD j 0) _)
    check T X s!"cupdN {oname} 2" c2 (p2 [0, 5, 1, 2, 1, 6]) (AnyBuf.ofTensor y2, (AnyBuf.ofTensorArr P2, ())) [4, 5] y2
      true (expect := some .i32In)
    check T X s!"cupdN {oname} 2, outside" c2 (p2 [0, 5, 1, 2, 1, 7]) (AnyBuf.ofTensor y2, (AnyBuf.ofTensorArr P2, ()))
      [4, 5] y2 false (expect := some .i32)
  -- no axis: one entry
  member (L.cupdN op) 0 s!"cupdN {oname}" fun c0 => do
    let p0 (xo yo : Int) : Env R (cupdN op 0).toKernel.sig.params := (alpha, Env.ints (fun j => [xo, yo].getD j 0) _)
    check T X s!"cupdN {oname} 0" c0 (p0 3 7) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) [] ys true
      (expect := some .i32In)
  unless ((L.cupdN op) 6).isSome && ((L.cupdN op) 7).isNone do
    throw <| IO.userError s!"host backend test failed: the table of cupdN {oname} has not the members 0 to 6"

/-- **Every complex kernel, launched and checked**, at one precision. -/
def cxKernels (T : Tally) (X : PrecOps R) (L : Host.CxCodes R) : IO Unit := do
  let z (n : Nat) : Tensor R (Fin n) := vec n fun _ => X.ofFloat 0
  let alpha : SmallTensor R h(2) := pg X 3 5
  for (op, oname) in [(Cx.Op.axpy, "axpy"), (.mul, "mul"), (.scal, "scal"), (.set, "set"), (.add, "add"), (.xpby, "xpby")] do
    cxUpd T X L op oname
  -- `cgatherN`: the column-major layout of a matrix and of a tensor of rank 3, and a contiguous slice
  let gath {q : Rank} (shape : Shape q) {n : Nat} (xmap : Layout shape h(n)) (name : String) : IO Unit := do
    member L.cgatherN (Layout.dims1 xmap).length "cgatherN" fun c =>
      check T X s!"cgatherN {name}" c (Env.ints (Layout.ints1 xmap) _) (AnyBuf.ofTensorArr (pdat X n 105), ())
        [shape.numel] (z (shape.numel * 2)) true (expect := some .i32In)
  gath h(3, 5) (Layout.colMajor _) "h(3, 5) column-major"
  gath h(3, 5) (Layout.rowMajor _) "h(3, 5) row-major"
  gath h(2, 3, 4) (Layout.colMajor _) "h(2, 3, 4) column-major"
  gath h(7) (Layout.contiguous1D (len := 7) (n := 11) 3 (by omega)) "a slice"
  gath h(7) (FinHTupleMap.strided1D (len := 7) (n := 22) 1 3 ⟨by omega, by decide⟩) "a slice with a stride"
  unless (L.cgatherN 6).isSome && (L.cgatherN 7).isNone do
    throw <| IO.userError "host backend test failed: the table of cgatherN has not the members 0 to 6"
  -- `couterK`
  check T X "couterK" L.couterK ((5 : Int), (alpha, ())) (AnyBuf.ofTensorArr (pdat X 4 106), (AnyBuf.ofTensorArr (pdat X 5 107), ()))
    [20] (z 40) true (expect := some .i32In)
  check T X "couterK, outside" L.couterK ((5 : Int), (alpha, ()))
    (AnyBuf.ofTensorArr (pdat X 3 106), (AnyBuf.ofTensorArr (pdat X 5 107), ())) [20] (z 40) false (expect := some .i32)
  -- `cgemvK`, `cgemmK`: every conjugation flag
  for conjA in [false, true] do
    check T X s!"cgemvK {conjA}" (L.cgemvK conjA) ((7 : Int), (alpha, ()))
      (AnyBuf.ofTensorArr (pdat X 35 108), (AnyBuf.ofTensorArr (pdat X 7 109), ())) [5] (z 10) true (expect := some .i32In)
    check T X s!"cgemvK {conjA}, outside" (L.cgemvK conjA) ((7 : Int), (alpha, ()))
      (AnyBuf.ofTensorArr (pdat X 35 108), (AnyBuf.ofTensorArr (pdat X 6 109), ())) [5] (z 10) false (expect := some .i32)
    for conjB in [false, true] do
      -- a batch of 2 products of 3 x 4 and 4 x 5
      check T X s!"cgemmK {conjA} {conjB}" (L.cgemmK conjA conjB) ((3 : Int), ((5 : Int), ((4 : Int), (alpha, ()))))
        (AnyBuf.ofTensorArr (pdat X 24 110), (AnyBuf.ofTensorArr (pdat X 40 111), ())) [30] (z 60) true
        (expect := some .i32In)
      check T X s!"cgemmK {conjA} {conjB}, outside" (L.cgemmK conjA conjB) ((3 : Int), ((5 : Int), ((4 : Int), (alpha, ()))))
        (AnyBuf.ofTensorArr (pdat X 24 110), (AnyBuf.ofTensorArr (pdat X 39 111), ())) [30] (z 60) false
        (expect := some .i32)
  -- `cgemmStrip`, `cuntile`: every width of strip and every conjugation flag; a batch of 2 products of 3 x 4 and
  -- 4 x J with J = tn + 3 columns (two strips a row, the second moved inward)
  for S in L.strips do
    let tn := S.tn
    let J := tn + 3
    for conjA in [false, true] do
      for conjB in [false, true] do
        check T X s!"cgemmStrip {conjA} {conjB} {tn}" (S.strip conjA conjB) ((3 : Int), ((J : Int), ((4 : Int), ())))
          (AnyBuf.ofTensorArr (pdat X 24 115), (AnyBuf.ofTensorArr (pdat X (8 * J) 116), ())) [6, 2] (z (12 * (tn * 2)))
          true (expect := some .i32In)
        check T X s!"cgemmStrip {conjA} {conjB} {tn}, outside" (S.strip conjA conjB)
          ((3 : Int), ((J : Int), ((4 : Int), ())))
          (AnyBuf.ofTensorArr (pdat X 24 115), (AnyBuf.ofTensorArr (pdat X (8 * J - 1) 116), ())) [6, 2]
          (z (12 * (tn * 2))) false (expect := some .i32)
    -- every load of `cuntile` is inside; the analysis of the bounds does not see that the position of a column in
    -- its strip is below `tn` (`j - min (J - tn) (j / tn * tn)`), so its launches keep the bounds tests
    check T X s!"cuntile {tn}" S.untile ((2 : Int), (alpha, ())) (AnyBuf.ofTensor (vec (12 * (tn * 2)) (g X 117)), ())
      [6, J] (z (6 * J * 2)) true (expect := some .i32)
  -- `cgemvStrip`, `cuntileV`: a product of 11 x 5 (two strips of 8 rows, the second moved inward)
  for S in L.vstrips do
    let tm := S.tm
    let I := tm + 3
    for conjA in [false, true] do
      check T X s!"cgemvStrip {conjA} {tm}" (S.strip conjA) ((I : Int), ((5 : Int), ()))
        (AnyBuf.ofTensorArr (pdat X (I * 5) 118), (AnyBuf.ofTensorArr (pdat X 5 119), ())) [2] (z (2 * (tm * 2))) true
        (expect := some .i32In)
      check T X s!"cgemvStrip {conjA} {tm}, outside" (S.strip conjA) ((I : Int), ((5 : Int), ()))
        (AnyBuf.ofTensorArr (pdat X (I * 5) 118), (AnyBuf.ofTensorArr (pdat X 4 119), ())) [2] (z (2 * (tm * 2))) false
        (expect := some .i32)
    check T X s!"cuntileV {tm}" S.untile (alpha, ()) (AnyBuf.ofTensor (vec (2 * (tm * 2)) (g X 120)), ()) [I]
      (z (I * 2)) true (expect := some .i32)
  -- `cdotK`, `csumK`: one work item
  check T X "cdotK" L.cdotK ((37 : Int), ()) (AnyBuf.ofTensorArr (pdat X 37 112), (AnyBuf.ofTensorArr (pdat X 37 113), ()))
    [1] (z 2) true (expect := some .i32In)
  check T X "cdotK, outside" L.cdotK ((37 : Int), ())
    (AnyBuf.ofTensorArr (pdat X 37 112), (AnyBuf.ofTensorArr (pdat X 30 113), ())) [1] (z 2) false (expect := some .i32)
  check T X "csumK" L.csumK ((37 : Int), ()) (AnyBuf.ofTensorArr (pdat X 37 114), ()) [1] (z 2) true
    (expect := some .i32In)
  check T X "csumK, empty" L.csumK ((0 : Int), ()) (AnyBuf.ofTensorArr (pdat X 0 114), ()) [1] (z 2) true

/-! ### The methods -/

/-- The methods over one shape (`tensorSum`, `tensorDot`, `tensorAxpy`, `tensorScal`, `tensorMul`), through two
layouts of the operand and an injective layout of the destination: `A` against `B`, bit for bit. -/
def cxVec (T : Tally) (X : PrecOps R) (A B : TensorRingOps Ks K) {q : Rank} (shape : Shape q) {n m : Nat}
    (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) (hy : ymap.Injective) (name : String) : IO Unit := do
  let xs : Tensor K (Fin n) := cdat X n 7
  let ys : Tensor K (Fin m) := cdat X m 11
  let a : K := cg X 5 3
  csameBits X s!"{name}: tensorSum" (A.tensorSum xs xmap) (B.tensorSum xs xmap)
  csameBits X s!"{name}: tensorSum (y)" (A.tensorSum ys ymap) (B.tensorSum ys ymap)
  csameBits X s!"{name}: tensorDot" (A.tensorDot xs xmap ys ymap) (B.tensorDot xs xmap ys ymap)
  csame X s!"{name}: tensorAxpy" (A.tensorAxpy a xs xmap ys ymap hy) (B.tensorAxpy a xs xmap ys ymap hy)
  csame X s!"{name}: tensorScal" (A.tensorScal a ys ymap hy) (B.tensorScal a ys ymap hy)
  csame X s!"{name}: tensorMul" (A.tensorMul xs xmap ys ymap hy) (B.tensorMul xs xmap ys ymap hy)
  T.calls.modify (· + 6)

/-- A contiguous slice and a slice with stride `2` behind it do not meet. -/
theorem cx_slices_disjoint (len : Nat) :
    Disjoint (Layout.contiguous1D (len := len) (n := 3 * len) 0 (by omega)).range
      (FinHTupleMap.strided1D (len := len) (n := 3 * len) len 2 ⟨by omega, by decide⟩).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < len := by simpa using i.isLt
  simp only [FinHTupleMap.Lemmas.eval_contiguous1D, FinHTupleMap.Lemmas.eval_strided1D] at h
  simp at h
  omega

/-- `tensorAxpySelf`: a slice with stride `2` gets `a` times a contiguous slice of the same tensor. -/
def cxSelf (T : Tally) (X : PrecOps R) (A B : TensorRingOps Ks K) (len : Nat) (name : String) : IO Unit := do
  let src : Layout h(len) h(3 * len) := Layout.contiguous1D 0 (by omega)
  let dst : Layout h(len) h(3 * len) := FinHTupleMap.strided1D len 2 ⟨by omega, by decide⟩
  have hd : dst.Injective := FinHTupleMap.Lemmas.injective_strided1D len 2 ⟨by omega, by decide⟩
  let data : Tensor K (Fin (3 * len)) := cdat X (3 * len) 13
  let a : K := cg X 5 4
  csame X s!"{name}: tensorAxpySelf ({len})" (A.tensorAxpySelf a data src dst hd (cx_slices_disjoint len))
    (B.tensorAxpySelf a data src dst hd (cx_slices_disjoint len))
  T.calls.modify (· + 1)

/-- `tensorGemv` (every conjugation flag, with and without `beta`), `tensorGemvNew` and `tensorGer` over two
shapes, through the given layouts. -/
def cxMat (T : Tally) (X : PrecOps R) (A B : TensorRingOps Ks K) {rr rc : Rank} (rows : Shape rr) (cols : Shape rc)
    {an xn yn : Nat} (amap : Layout (rows.prod cols) h(an)) (ha : amap.Injective) (xmap : Layout cols h(xn))
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (name : String) : IO Unit := do
  let M : Tensor K (Fin an) := cdat X an 17
  let x : Tensor K (Fin xn) := cdat X xn 19
  let y : Tensor K (Fin yn) := cdat X yn 23
  let alpha : K := cg X 5 6
  for conjA in [false, true] do
    for beta in [none, some (cg X 5 8 : K)] do
      csame X s!"{name}: tensorGemv, conjA {conjA}, beta {beta.isSome}"
        (A.tensorGemv conjA alpha beta M amap x xmap y ymap hy) (B.tensorGemv conjA alpha beta M amap x xmap y ymap hy)
      T.calls.modify (· + 1)
    csame X s!"{name}: tensorGemvNew, conjA {conjA}" (A.tensorGemvNew conjA alpha M amap x xmap)
      (B.tensorGemvNew conjA alpha M amap x xmap)
    T.calls.modify (· + 1)
  -- the rank-one update `M := M + alpha y xᵀ` (`y` over the rows, `x` over the columns)
  csame X s!"{name}: tensorGer" (A.tensorGer alpha y ymap x xmap M amap ha) (B.tensorGer alpha y ymap x xmap M amap ha)
  T.calls.modify (· + 1)

/-- `tensorGemm` (every conjugation flag, with and without `beta`) and `tensorGemmNew` over a batch and three
shapes, through the given layouts. -/
def cxGemm (T : Tally) (X : PrecOps R) (A B : TensorRingOps Ks K) {rb ri rj rk : Rank} (bs : Shape rb)
    (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (amap : Layout (bs.prod (is.prod ks)) h((bs.prod (is.prod ks)).numel))
    (bmap : Layout (bs.prod (ks.prod js)) h((bs.prod (ks.prod js)).numel))
    (cmap : Layout (bs.prod (is.prod js)) h((bs.prod (is.prod js)).numel)) (hc : cmap.Injective)
    (name : String) : IO Unit := do
  let M : Tensor K (Fin (bs.prod (is.prod ks)).numel) := cdat X _ 29
  let N : Tensor K (Fin (bs.prod (ks.prod js)).numel) := cdat X _ 37
  let C : Tensor K (Fin (bs.prod (is.prod js)).numel) := cdat X _ 41
  let alpha : K := cg X 5 9
  for conjA in [false, true] do
    for conjB in [false, true] do
      for beta in [none, some (cg X 5 10 : K)] do
        csame X s!"{name}: tensorGemm, conj {conjA} {conjB}, beta {beta.isSome}"
          (A.tensorGemm conjA conjB alpha beta M amap N bmap C cmap hc)
          (B.tensorGemm conjA conjB alpha beta M amap N bmap C cmap hc)
        T.calls.modify (· + 1)
      csame X s!"{name}: tensorGemmNew, conj {conjA} {conjB}" (A.tensorGemmNew conjA conjB alpha M amap N bmap)
        (B.tensorGemmNew conjA conjB alpha M amap N bmap)
      T.calls.modify (· + 1)

/-- Every method, through contiguous and strided layouts: `A` against `B`. With `big`, on larger operands too
(not for the interpreter). -/
def cxAll (T : Tally) (X : PrecOps R) (A B : TensorRingOps Ks K) (name : String) (big : Bool) : IO Unit := do
  -- one axis: a contiguous slice and a slice with a stride
  for len in (if big then [1, 7, 300, 4099] else [1, 7, 61]) do
    let xc : Layout h(len) h(len + 2) := Layout.contiguous1D 1 (by omega)
    let xst : Layout h(len) h(3 * len) := FinHTupleMap.strided1D 0 3 ⟨by omega, by decide⟩
    let yc : Layout h(len) h(len + 3) := Layout.contiguous1D 2 (by omega)
    let yst : Layout h(len) h(2 * len + 1) := FinHTupleMap.strided1D 1 2 ⟨by omega, by decide⟩
    cxVec T X A B h(len) xc yc (FinHTupleMap.Lemmas.injective_contiguous1D 2 (by omega))
      s!"{name}, {len}, contiguous/contiguous"
    cxVec T X A B h(len) xst yc (FinHTupleMap.Lemmas.injective_contiguous1D 2 (by omega))
      s!"{name}, {len}, strided/contiguous"
    cxVec T X A B h(len) xc yst (FinHTupleMap.Lemmas.injective_strided1D 1 2 ⟨by omega, by decide⟩)
      s!"{name}, {len}, contiguous/strided"
    cxVec T X A B h(len) xst yst (FinHTupleMap.Lemmas.injective_strided1D 1 2 ⟨by omega, by decide⟩)
      s!"{name}, {len}, strided/strided"
  -- several axes: row-major (contiguous) and column-major (strided)
  cxVec T X A B h(3, 5) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(3, 5), row/row"
  cxVec T X A B h(3, 5) (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(3, 5), col/row"
  cxVec T X A B h(2, 3, 4) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, h(2, 3, 4), row/col"
  cxVec T X A B h(0) (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, h(0)"
  cxSelf T X A B 1 name
  cxSelf T X A B 9 name
  -- matrices
  cxMat T X A B h(4) h(5) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (Layout.contiguous1D (n := 7) 1 (by omega)) (Layout.contiguous1D (n := 4) 0 (by omega))
    (FinHTupleMap.Lemmas.injective_contiguous1D 0 (by omega)) s!"{name}, 4 x 5, contiguous"
  cxMat T X A B h(4) h(5) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (FinHTupleMap.strided1D (n := 11) 1 2 ⟨by omega, by decide⟩) (FinHTupleMap.strided1D (n := 12) 0 3 ⟨by omega, by decide⟩)
    (FinHTupleMap.Lemmas.injective_strided1D 0 3 ⟨by omega, by decide⟩) s!"{name}, 4 x 5, strided"
  cxMat T X A B h(2, 3) h(3, 2) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (Layout.colMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    s!"{name}, (2, 3) x (3, 2), col/col/row"
  -- a matrix with the rows of a strip (8): the matrix-vector product by strips, with a last strip moved inward
  cxMat T X A B h(11) h(3) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, 11 x 3, contiguous"
  cxMat T X A B h(8) h(5) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
    (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, 8 x 5, column-major"
  -- matrix products: no batch, and a batch
  cxGemm T X A B (HTuple.unit : Shape .unit) h(3) h(4) h(5) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm 3 x 5 x 4, contiguous"
  cxGemm T X A B (HTuple.unit : Shape .unit) h(3) h(4) h(5) (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm 3 x 5 x 4, strided"
  cxGemm T X A B h(2) h(3) h(2, 2) h(3) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm batch 2, contiguous"
  cxGemm T X A B h(2) h(3) h(2, 2) h(3) (Layout.rowMajor _) (Layout.colMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm batch 2, strided"
  -- products with the columns of a strip (16, and 32 at `Complex32`): by strips, with a last strip moved inward
  cxGemm T X A B h(2) h(3) h(19) h(4) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm batch 2 of 3 x 4 x 19, contiguous"
  cxGemm T X A B (HTuple.unit : Shape .unit) h(2) h(35) h(3) (Layout.colMajor _) (Layout.rowMajor _) (Layout.colMajor _)
    (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm 2 x 3 x 35, strided"
  cxGemm T X A B (HTuple.unit : Shape .unit) h(3) h(16) h(2) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm 3 x 2 x 16, contiguous"
  if big then
    cxMat T X A B h(37) h(53) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
      (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, 37 x 53, contiguous"
    cxMat T X A B h(37) h(53) (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1
      (Layout.rowMajor _) (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, 37 x 53, column-major"
    cxGemm T X A B (HTuple.unit : Shape .unit) h(33) h(41) h(29) (Layout.rowMajor _) (Layout.rowMajor _)
      (Layout.rowMajor _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm 33 x 29 x 41, contiguous"
    cxGemm T X A B (HTuple.unit : Shape .unit) h(33) h(41) h(29) (Layout.colMajor _) (Layout.colMajor _)
      (Layout.colMajor _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 s!"{name}, gemm 33 x 29 x 41, column-major"
    cxGemm T X A B h(5) h(9) h(17) h(6) (Layout.rowMajor _) (Layout.rowMajor _) (Layout.rowMajor _)
      (FinHTupleMap.Lemmas.injective_rowMajorMap _) s!"{name}, gemm batch 5 of 9 x 6 x 17"

end

/-- The codes `L` with the strips of every product of two or more multiply-adds and every element-wise update of two
or more entries on several threads (the team of all the cores; capped at run time by `NUMLEAN_THREADS`). -/
def parCx {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] (L : Host.CxCodes R) : Host.CxCodes R :=
  { L with
    sched := { per := 1, max := Host.Tuning.ParMax.cores.word, cap := 64 }
    strips := L.strips.map fun S => { S with parFloor := 1, parTeam := Host.Tuning.ParMax.cores.word }
    vstrips := L.vstrips.map fun S => { S with sched := { per := 1, max := Host.Tuning.ParMax.cores.word, cap := 64 } } }

/-- The compiled complex kernels, the compiled structures against the interpreter and against the instances of
the host. -/
def runComplex : IO Unit := do
  let T ← Tally.new
  cxKernels T p32 Host.cxCodes32
  cxKernels T p64 Host.cxCodes64
  IO.println s!"host backend, complex: {← T.launches.get} launches of the compiled complex kernels agree with the semantics bit for bit ({← T.calls.get} calls of compiled code; {← T.allIn.get} launches without bounds tests, {← T.fallbacks.get} by the semantics)"
  let T ← Tally.new
  cxAll T p32 Host.Cx.tensorRingOps32 (Cx.tensorRingOps (R := Float32)) "Complex32, compiled/interpreter" false
  cxAll T p64 Host.Cx.tensorRingOps64 (Cx.tensorRingOps (R := Float64)) "Complex64, compiled/interpreter" false
  -- the products by strips on several threads: the same bits
  cxAll T p32 (Host.Cx.tensorRingOps (R := Float32) (parCx Host.cxCodes32) :
      TensorRingOps (Buffer Complex32) Complex32) (Cx.tensorRingOps (R := Float32))
    "Complex32, compiled on several threads/interpreter" false
  cxAll T p64 (Host.Cx.tensorRingOps (R := Float64) (parCx Host.cxCodes64) :
      TensorRingOps (Buffer Complex64) Complex64) (Cx.tensorRingOps (R := Float64))
    "Complex64, compiled on several threads/interpreter" false
  IO.println s!"host backend, complex: {← T.calls.get} calls of the eleven methods of Host.Cx.tensorRingOps32 and Host.Cx.tensorRingOps64 agree with the interpreter (Cx.tensorRingOps) bit for bit"
  let T ← Tally.new
  cxAll T p32 Host.Cx.tensorRingOps32 (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32)
    "Complex32, compiled/generic loops" true
  cxAll T p64 Host.Cx.tensorRingOps64 (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64)
    "Complex64, compiled/generic loops" true
  IO.println s!"host backend, complex: {← T.calls.get} calls of the eleven methods of Host.Cx.tensorRingOps32 and Host.Cx.tensorRingOps64 agree with NumLean's generic loops (instTensorRingOpsOfArrayType, which the instances of Complex32 and Complex64 are for the logic) bit for bit"

/-- The structures by size against NumLean's generic loops, named (in a compiled program the code of the instances
of `Complex32` and `Complex64` is the structures by size themselves): operands below and above the cutoffs. -/
def runComplexAuto : IO Unit := do
  let T ← Tally.new
  cxAll T p32 Host.Cx.tensorRingOpsAuto32 (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32)
    "Complex32, by size/generic loops" true
  cxAll T p64 Host.Cx.tensorRingOpsAuto64 (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64)
    "Complex64, by size/generic loops" true
  IO.println s!"host backend, complex: {← T.calls.get} calls of the eleven methods of Host.Cx.tensorRingOpsAuto32 and Host.Cx.tensorRingOpsAuto64 (the loops below the cutoffs, the compiled kernels from them on) agree with NumLean's generic loops (instTensorRingOpsOfArrayType) bit for bit"

/-- **Updates in place of a complex tensor**: a tensor that nothing else holds is stored into; a tensor that is
still held is not changed. -/
unsafe def runComplexInPlace : IO Unit := do
  -- a size that the compiler does not know: a tensor that is a constant of the program is held by the program
  let N := 1000 + (← IO.rand 0 0)
  let shape : Shape _ := h(N)
  let row : Layout shape h(N) := Layout.rowMajor shape
  have hrow : row.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap shape
  let x : Complex64^[N] := cdat p64 N 71
  let y0 : Complex64^[N] := cdat p64 N 72
  let a : Complex64 := ⟨0.3, -0.7⟩
  let want := (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64).tensorAxpy a x row y0 row hrow
  -- a tensor of its own (built from `y0` by another expression: the compiler shares equal expressions)
  let y : Complex64^[N] := Tensor.ofFn fun i => y0[i]
  let addr := ptrAddrUnsafe y.data
  let r := Host.Ops.caxpy Host.cxCodes64 a x row y row hrow
  csame p64 "caxpy in place, a tensor of its own" r want
  unless ptrAddrUnsafe r.data == addr do
    throw <| IO.userError "host backend test failed: an update in place of a complex tensor that nothing else holds made a copy"
  -- a tensor that is still held
  let y' : Complex64^[N] := Tensor.ofFn fun i => y0[i] + 0
  let addr' := ptrAddrUnsafe y'.data
  let r' := Host.Ops.caxpy Host.cxCodes64 a x row y' row hrow
  csame p64 "caxpy in place, a held tensor" r' want
  if ptrAddrUnsafe r'.data == addr' then
    throw <| IO.userError "host backend test failed: an update in place stored into a complex tensor that is still held"
  csame p64 "caxpy in place, the held tensor afterwards" y' (Tensor.ofFn fun i => y0[i] + 0)
  IO.println "host backend, complex: an update in place stores into a complex tensor that nothing else holds, and copies one that is held"

end NumLean.Tests.KernelLang.Host
