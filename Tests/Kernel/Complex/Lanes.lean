/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Complex.TensorRingOpsLemmas
public meta import NumLean.Kernel.Complex.TensorRingOpsLemmas
public import NumLean.Kernel.Complex.Lib.LanesLemmas
public meta import NumLean.Kernel.Complex.Lib.LanesLemmas
public import NumLean.Kernel.Complex.Ops.LanesLemmas
public meta import NumLean.Kernel.Complex.Ops.LanesLemmas
public import NumLean.Kernel.Complex.Ops.ProductsLemmas
public meta import NumLean.Kernel.Complex.Ops.ProductsLemmas
public import NumLean.Kernel.Machine.InBounds
public meta import NumLean.Kernel.Machine.InBounds
public import Tests.Kernel.Complex.Util
public meta import Tests.Kernel.Complex.Util

/-!
# Complex lane reductions and the matrix-vector product by lanes on host tensors

`csumByLanes`, `cdotByLanes`, `cgemvNewByLanes`, `cgemvByLanes` (`Complex/Ops/Lanes.lean`) and the structure `Cx.tensorRingOpsLanes` run by
the interpreter on host tensors of `Complex64` and `Complex32`, against the exact-order operations `csum`,
`cdot`, `cgemvNew`, `cgemv`:

* **bit for bit on exactly representable data** (small integer parts: every sum and product is exact, whatever
  the order);
* **within the bound of the class on data that rounds**: both results are within the bound of
  `LawfulRoundingComplexTensorRingOps` of the exact value, so they differ by at most twice the bound (computed in
  `Float64` from the data).

Every conjugation flag, `beta` given or not, row-major, column-major and strided layouts, several numbers of
groups, sizes below, at and above multiples of the `2 ^ 8` lanes of a group. Then the kernels: `Kernel.bound`
exists and `Kernel.launchInBounds` (with `lz := true`) accepts the launches of the operations and refuses a buffer
that is one entry short. Then the axioms of the theorems and the laws as instances. The matrix products are in
`Tests/Kernel/Complex/GemmTiled.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Cx.Lanes

open NumLean.KernelLang NumLean.KernelLang.Ops NumLean NumLean.Tensor NumLean.Tests.KernelLang
  NumLean.Tests.KernelLang.Cx

/-- `γ k = k u / (1 - k u)` in `Float64`. -/
def gam (u : Float) (k : Nat) : Float := k.toFloat * u / (1 - k.toFloat * u)

/-- The unit roundoff of `Float64`. -/
def u64 : Float := 1.1102230246251565e-16
/-- The unit roundoff of `Float32`. -/
def u32 : Float := 5.9604644775390625e-8

/-- A complex number in `Float64` parts. -/
structure Z where
  /-- The real part. -/
  re : Float
  /-- The imaginary part. -/
  im : Float

/-- The parts of a `Complex64`. -/
def z64 (z : Complex64) : Z := ⟨z.re, z.im⟩
/-- The parts of a `Complex32`, in `Float64`. -/
def z32 (z : Complex32) : Z := ⟨z.re.toFloat, z.im.toFloat⟩
/-- The norm. -/
def Z.norm (z : Z) : Float := Float.sqrt (z.re * z.re + z.im * z.im)
/-- The distance. -/
def Z.dist (z w : Z) : Float := Z.norm ⟨z.re - w.re, z.im - w.im⟩

/-- The entries of a host tensor. -/
def ents64 {n : Nat} (x : Complex64^[n]) : Array Z := x.data.toArray.map z64
/-- The entries of a host tensor. -/
def ents32 {n : Nat} (x : Complex32^[n]) : Array Z := x.data.toArray.map z32

/-- Twice the bound of `tensorSum_error_le`, with a margin for its evaluation in floats. -/
def sumBound (u : Float) (xs : Array Z) : Float :=
  2.02 * gam u (xs.size - 1) * (xs.foldl (fun a z => a + z.norm) 0)

/-- Twice the bound of `tensorDot_error_le` (without the underflow term, which is below the margin here). -/
def dotBound (u : Float) (xs ys : Array Z) : Float :=
  2.02 * Float.sqrt 2 * gam u (xs.size + 1) * ((xs.zip ys).foldl (fun a p => a + p.1.norm * p.2.norm) 0)

/-- Twice the bound of `tensorGemv_error_le` for a row with the sum `T` of the products of the norms. -/
def gemvBound (u : Float) (N : Nat) (alpha : Float) (T : Float) (betaY : Float) : Float :=
  let mu := Float.sqrt 2 * gam u 2
  2.02 * (((1 + u) * (1 + mu) * (1 + Float.sqrt 2 * gam u (N + 1)) - 1) * alpha * T
    + ((1 + u) * (1 + mu) - 1) * betaY)

/-- `csumByLanes` and `cdotByLanes` on `Complex64` for a shape and a number of groups. -/
def testVec64 {q : Rank} (shape : Shape q) (G : Nat) (name : String) : IO Unit := do
  let n := shape.numel
  let one (xmap ymap : Layout shape h(n)) (lname : String) : IO Unit := do
    -- exactly representable data: bit for bit
    let xe := t64 n (e64 1)
    let ye := t64 n (e64 7)
    check (sameZ64 (csumByLanes G xe xmap) (csum xe xmap))
      s!"Complex64 {name}, G = {G}, {lname}: csumByLanes differs from csum on exact data"
    check (sameZ64 (cdotByLanes G xe xmap ye ymap) (cdot xe xmap ye ymap))
      s!"Complex64 {name}, G = {G}, {lname}: cdotByLanes differs from cdot on exact data"
    -- data that rounds: within twice the bound of the class
    let xs := t64 n (c64 1)
    let ys := t64 n (c64 77)
    check ((z64 (csumByLanes G xs xmap)).dist (z64 (csum xs xmap)) ≤ sumBound u64 (ents64 xs))
      s!"Complex64 {name}, G = {G}, {lname}: csumByLanes is not within the bound of csum"
    check ((z64 (cdotByLanes G xs xmap ys ymap)).dist (z64 (cdot xs xmap ys ymap)) ≤ dotBound u64 (ents64 xs) (ents64 ys))
      s!"Complex64 {name}, G = {G}, {lname}: cdotByLanes is not within the bound of cdot"
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"
  one (Layout.rowMajor _) (Layout.colMajor _) "row/col"

/-- `csumByLanes` and `cdotByLanes` on `Complex32` for a shape and a number of groups. -/
def testVec32 {q : Rank} (shape : Shape q) (G : Nat) (name : String) : IO Unit := do
  let n := shape.numel
  let one (xmap ymap : Layout shape h(n)) (lname : String) : IO Unit := do
    let xe := t32 n (e32 1)
    let ye := t32 n (e32 7)
    check (sameZ32 (csumByLanes G xe xmap) (csum xe xmap))
      s!"Complex32 {name}, G = {G}, {lname}: csumByLanes differs from csum on exact data"
    check (sameZ32 (cdotByLanes G xe xmap ye ymap) (cdot xe xmap ye ymap))
      s!"Complex32 {name}, G = {G}, {lname}: cdotByLanes differs from cdot on exact data"
    let xs := t32 n (c32 1)
    let ys := t32 n (c32 77)
    check ((z32 (csumByLanes G xs xmap)).dist (z32 (csum xs xmap)) ≤ sumBound u32 (ents32 xs))
      s!"Complex32 {name}, G = {G}, {lname}: csumByLanes is not within the bound of csum"
    check ((z32 (cdotByLanes G xs xmap ys ymap)).dist (z32 (cdot xs xmap ys ymap)) ≤ dotBound u32 (ents32 xs) (ents32 ys))
      s!"Complex32 {name}, G = {G}, {lname}: cdotByLanes is not within the bound of cdot"
  one (Layout.rowMajor _) (Layout.rowMajor _) "row/row"
  one (Layout.colMajor _) (Layout.rowMajor _) "col/row"

/-- `csumByLanes` and `cdotByLanes` through strided layouts of one axis: `len` entries of a tensor of `n`, from `off`, every
`inc`-th. -/
def testStrided64 (n len off inc G : Nat) (hb : off + len * inc ≤ n ∧ inc ≠ 0) : IO Unit := do
  let xe := t64 n (e64 3)
  let ye := t64 n (e64 9)
  let m : Layout h(len) h(n) := FinHTupleMap.strided1D off inc hb
  let c : Layout h(len) h(n) := FinHTupleMap.strided1D 0 1
    ⟨by have := Nat.le_mul_of_pos_right len (Nat.pos_of_ne_zero hb.2); omega, by omega⟩
  check (sameZ64 (csumByLanes G xe m) (csum xe m)) s!"Complex64 strided {off} + {inc} i, G = {G}: csumByLanes differs from csum"
  check (sameZ64 (cdotByLanes G xe m ye c) (cdot xe m ye c))
    s!"Complex64 strided {off} + {inc} i, G = {G}: cdotByLanes differs from cdot"
  check (sameZ64 (cdotByLanes G xe c ye m) (cdot xe c ye m))
    s!"Complex64 strided {off} + {inc} i (second operand), G = {G}: cdotByLanes differs from cdot"

/-- The sum of the products of the norms of the row `i` of a row-major `I x K` matrix with a vector. -/
def rowT (A x : Array Z) (K i : Nat) : Float :=
  (List.range K).foldl (fun a k => a + (A.getD (i * K + k) ⟨0, 0⟩).norm * (x.getD k ⟨0, 0⟩).norm) 0

/-- `cgemvNewByLanes`, `cgemvByLanes` on `Complex64`. -/
def testMat64 {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let an := (rows.prod cols).numel
  let alphaE : Complex64 := ⟨2, -1⟩
  let alpha : Complex64 := ⟨1.1, 0.7⟩
  let one (amap : Layout (rows.prod cols) h(an)) (lname : String) : IO Unit := do
    for conjA in [false, true] do
      -- exactly representable data: bit for bit
      let A := t64 an (e64 5)
      let x := t64 cols.numel (e64 11)
      let y := t64 rows.numel (e64 23)
      -- every number of lanes of a row (`Ops.gemvLanesD`: `2 ^ 8`, `2 ^ 6`, `2 ^ 5`)
      for lg in [8, 6, 5] do
        check (same64 (cgemvNewByLanes conjA alphaE A amap x (Layout.colMajor _) lg)
            (cgemvNew conjA alphaE A amap x (Layout.colMajor _)))
          s!"Complex64 {name}, {lname}, conjA = {conjA}, lanes 2 ^ {lg}: cgemvNewByLanes differs from cgemvNew on exact data"
      for beta in [none, some (⟨-1, 2⟩ : Complex64)] do
        check (same64
            (cgemvByLanes conjA alphaE beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1)
            (cgemv conjA alphaE beta A amap x (Layout.rowMajor _) y (Layout.colMajor _)
              (FinHTupleMap.Lemmas.bijective_colMajorMap _).1))
          s!"Complex64 {name}, {lname}, conjA = {conjA}, beta = {beta.isSome}: cgemvByLanes differs from cgemv on exact data"
  one (Layout.rowMajor _) "A row-major"
  one (Layout.colMajor _) "A column-major"
  -- data that rounds, row-major (the rows of the bound are read row-major): within twice the bound of the class
  let A := t64 an (c64 5)
  let x := t64 cols.numel (c64 11)
  let y := t64 rows.numel (c64 23)
  for conjA in [false, true] do
    let P := ents64 (cgemvNewByLanes conjA alpha A (Layout.rowMajor _) x (Layout.rowMajor _))
    let Q := ents64 (cgemvNew conjA alpha A (Layout.rowMajor _) x (Layout.rowMajor _))
    for i in List.range rows.numel do
      check ((P.getD i ⟨0, 0⟩).dist (Q.getD i ⟨0, 0⟩)
          ≤ gemvBound u64 cols.numel (z64 alpha).norm (rowT (ents64 A) (ents64 x) cols.numel i) 0)
        s!"Complex64 {name}, conjA = {conjA}, row {i}: cgemvNewByLanes is not within the bound of cgemvNew"
    let beta : Complex64 := ⟨-0.3, 2.1⟩
    let P := ents64 (cgemvByLanes conjA alpha (some beta) A (Layout.rowMajor _) x (Layout.rowMajor _) y (Layout.rowMajor _)
      (FinHTupleMap.Lemmas.injective_rowMajorMap _))
    let Q := ents64 (cgemv conjA alpha (some beta) A (Layout.rowMajor _) x (Layout.rowMajor _) y (Layout.rowMajor _)
      (FinHTupleMap.Lemmas.injective_rowMajorMap _))
    for i in List.range rows.numel do
      check ((P.getD i ⟨0, 0⟩).dist (Q.getD i ⟨0, 0⟩)
          ≤ gemvBound u64 cols.numel (z64 alpha).norm (rowT (ents64 A) (ents64 x) cols.numel i)
              ((z64 beta).norm * ((ents64 y).getD i ⟨0, 0⟩).norm))
        s!"Complex64 {name}, conjA = {conjA}, row {i}: cgemvByLanes is not within the bound of cgemv"

/-- `cgemvNewByLanes`, `cgemvByLanes` on `Complex32`, exactly representable data. -/
def testMat32 {rr rc : Rank} (rows : Shape rr) (cols : Shape rc) (name : String) : IO Unit := do
  let an := (rows.prod cols).numel
  let alphaE : Complex32 := ⟨2, -1⟩
  let A := t32 an (e32 5)
  let x := t32 cols.numel (e32 11)
  let y := t32 rows.numel (e32 23)
  for conjA in [false, true] do
    check (same32 (cgemvNewByLanes conjA alphaE A (Layout.colMajor _) x (Layout.rowMajor _))
        (cgemvNew conjA alphaE A (Layout.colMajor _) x (Layout.rowMajor _)))
      s!"Complex32 {name}, conjA = {conjA}: cgemvNewByLanes differs from cgemvNew on exact data"
    for beta in [none, some (⟨-1, 2⟩ : Complex32)] do
      check (same32
          (cgemvByLanes conjA alphaE beta A (Layout.rowMajor _) x (Layout.colMajor _) y (Layout.colMajor _)
            (FinHTupleMap.Lemmas.bijective_colMajorMap _).1)
          (cgemv conjA alphaE beta A (Layout.rowMajor _) x (Layout.colMajor _) y (Layout.colMajor _)
            (FinHTupleMap.Lemmas.bijective_colMajorMap _).1))
        s!"Complex32 {name}, conjA = {conjA}, beta = {beta.isSome}: cgemvByLanes differs from cgemv on exact data"

/-- The structure `Cx.tensorRingOpsLanes` on `Complex64` against the exact-order structure `Cx.tensorRingOps`:
the reductions and the matrix-vector product bit for bit on exactly representable data, the updates the same
operations. -/
def testStruct64 (n : Nat) : IO Unit := do
  let L : TensorRingOps (Buffer Complex64) Complex64 := KernelLang.Cx.tensorRingOpsLanes (R := Float64)
  let E : TensorRingOps (Buffer Complex64) Complex64 := KernelLang.Cx.tensorRingOps (R := Float64)
  let xe := t64 n (e64 1)
  let ye := t64 n (e64 7)
  let m : Layout h(n) h(n) := Layout.rowMajor _
  check (sameZ64 (L.tensorSum xe m) (E.tensorSum xe m)) s!"Complex64 {n}: tensorSum of the two structures differ"
  check (sameZ64 (L.tensorDot xe m ye m) (E.tensorDot xe m ye m))
    s!"Complex64 {n}: tensorDot of the two structures differ"
  let a : Complex64 := ⟨0.37, -1.73⟩
  let xs := t64 n (c64 1)
  let ys := t64 n (c64 77)
  check (same64 (L.tensorAxpy a xs m ys m (FinHTupleMap.Lemmas.injective_rowMajorMap _))
      (E.tensorAxpy a xs m ys m (FinHTupleMap.Lemmas.injective_rowMajorMap _)))
    s!"Complex64 {n}: tensorAxpy of the two structures differ"
  check ((z64 (L.tensorSum xs m)).dist (z64 (TensorRingOps.tensorSum xs m)) ≤ sumBound u64 (ents64 xs))
    s!"Complex64 {n}: tensorSum by lanes is not within the bound of the host instance"
  check ((z64 (L.tensorDot xs m ys m)).dist (z64 (TensorRingOps.tensorDot xs m ys m))
      ≤ dotBound u64 (ents64 xs) (ents64 ys))
    s!"Complex64 {n}: tensorDot by lanes is not within the bound of the host instance"

-- the sum and the dot product: below, at and above the `2 ^ 8` lanes of a group and their multiples
#eval testVec64 h(5) 1 "5"
#eval testVec64 h(255) 1 "255"
#eval testVec64 h(256) 1 "256"
#eval testVec64 h(257) 1 "257"
#eval testVec64 h(511) 2 "511"
#eval testVec64 h(512) 2 "512"
#eval testVec64 h(513) 2 "513"
#eval testVec64 h(3, 100) 3 "3 x 100"
#eval testVec64 h(2, 3, 50) 1 "2 x 3 x 50"
#eval testVec64 h(7) 3 "7 (more lanes than entries)"
#eval testVec32 h(257) 1 "257"
#eval testVec32 h(6, 100) 2 "6 x 100"
#eval testStrided64 2000 600 3 3 1 ⟨by decide, by decide⟩
#eval testStrided64 2000 600 5 2 2 ⟨by decide, by decide⟩
-- the matrix-vector product: rows shorter than, as long as and longer than the lanes of a group
#eval testMat64 h(3) h(4) "3 x 4"
#eval testMat64 h(4) h(256) "4 x 256"
#eval testMat64 h(3) h(300) "3 x 300"
#eval testMat64 h(2, 2) h(3, 5) "(2 x 2) x (3 x 5)"
#eval testMat32 h(4) h(3) "4 x 3"
#eval testMat32 h(2) h(2, 130) "2 x (2 x 130)"
#eval testStruct64 300

/-! ### The kernels: `Kernel.bound` and `Kernel.launchInBounds` -/

#guard (csumLanesN8 1).bound.isSome
#guard (csumLanesN8 3).bound.isSome
#guard (cdotLanesN8 1).bound.isSome
#guard (cdotLanesN8 2).bound.isSome
#guard (cgemvLanesN8 false 1 1).bound.isSome
#guard (cgemvLanesN8 true 2 1).bound.isSome
#guard (cgemvLanesN8 true 3 2).bound.isSome

/-- The launch of `csumPartialsByLanes` is in bounds. -/
def sumInBounds {q : Rank} {shape : Shape q} (G : Nat) {n : Nat} (xs : Complex64^[n]) (xmap : Layout shape h(n)) :
    Bool :=
  (csumLanesN8 (Layout.dims1 xmap).length).launchInBounds (R := Float64)
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 xmap) _))
    (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) xs), ()) [G] [G] true

/-- The launch of `cdotPartialsByLanes` is in bounds. -/
def dotInBounds {q : Rank} {shape : Shape q} (G : Nat) {n m : Nat} (xs : Complex64^[n]) (xmap : Layout shape h(n))
    (ys : Complex64^[m]) (ymap : Layout shape h(m)) : Bool :=
  (cdotLanesN8 (Layout.dims2 xmap ymap).length).launchInBounds (R := Float64)
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
    (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) xs),
      (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) ys), ())) [G] [G] true

/-- The launch of `cgemvNewByLanesPairs` is in bounds. -/
def gemvInBounds {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} {an xn : Nat} (conjA : Bool)
    (A : Complex64^[an]) (amap : Layout (.prod rows cols) h(an)) (x : Complex64^[xn]) (xmap : Layout cols h(xn)) :
    Bool :=
  (cgemvLanesN8 conjA (Layout.dims1 amap).length (Layout.dims1 xmap).length).launchInBounds (R := Float64)
    ((cols.numel : Int), (KernelLang.Cx.toPair (⟨1.1, 0.7⟩ : Complex64), Env.ints (KernelLang.Cx.gemvInts amap xmap) _))
    (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) A),
      (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) x), ())) [rows.numel] [rows.numel] true

#guard sumInBounds 1 (t64 300 (c64 1)) (Layout.rowMajor h(300))
#guard sumInBounds 3 (t64 300 (c64 1)) (Layout.colMajor h(3, 100))
#guard sumInBounds 2 (t64 2000 (c64 1)) (FinHTupleMap.strided1D (len := 600) 5 2 ⟨by decide, by decide⟩)
#guard dotInBounds 2 (t64 300 (c64 1)) (Layout.rowMajor h(3, 100)) (t64 300 (c64 7)) (Layout.colMajor h(3, 100))
#guard gemvInBounds true (t64 900 (c64 1)) (Layout.colMajor h(3, 300)) (t64 300 (c64 7)) (Layout.rowMajor h(300))
#guard gemvInBounds (rows := h(2, 2)) (cols := h(3, 5)) false (t64 60 (c64 1)) (Layout.rowMajor _) (t64 15 (c64 7))
  (Layout.colMajor _)
-- the second launch of a reduction: one group over `G` pairs on the identity layout
#guard (csumLanesN8 1).launchInBounds (R := Float64)
  ((3 : Int), (((1 * 2 ^ 8 : Nat) : Int), Env.ints KernelLang.Cx.idInts _))
  (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) (t64 3 (c64 1))), ()) [1] [1] true
-- refused: a layout that reads beyond the buffer (one entry short)
#guard !(csumLanesN8 (Layout.dims1 (Layout.rowMajor h(301))).length).launchInBounds (R := Float64)
  ((301 : Int), (((1 * 2 ^ 8 : Nat) : Int), Env.ints (Layout.ints1 (Layout.rowMajor h(301))) _))
  (AnyBuf.ofTensorArr (KernelLang.Cx.toPairs (R := Float64) (t64 300 (c64 1))), ()) [1] [1] true

/-! ### The theorems: axioms, and the laws as instances -/

/--
info: 'NumLean.KernelLang.Cx.Lemmas.lawfulRoundingComplexTensorRingOpsLanes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.lawfulRoundingComplexTensorRingOpsLanes

/--
info: 'NumLean.KernelLang.Cx.Lemmas.tensorRingOpsLanes_complex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.tensorRingOpsLanes_complex_eq

/--
info: 'NumLean.KernelLang.Cx.Lemmas.csumLanesN_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.csumLanesN_independent

/--
info: 'NumLean.KernelLang.Cx.Lemmas.cgemvLanesN_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumLean.KernelLang.Cx.Lemmas.cgemvLanesN_group

/-- The rounding law on `Complex64`, for the interpreter. -/
example : @LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 Float64 _ _ _ _ _
    (KernelLang.Cx.tensorRingOpsLanes (R := Float64)) :=
  KernelLang.Cx.Lemmas.lawfulRoundingComplexTensorRingOpsLanes_complex64 _

/-- The rounding law on `Complex32`, for the interpreter. -/
example : @LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 Float32 _ _ _ _ _
    (KernelLang.Cx.tensorRingOpsLanes (R := Float32)) :=
  KernelLang.Cx.Lemmas.lawfulRoundingComplexTensorRingOpsLanes_complex32 _

/-- Over `ℂ` on its storage `Array ℂ` (pairs in `Array ℝ`), the sum by lanes is NumLean's `tensorSum`, for every
number of groups. -/
example {q : Rank} {shape : Shape q} {n : Nat} (G : Nat) (hG : 0 < G) (xs : ℂ^[n]) (xmap : Layout shape h(n)) :
    csumByLanes G xs xmap = TensorRingOps.tensorSum xs xmap :=
  Ops.Internal.csumByLanes_eq_tensorSum G hG xs xmap

/-- Over `ℂ` on its storage `Array ℂ`, the matrix-vector product by lanes is NumLean's `tensorGemv`. -/
example {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} {an xn yn : Nat} (conjA : Bool) (alpha : ℂ)
    (beta : Option ℂ) (A : ℂ^[an]) (amap : Layout (.prod rows cols) h(an)) (x : ℂ^[xn]) (xmap : Layout cols h(xn))
    (y : ℂ^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    cgemvByLanes conjA alpha beta A amap x xmap y ymap hy = TensorRingOps.tensorGemv conjA alpha beta A amap x xmap y ymap hy :=
  Ops.Internal.cgemvByLanes_eq_tensorGemv conjA alpha beta A amap x xmap y ymap hy

end NumLean.Tests.KernelLang.Cx.Lanes
