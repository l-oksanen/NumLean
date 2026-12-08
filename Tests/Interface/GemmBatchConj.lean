/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Util
public meta import Tests.Util

/-! Batched, conjugated and `beta := none` GEMM/GEMV, bit for bit.

`TensorRingOps.tensorGemm`/`tensorGemv` at `Buffer Float` (the generic instance) and at
`Buffer Complex64` (the native instance), and `ArrayType.tensorGemm`/`tensorGemv` at
`Buffer Complex64` (the generic loops), are compared through `Float.toBits` of every entry (both
parts of a `Complex64`) against

* a loop of single GEMMs, one per batch entry, each on the slice layouts
  `map.comp ((const h() bs b).pair (id _))` (rank-0 batch), threading the destination;
* the `Vector` reference model `NumLean.Vector.tensorGemm`/`tensorGemv`;
* the `false, false` call on operands with `star` applied first (conjugation flags);
* the `false, false` call (real scalars ignore the flags);
* the `some 0` call on a zero destination (`beta := none` on a destination filled with `NaN`).
* the fresh-output `ArrayType.tensorGemmNew`/`tensorGemvNew` (generic loops, one allocation, entries
  pushed in walk order) and `TensorRingOps.tensorGemmNew`/`tensorGemvNew` (at `Buffer Complex64` the
  native kernel on a privately allocated uninitialised buffer, bit-equal to the generic loops) against `ArrayType.tensorGemm`/`tensorGemv … none` on a `NaN` destination at
  the row-major layout of the output, and against `Vector.tensorGemmNew`/`tensorGemvNew`, for every
  flag combination, including outputs with an extent-0 axis and an empty `k` group.

The batched cases cover a rank-1 and a rank-2 batch shape, row-major and transposed operands,
a shared operand (batch stride 0) and sizes that reach the native panel path (`nj ≥ 4`). -/

@[expose] public section

namespace NumLean.Tests.GemmBatchConj

set_option backward.do.legacy false

open NumLean Tensor
open NumLean.Tests.Util

/-- The scalar type of a test run: random tensors, the bit patterns of a scalar, a `NaN`, and
whether `star` is the identity. -/
structure TestScalar (Ks K : Type) [ArrayType Ks K] [HasDefaultFlatRepr K Ks] where
  tensor : (n seed : Nat) → Tensor K (Fin n)
  bits : K → List UInt64
  nan : K
  isNaN : K → Bool
  real : Bool

/-- The `Float` scalar, with data on the grid `1/16` in `[-1, 1]`: every product and every partial sum of the
compared products is exact, fused (`fma`) or not, so the paths of the dispatch (the generic loop below a
threshold, the compiled kernels from it on, at thresholds of their own for `gemm` and `gemmNew`) agree bit for bit
(a float fact independent of the order and of fusing). -/
def floatScalar : TestScalar (Buffer Float) Float where
  tensor _ seed := Tensor.ofFn fun i => (rand seed i.val * 16).round / 16
  bits x := [x.toBits]
  nan := 0.0 / 0.0
  isNaN x := x.isNaN
  real := true

def complexScalar : TestScalar (Buffer Complex64) Complex64 where
  tensor _ seed := Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩
  bits z := [z.re.toBits, z.im.toBits]
  nan := ⟨0.0 / 0.0, 0.0 / 0.0⟩
  isNaN z := z.re.isNaN || z.im.isNaN
  real := false

/-- A layout together with the size of the tensor it indexes. -/
abbrev LayoutOf {p : Rank} (shape : Shape p) := (n : Nat) × Layout shape h(n)

/-- Row-major layout. -/
def rmOp {p : Rank} (shape : Shape p) : LayoutOf shape :=
  ⟨shape.numel, FinHTupleMap.rowMajorMap shape⟩

/-- Batch-major layout of transposed matrices `(b, i, k) ↦ rowMajor (b, k, i)`. -/
def trOp {pb pr pc : Rank} (bs : Shape pb) (rows : Shape pr) (cols : Shape pc) :
    LayoutOf (bs.prod (rows.prod cols)) :=
  ⟨(bs.prod (cols.prod rows)).numel,
    (FinHTupleMap.rowMajorMap (bs.prod (cols.prod rows))).comp
      ((FinHTupleMap.id bs).pair
        (Layout.swap rows cols))⟩

/-- The same row-major matrix for every batch entry (batch stride 0). -/
def sharedOp {pb pm : Rank} (bs : Shape pb) (m : Shape pm) : LayoutOf (bs.prod m) :=
  ⟨m.numel, (FinHTupleMap.rowMajorMap m).comp (FinHTupleMap.sndMap bs m)⟩

/-- Transposed matrix (no batch): `(i, j) ↦ rowMajor (j, i)`. -/
def trMat {pr pc : Rank} (rows : Shape pr) (cols : Shape pc) : LayoutOf (rows.prod cols) :=
  ⟨(cols.prod rows).numel,
    (FinHTupleMap.rowMajorMap (cols.prod rows)).comp
      (Layout.swap rows cols)⟩

/-- The layout of batch entry `b`, seen through a rank-0 batch. -/
def slice {pb ps : Rank} {bs : Shape pb} {s : Shape ps} {n : Nat}
    (f : Layout (.prod bs s) h(n)) (b : FinHTuple bs) : Layout (.prod h() s) h(n) :=
  f.comp ((FinHTupleMap.const h() bs b.val b.isLt).pair (FinHTupleMap.id s))

theorem injective_slice {pb ps : Rank} {bs : Shape pb} {s : Shape ps} {n : Nat}
    {f : Layout (.prod bs s) h(n)} (hf : f.Injective) (b : FinHTuple bs) :
    (slice f b).Injective := by
  refine FinHTupleMap.Lemmas.injective_comp _ _ hf (FinHTupleMap.Lemmas.injective_of_pair ?_ (FinHTupleMap.Lemmas.injective_id _))
  intro ⟨.unit, _⟩ ⟨.unit, _⟩ _
  rfl

section Generic

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]
  [TensorRingOps Ks K]

def tBits {n : Nat} (S : TestScalar Ks K) (x : Tensor K (Fin n)) : Array (List UInt64) :=
  x.toVector.toArray.map S.bits

def vBits {n : Nat} (S : TestScalar Ks K) (x : _root_.Vector K n) : Array (List UInt64) :=
  x.toArray.map S.bits

/-- `x` with `star` applied to every entry when `c` is set. -/
def starIfT {n : Nat} (c : Bool) (x : Tensor K (Fin n)) : Tensor K (Fin n) :=
  if c then Tensor.ofFn fun i => star x[i] else x

/-- One batched GEMM configuration: all the checks of the module. -/
def gemmCase (S : TestScalar Ks K) (name : String) {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (A : LayoutOf (.prod bs (.prod is ks))) (B : LayoutOf (.prod bs (.prod ks js)))
    (C : LayoutOf (.prod bs (.prod is js))) (hc : C.2.Injective) : IO Unit := do
  let A0 := S.tensor A.1 1
  let B0 := S.tensor B.1 2
  let C0 := S.tensor C.1 3
  let alpha : K := (S.tensor 1 4).toVector[0]
  let beta : K := (S.tensor 1 5).toVector[0]
  let cls (cA cB : Bool) (bo : Option K) (a : Tensor K (Fin A.1)) (b : Tensor K (Fin B.1))
      (c : Tensor K (Fin C.1)) : Tensor K (Fin C.1) :=
    TensorRingOps.tensorGemm (Ks := Ks) cA cB alpha bo a A.2 b B.2 c C.2 hc
  let gen (cA cB : Bool) (bo : Option K) (a : Tensor K (Fin A.1)) (b : Tensor K (Fin B.1))
      (c : Tensor K (Fin C.1)) : Tensor K (Fin C.1) :=
    ArrayType.tensorGemm (Ks := Ks) cA cB alpha bo a A.2 b B.2 c C.2 hc
  let ref (cA cB : Bool) (bo : Option K) (a : Tensor K (Fin A.1)) (b : Tensor K (Fin B.1))
      (c : Tensor K (Fin C.1)) : _root_.Vector K C.1 :=
    NumLean.Vector.tensorGemm cA cB alpha bo a.toVector A.2 b.toVector B.2 c.toVector C.2 hc
  -- one single GEMM per batch entry, threading `C`
  let loopGen (useCls : Bool) (cA cB : Bool) (bo : Option K) (c : Tensor K (Fin C.1)) :
      Tensor K (Fin C.1) :=
    (NumLean.entries ((0 : Shape rb)...bs)).foldl (fun acc e =>
      let b : FinHTuple bs := FinHTuple.ofEntry e
      if useCls then
        TensorRingOps.tensorGemm (Ks := Ks) cA cB alpha bo A0 (slice A.2 b) B0 (slice B.2 b)
          acc (slice C.2 b) (injective_slice hc b)
      else
        ArrayType.tensorGemm (Ks := Ks) cA cB alpha bo A0 (slice A.2 b) B0 (slice B.2 b)
          acc (slice C.2 b) (injective_slice hc b)) c
  let nm := s!"GEMM {name}"
  -- 1. batched against a loop of single GEMMs; 6. against the reference
  check s!"{nm}: class = loop (class)" <|
    tBits S (cls false false (some beta) A0 B0 C0) == tBits S (loopGen true false false (some beta) C0)
  check s!"{nm}: class = loop (generic)" <|
    tBits S (cls false false (some beta) A0 B0 C0) == tBits S (loopGen false false false (some beta) C0)
  check s!"{nm}: generic = loop (class)" <|
    tBits S (gen false false (some beta) A0 B0 C0) == tBits S (loopGen true false false (some beta) C0)
  check s!"{nm}: class = reference" <|
    tBits S (cls false false (some beta) A0 B0 C0) == vBits S (ref false false (some beta) A0 B0 C0)
  check s!"{nm}: generic = reference" <|
    tBits S (gen false false (some beta) A0 B0 C0) == vBits S (ref false false (some beta) A0 B0 C0)
  -- 3. conjugation against `star` applied first (and the reference with the flags)
  for cA in [false, true] do
    for cB in [false, true] do
      let A' := starIfT cA A0
      let B' := starIfT cB B0
      let want := tBits S (cls false false (some beta) A' B' C0)
      check s!"{nm}: class conj {cA} {cB}" <| tBits S (cls cA cB (some beta) A0 B0 C0) == want
      check s!"{nm}: generic conj {cA} {cB}" <| tBits S (gen cA cB (some beta) A0 B0 C0) == want
      check s!"{nm}: loop conj {cA} {cB}" <|
        tBits S (loopGen true cA cB (some beta) C0) == want
      check s!"{nm}: reference conj {cA} {cB}" <|
        vBits S (ref cA cB (some beta) A0 B0 C0) == want
  -- 4. real scalars ignore the flags
  if S.real then
    check s!"{nm}: real flags (class)" <|
      tBits S (cls true true (some beta) A0 B0 C0) == tBits S (cls false false (some beta) A0 B0 C0)
    check s!"{nm}: real flags (generic)" <|
      tBits S (gen true true (some beta) A0 B0 C0) == tBits S (gen false false (some beta) A0 B0 C0)
  -- 5. `beta := none` overwrites a destination filled with NaN
  let Cnan : Tensor K (Fin C.1) := Tensor.ofFn fun _ => S.nan
  let Czero : Tensor K (Fin C.1) := Tensor.ofFn fun _ => (0 : K)
  let want := tBits S (cls false false (some 0) A0 B0 Czero)
  check s!"{nm}: none, class, no NaN" <|
    !((cls false false none A0 B0 Cnan).toVector.toArray.any S.isNaN)
  check s!"{nm}: none, generic, no NaN" <|
    !((gen false false none A0 B0 Cnan).toVector.toArray.any S.isNaN)
  check s!"{nm}: none = some 0 (class)" <| tBits S (cls false false none A0 B0 Cnan) == want
  check s!"{nm}: none = some 0 (generic)" <| tBits S (gen false false none A0 B0 Cnan) == want
  check s!"{nm}: none = some 0 (loop)" <| tBits S (loopGen true false false none Cnan) == want
  check s!"{nm}: none = some 0 (reference)" <| vBits S (ref false false none A0 B0 Cnan) == want
  check s!"{nm}: none, flags" <|
    tBits S (cls true false none A0 B0 Cnan) == tBits S (cls false false (some 0) (starIfT true A0) B0 Czero)

/-- One fresh-output GEMM configuration: `ArrayType.tensorGemmNew` for every flag combination against
`ArrayType.tensorGemm … none` on a `NaN` destination at the row-major layout of the output, and
against the `Vector` reference model. -/
def gemmNewCase (S : TestScalar Ks K) (name : String) {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (A : LayoutOf (.prod bs (.prod is ks))) (B : LayoutOf (.prod bs (.prod ks js))) : IO Unit := do
  let A0 := S.tensor A.1 1
  let B0 := S.tensor B.1 2
  let alpha : K := (S.tensor 1 4).toVector[0]
  let cmap := FinHTupleMap.rowMajorMap (bs.prod (is.prod js))
  let hc := FinHTupleMap.Lemmas.injective_rowMajorMap (bs.prod (is.prod js))
  let Cnan : Tensor K (Fin (bs.prod (is.prod js)).numel) := Tensor.ofFn fun _ => S.nan
  let nm := s!"GEMM new {name}"
  for cA in [false, true] do
    for cB in [false, true] do
      let new := ArrayType.tensorGemmNew (Ks := Ks) cA cB alpha A0 A.2 B0 B.2
      let viaNone := ArrayType.tensorGemm (Ks := Ks) cA cB alpha none A0 A.2 B0 B.2 Cnan cmap hc
      let ref := NumLean.Vector.tensorGemmNew cA cB alpha A0.toVector A.2 B0.toVector B.2
      check s!"{nm}: new = none on NaN {cA} {cB}" <| tBits S new == tBits S viaNone
      check s!"{nm}: new = reference {cA} {cB}" <| tBits S new == vBits S ref
      check s!"{nm}: new has no NaN {cA} {cB}" <| !(new.toVector.toArray.any S.isNaN)
      -- the class operation (the native kernel at `Buffer Complex64`)
      let cls := TensorRingOps.tensorGemmNew (Ks := Ks) cA cB alpha A0 A.2 B0 B.2
      let clsNone := TensorRingOps.tensorGemm (Ks := Ks) cA cB alpha none A0 A.2 B0 B.2 Cnan cmap hc
      check s!"{nm}: class new = class none on NaN {cA} {cB}" <| tBits S cls == tBits S clsNone
      check s!"{nm}: class new = reference {cA} {cB}" <| tBits S cls == vBits S ref
      check s!"{nm}: class new = generic new {cA} {cB}" <| tBits S cls == tBits S new

/-- The fresh-output GEMM configurations for one batch shape and one matrix size. -/
def gemmNewSuite (S : TestScalar Ks K) (label : String) {rb ri rj rk : Rank}
    (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk) : IO Unit := do
  gemmNewCase S s!"{label} rm·rm" (rmOp (bs.prod (is.prod ks))) (rmOp (bs.prod (ks.prod js)))
  gemmNewCase S s!"{label} tr·rm" (trOp bs is ks) (rmOp (bs.prod (ks.prod js)))
  gemmNewCase S s!"{label} rm·tr" (rmOp (bs.prod (is.prod ks))) (trOp bs ks js)
  gemmNewCase S s!"{label} tr·tr" (trOp bs is ks) (trOp bs ks js)
  gemmNewCase S s!"{label} rm·shared" (rmOp (bs.prod (is.prod ks))) (sharedOp bs (ks.prod js))
  gemmNewCase S s!"{label} shared·rm" (sharedOp bs (is.prod ks)) (rmOp (bs.prod (ks.prod js)))

/-- The GEMM configurations for one batch shape and one matrix size. -/
def gemmSuite (S : TestScalar Ks K) (label : String) {rb ri rj rk : Rank}
    (bs : Shape rb) (is : Shape ri) (js : Shape rj) (ks : Shape rk) : IO Unit := do
  let hc := FinHTupleMap.Lemmas.injective_rowMajorMap (bs.prod (is.prod js))
  let c : LayoutOf (.prod bs (.prod is js)) := rmOp _
  gemmCase S s!"{label} rm·rm" (rmOp (bs.prod (is.prod ks))) (rmOp (bs.prod (ks.prod js))) c hc
  gemmCase S s!"{label} tr·rm" (trOp bs is ks) (rmOp (bs.prod (ks.prod js))) c hc
  gemmCase S s!"{label} rm·tr" (rmOp (bs.prod (is.prod ks))) (trOp bs ks js) c hc
  gemmCase S s!"{label} tr·tr" (trOp bs is ks) (trOp bs ks js) c hc
  gemmCase S s!"{label} rm·shared" (rmOp (bs.prod (is.prod ks)))
    (sharedOp bs (ks.prod js)) c hc
  gemmCase S s!"{label} shared·rm" (sharedOp bs (is.prod ks))
    (rmOp (bs.prod (ks.prod js))) c hc

/-- One GEMV configuration. -/
def gemvCase (S : TestScalar Ks K) (name : String) {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (A : LayoutOf (.prod rows cols)) (x : LayoutOf cols) (y : LayoutOf rows)
    (hy : y.2.Injective) : IO Unit := do
  let A0 := S.tensor A.1 1
  let x0 := S.tensor x.1 2
  let y0 := S.tensor y.1 3
  let alpha : K := (S.tensor 1 4).toVector[0]
  let beta : K := (S.tensor 1 5).toVector[0]
  let cls (cA : Bool) (bo : Option K) (a : Tensor K (Fin A.1)) (v : Tensor K (Fin y.1)) :
      Tensor K (Fin y.1) :=
    TensorRingOps.tensorGemv (Ks := Ks) cA alpha bo a A.2 x0 x.2 v y.2 hy
  let gen (cA : Bool) (bo : Option K) (a : Tensor K (Fin A.1)) (v : Tensor K (Fin y.1)) :
      Tensor K (Fin y.1) :=
    ArrayType.tensorGemv (Ks := Ks) cA alpha bo a A.2 x0 x.2 v y.2 hy
  let ref (cA : Bool) (bo : Option K) (a : Tensor K (Fin A.1)) (v : Tensor K (Fin y.1)) :
      _root_.Vector K y.1 :=
    NumLean.Vector.tensorGemv cA alpha bo a.toVector A.2 x0.toVector x.2 v.toVector y.2 hy
  let nm := s!"GEMV {name}"
  check s!"{nm}: class = reference" <|
    tBits S (cls false (some beta) A0 y0) == vBits S (ref false (some beta) A0 y0)
  check s!"{nm}: generic = reference" <|
    tBits S (gen false (some beta) A0 y0) == vBits S (ref false (some beta) A0 y0)
  for cA in [false, true] do
    let want := tBits S (cls false (some beta) (starIfT cA A0) y0)
    check s!"{nm}: class conj {cA}" <| tBits S (cls cA (some beta) A0 y0) == want
    check s!"{nm}: generic conj {cA}" <| tBits S (gen cA (some beta) A0 y0) == want
    check s!"{nm}: reference conj {cA}" <| vBits S (ref cA (some beta) A0 y0) == want
  if S.real then
    check s!"{nm}: real flag (class)" <|
      tBits S (cls true (some beta) A0 y0) == tBits S (cls false (some beta) A0 y0)
    check s!"{nm}: real flag (generic)" <|
      tBits S (gen true (some beta) A0 y0) == tBits S (gen false (some beta) A0 y0)
  let ynan : Tensor K (Fin y.1) := Tensor.ofFn fun _ => S.nan
  let yzero : Tensor K (Fin y.1) := Tensor.ofFn fun _ => (0 : K)
  let want := tBits S (cls false (some 0) A0 yzero)
  check s!"{nm}: none, class, no NaN" <| !((cls false none A0 ynan).toVector.toArray.any S.isNaN)
  check s!"{nm}: none, generic, no NaN" <| !((gen false none A0 ynan).toVector.toArray.any S.isNaN)
  check s!"{nm}: none = some 0 (class)" <| tBits S (cls false none A0 ynan) == want
  check s!"{nm}: none = some 0 (generic)" <| tBits S (gen false none A0 ynan) == want
  check s!"{nm}: none = some 0 (reference)" <| vBits S (ref false none A0 ynan) == want
  check s!"{nm}: none, flag" <|
    tBits S (cls true none A0 ynan) == tBits S (cls false (some 0) (starIfT true A0) yzero)

/-- One fresh-output GEMV configuration: `ArrayType.tensorGemvNew` for both flags against
`ArrayType.tensorGemv … none` on a `NaN` destination at the row-major layout of `rows`, and against
the `Vector` reference model. -/
def gemvNewCase (S : TestScalar Ks K) (name : String) {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (A : LayoutOf (.prod rows cols)) (x : LayoutOf cols) : IO Unit := do
  let A0 := S.tensor A.1 1
  let x0 := S.tensor x.1 2
  let alpha : K := (S.tensor 1 4).toVector[0]
  let ymap := FinHTupleMap.rowMajorMap rows
  let hy := FinHTupleMap.Lemmas.injective_rowMajorMap rows
  let ynan : Tensor K (Fin rows.numel) := Tensor.ofFn fun _ => S.nan
  let nm := s!"GEMV new {name}"
  for cA in [false, true] do
    let new := ArrayType.tensorGemvNew (Ks := Ks) cA alpha A0 A.2 x0 x.2
    let viaNone := ArrayType.tensorGemv (Ks := Ks) cA alpha none A0 A.2 x0 x.2 ynan ymap hy
    let ref := NumLean.Vector.tensorGemvNew cA alpha A0.toVector A.2 x0.toVector x.2
    check s!"{nm}: new = none on NaN {cA}" <| tBits S new == tBits S viaNone
    check s!"{nm}: new = reference {cA}" <| tBits S new == vBits S ref
    check s!"{nm}: new has no NaN {cA}" <| !(new.toVector.toArray.any S.isNaN)
    -- the class operation (the native kernel at `Buffer Complex64`)
    let cls := TensorRingOps.tensorGemvNew (Ks := Ks) cA alpha A0 A.2 x0 x.2
    let clsNone := TensorRingOps.tensorGemv (Ks := Ks) cA alpha none A0 A.2 x0 x.2 ynan ymap hy
    check s!"{nm}: class new = class none on NaN {cA}" <| tBits S cls == tBits S clsNone
    check s!"{nm}: class new = reference {cA}" <| tBits S cls == vBits S ref
    check s!"{nm}: class new = generic new {cA}" <| tBits S cls == tBits S new

def gemvNewSuite (S : TestScalar Ks K) (label : String) (nr nc : Nat) : IO Unit := do
  let rows : Shape .leaf := h(nr)
  let cols : Shape .leaf := h(nc)
  gemvNewCase S s!"{label} rm" (rmOp (rows.prod cols)) (rmOp cols)
  gemvNewCase S s!"{label} tr" (trMat rows cols) (rmOp cols)
  gemvNewCase S s!"{label} strided" (rmOp (rows.prod cols))
    ⟨2 * nc + 1, FinHTupleMap.strided1D (len := nc) (n := 2 * nc + 1) 1 2 (by omega)⟩

def gemvSuite (S : TestScalar Ks K) (label : String) (nr nc : Nat) : IO Unit := do
  let rows : Shape .leaf := h(nr)
  let cols : Shape .leaf := h(nc)
  let hy := FinHTupleMap.Lemmas.injective_rowMajorMap rows
  gemvCase S s!"{label} rm" (rmOp (rows.prod cols)) (rmOp cols) (rmOp rows) hy
  gemvCase S s!"{label} tr" (trMat rows cols) (rmOp cols) (rmOp rows) hy
  -- strided `x` inside a larger vector (`y` stays dense: every entry of `y` is selected, so the
  -- `NaN` destination of the `none` checks is fully overwritten)
  gemvCase S s!"{label} strided"  (rmOp (rows.prod cols))
    ⟨2 * nc + 1, FinHTupleMap.strided1D (len := nc) (n := 2 * nc + 1) 1 2 (by omega)⟩
    (rmOp rows) hy

/-- All the checks at one scalar type. -/
def runScalar (S : TestScalar Ks K) (label : String) : IO Unit := do
  -- (ni, nj, nk): odd sizes, `nj ≥ 4` for the native panel path, a long `k`
  for (ni, nj, nk) in [(3, 5, 7), (1, 4, 3), (5, 9, 6), (2, 13, 70)] do
    let tag := s!"{label} {ni}x{nj}x{nk}"
    gemmSuite S s!"{tag} batch h(3)" h(3) h(ni) h(nj) h(nk)
    gemmSuite S s!"{tag} batch h(2,3)" h(2, 3) h(ni) h(nj) h(nk)
  gemmSuite S s!"{label} rank-0 batch" h() h(3) h(5) h(7)
  gemmSuite S s!"{label} rank-2 shapes" h(2) h(2, 3) h(3, 2) h(2, 2)
  for (nr, nc) in [(7, 13), (2, 5), (11, 3)] do
    gemvSuite S s!"{label} {nr}x{nc}" nr nc
  -- fresh output
  -- (`nj ≥ 4` reaches the native panel path; `nj % 4 ≠ 0` its remainder columns)
  for (ni, nj, nk) in [(3, 5, 7), (1, 4, 3), (5, 9, 6), (2, 13, 70), (6, 6, 5), (3, 7, 1), (9, 4, 2)] do
    let tag := s!"{label} {ni}x{nj}x{nk}"
    gemmNewSuite S s!"{tag} batch h(3)" h(3) h(ni) h(nj) h(nk)
    gemmNewSuite S s!"{tag} batch h(2,3)" h(2, 3) h(ni) h(nj) h(nk)
  gemmNewSuite S s!"{label} rank-0 batch" h() h(3) h(5) h(7)
  gemmNewSuite S s!"{label} rank-2 shapes" h(2) h(2, 3) h(3, 2) h(2, 2)
  -- an extent-0 axis in the output (batch, rows, columns) and an empty `k` group
  gemmNewSuite S s!"{label} empty batch" h(0) h(3) h(4) h(5)
  gemmNewSuite S s!"{label} empty rows" h(2) h(0) h(4) h(5)
  gemmNewSuite S s!"{label} empty cols" h(2) h(3) h(0) h(5)
  gemmNewSuite S s!"{label} empty rank-0 batch cols" h() h(3) h(0) h(5)
  gemmNewSuite S s!"{label} empty k" h(2) h(3) h(4) h(0)
  gemmNewSuite S s!"{label} empty k rank-0 batch" h() h(3) h(4) h(0)
  gemmNewSuite S s!"{label} empty k and rows" h(2) h(0) h(4) h(0)
  for (nr, nc) in [(7, 13), (2, 5), (11, 3), (0, 4), (3, 0), (0, 0)] do
    gemvNewSuite S s!"{label} {nr}x{nc}" nr nc

end Generic

def run : IO Unit := do
  runScalar floatScalar "Float64"
  runScalar complexScalar "Complex64"

end NumLean.Tests.GemmBatchConj
