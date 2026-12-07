/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of triangular reads

The reads and writes of `Float64` tensors over the triangular index types
(`NumLean/Index/Triangular.lean`), checked on the final IR of this module (`NumLean.CodegenCheck`):

* (a) **Direct reads.** `A[x]` in each of the four parts and orders of `TriangularIndex`, with `k = 0`
  and `k = 1`, at a raw pair `(i, j) : Nat × Nat`, and on `UpperHessenbergIndex n`, compiles to
  `USize.ofNat` of the coordinates (and of `n`), one offset formula in `USize` with one multiplication
  (the division is `USize.shiftRight`), and one `ureadFloat`: no comparison, no constructor (the raw
  pair does not build the index), no closure, no `Nat` arithmetic. The `match` on `part` and `order`
  is decided at compile time and a literal `k` is an immediate.
* (b) **Generic code.** Functions generic over the index type (`[IndexType I nI]`: a read, a write)
  called at these types: the compiler specializes them on the instance, and the specialized copies
  (in the family of the caller) have the same branch-free offsets. A loop over a column of a
  Hessenberg matrix, generic over its size, needs no specialization: the instance has no argument.
* (c) **Parts and orders as values.** A read generic over `part` and `order` compiles to a switch on
  the two and the four formulas: still no `Nat` arithmetic and no closure.
* (d) **Products.** `A[(a, x)]` on `Float64^[Fin m × TriangularIndex n]` adds the stride `sizeUSize`,
  `s * (s + 1) / 2` in `USize`. With `k = 1` the side `s = n - 1` is one `Nat.sub`: the `USize`
  difference would be wrong for `n < k`.
-/

namespace NumLean.Tests.TriangularIR

open NumLean NumLean.CodegenCheck TriangularIndex

/-! The names are chosen so that none is a substring of another: the family of a declaration is found
by name. -/

/-! ### (a) Direct reads -/

@[noinline] def triUpperRow (n : Nat) (A : @& Float64^[TriangularIndex n]) (x : TriangularIndex n) :
    Float64 :=
  A[x]

@[noinline] def triUpperCol (n : Nat) (A : @& Float64^[TriangularIndex n 0 .upper .colMajor])
    (x : TriangularIndex n 0 .upper .colMajor) : Float64 :=
  A[x]

@[noinline] def triLowerRow (n : Nat) (A : @& Float64^[LowerTriangularIndex n])
    (x : LowerTriangularIndex n) : Float64 :=
  A[x]

/-- GMM's strict lower triangle, column by column. -/
@[noinline] def triLowerColStrict (d : Nat) (A : @& Float64^[TriangularIndex d 1 .lower .colMajor])
    (x : TriangularIndex d 1 .lower .colMajor) : Float64 :=
  A[x]

@[noinline] def triStrictUpper (n : Nat) (A : @& Float64^[StrictUpperTriangularIndex n])
    (x : StrictUpperTriangularIndex n) : Float64 :=
  A[x]

/-- A raw pair. -/
@[noinline] def triRawPair (d : Nat) (A : @& Float64^[TriangularIndex d 1 .lower .colMajor]) (i j : Nat)
    (h : i < d ∧ j < d ∧ j + 1 ≤ i) : Float64 :=
  A[(i, j)]'h

/-- Arnoldi's Hessenberg matrix. -/
@[noinline] def triHessenberg (n : Nat) (A : @& Float64^[UpperHessenbergIndex n])
    (x : UpperHessenbergIndex n) : Float64 :=
  A[x]

/-! ### (b) Generic code -/

/-- A read, generic over the index type. -/
def genReadAny {I : Type} {nI : Nat} [IndexType I nI] (A : Float64^[I]) (x : I) : Float64 := A[x]

/-- A write, generic over the index type. -/
def genWriteAny {I : Type} {nI : Nat} [IndexType I nI] (A : Float64^[I]) (x : I) (v : Float64) :
    Float64^[I] :=
  setElem A x v (by get_elem_tactic)

/-- The sum of column `j` of a Hessenberg matrix (rows `0 … j + 1`), generic over its size. -/
def genHessColSum {n : Nat} (A : Float64^[UpperHessenbergIndex n]) (j : Fin n) : Float64 :=
  Fin.foldl (j.1 + 2) (fun acc i =>
    acc + A[(⟨⟨i.1, by omega⟩, j, by have := i.2; simp; omega⟩ : UpperHessenbergIndex n)]) 0

@[noinline] def useAnyUpperRow (n : Nat) (A : @& Float64^[TriangularIndex n]) (x : TriangularIndex n) :
    Float64 :=
  genReadAny A x

@[noinline] def useAnyUpperCol (n : Nat) (A : @& Float64^[TriangularIndex n 0 .upper .colMajor])
    (x : TriangularIndex n 0 .upper .colMajor) : Float64 :=
  genReadAny A x

@[noinline] def useAnyGmm (d : Nat) (A : @& Float64^[TriangularIndex d 1 .lower .colMajor])
    (x : TriangularIndex d 1 .lower .colMajor) : Float64 :=
  genReadAny A x

@[noinline] def useAnyHess (n : Nat) (A : @& Float64^[UpperHessenbergIndex n])
    (x : UpperHessenbergIndex n) : Float64 :=
  genReadAny A x

@[noinline] def useWriteHess (n : Nat) (A : Float64^[UpperHessenbergIndex n])
    (x : UpperHessenbergIndex n) (v : Float64) : Float64^[UpperHessenbergIndex n] :=
  genWriteAny A x v

/-! ### (c) Parts and orders as values -/

@[noinline] def triAnyFlags (n k : Nat) (part : Part) (order : Order)
    (A : @& Float64^[TriangularIndex n k part order]) (x : TriangularIndex n k part order) : Float64 :=
  A[x]

/-! ### (d) Products -/

@[noinline] def triProdDiag (m n : Nat) (A : @& Float64^[Fin m × TriangularIndex n])
    (a : Fin m) (x : TriangularIndex n) : Float64 :=
  A[(a, x)]

@[noinline] def triProdStrict (m d : Nat) (A : @& Float64^[Fin m × TriangularIndex d 1 .lower .colMajor])
    (a : Fin m) (x : TriangularIndex d 1 .lower .colMajor) : Float64 :=
  A[(a, x)]

run_meta do
  let noBranch := ["USize.decLt", "USize.decLe", "Nat.decLt", "Nat.decLe", "Int.", "Fintype",
    "List.finRange"]
  -- (a), (b): one formula, one multiplication, nothing else.
  for decl in [``triUpperRow, ``triUpperCol, ``triLowerRow, ``triLowerColStrict, ``triStrictUpper,
      ``triRawPair, ``triHessenberg, ``useAnyUpperRow, ``useAnyUpperCol, ``useAnyGmm, ``useAnyHess,
      ``useWriteHess] do
    assertHotPath decl
    assertIRLacks decl noBranch (family := true)
    assertIRHas decl ["USize.shiftRight"] (family := true)
    let mul ← countIn decl "USize.mul"
    unless mul == 1 do throwError "{decl}: expected one USize.mul, got {mul}"
  -- (b) the loop (it has no instance argument, so it is compiled once, for every `n`): its counter is
  -- `Nat` (`Fin.foldl`), the read in it is the one formula.
  assertHotPath ``genHessColSum (allow := ["Nat.add", "Nat.decLt"])
  assertIRLacks ``genHessColSum ["USize.decLt", "USize.decLe", "Int."] (family := true)
  unless (← countIn ``genHessColSum "USize.mul") == 1 do
    throwError "genHessColSum: expected one USize.mul, got {← countIn ``genHessColSum "USize.mul"}"
  -- (c) a switch on `part` and `order`, four formulas.
  assertHotPath ``triAnyFlags
  unless (← countIn ``triAnyFlags "USize.mul") == 4 do
    throwError "triAnyFlags: expected the four formulas"
  -- (d) the stride: `s * (s + 1) / 2`, then the product; one `Nat.sub` for `k = 1`.
  assertHotPath ``triProdDiag
  assertIRLacks ``triProdDiag noBranch (family := true)
  assertHotPath ``triProdStrict (allow := ["Nat.sub"])
  assertIRLacks ``triProdStrict noBranch (family := true)
  for decl in [``triProdDiag, ``triProdStrict] do
    unless (← countIn decl "USize.mul") == 3 do
      throwError "{decl}: expected three USize.mul (offset, stride, product)"

end NumLean.Tests.TriangularIR
