/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of the products of `CsrMatrix` and `CscMatrix` with dense tensors
(`NumLean/Sparse/LinAlg.lean`): `A *ᵥ x`, `x *ᵥ A` and `A *ᵥ B` of both formats against the
dense product of `toDense A` (`Tensor`'s `*ᵥ`) and against a plain loop over the dense entries, entry by
entry. The entries are small integers, so that every sum is exact at `Float64` and the comparison does
not depend on the order of the additions. The matrices have empty rows and columns (every third row and
every fourth column), one has no stored entry at all, and the shapes include `nI = 0`, `nJ = 0` and
`nL = 0`. -/

namespace NumLean.Tests.Product

open NumLean.Tests.IndexArray

/-- A small integer, `-3 ≤ v ≤ 3`, pseudo-random in `seed` and `k`. -/
def smallInt (seed k : Nat) : Float64 := ((prng (seed + 977 * k) / 2 ^ 9 % 7 : Nat).toFloat) - 3.0

/-- The dense matrix of the test: every third row and every fourth column are empty, and of the other
entries about `keep` in 8 are not `0` (`keep = 0`: no stored entry). -/
def denseMatrix (nI nJ seed keep : Nat) : Tensor Float64 (Fin nI × Fin nJ) :=
  Tensor.ofFn fun (i, j) =>
    if i.1 % 3 == 2 || j.1 % 4 == 3 || prng (seed + 131 * i.1 + j.1) / 2 ^ 7 % 8 ≥ keep then 0.0
    else smallInt seed (i.1 * 17 + j.1) + 4.0

/-- Entries `x[k]`: small integers. -/
def denseVector (n seed : Nat) : Tensor Float64 (Fin n) := Tensor.ofFn fun k => smallInt seed k.1

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"Product test failed: {msg}")

/-- All six products at one shape, against the dense product and against a loop over the entries. -/
def checkShape (nI nJ nL seed keep : Nat) : IO Unit := do
  let D := denseMatrix nI nJ seed keep
  let tag := s!"{nI}×{nJ}×{nL}, seed {seed}, keep {keep}"
  let x : Tensor Float64 (Fin nJ) := denseVector nJ (seed + 1)
  let y : Tensor Float64 (Fin nI) := denseVector nI (seed + 2)
  let B : Tensor Float64 (Fin nJ × Fin nL) := Tensor.ofFn fun (j, l) => smallInt (seed + 3) (j.1 * 5 + l.1)
  let R : CsrMatrix Float64 (Fin nI) (Fin nJ) := SparseMatrix.ofDense D
  let C : CscMatrix Float64 (Fin nI) (Fin nJ) := SparseMatrix.ofDense D
  let dx := SparseMatrix.toDense R *ᵥ x
  let dy := y *ᵥ SparseMatrix.toDense R
  let dB := SparseMatrix.toDense R *ᵥ B
  let rx := R *ᵥ x
  let ry := y *ᵥ R
  let rB := R *ᵥ B
  let cx := C *ᵥ x
  let cy := y *ᵥ C
  let cB := C *ᵥ B
  for i in List.finRange nI do
    let model := (List.finRange nJ).foldl (fun acc j => acc + D[(i, j)] * x[j]) 0.0
    check (rx[i] == dx[i] && cx[i] == dx[i] && dx[i] == model) s!"A *ᵥ x [{i}] ({tag})"
    for l in List.finRange nL do
      let model := (List.finRange nJ).foldl (fun acc j => acc + D[(i, j)] * B[(j, l)]) 0.0
      check (rB[(i, l)] == dB[(i, l)] && cB[(i, l)] == dB[(i, l)] && dB[(i, l)] == model)
        s!"A *ᵥ B [{i}, {l}] ({tag})"
  for j in List.finRange nJ do
    let model := (List.finRange nI).foldl (fun acc i => acc + y[i] * D[(i, j)]) 0.0
    check (ry[j] == dy[j] && cy[j] == dy[j] && dy[j] == model) s!"x *ᵥ A [{j}] ({tag})"
  -- the formats store the same matrix
  for i in List.finRange nI do
    for j in List.finRange nJ do
      check ((SparseMatrix.toDense R)[(i, j)] == D[(i, j)] && (SparseMatrix.toDense C)[(i, j)] == D[(i, j)])
        s!"toDense [{i}, {j}] ({tag})"

def shapes : List (Nat × Nat × Nat) :=
  [(0, 3, 2), (3, 0, 2), (0, 0, 1), (4, 5, 0), (1, 1, 1), (1, 7, 2), (7, 1, 3), (4, 5, 3),
    (7, 3, 2), (9, 12, 4), (6, 8, 5), (30, 25, 3)]

def run : IO Unit := do
  for (nI, nJ, nL) in shapes do
    for seed in [1, 2, 3] do
      for keep in [0, 3, 8] do
        checkShape nI nJ nL seed keep

end NumLean.Tests.Product
