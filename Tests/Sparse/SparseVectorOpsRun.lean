/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import Tests.Storage.IndexArrayRun
public import Tests.Sparse.SparseVectorRun

@[expose] public section

/-! Run-time tests of the operations of `SparseVector` that keep the pattern: `0`, `a • x`, `-x` and
`addSamePattern`, on vectors whose indices have each of the three storages. `toDense` of the result is
compared with a model computed entry by entry in the test (`a * v`, `-v`, `v + w`). The `Float64`
inputs contain no NaN and are compared with `==`.

`x.dot y` with a dense `y` is compared with the model `∑ₖ v_k * y[idx_k]`, a fold over the stored
pairs: exactly for values that are small integers (every partial sum is an integer far below `2 ^ 53`,
so every summation order gives the same `Float64`), and within `1e-12` relative to `∑ₖ |v_k * y[idx_k]|`
for random values in `[-1, 1)`. -/

namespace NumLean.Tests.SparseVectorOps

open NumLean.Tests.IndexArray NumLean.Tests.SparseVector

/-- Finite stored values, two families: `value1` and `value2` (with exact zeros among them). -/
def finite (seed k : Nat) : Float64 :=
  match prng (seed + 17 * k) / 2 ^ 7 % 5 with
  | 0 => 0.0
  | 1 => -0.0
  | 2 => k.toFloat + 0.25
  | 3 => -(k.toFloat) - 1.5
  | _ => 1e10 + k.toFloat

/-- The dense model of the stored pairs, of length `n`. -/
def denseModel (n : Nat) (pairs : List (Nat × Float64)) : Array Float64 :=
  pairs.foldl (fun (a : Array Float64) (q, v) => a.set! q v) (Array.replicate n 0.0)

/-- Compare `toDense` with the model at every position. -/
def checkDense (what : String) (n : Nat) (d : Tensor Float64 (Fin n)) (model : Array Float64) :
    IO Unit := do
  for q in [0:n] do
    if h : q < n then
      check (d[(⟨q, h⟩ : Fin n)] == model[q]!) s!"{what} at {q} (n = {n})"

def check1 (n nnz bound spread seed : Nat) (hb : 0 < bound) : IO Unit := do
  let indices := IndexArray.ofFn (n := nnz) bound (fun k => position bound spread seed k.1)
    (fun _ => Nat.mod_lt _ hb)
  let w := width indices
  check (w == expectedWidth bound) s!"ops: index width {w}, bound {bound}"
  let v1 : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => finite seed k.1
  let v2 : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => finite (seed + 99) k.1
  match SparseVector.mk? (I := Fin n) indices v1, SparseVector.mk? (I := Fin n) indices v2 with
  | some x, some y =>
    if h : x.pattern = y.pattern then
      let pos := (List.range nnz).map fun k => position bound spread seed k
      let pairs1 := pos.zipIdx.map fun (q, k) => (q, finite seed k)
      let pairs2 := pos.zipIdx.map fun (q, k) => (q, finite (seed + 99) k)
      let a : Float64 := 2.5
      checkDense "toDense 0" n (SparseVector.toDense (0 : SparseVector Float64 (Fin n)))
        (Array.replicate n 0.0)
      checkDense s!"toDense (a • x) (width {w})" n (SparseVector.toDense (a • x))
        (denseModel n (pairs1.map fun (q, v) => (q, a * v)))
      checkDense s!"toDense (-x) (width {w})" n (SparseVector.toDense (-x))
        (denseModel n (pairs1.map fun (q, v) => (q, -v)))
      checkDense s!"toDense (addSamePattern) (width {w})" n
        (SparseVector.toDense (x.addSamePattern y h))
        (denseModel n ((pairs1.zip pairs2).map fun ((q, v), (_, u)) => (q, v + u)))
      check ((a • x).nnz == nnz && (-x).nnz == nnz && (x.addSamePattern y h).nnz == nnz)
        s!"the operations keep the pattern (width {w})"
    else throw (IO.userError "SparseVector test failed: equal indices give different patterns")
  | _, _ => throw (IO.userError s!"SparseVector test failed: mk? rejects (n = {n}, nnz = {nnz})")

/-- A small integer in `[-8, 8]`, as a `Float64`. -/
def smallInt (seed k : Nat) : Float64 :=
  (prng (seed + 13 * k) / 2 ^ 9 % 17).toFloat - 8.0

/-- A pseudo-random number in `[-1, 1)`. -/
def unit (seed k : Nat) : Float64 :=
  (prng (seed + 29 * k) / 2 ^ 11 % 2 ^ 40).toFloat / 2 ^ 39 - 1.0

/-- `x.dot y` against the model `∑ₖ v_k * y[idx_k]` for the values `val seed k` at the positions of
`check1`, `y[q] = val (seed + 5) q`: equal if `exact`, else within `1e-12` relative to
`∑ₖ |v_k * y[idx_k]|`. -/
def checkDot (val : Nat → Nat → Float64) (exact : Bool) (n nnz bound spread seed : Nat)
    (hb : 0 < bound) : IO Unit := do
  let indices := IndexArray.ofFn (n := nnz) bound (fun k => position bound spread seed k.1)
    (fun _ => Nat.mod_lt _ hb)
  let w := width indices
  check (w == expectedWidth bound) s!"dot: index width {w}, bound {bound}"
  let values : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => val seed k.1
  let y : Tensor Float64 (Fin n) := Tensor.ofFn fun i => val (seed + 5) i.1
  match SparseVector.mk? (I := Fin n) indices values with
  | none => throw (IO.userError s!"SparseVector test failed: mk? rejects (n = {n}, nnz = {nnz})")
  | some x =>
    let terms := (List.range nnz).map fun k => val seed k * val (seed + 5) (position bound spread seed k)
    let model := terms.foldl (· + ·) 0.0
    let scale := terms.foldl (fun s t => s + t.abs) 0.0
    let d := x.dot y
    let what := s!"dot (n = {n}, nnz = {nnz}, width {w}, exact {exact}): {d}, expected {model}"
    if exact then check (d == model) what
    else check ((d - model).abs ≤ 1e-12 * scale) what

/-- The entries of `y`: `-0.0` and `0.0` among numbers, so that `-0.0` outside the pattern must stay. -/
def yValue (seed k : Nat) : Float64 :=
  match prng (seed + 11 * k) / 2 ^ 7 % 4 with
  | 0 => -0.0
  | 1 => 0.0
  | 2 => k.toFloat - 3.5
  | _ => -1e8 + k.toFloat

/-- `x.axpy a y` against the model (`a * v + y[idx]` on the pattern, `y` elsewhere), bit for bit, and
the `y` that is still used afterwards unchanged: no write into a shared tensor. -/
def checkAxpy (a : Float64) (n nnz bound spread seed : Nat) (hb : 0 < bound) : IO Unit := do
  let indices := IndexArray.ofFn (n := nnz) bound (fun k => position bound spread seed k.1)
    (fun _ => Nat.mod_lt _ hb)
  let w := width indices
  check (w == expectedWidth bound) s!"axpy: index width {w}, bound {bound}"
  let values : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => finite seed k.1
  let y : Tensor Float64 (Fin n) := Tensor.ofFn fun i => yValue (seed + 5) i.1
  match SparseVector.mk? (I := Fin n) indices values with
  | none => throw (IO.userError s!"SparseVector test failed: mk? rejects (n = {n}, nnz = {nnz})")
  | some x =>
    let pairs := (List.range nnz).map fun k => (position bound spread seed k, finite seed k)
    let base := Array.ofFn fun i : Fin n => yValue (seed + 5) i.1
    let model := pairs.foldl (fun (arr : Array Float64) (q, v) => arr.set! q (a * v + arr[q]!)) base
    let r := x.axpy a y
    for q in [0:n] do
      if h : q < n then
        check ((r[(⟨q, h⟩ : Fin n)]).toBits == model[q]!.toBits)
          s!"axpy {a} at {q} (n = {n}, nnz = {nnz}, width {w}): {r[(⟨q, h⟩ : Fin n)]}, expected {model[q]!}"
    -- `y` is still used here, so the call had to copy it
    for q in [0:n] do
      if h : q < n then
        check ((y[(⟨q, h⟩ : Fin n)]).toBits == base[q]!.toBits)
          s!"axpy changed a shared y at {q} (n = {n}, nnz = {nnz}, width {w})"
    -- an exclusive `y`
    let r2 := x.axpy a (Tensor.ofFn fun i : Fin n => yValue (seed + 5) i.1)
    for q in [0:n] do
      if h : q < n then
        check ((r2[(⟨q, h⟩ : Fin n)]).toBits == model[q]!.toBits)
          s!"axpy {a} (exclusive y) at {q} (n = {n}, nnz = {nnz}, width {w})"

/-- `toDense (x + y)` for two vectors with different patterns against the model: one-sided entries are
copied, two-sided ones added. -/
def checkAdd (n nnz bound spread seed : Nat) (hb : 0 < bound) : IO Unit := do
  let mk (sd : Nat) : IO (SparseVector Float64 (Fin n) × List (Nat × Float64)) := do
    let indices := IndexArray.ofFn (n := nnz) bound (fun k => position bound spread sd k.1)
      (fun _ => Nat.mod_lt _ hb)
    check (width indices == expectedWidth bound) s!"add: index width, bound {bound}"
    let values : Tensor Float64 (Fin nnz) := Tensor.ofFn fun k => finite sd k.1
    match SparseVector.mk? (I := Fin n) indices values with
    | none => throw (IO.userError s!"SparseVector test failed: mk? rejects (n = {n}, nnz = {nnz})")
    | some x => return (x, (List.range nnz).map fun k => (position bound spread sd k, finite sd k))
  let (x, px) ← mk seed
  let (y, py) ← mk (seed + 3)
  let model := py.foldl (fun (arr : Array Float64) (q, v) => arr.set! q (arr[q]! + v))
    (px.foldl (fun (arr : Array Float64) (q, v) => arr.set! q v) (Array.replicate n 0.0))
  checkDense s!"toDense (x + y) (n = {n}, nnz = {nnz})" n (SparseVector.toDense (x + y)) model
  check ((x + y).nnz ≤ x.nnz + y.nnz && x.nnz ≤ (x + y).nnz) "add: nnz of the union"
  -- the merge that runs (`unionImpl`) is the formula of `union`
  check (x.pattern.union y.pattern ==
      SparseVector.Pattern.filter n fun k => decide (k.1 ∈ x.pattern) || decide (k.1 ∈ y.pattern))
    s!"union is its formula (n = {n}, nnz = {nnz})"

def run : IO Unit := do
  for n in [1, 7, 300] do
    for nnz in [0, 1, 3, n] do
      if nnz ≤ n then
        for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
          if hb : 0 < bound then
            let spread := if nnz = 0 then 1 else n / nnz
            check1 n nnz bound spread (n + nnz) hb
            checkDot smallInt true n nnz bound spread (n + nnz) hb
            checkDot unit false n nnz bound spread (n + nnz) hb
            checkAdd n nnz bound spread (n + nnz) hb
            for a in [0.0, -1.0, 2.5, 1.0 / 0.0] do
              checkAxpy a n nnz bound spread (n + nnz) hb
          else throw (IO.userError "bound")

end NumLean.Tests.SparseVectorOps
