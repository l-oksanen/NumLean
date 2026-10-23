module

public import NumLean
public meta import NumLean

/-! The range kernels `Tensor.axpyRange`, `xpayRange` and `scalRange`
(`NumLean/Data/Tensor/RangeKernels.lean`) at `Float^[n]`: the compiled results (the stride-1 loops
of `Impl/RangeKernels.lean`) against the specification, a `Tensor.ofFn` with the entry formula,
compared exactly (`==`).

The reductions `dotRange`, `normSqRange`, `weightedDotRange` and `norm2Range` at `Float` and at
`Complex64` (conjugation of `x`) against the left fold from `0` over `rangeIndices`, compared by
the bits of the result.

The fused `residualUpdateRange` at `Float`: the updated residual against `r - a * Ad` on the range,
the two sums against `weightedDotRange`/`normSqRange` of it and against the fold written out, and
the residual against `axpyRange (-a)`, with `r` exclusive, shared (used afterwards) and the same
object as `Ad`.

Ranges: empty (`lo = hi`), full, interior, a range ending at `n`, and `lo > hi` (empty, with
`hi ≤ n`). The output is exclusive (a fresh tensor, threaded through the calls) or shared (still
used afterwards, or the same object as the input `x`): a shared output is copied once and the
original, and every input, stays unchanged. -/

@[expose] public section

namespace NumLean.Tests.RangeKernels

open NumLean Tensor

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"range kernel test failed: {name}"

def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mk (n seed : Nat) : Float^[n] :=
  Tensor.ofFn fun i => rand seed i.val

/-- The entries as an array, to compare and to keep a copy. -/
def entries {n : Nat} (t : Float^[n]) : Array Float :=
  Array.ofFn fun i : Fin n => t[i]

/-- The tensor with these entries. -/
def ofArr (n : Nat) (xs : Array Float) : Float^[n] :=
  Tensor.ofFn fun i => xs[i.val]!

def specAxpy {n : Nat} (a : Float) (x y : Float^[n]) (lo hi : Nat) : Array Float :=
  Array.ofFn fun i : Fin n => if lo ≤ i.val ∧ i.val < hi then y[i] + a * x[i] else y[i]

def specXpay {n : Nat} (a : Float) (x y : Float^[n]) (lo hi : Nat) : Array Float :=
  Array.ofFn fun i : Fin n => if lo ≤ i.val ∧ i.val < hi then x[i] + a * y[i] else y[i]

def specScal {n : Nat} (a : Float) (x : Float^[n]) (lo hi : Nat) : Array Float :=
  Array.ofFn fun i : Fin n => if lo ≤ i.val ∧ i.val < hi then a * x[i] else x[i]

/-- All kernels on one range, with an exclusive and with a shared output. The tensors are built
by `fresh`, which reads the seed from a reference, so that two of them are never one shared value
(the compiler cannot merge them). -/
def runRange (n lo hi : Nat) (h : hi ≤ n) : IO Unit := do
  let label := s!"n={n} [{lo},{hi})"
  let a : Float := rand 7 n + 1.5
  let seed ← IO.mkRef 2
  let fresh : IO (Float^[n]) := do return mk n (← seed.get)
  let x ← fresh
  let x0 := entries x
  let y0 := entries (← fresh)
  -- exclusive output: a fresh tensor, used only by the call
  check s!"{label} axpy exclusive" <|
    entries (axpyRange a x (← fresh) lo hi h) == specAxpy a x (← fresh) lo hi
  check s!"{label} xpay exclusive" <|
    entries (xpayRange a x (← fresh) lo hi h) == specXpay a x (← fresh) lo hi
  check s!"{label} scal exclusive" <|
    entries (scalRange a (← fresh) lo hi h) == specScal a (← fresh) lo hi
  -- shared output: `y` is used again after the calls
  let y ← fresh
  let r1 := axpyRange a x y lo hi h
  let r2 := xpayRange a x y lo hi h
  let r3 := scalRange a y lo hi h
  check s!"{label} axpy shared" <| entries r1 == specAxpy a x (← fresh) lo hi
  check s!"{label} xpay shared" <| entries r2 == specXpay a x (← fresh) lo hi
  check s!"{label} scal shared" <| entries r3 == specScal a (← fresh) lo hi
  check s!"{label} shared output unchanged" <| entries y == y0
  check s!"{label} input unchanged" <| entries x == x0
  -- the same object as input and output
  seed.set 3
  let z ← fresh
  let z0 := entries z
  let s1 := axpyRange a z z lo hi h
  let s2 := xpayRange a z z lo hi h
  check s!"{label} axpy x := y" <| entries s1 == specAxpy a (← fresh) (← fresh) lo hi
  check s!"{label} xpay x := y" <| entries s2 == specXpay a (← fresh) (← fresh) lo hi
  check s!"{label} aliased input unchanged" <| entries z == z0
  -- threading the output through the calls (in place after the first copy)
  seed.set 2
  let t := scalRange a (xpayRange a x (axpyRange a x (← fresh) lo hi h) lo hi h) lo hi h
  let e1 := specAxpy a x (← fresh) lo hi
  let e2 := specXpay a x (ofArr n e1) lo hi
  let e3 := specScal a (ofArr n e2) lo hi
  check s!"{label} threaded" <| entries t == e3

/-! ### Reductions -/

def mkC (n seed : Nat) : Complex64^[n] :=
  Tensor.ofFn fun i => ⟨rand seed (2 * i.val), rand seed (2 * i.val + 1)⟩

def bitsEqF (a b : Float) : Bool := a.toBits == b.toBits

def bitsEqC (a b : Complex64) : Bool := bitsEqF a.re b.re && bitsEqF a.im b.im

section Reductions

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]

/-- The three reductions on one range, against the fold specification, by `eq`. -/
def runReduce (label : String) (eq : K → K → Bool) (mk : (n seed : Nat) → Tensor K (Fin n))
    (n lo hi : Nat) (h : hi ≤ n) : IO Unit := do
  let label := s!"{label} n={n} [{lo},{hi})"
  let x := mk n 1
  let y := mk n 2
  let w := mk n 3
  let idx := rangeIndices n lo hi
  check s!"{label} dot" <| eq (dotRange x y lo hi h)
    (idx.foldl (fun acc i => acc + star x[i] * y[i]) 0)
  check s!"{label} dot self" <| eq (dotRange x x lo hi h)
    (idx.foldl (fun acc i => acc + star x[i] * x[i]) 0)
  check s!"{label} normSq" <| eq (normSqRange x lo hi h)
    (idx.foldl (fun acc i => acc + star x[i] * x[i]) 0)
  check s!"{label} weighted dot" <| eq (weightedDotRange w x y lo hi h)
    (idx.foldl (fun acc i => acc + (star x[i] * y[i]) * w[i]) 0)
  check s!"{label} rangeIndices" <|
    idx.map (·.val) == (List.range n).filter fun i => lo ≤ i && i < hi

end Reductions

def runReduceAll (n lo hi : Nat) (h : hi ≤ n) : IO Unit := do
  runReduce "Float" bitsEqF mk n lo hi h
  runReduce "Complex64" bitsEqC mkC n lo hi h
  let x := mk n 1
  check s!"Float norm2 n={n} [{lo},{hi})" <| bitsEqF (norm2Range (R := Float) x lo hi h)
    (ROps.sqrt (RCOps.re ((rangeIndices n lo hi).foldl (fun acc i => acc + star x[i] * x[i])
      (0 : Float))))
  let z := mkC n 1
  check s!"Complex64 norm2 n={n} [{lo},{hi})" <| bitsEqF (norm2Range (R := Float) z lo hi h)
    (ROps.sqrt (RCOps.re ((rangeIndices n lo hi).foldl (fun acc i => acc + star z[i] * z[i])
      (0 : Complex64))))

/-! ### Fused residual update -/

def runResidual (n lo hi : Nat) (h : hi ≤ n) : IO Unit := do
  let label := s!"residual n={n} [{lo},{hi})"
  let a : Float := rand 11 n + 1.5
  let seed ← IO.mkRef 1
  let fresh : IO (Float^[n]) := do return mk n (← seed.get)
  seed.set 1
  let Ad ← fresh
  let Ad0 := entries Ad
  seed.set 3
  let w ← fresh
  seed.set 2
  let r0 := entries (← fresh)
  -- the specification, written out
  let rSpec : Float^[n] := Tensor.ofFn fun i : Fin n =>
    if lo ≤ i.val ∧ i.val < hi then (r0[i.val]! - a * Ad[i]) else r0[i.val]!
  let idx := rangeIndices n lo hi
  let s1 := idx.foldl (fun acc i => acc + (star rSpec[i] * rSpec[i]) * w[i]) 0
  let s2 := idx.foldl (fun acc i => acc + star rSpec[i] * rSpec[i]) 0
  -- r exclusive
  let u := residualUpdateRange a Ad w (← fresh) lo hi h
  check s!"{label} r" <| entries u.r == entries rSpec
  check s!"{label} weightedNormSq" <| bitsEqF u.weightedNormSq s1
  check s!"{label} normSq" <| bitsEqF u.normSq s2
  check s!"{label} weightedNormSq = weightedDotRange" <|
    bitsEqF u.weightedNormSq (weightedDotRange w u.r u.r lo hi h)
  check s!"{label} normSq = normSqRange" <| bitsEqF u.normSq (normSqRange u.r lo hi h)
  check s!"{label} r = axpyRange (-a)" <|
    entries u.r == entries (axpyRange (-a) Ad (← fresh) lo hi h)
  -- r shared: used again afterwards
  let r ← fresh
  let v := residualUpdateRange a Ad w r lo hi h
  check s!"{label} shared r" <| entries v.r == entries rSpec
  check s!"{label} shared sums" <|
    bitsEqF v.weightedNormSq s1 && bitsEqF v.normSq s2
  check s!"{label} shared r unchanged" <| entries r == r0
  check s!"{label} Ad unchanged" <| entries Ad == Ad0
  -- r is also Ad
  seed.set 1
  let z ← fresh
  let z0 := entries z
  let q := residualUpdateRange a z w z lo hi h
  let qSpec : Float^[n] := Tensor.ofFn fun i : Fin n =>
    if lo ≤ i.val ∧ i.val < hi then (z0[i.val]! - a * z0[i.val]!) else z0[i.val]!
  check s!"{label} r = Ad" <| entries q.r == entries qSpec
  check s!"{label} r = Ad unchanged" <| entries z == z0

def run : IO Unit := do
  for n in [0, 1, 2, 7, 16, 33] do
    for (lo, hi) in [(0, 0), (n, n), (0, n), (1, n - 1), (2, n), (0, n / 2), (n / 3, 2 * n / 3),
        (5, 2), (n, 0), (3, 1)] do
      if h : hi ≤ n then
        runRange n lo hi h
        runReduceAll n lo hi h
        runResidual n lo hi h
  IO.println "range kernels tests passed"

end NumLean.Tests.RangeKernels
