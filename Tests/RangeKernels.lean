module

public import NumLean
public meta import NumLean

/-! The range kernels `Tensor.axpyRange`, `xpayRange` and `scalRange`
(`NumLean/Data/Tensor/RangeKernels.lean`) at `Float^[n]`: the compiled results (the stride-1 loops
of `Impl/RangeKernels.lean`) against the specification, a `Tensor.ofFn` with the entry formula,
compared exactly (`==`).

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

def run : IO Unit := do
  for n in [0, 1, 2, 7, 16, 33] do
    for (lo, hi) in [(0, 0), (n, n), (0, n), (1, n - 1), (2, n), (0, n / 2), (n / 3, 2 * n / 3),
        (5, 2), (n, 0), (3, 1)] do
      if h : hi ≤ n then
        runRange n lo hi h
  IO.println "range kernels tests passed"

end NumLean.Tests.RangeKernels
