module

public import NumLean
public meta import NumLean

/-! SciLeanAMR's range operations (axpy, xpay, scal, dot and squared norm on `[lo, hi)` of a
`Float^[n]`) done with slice views, `x[lo:hi]&`, and the existing `TensorRingOps` operations; no
range kernel exists for this.

Each operation is written twice:
* through the `View` operators, where they exist: `(y[lo:hi]& + x[lo:hi]&).data` (axpy with
  `a = 1`), `(a • y[lo:hi]& + x[lo:hi]&).data` (xpay), `(a • x[lo:hi]&).data` (scal), `View.dot`
  (dot and squared norm);
* directly through `TensorRingOps` on the slices' rank-1 layouts: `tensorAxpy a x xl y yl hy`,
  `tensorScal a x xl hx`, `tensorDot x xl y yl`; xpay is `tensorScal a` on the `y` slice followed
  by `tensorAxpy 1` of the `x` slice (two passes, there is no fused xpay).

Both are compared with a hand-written tail-recursive `USize` loop over `Tensor.uget`/`Tensor.uset`
that does the same arithmetic in the same order (`y[i] + a * x[i]`; `a * y[i] + 1 * x[i]`, which
is `x[i] + a * y[i]` bit for bit; `a * x[i]`; the sum from `0.0` upward in `i`), by `Float.toBits`
on the whole result, which includes the entries outside the range (unchanged, also checked
against the input). The inputs are shared (used again afterwards) and must stay unchanged.

Ranges at `Float^[n]`, `n ∈ {0, 1, 2, 7, 16, 33}`, read at run time (`lo ≤ hi`, `hi ≤ n` are
hypotheses of the functions below, which the `omega` of the slice elaborator uses): empty, full,
interior, ending at `n`. -/

@[expose] public section

namespace NumLean.Tests.SliceRangeOps

set_option backward.do.legacy false

open NumLean Tensor

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do
    throw <| IO.userError s!"slice range ops test failed: {name}"

def rand (seed i : Nat) : Float :=
  let h := (seed * 2654435761 + i * 40503 + 12345) * 2246822519 % 1000003
  h.toFloat / 500001.5 - 1.0

def mk (n seed : Nat) : Float^[n] :=
  Tensor.ofFn fun i => rand seed i.val

/-- The bits of the entries, to compare exactly and to keep a copy. -/
def bits {n : Nat} (t : Float^[n]) : Array UInt64 :=
  Array.ofFn fun i : Fin n => t[i].toBits

/-! ### Hand-written loops -/

/-- The `USize` bound `hi` and its proof. -/
def bound (n hi : Nat) (h : hi ≤ n) : { stop : USize // stop.toNat ≤ n } :=
  ⟨hi.toUSize, by
    simp only [Nat.toUSize]
    exact Nat.le_trans (Nat.mod_le _ _) h⟩

partial def axpyLoop {n : Nat} (a : Float) (x : Float^[n]) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : Float^[n]) : Float^[n] :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    axpyLoop a x stop hs (i + 1) (z.uset i (z.uget i hi + a * x.uget i hi) hi)
  else z

partial def xpayLoop {n : Nat} (a : Float) (x : Float^[n]) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : Float^[n]) : Float^[n] :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    xpayLoop a x stop hs (i + 1) (z.uset i (x.uget i hi + a * z.uget i hi) hi)
  else z

partial def scalLoop {n : Nat} (a : Float) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : Float^[n]) : Float^[n] :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    scalLoop a stop hs (i + 1) (z.uset i (a * z.uget i hi) hi)
  else z

partial def dotLoop {n : Nat} (x y : Float^[n]) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (acc : Float) : Float :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    dotLoop x y stop hs (i + 1) (acc + x.uget i hi * y.uget i hi)
  else acc

/-! ### Slice forms -/

/-- `y[lo:hi] += x[lo:hi]` (axpy with `a = 1`) through the `View` operator. -/
def axpyView (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (x y : Float^[n]) : Float^[n] :=
  (y[lo:hi]& + x[lo:hi]&).data

/-- `y[lo:hi] := x[lo:hi] + a * y[lo:hi]` through the `View` operators. -/
def xpayView (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (a : Float) (x y : Float^[n]) :
    Float^[n] :=
  (a • y[lo:hi]& + x[lo:hi]&).data

/-- `x[lo:hi] := a * x[lo:hi]` through the `View` operator. -/
def scalView (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (a : Float) (x : Float^[n]) :
    Float^[n] :=
  (a • x[lo:hi]&).data

/-- `∑ i ∈ [lo, hi), x[i] * y[i]` through `View.dot`. -/
def dotView (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (x y : Float^[n]) : Float :=
  View.dot (x[lo:hi]& : View Float (Fin (hi - lo)) (Fin n))
    (y[lo:hi]& : View Float (Fin (hi - lo)) (Fin n))

/-- `∑ i ∈ [lo, hi), x[i] * x[i]` through `View.dot`. -/
def normSqView (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (x : Float^[n]) : Float :=
  dotView n lo hi hlo hhi x x

/-- `y[lo:hi] += a * x[lo:hi]` through `tensorAxpy` on the layouts of the slices. -/
def axpyDirect (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (a : Float) (x y : Float^[n]) :
    Float^[n] :=
  TensorRingOps.tensorAxpy a x (x[lo:hi]&).layout y (y[lo:hi]&).layout (y[lo:hi]&).injective

/-- `y[lo:hi] := x[lo:hi] + a * y[lo:hi]`: `tensorScal a` on the `y` slice, then `tensorAxpy 1`. -/
def xpayDirect (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (a : Float) (x y : Float^[n]) :
    Float^[n] :=
  TensorRingOps.tensorAxpy 1.0 x (x[lo:hi]&).layout
    (TensorRingOps.tensorScal a y (y[lo:hi]&).layout (y[lo:hi]&).injective)
    (y[lo:hi]&).layout (y[lo:hi]&).injective

/-- `x[lo:hi] := a * x[lo:hi]` through `tensorScal`. -/
def scalDirect (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (a : Float) (x : Float^[n]) :
    Float^[n] :=
  TensorRingOps.tensorScal a x (x[lo:hi]&).layout (x[lo:hi]&).injective

/-- `∑ i ∈ [lo, hi), x[i] * y[i]` through `tensorDot`. -/
def dotDirect (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (x y : Float^[n]) : Float :=
  TensorRingOps.tensorDot x (x[lo:hi]&).layout y (y[lo:hi]&).layout

/-- `∑ i ∈ [lo, hi), x[i] * x[i]` through `tensorDot`. -/
def normSqDirect (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) (x : Float^[n]) : Float :=
  dotDirect n lo hi hlo hhi x x

/-! ### The checks -/

/-- Entries outside `[lo, hi)` are those of `old`. -/
def outsideEq {n : Nat} (lo hi : Nat) (got old : Array UInt64) : Bool :=
  (List.range n).all fun i => (lo ≤ i && i < hi) || got[i]! == old[i]!

/-- All operations on one range. -/
def runRange (n lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ n) : IO Unit := do
  let label := s!"n={n} [{lo},{hi})"
  let a : Float := rand 7 n + 1.5
  -- the seeds are read from a reference so that two tensors are never one shared value
  let seed ← IO.mkRef 0
  let fresh (s : Nat) : IO (Float^[n]) := do
    seed.set s
    return mk n (← seed.get)
  let x ← fresh 1
  let y ← fresh 2
  let x0 := bits x
  let y0 := bits y
  let b := bound n hi hhi
  let lo' := lo.toUSize
  let ok (name : String) (got ref old : Array UInt64) : IO Unit := do
    check s!"{label} {name}" (got == ref)
    check s!"{label} {name} outside" (outsideEq (n := n) lo hi got old)
  -- axpy with `a = 1` (the `View` operator) and with `a`; `y` and `x` stay unchanged
  let axpy1 := bits (axpyLoop 1.0 x b.1 b.2 lo' (← fresh 2))
  let axpyA := bits (axpyLoop a x b.1 b.2 lo' (← fresh 2))
  ok "axpy view" (bits (axpyView n lo hi hlo hhi x y)) axpy1 y0
  ok "axpy direct" (bits (axpyDirect n lo hi hlo hhi a x y)) axpyA y0
  ok "axpy direct a = 1" (bits (axpyDirect n lo hi hlo hhi 1.0 x y)) axpy1 y0
  -- xpay
  let xpay := bits (xpayLoop a x b.1 b.2 lo' (← fresh 2))
  ok "xpay view" (bits (xpayView n lo hi hlo hhi a x y)) xpay y0
  ok "xpay direct" (bits (xpayDirect n lo hi hlo hhi a x y)) xpay y0
  -- scal
  let scal := bits (scalLoop a b.1 b.2 lo' (← fresh 1))
  ok "scal view" (bits (scalView n lo hi hlo hhi a x)) scal x0
  ok "scal direct" (bits (scalDirect n lo hi hlo hhi a x)) scal x0
  -- reductions
  let d := dotLoop x y b.1 b.2 lo' 0.0
  let q := dotLoop x x b.1 b.2 lo' 0.0
  check s!"{label} dot view" ((dotView n lo hi hlo hhi x y).toBits == d.toBits)
  check s!"{label} dot direct" ((dotDirect n lo hi hlo hhi x y).toBits == d.toBits)
  check s!"{label} normSq view" ((normSqView n lo hi hlo hhi x).toBits == q.toBits)
  check s!"{label} normSq direct" ((normSqDirect n lo hi hlo hhi x).toBits == q.toBits)
  -- the shared inputs are unchanged
  check s!"{label} x unchanged" (bits x == x0)
  check s!"{label} y unchanged" (bits y == y0)
  -- threading the output through the calls (in place after the first copy)
  let t := scalDirect n lo hi hlo hhi a
    (xpayDirect n lo hi hlo hhi a x (axpyView n lo hi hlo hhi x (← fresh 2)))
  let tRef := scalLoop a b.1 b.2 lo'
    (xpayLoop a x b.1 b.2 lo' (axpyLoop 1.0 x b.1 b.2 lo' (← fresh 2)))
  check s!"{label} threaded" (bits t == bits tRef)
  check s!"{label} x unchanged by threading" (bits x == x0)

/-- The ranges of `n` are read at run time. -/
def run : IO Unit := do
  for n in [0, 1, 2, 7, 16, 33] do
    for (lo, hi) in [(n / 2, n / 2), (0, n), (n / 3, 2 * n / 3), (n / 2, n), (n, n), (0, 0)] do
      if h : lo ≤ hi ∧ hi ≤ n then
        runRange n lo hi h.1 h.2
      else
        throw <| IO.userError s!"slice range ops test: bad range [{lo},{hi}) of {n}"
  IO.println "slice range ops tests passed"

end NumLean.Tests.SliceRangeOps
