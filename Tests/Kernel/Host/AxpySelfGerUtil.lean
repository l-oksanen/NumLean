module

public import NumLean

/-!
# Layouts and timing helpers of the tests of `axpySelfD` and `gerD`

For `Tests/Kernel/Host/AxpySelfGerRun.lean` (the compiled operations against the interpreter) and
`Tests/Kernel/Host/AxpySelfGerBench.lean` (their timings):

* layouts of one tensor with disjoint ranges and their proofs: two contiguous pieces (`contiguous_disjoint`,
  `halves_disjoint`), the entries at even and at odd positions (`evenOdd_disjoint`), two blocks of a row-major
  matrix (`block`, `block_injective`, `blocks_disjoint`);
* a strided layout of a matrix inside a larger row-major matrix (`stridedMat`, `stridedMat_injective`);
* `timeLoop`, `itersFor`, `showNs`, `showG`, `mk`: the timing helpers of `Tests/Kernel/Host/Bench.lean` (that
  file has a `main`, so a program with a `main` of its own cannot import it).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.SelfGer

open NumLean NumLean.Tensor

/-- Two contiguous pieces of a tensor, the second after the first, do not meet. -/
theorem contiguous_disjoint {len len' n : Nat} (o o' : Nat) (h : o + len ≤ n) (h' : o' + len' ≤ n)
    (hd : o + len ≤ o') :
    Disjoint (Layout.contiguous1D (len := len) (n := n) o h).range
      (Layout.contiguous1D (len := len') (n := n) o' h').range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have he := congrArg HTuple.toScalar hj
  have hi : i.val.toScalar < len := by simpa using i.isLt
  simp only [FinHTupleMap.Lemmas.eval_contiguous1D] at he
  simp at he
  omega

/-- The two halves of a tensor do not meet. -/
theorem halves_disjoint (n : Nat) :
    Disjoint (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)).range
      (Layout.contiguous1D (len := n) (n := 2 * n) n (by omega)).range :=
  contiguous_disjoint 0 n _ _ (by omega)

/-- The entries at even positions and the entries at odd positions do not meet. -/
theorem evenOdd_disjoint (n : Nat) :
    Disjoint (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 0 2 (by omega)).range
      (FinHTupleMap.strided1D (len := n) (n := 2 * n + 1) 1 2 (by omega)).range := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have he := congrArg HTuple.toScalar hj
  simp only [FinHTupleMap.Lemmas.eval_strided1D] at he
  simp at he
  omega

/-- The block of `r x c` entries at the row `r0` and the column `c0` of a row-major matrix `Rr x C`: a layout of
two axes that are not chained (the launch keeps two axes when `c < C`). -/
def block (Rr C r c r0 c0 : Nat) (hr : r0 + r ≤ Rr) (hc : c0 + c ≤ C) : Layout h(r, c) h((h(Rr, C)).numel) :=
  (FinHTupleMap.rowMajorMap h(Rr, C)).comp
    ((Layout.contiguous1D (len := r) r0 hr).pair (Layout.contiguous1D (len := c) c0 hc))

/-- A block layout is injective. -/
theorem block_injective (Rr C r c r0 c0 : Nat) (hr : r0 + r ≤ Rr) (hc : c0 + c ≤ C) :
    (block Rr C r c r0 c0 hr hc).Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (FinHTupleMap.Lemmas.injective_contiguous1D _ _)
      (FinHTupleMap.Lemmas.injective_contiguous1D _ _))

/-- Two blocks of rows that do not meet do not meet. -/
theorem blocks_disjoint (Rr C r c r0 c0 r1 c1 : Nat) (hr : r0 + r ≤ Rr) (hc : c0 + c ≤ C) (hr1 : r1 + r ≤ Rr)
    (hc1 : c1 + c ≤ C) (hd : r0 + r ≤ r1) :
    Disjoint (block Rr C r c r0 c0 hr hc).range (block Rr C r c r1 c1 hr1 hc1).range :=
  FinHTupleMap.Lemmas.disjoint_range_comp_of_injective
    (FinHTupleMap.Lemmas.disjoint_range_pair_left (contiguous_disjoint r0 r1 hr hr1 hd))
    (FinHTupleMap.Lemmas.injective_rowMajorMap _)

/-- The matrix `I x J` at the rows `ro, ro + ri, …` and the columns `co, co + ci, …` of a row-major matrix
`Rr x C`: a strided layout of a matrix. -/
def stridedMat (Rr C I J ro ri co ci : Nat) (hr : ro + I * ri ≤ Rr ∧ ri ≠ 0) (hc : co + J * ci ≤ C ∧ ci ≠ 0) :
    Layout (h(I).prod h(J)) h((h(Rr, C)).numel) :=
  (FinHTupleMap.rowMajorMap h(Rr, C)).comp
    ((FinHTupleMap.strided1D (len := I) ro ri hr).pair (FinHTupleMap.strided1D (len := J) co ci hc))

/-- A strided layout of a matrix is injective. -/
theorem stridedMat_injective (Rr C I J ro ri co ci : Nat) (hr : ro + I * ri ≤ Rr ∧ ri ≠ 0)
    (hc : co + J * ci ≤ C ∧ ci ≠ 0) : (stridedMat Rr C I J ro ri co ci hr hc).Injective :=
  FinHTupleMap.Lemmas.injective_comp _ _ (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    (FinHTupleMap.Lemmas.injective_of_pair (FinHTupleMap.Lemmas.injective_strided1D _ _ _)
      (FinHTupleMap.Lemmas.injective_strided1D _ _ _))

/-! ### Timing helpers -/

/-- The time of `iters` runs of `f` from `init`, in nanoseconds per run: the best of `reps` measurements. -/
@[specialize] def timeLoop {α : Type} (reps iters : Nat) (init : α) (f : α → α) (sink : α → Float) :
    IO (Float × Float) := do
  let mut best : Float := 1e30
  let mut acc : Float := 0
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    let mut x := init
    for _ in [0:iters] do
      x := f x
    acc := acc + sink x
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, acc)

/-- The number of calls of a measurement for a problem of `work` scalar operations. -/
def itersFor (work : Nat) : Nat := max 1 (min 200000 (20000000 / max 1 work))

/-- A rate with two decimals. -/
def showG (x : Float) : String :=
  let n := (x * 100).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- A time in a readable unit. -/
def showNs (t : Float) : String :=
  let f (x : Float) : String :=
    let n := (x * 100).round.toUInt64.toNat
    s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"
  if t < 1e3 then s!"{f t} ns" else if t < 1e6 then s!"{f (t / 1e3)} us" else s!"{f (t / 1e6)} ms"

/-- Data in `[-2, 2]`. -/
@[specialize] def mk {R Rs : Type} [ROps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (ofFloat : Float → R)
    (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

end NumLean.Tests.KernelLang.Host.SelfGer
