module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util
public meta import Tests.Kernel.Run.Stores
public import Tests.Kernel.Run.Stores
public import Tests.Kernel.Lib.Examples.Update
public meta import Tests.Kernel.Lib.Examples.Update

/-!
# Updates in place through strided layouts

`axpyS`, `scalS`, `mulS`, `axpySelfS`, `gemvS` and `gerS` (`Lib/Update.lean`, `Tests/Kernel/Lib/Examples/Update.lean`)
through `StoreKernel.runInPlace`, with their proofs of independence and of `StoreKernel.InPlace`: the reference
semantics on host tensors (the interpreter) against the same update written as a loop in plain Lean, bit for bit,
for strides and offsets that leave entries untouched.

Changed from the source: `StoreKernel.runInPlace` takes all the inputs (the updated buffer `y` is the first one)
and the position of that buffer, and `StoreKernel.InPlace` is about loads, so its proofs take no hypothesis on
the strides. The device half (one launch that reads and writes the buffer of `y`, with no allocation) is in
NumLeanOpenCL's tests.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Update

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang
open NumLean.Tests.KernelLang.Examples

def same (a b : Array Float32) : Bool := a.size == b.size && (a.toList.zip b.toList).all fun (u, v) => u.toBits == v.toBits

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- `y[yo + i ys] := a x[xo + i xs] + y[yo + i ys]` for `i < n`, in place. -/
def axpyT {m k : Nat} (a : R) (xo xs yo ys : Int) (hys : ys ≠ 0) (n : Nat) (x : R^[k]) (y : R^[m]) : R^[m] :=
  axpyS.runInPlace (a, (xo, (xs, (yo, (ys, ()))))) (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) (n : Grid) .here
    (Update.Lemmas.axpyS_independent a xo xs yo ys hys _ _ n m) (Update.Lemmas.axpyS_inPlace a xo xs yo ys _ _ n m)

/-- `y[yo + i ys] := a y[yo + i ys]` for `i < n`, in place. -/
def scalT {m : Nat} (a : R) (yo ys : Int) (hys : ys ≠ 0) (n : Nat) (y : R^[m]) : R^[m] :=
  scalS.runInPlace (a, (yo, (ys, ()))) (AnyBuf.ofTensor y, ()) (n : Grid) .here
    (Update.Lemmas.scalS_independent a yo ys hys _ n m) (Update.Lemmas.scalS_inPlace a yo ys _ n m)

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] in
/-- `mulS` is independent when the stride of the destination is not zero. (The library has this for `axpyS`,
`scalS`, `axpySelfS`, `gemvS`; the one for `mulS` was in the source's `Lib/UpdateLemmas.lean` and is not in
`NumLean/Kernel/Lib/Internal/Update.lean`.) -/
theorem mulS_independent (xo xs yo ys : Int) (hys : ys ≠ 0) (y x : BufView R .real) (n m : Nat) :
    mulS.Independent (R := R) (xo, (xs, (yo, (ys, ())))) (y, (x, ())) n m := by
  refine StoreKernel.Lemmas.independent_of_inj _ _ _ _ _ fun i s i' s' _ hs _ hs' _ he => ?_
  rw [Update.Lemmas.mulS_countAt] at hs hs'
  rw [Update.Lemmas.mulS_destAt, Update.Lemmas.mulS_destAt] at he
  exact ⟨Update.Lemmas.affine_inj hys he, by omega⟩

/-- `y[yo + i ys] := y[yo + i ys] x[xo + i xs]` for `i < n`, in place. -/
def mulT {m k : Nat} (xo xs yo ys : Int) (hys : ys ≠ 0) (n : Nat) (x : R^[k]) (y : R^[m]) : R^[m] :=
  mulS.runInPlace (xo, (xs, (yo, (ys, ())))) (AnyBuf.ofTensor y, (AnyBuf.ofTensor x, ())) (n : Grid) .here
    (mulS_independent xo xs yo ys hys _ _ n m) (Update.Lemmas.mulS_inPlace xo xs yo ys _ _ n m)

/-- `d[dt + i ts] := a d[so + i ss] + d[dt + i ts]` for `i < n`, in place: the sources are no destinations. -/
def axpySelfT {m : Nat} (a : R) (so ss dt ts : Int) (hts : ts ≠ 0) (n : Nat) (d : R^[m])
    (hdisj : ∀ i i' : Nat, i < n → i' < n → so + (i : Int) * ss ≠ dt + (i' : Int) * ts) : R^[m] :=
  axpySelfS.runInPlace (a, (so, (ss, (dt, (ts, ()))))) (AnyBuf.ofTensor d, ()) (n : Grid) .here
    (Update.Lemmas.axpySelfS_independent a so ss dt ts hts _ n m)
    (Update.Lemmas.axpySelfS_inPlace a so ss dt ts _ n m hdisj)

/-- `y[yo + i ys] := alpha (A x)[i] + beta y[yo + i ys]` for the `n` rows of a row-major `n x K` matrix, in place. -/
def gemvT {m k : Nat} (alpha beta : R) (n K : Nat) (yo ys : Int) (hys : ys ≠ 0) (A : R^[n * K]) (x : R^[k])
    (y : R^[m]) : R^[m] :=
  gemvS.runInPlace (alpha, (beta, ((K : Int), (0, ((K : Int), (1, (0, (1, (yo, (ys, ()))))))))))
    (AnyBuf.ofTensor y, (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ()))) (n : Grid) .here
    (Update.Lemmas.gemvS_independent alpha beta K 0 K 1 0 1 yo ys hys _ _ _ n m)
    (Update.Lemmas.gemvS_inPlace alpha beta K 0 K 1 0 1 yo ys _ _ _ n m)

/-- `A := alpha x yᵀ + A` for a row-major `I x J` matrix, in place. -/
def gerT {I J : Nat} (alpha : R) (x : R^[I]) (y : R^[J]) (A : R^[I * J]) : R^[I * J] :=
  gerS.runInPlace (alpha, ((J : Int), (0, (1, (0, (1, (0, ((J : Int), (1, ())))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ()))) ((I * J : Nat) : Grid) .here
    (Update.Lemmas.gerS_independent alpha J 0 1 0 1 0 J 1 _ _ _ (I * J) (I * J)
      fun g g' _ _ h => Update.Lemmas.gerDest_rowMajor_inj J g g' h)
    (Update.Lemmas.gerS_inPlace alpha J 0 1 0 1 0 J 1 _ _ _ ((I * J : Nat) : Grid) (I * J))

end

def run : IO Unit := do
  let m := 300
  let yh : Float32^[m] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 13 + 5) % 23) * 0.25 - 2
  let xh : Float32^[m] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 31 + 7) % 29) * 0.125 - 1.5
  let ya := yh.data.toArray
  let xa := xh.data.toArray
  let a : Float32 := 0.75
  -- axpy: 90 entries, `x` from 7 with stride 3, `y` from 2 with stride 2
  let n := 90
  let ref := (List.range n).foldl (fun (r : Array Float32) i => r.set! (2 + i * 2) (Float32.fma a xa[7 + i * 3]! ya[2 + i * 2]!)) ya
  let h1 : Float32^[m] := axpyT a 7 3 2 2 (by decide) n xh yh
  check (same h1.data.toArray ref) "Update: axpyS: the semantics differs from the loop"
  -- the operand is not changed by an update of another value
  check (same yh.data.toArray ya) "Update: axpyS: the operand changed"
  -- scal: every entry (stride 1), and a strided part with a negative stride
  let ref2 := (List.range m).foldl (fun (r : Array Float32) i => r.set! i (a * ya[i]!)) ya
  check (same (scalT a 0 1 (by decide) m yh : Float32^[m]).data.toArray ref2) "Update: scalS: the semantics differs from the loop"
  let ref3 := (List.range 50).foldl (fun (r : Array Float32) i => r.set! (299 - i * 5) (a * ya[299 - i * 5]!)) ya
  check (same (scalT a 299 (-5) (by decide) 50 yh : Float32^[m]).data.toArray ref3)
    "Update: scalS, negative stride: the semantics differs from the loop"
  -- mul
  let ref4 := (List.range n).foldl (fun (r : Array Float32) i => r.set! (1 + i * 3) (ya[1 + i * 3]! * xa[i]!)) ya
  check (same (mulT 0 1 1 3 (by decide) n xh yh : Float32^[m]).data.toArray ref4) "Update: mulS: the semantics differs from the loop"
  -- axpySelf: the odd entries get `a` times the even ones
  let k := 150
  let ref5 := (List.range k).foldl (fun (r : Array Float32) i => r.set! (1 + i * 2) (Float32.fma a ya[i * 2]! ya[1 + i * 2]!)) ya
  have hdisj : ∀ i i' : Nat, i < k → i' < k → (0 : Int) + (i : Int) * 2 ≠ 1 + (i' : Int) * 2 := by intro i i' _ _; omega
  check (same (axpySelfT a 0 2 1 2 (by decide) k yh hdisj : Float32^[m]).data.toArray ref5) "Update: axpySelfS: the semantics differs from the loop"
  -- gemv in place: a 17 x 23 matrix, `y` with the stride 2 from 5; `y := 0.75 A x - 1.25 y`
  let (rI, rK) := (17, 23)
  let Ah : Float32^[rI * rK] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 31 + 3) % 29) * 0.125 - 1.5
  let Aa := Ah.data.toArray
  let b : Float32 := -1.25
  let ref6 := (List.range rI).foldl (fun (r : Array Float32) i =>
    let row := (List.range rK).foldl (fun acc k => Float32.fma Aa[i * rK + k]! xa[k]! acc) 0
    r.set! (5 + i * 2) (Float32.fma a row (b * ya[5 + i * 2]!))) ya
  check (same (gemvT a b rI rK 5 2 (by decide) Ah xh yh : Float32^[m]).data.toArray ref6) "Update: gemvS: the semantics differs from the loop"
  -- ger in place: `A := 0.75 u vᵀ + A`
  let uh : Float32^[rI] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 7 + 2) % 19) * 0.5 - 3
  let vh : Float32^[rK] := Tensor.ofFn fun i => Float32.ofNat ((i.val * 11 + 1) % 17) * 0.25 - 1
  let ua := uh.data.toArray
  let va := vh.data.toArray
  let ref7 : Array Float32 := Array.ofFn fun (p : Fin (rI * rK)) =>
    Float32.fma (a * ua[p.val / rK]!) va[p.val % rK]! Aa[p.val]!
  check (same (gerT a uh vh Ah : Float32^[rI * rK]).data.toArray ref7) "Update: gerS: the semantics differs from the loop"

#eval run

end NumLean.Tests.KernelLang.Update
