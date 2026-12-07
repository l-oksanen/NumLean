/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Storage.UnsafeStorage
public import Tests.Storage.IndexArrayRun
public import Tests.Tensor.GatherRun

@[expose] public section

/-! Run-time tests of `Tensor.scatterAdd dst map src` through a `LookupMap`: the three storages of the table (32-bit,
64-bit and `Nat`, all three running the kernel `Tensor.Internal.scatterAddKernel`, which must apply:
`kernelApplies`), random positions with repeats (a table of `300` entries into `1` or `7` positions), and `Float64`
and `Complex64` entries (with `-0.0`, a NaN payload and arbitrary bit patterns), against the ordered reference: for
`k = 0, 1, …` in order, `dst[map[k]] := dst[map[k]] + src[k]`, compared bit for bit. And an `ℝ` example of the
order-independent law `Tensor.Lemmas.getElem_scatterAdd`. -/

namespace NumLean.Tests.ScatterAdd

open NumLean.Tests.IndexArray NumLean.Tests.Gather

/-- The ordered reference: the entries of `dst` with `src[k]` added at `map[k]`, for `k = 0, 1, …` in order. -/
def reference {X : Type} [Add X] {m n : Nat} (dst : Array X) (map : Tensor.LookupMap m n) (src : Fin m → X) :
    Array X := Id.run do
  let mut a := dst
  for h : k in [0:m] do
    have hk : k < m := Membership.get_elem_helper h rfl
    let p := (map.get ⟨k, hk⟩).1
    if hp : p < a.size then
      a := a.set p (a[p] + src ⟨k, hk⟩)
  return a

/-- The scatter-add kernel on the store of the table, read through `unsafeStorage`: `some`, that is, the kernel
applies and `scatterAdd` does not run its formula. -/
unsafe def kernelApplies {m n : Nat} (dst : Tensor Float64 (Fin n)) (map : Tensor.LookupMap m n)
    (src : Tensor Float64 (Fin m)) : Bool :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage map.table fun s hs =>
    (Tensor.Internal.scatterAddKernel s hs dst src lcProof).isSome

/-- `Complex64` entries from the bits of two `Float64` entries. -/
def cvalue (seed k : Nat) : Complex64 := ⟨value seed k, value (seed + 5) (k + 3)⟩

unsafe def checkScatterAdd (m n bound seed : Nat) (hn : 0 < n) (hb : n ≤ bound) : IO Unit := do
  let ⟨idx, h⟩ := indices m n bound seed hn hb
  let w := width idx
  check (w == expectedWidth bound) s!"scatterAdd table width {w}, bound {bound}"
  let map : Tensor.LookupMap m n := ⟨idx, h⟩
  -- `Float64`
  let dst : Tensor Float64 (Fin n) := Tensor.ofFn fun i => value (seed + 1) i.1
  let src : Tensor Float64 (Fin m) := Tensor.ofFn fun k => value seed k.1
  check (kernelApplies dst map src) s!"scatterAddKernel applies (m = {m}, n = {n}, width {w})"
  let ys := dst.scatterAdd map src
  let want := reference (Array.ofFn fun i : Fin n => dst[i]) map fun k => src[k]
  for i in [0:n] do
    if hi : i < n then
      check ((ys[(⟨i, hi⟩ : Fin n)]).toBits == want[i]!.toBits)
        s!"scatterAdd Float64 at {i} (m = {m}, n = {n}, width {w})"
  -- `Complex64`
  let cdst : Tensor Complex64 (Fin n) := Tensor.ofFn fun i => cvalue (seed + 1) i.1
  let csrc : Tensor Complex64 (Fin m) := Tensor.ofFn fun k => cvalue seed k.1
  let cys := cdst.scatterAdd map csrc
  let cwant := reference (Array.ofFn fun i : Fin n => cdst[i]) map fun k => csrc[k]
  for i in [0:n] do
    if hi : i < n then
      let y := cys[(⟨i, hi⟩ : Fin n)]
      let z := cwant[i]!
      check (y.re.toBits == z.re.toBits && y.im.toBits == z.im.toBits)
        s!"scatterAdd Complex64 at {i} (m = {m}, n = {n}, width {w})"

unsafe def run : IO Unit := do
  for m in [0, 1, 300] do
    for n in [1, 7, 300] do
      for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
        if hb : n ≤ bound then
          if hn : 0 < n then checkScatterAdd m n bound (m + n + 3) hn hb else throw (IO.userError "n")
        else throw (IO.userError "bound")

/-- The public law at `ℝ`: entry `i` is `dst[i]` plus the sum of the entries of `src` sent to `i`. -/
example (dst : ℝ^[3]) (map : Tensor.LookupMap 4 3) (src : ℝ^[4]) (i : Fin 3) :
    (dst.scatterAdd map src)[i] = dst[i] + ∑ k : Fin 4 with map.get k = i, src[k] :=
  Tensor.Lemmas.getElem_scatterAdd dst map src i

end NumLean.Tests.ScatterAdd
