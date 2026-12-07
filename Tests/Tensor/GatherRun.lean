/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import Tests.Storage.UnsafeStorage
public import NumLean
public import Tests.Storage.IndexArrayRun

@[expose] public section

/-! Run-time tests of `Tensor.gather` through a `LookupMap`: the three storages of the table (all three run the gather
kernel, `Tensor.Internal.gatherKernel`, which must apply: `kernelApplies`), random indices with repeats, `Float64`
entries and entries with two components (`Float64 × Float64`), against the model `xs[idx[k]]`, bit for bit; and
`LookupMap.comp` on the nine pairs of storages, against the entry-wise composition. -/

namespace NumLean.Tests.Gather

open NumLean.Tests.IndexArray

/-- Pairs of `Float64` are stored in a `Buffer Float64`, two components per entry. -/
instance : HasDefaultFlatRepr (Float64 × Float64) (Buffer Float64) where

/-- The entries of the source: `-0.0`, a NaN with a payload, and arbitrary bit patterns. -/
def value (seed k : Nat) : Float64 :=
  match prng (seed + 13 * k) / 2 ^ 7 % 4 with
  | 0 => -0.0
  | 1 => Float.ofBits 0x7ff8000000000123
  | 2 => k.toFloat + 0.5
  | _ => Float.ofBits (prng (seed + k)).toUInt64

/-- The index array of `m` random entries below `n` with the storage chosen by `bound ≥ n`, and its
proof of boundedness. -/
def indices (m n bound seed : Nat) (hn : 0 < n) (hb : n ≤ bound) :
    { idx : IndexArray m // idx.Bounded n } :=
  let f : Fin m → Nat := fun k => prng (seed + 31 * k.1) / 2 ^ 9 % n
  have hf : ∀ k, f k < bound := fun k => Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) hb
  ⟨IndexArray.ofFn bound f hf, fun k => by
    rw [IndexArray.Lemmas.getElem_ofFn]; exact Nat.mod_lt _ hn⟩

/-- The gather kernel on the store of `idx`, read through `unsafeStorage` (the bound of the entries is not
visible to the logic there): `some`, that is, the kernel applies and `gather` does not run its formula. -/
unsafe def kernelApplies {m n : Nat} (xs : Tensor Float64 (Fin n)) (idx : IndexArray m) : Bool :=
  NumLean.Tests.UnsafeStorage.unsafeWithStorage idx fun s hs =>
    (Tensor.Internal.gatherKernel s hs lcProof 1 xs.data xs.size_data lcProof).isSome

unsafe def checkGather (m n bound seed : Nat) (hn : 0 < n) (hb : n ≤ bound) : IO Unit := do
  let ⟨idx, h⟩ := indices m n bound seed hn hb
  let w := width idx
  check (w == expectedWidth bound) s!"gather index width {w}, bound {bound}"
  let map : Tensor.LookupMap m n := ⟨idx, h⟩
  -- `Float64`
  let xs : Tensor Float64 (Fin n) := Tensor.ofFn fun i => value seed i.1
  let ys := xs.gather map
  check (kernelApplies xs idx) s!"gatherKernel applies (m = {m}, n = {n}, width {w})"
  for k in [0:m] do
    if hk : k < m then
      let want := xs[(⟨idx[(⟨k, hk⟩ : Fin m)], h ⟨k, hk⟩⟩ : Fin n)]
      check ((ys[(⟨k, hk⟩ : Fin m)]).toBits == want.toBits)
        s!"gather Float64 at {k} (m = {m}, n = {n}, width {w})"
  -- two components
  let ps : Tensor (Float64 × Float64) (Fin n) := Tensor.ofFn fun i => (value seed i.1, value (seed + 7) i.1)
  let qs := ps.gather map
  for k in [0:m] do
    if hk : k < m then
      let want := ps[(⟨idx[(⟨k, hk⟩ : Fin m)], h ⟨k, hk⟩⟩ : Fin n)]
      let got := qs[(⟨k, hk⟩ : Fin m)]
      check (got.1.toBits == want.1.toBits && got.2.toBits == want.2.toBits)
        s!"gather pairs at {k} (m = {m}, n = {n}, width {w})"

/-- `LookupMap.mk?`: `some` with the entries of the table when they are below `n`, `none` when one is not. -/
def checkChecked : IO Unit := do
  let xs : Tensor Float64 (Fin 5) := Tensor.ofFn fun i => 10 * i.1.toFloat
  match Tensor.LookupMap.mk? 5 (IndexArray.ofArray #[4, 0, 2] : IndexArray 3) with
  | some map =>
    let ys := xs.gather map
    check (ys[(0 : Fin 3)] == 40 && ys[(1 : Fin 3)] == 0 && ys[(2 : Fin 3)] == 20) "mk? some"
  | none => throw (IO.userError "IndexArray test failed: mk? returned none")
  check (Tensor.LookupMap.mk? 5 (IndexArray.ofArray #[4, 5, 2] : IndexArray 3)).isNone "mk? none"

/-- `LookupMap.comp` of an outer table of `m` entries below `k` stored for `outerBound` and an inner table of `l`
entries below `m` stored for `innerBound`: entry `i` of the composition is the outer entry at the inner entry, and
the storage of the result is that of the outer table. -/
def checkComp (l m k outerBound innerBound seed : Nat) (hm : 0 < m) (hk : 0 < k) (hbo : k ≤ outerBound)
    (hbi : m ≤ innerBound) : IO Unit := do
  let ⟨outer, ho⟩ := indices m k outerBound seed hk hbo
  let ⟨inner, hi⟩ := indices l m innerBound (seed + 5) hm hbi
  let comp := (⟨outer, ho⟩ : Tensor.LookupMap m k).comp ⟨inner, hi⟩
  let what := s!"comp (l = {l}, m = {m}, k = {k}, outer {outerBound}, inner {innerBound})"
  check (width comp.table == width outer) s!"{what}: width {width comp.table}"
  for i in [0:l] do
    if hl : i < l then
      let want := outer[(⟨inner[(⟨i, hl⟩ : Fin l)], hi ⟨i, hl⟩⟩ : Fin m)]
      check (comp.table[(⟨i, hl⟩ : Fin l)] == want) s!"{what}: entry {i}"

unsafe def run : IO Unit := do
  checkChecked
  for m in [0, 1, 300] do
    for n in [1, 7, 300] do
      for bound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
        if hb : n ≤ bound then
          if hn : 0 < n then checkGather m n bound (m + n) hn hb else throw (IO.userError "n")
        else throw (IO.userError "bound")
  for l in [0, 1, 300] do
    for m in [1, 7, 300] do
      for k in [1, 7, 300] do
        for outerBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
          for innerBound in [2 ^ 31, 2 ^ 40, 2 ^ 70] do
            if hm : 0 < m then
              if hk : 0 < k then
                if hbo : k ≤ outerBound then
                  if hbi : m ≤ innerBound then
                    checkComp l m k outerBound innerBound (l + m + k) hm hk hbo hbi
                  else throw (IO.userError "bound")
                else throw (IO.userError "bound")
              else throw (IO.userError "k")
            else throw (IO.userError "m")

end NumLean.Tests.Gather
