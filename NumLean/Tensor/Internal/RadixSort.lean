module

public import NumLean.Storage.IndexInteger
public import NumLean.Tensor.IndirectLemmas
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas

/-!
# The radix sort kernel: a stable sort permutation by `bucket?` passes

`radixSortAt? s hs bound` is a stable sort permutation of the `n` entries of an index store `s`, all below
`bound`: the `LookupMap n n` whose table maps a sorted position to a source position, so that the entries read
along it are non-decreasing and equal entries keep their source order. It is written once over
`[IndexInteger ι]`, so it sorts the entries of the three storages of an `IndexArray`
(`radixSortStorage`). `Tensor.radixSort?` (`NumLean/Tensor/RadixSort.lean`) is the case of 64-bit keys, and the meaning of this
definition is `Tensor.Internal.radixSortAt?_spec` (`Internal/RadixSortSpec.lean`).

Every pass is one call of the stable bucket sort `Tensor.bucket?` (`Tensor/Indirect.lean`) on
a `Buffer UInt64` of digit keys, so that the certificate of `Bucketed` (a permutation, sorted, stable) is
checked by `bucket?`'s linear check once per pass; the kernel does not call the pieces of `bucket?`
(`bucketCounts`, `bucketOffsets`, `bucketCursors`, `bucketMaps`) itself.

* **One pass** when `bound ≤ max (2 * n) (2 ^ 16)`: the digit of an entry is the entry, and the pass
  has `bound` buckets.
* **Several passes** otherwise (an LSD radix sort): `b`-bit digits, `b = ⌈L / P⌉` for the bit length
  `L` of `bound - 1` and `P = ⌈L / b₀⌉` passes, `b₀ = log2 n` clamped to `8 ≤ b₀ ≤ 16`. Pass `t` sorts by
  the digit `(x >>> (b * t)) &&& (2 ^ b - 1)`; the last pass takes `x >>> (b * (P - 1))` unmasked, with
  `((bound - 1) >>> (b * (P - 1))) + 1` buckets. Each pass is stable, so after the last one the order is
  that of the entries, ties in source order.

A pass builds the digit keys of the entries in source order (`IndexInteger.map`), gathers them into the
current order with `Tensor.gather` through the current permutation, runs `bucket?`, and
composes the permutations with `Tensor.LookupMap.comp`.

The digits are exact for every storage: below `bound ≤ USize.size` they are computed on `toUSize`
(words), above it on `toNat` (`Nat` shifts), so entries of the `Nat` storage above `2 ^ 64` sort too.

The kernel returns `none` (the caller runs the formula) where `n` does not fit a `USize` or below
`2 ^ 63`, or where a `bucket?` rejects its keys: no theorem says that `bucket?` accepts keys in range,
and an entry not below `bound` can produce a digit out of range. Whenever it returns `some`, the result
is a permutation of `0, …, n - 1` (each pass is a certified permutation); it is a stable sort
permutation when the entries are below `bound`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Internal

open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι] {n : Nat}

/-- The digits `(s[k] >>> shift) &&& mask` of the entries of `s`, in source order, computed on the
`USize` of the entries (`toUSize`): exact for the entries below `USize.size`. -/
@[specialize] def wordDigits (s : IndexInteger.Store ι) (shift mask : USize) : Buffer UInt64 :=
  IndexInteger.map (κ := UInt64) s fun x => ((IndexInteger.toUSize x >>> shift) &&& mask).toUInt64

/-- The digits `(s[k] >>> shift) &&& mask` of the entries of `s`, in source order, computed on the
`Nat` values of the entries (`toNat`): exact for every entry. -/
@[specialize] def natDigits (s : IndexInteger.Store ι) (shift mask : Nat) : Buffer UInt64 :=
  IndexInteger.map (κ := UInt64) s fun x => ((IndexInteger.toNat x >>> shift) &&& mask).toUInt64

/-- The digit keys of pass `pass` of `passes` with `bits`-bit digits, in source order: masked to
`bits` bits except in the last pass. `word`: the entries are below `USize.size`, the digits are computed
on words. -/
@[specialize] def passDigits (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (word : Bool) (bits passes pass : Nat) :
    { keys : Buffer UInt64 // keys.size = n } :=
  let shift := bits * pass
  let top := pass + 1 = passes
  if word then
    let mask : USize := if top then (USize.size - 1).toUSize else ((1 <<< bits) - 1).toUSize
    ⟨wordDigits s shift.toUSize mask, (IndexInteger.size_map (κ := UInt64) s _).trans hs⟩
  else
    let mask : Nat := if top then 2 ^ 64 - 1 else (1 <<< bits) - 1
    ⟨natDigits s shift mask, (IndexInteger.size_map (κ := UInt64) s _).trans hs⟩

/-- The number of buckets of pass `pass` of `passes` with `bits`-bit digits, for the entries below
`bound`: `2 ^ bits`, or in the last pass the number of values of the unmasked top digit. -/
def passBuckets (bound bits passes pass : Nat) : Nat :=
  if pass + 1 = passes then ((bound - 1) >>> (bits * pass)) + 1 else 1 <<< bits

/-- The stable bucket order of `keys` as a lookup map, through `bucket?` (`none` where it
rejects the keys). -/
def bucketPass (keys : Buffer UInt64) (hk : keys.size = n) (nBuckets : Nat) :
    Option (LookupMap n n) :=
  match bucket? nBuckets keys with
  | some bucketed => some { table := bucketed.permutation, valid := hk ▸ bucketed.sourceMap.valid }
  | none => none

/-- The passes `pass, pass + 1, …` (`fuel` of them) of the radix sort, `perm` being the order after the
earlier passes: the digit keys gathered into the current order, one `bucket?`, and the composition. -/
@[specialize] def radixLoop (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (word : Bool) (bound bits passes : Nat)
    (pass fuel : Nat) (perm : LookupMap n n) : Option (LookupMap n n) :=
  match fuel with
  | 0 => some perm
  | fuel + 1 =>
    let digits := passDigits s hs word bits passes pass
    let keys := Tensor.gather (⟨digits.1, by simp [ArrayType.size, digits.2]⟩ :
      Tensor UInt64 (Fin n)) perm
    match bucketPass keys.data (by simpa [ArrayType.size] using keys.size_data)
        (passBuckets bound bits passes pass) with
    | some step => radixLoop s hs word bound bits passes (pass + 1) fuel (perm.comp step)
    | none => none

/-- The bit length of the entries below `bound`: that of `bound - 1`, `0` for `bound ≤ 1`. -/
def boundBits (bound : Nat) : Nat := if bound ≤ 1 then 0 else (bound - 1).log2 + 1

/-- The digit width and the number of passes for `n` entries below `bound`: one pass when
`bound ≤ max (2 * n) (2 ^ 16)`, otherwise `P = ⌈L / b₀⌉` passes of `⌈L / P⌉` bits, with `L` the bit length
of the entries and `b₀ = log2 n` clamped to `8 ≤ b₀ ≤ 16`. -/
def sortPlan (n bound : Nat) : Nat × Nat :=
  let L := boundBits bound
  if bound ≤ max (2 * n) (2 ^ 16) then (L, 1)
  else
    let b₀ := min 16 (max 8 n.log2)
    let passes := (L + b₀ - 1) / b₀
    ((L + passes - 1) / passes, passes)

/-- A stable sort permutation of the `n` entries of `s` (`hs`), all below `bound`: sorted position ↦
source position, as a `LookupMap n n` (a `Buffer UInt64` of length `n`). One `bucket?` pass when `bound`
is small next to `n`, an LSD radix sort of `bucket?` passes otherwise (see the module docstring); each
pass calls `bucket?` itself. `none` where `n` does not fit a `USize` or below `2 ^ 63`, or where a pass is
rejected; the caller then runs the formula. Never panics. -/
@[specialize] def radixSortAt? (s : IndexInteger.Store ι) (hs : IndexInteger.size s = n) (bound : Nat) :
    Option (LookupMap n n) :=
  if n < USize.size ∧ n < 2 ^ 63 then
    let plan := sortPlan n bound
    let bits := plan.1
    let passes := plan.2
    let word := decide (bound ≤ USize.size)
    let digits := passDigits s hs word bits passes 0
    match bucketPass digits.1 digits.2 (passBuckets bound bits passes 0) with
    | some first => radixLoop s hs word bound bits passes 1 (passes - 1) first
    | none => none
  else none

/-- `radixSortAt?` on the entries of the storage `a`: one match on the storage, then the kernel. -/
@[inline] def radixSortStorage (a : IndexArray.Storage n) (bound : Nat) :
    Option (LookupMap n n) :=
  match a with
  | .u32 data h => radixSortAt? (ι := UInt32) data h bound
  | .u64 data h => radixSortAt? (ι := UInt64) data h bound
  | .nat data h => radixSortAt? (ι := Nat) data h bound

end Tensor.Internal

end NumLean
