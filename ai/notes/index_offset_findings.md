# Machine-word offsets for tensor indexing (2026-11-18)

Branch `perf/index-offset`, on `master` `6ed62af`. The brief is
`~/Documents/NumLeanAD-perf/ai/notes/numlean_index_offset_brief.md`: a read or write at a product index
(`A[i, j]` on `Float64^[m, n]`) cost about 6 times a raw `USize` loop, because the row-major offset ran in
boxed `Nat`.

## Design

* `IndexType` has two new fields with defaults, `toUSize : I → USize` and `sizeUSize : USize`, with the laws
  `toUSize i = (toFin i).1.toUSize` and `sizeUSize = n.toUSize`. The laws have **no size hypothesis**:
  `Nat.toUSize` is a ring homomorphism, so the product instance `toUSize (a, b) = toUSize b + sizeUSize J *
  toUSize a` satisfies them for every size. Existing instances compile unchanged (the defaults go through
  `toFin`); the product instance and `ofEquiv` override.
* `HasFlatRepr` has `uget`/`uset` at a `USize` offset and `nXUSize`, with defaults through `get`/`set`; the
  scalar instance uses `ArrayType.uget`/`uset`. Composite elements (`nX > 1`: products, derived structures)
  still take the default.
* The size assumption is one declaration, `fitsWord n` (`NumLean/Storage/HasFlatRepr.lean`): logically
  `decide (n < USize.size)`, at run time the constant `true` (`implemented_by`). `Tensor.getImpl`/`setImpl`
  are `if h : fitsWord (nI * nX) then <USize path> else <Nat specification>`, proved equal to `get`/`set`
  and attached by `@[csimp]`. The index arithmetic is verified; what is trusted is that a storage in memory
  has fewer than `USize.size` scalars. The branch leaves no trace in the IR.
* A raw `Int64` index of `Fin n` becomes a `Nat` by `int64ToNatMasked` (the sign bit masked off, proved equal
  on `0 ≤ i.toInt`). Without the mask the big-number branch of `lean_uint64_to_nat` stays in the loop and the
  C compiler keeps the loop's accumulator on the stack: the `Idx64` read stayed at 6 times raw although its
  offset was already in `USize`.

No statement about `get`, `set`, `getElem` or `setElem` changed; `lake build NumLeanAll Tests` and `lake test`
pass. `Tests/IR/IdxIR.lean` (b) now pins one `USize.mul` and one `USize.add` and no `Nat` arithmetic.

## Loops: a machine counter for `Nat` ranges

After the offset change the read was no longer the cost of a `Fin` loop; the boxed `Nat` counter was.

* `foldRcoNativeLoop` and the arity loops `forAllInRcoNativeMProd{2..6}Loop` have run-time bodies
  (`foldRcoNativeLoopImpl`, `…LoopImpl`, attached by proved `@[csimp]`), built on `foldRcoNativeCore` and
  `forAllInRcoNativeMProd{n}Core`, which take the two bounds and no range object. Before, the specialised
  loops kept `xs` as an argument that is never read and every loop entry allocated it (one object for a
  `Nat` range, three for an `Int64` range). Removing the allocation did not change the timings below by
  itself.
* `RcoNativeStep` has defaulted fields for an optional **machine prefix**: `hasFast`, `fastLower`,
  `fastUpper`, `ofFast`, `fastRest`, `fastDone`, with the laws `RcoNativeFastLaws` (the loop from `i` visits
  `ofFast i j` for the `UInt64` counters `j` of `[fastLower, fastUpper)` in order, then goes on from
  `fastRest`). `foldRcoNativeLoop_eq_fast` proves the split for any instance; the run-time body runs the
  prefix with `foldRcoNativeCore` at `UInt64`, then the ordinary loop unless `fastDone`.
* Only the `Nat` instance sets it: the prefix is `[lo, min hi (2^63 - 1))` on a `UInt64` counter, the element
  `RcoNatFast.maskNat j` (top bit masked, so the C compiler sees a scalar `Nat`), the `Nat` tail empty unless
  `hi ≥ 2^63`. Nothing is trusted. The bound is tested with `hi >>> 63 = 0`: the literal `2^63 - 1` as a
  `Nat` is parsed from a string (`lean_cstr_to_nat`) on every loop entry (kmeans went to 14 times raw).
* No term changed: `for_all`/`for_all_fast` elaborate to the same instances and loops, so
  `foldRcoNativeLoop_eq_foldl` and downstream rewrite sets are untouched. Code size: the 3-deep `Fin` nest of
  case C has 25 specialised loop functions, 11 before.

## Timings

`Benchmarks/FinIndexBench.lean` (`finIndexBench`), AMD Ryzen 9 9950X3D, `taskset -c 2`, ns per element, every
case bit-identical to the raw loop. **Not a quiet-rule measurement**: the load average was 2 to 11 (Xorg held
another core, builds had just finished; the machine was over 90 % idle). Runs agreed within a few percent on
the tensor rows. The raw rows of C and E moved between builds (C 0.31 to 0.53, E 0.54 to 0.68), so compare
ns, not ratios. Repeat on a quiet machine before quoting.

| case | raw | before | offsets only | offsets and loops |
|---|---:|---:|---:|---:|
| A 1D sum, `Fin` loop | 0.36 | 0.55 | 0.54 | 0.36 |
| A 1D sum, `Idx64` loop | 0.36 | 0.36 | 0.36 | 0.36 |
| B 2D sum, `Fin` loops | 0.36 | 2.16 | 0.59 | 0.36 |
| B 2D sum, `Idx64` loops | 0.36 | 2.16 | 0.37 | 0.37 |
| C kmeans distance, `Fin` loops | 0.31–0.53 | 1.90 | 1.14 | 0.48 |
| C kmeans distance, `Idx64` loops | 0.31–0.53 | 2.31 | 0.59 | 0.59 |
| D `ofFn` over `Fin m × Fin n` | 1.14 | 2.46 | 2.23 | 2.24 |
| E 2D write, `Fin` loops | 0.54–0.68 | 1.27 | 0.88 | 0.45 |
| E 2D write, `Idx64` loops | 0.54–0.68 | 1.41 | 0.57 | 0.57 |

`prodIndexBenchmark` after the changes: `x[(i, j)]` 0.81 ns per access (its flat `FloatArray` row 1.16), the
nested `x[(i, j, k)]` 3.36 (flat 3.39). No "before" run of it was taken on this machine.

## What is left

* **`Idx64` loops are now slower than `Fin` loops in short nests** (C: 0.59 against 0.48). The `Idx64`
  binder converts its bounds through `Int` on every loop entry (`IdxOf.rcoInt64`); not looked at further.
* **`Tensor.ofFn` over a product (D)**: unchanged, `fromFin` divides per entry; needs an ordered iteration
  on `IndexType`.
* **`Idx lo hi` tensors**: `Idx.instIndexType` takes the default `toUSize` (through `toFin`, `Int`
  arithmetic), as before.
* **Elements wider than a scalar**: `uget`/`uset` overrides for the product and derived `HasFlatRepr`
  instances.
