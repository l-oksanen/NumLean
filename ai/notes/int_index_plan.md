# Integer indices: `Idx lo hi`, machine-integer indices, `Int` raw indexing (2026-11-16)

Indexing in NumLean is based on `Nat`: `R^[n]` is `Tensor R (Fin n)` and a raw index is a `Nat` with `i < n`.
Numerical code does arithmetic on indices all the time, and `Nat` is the wrong type for it: `1 - 2 = 0`, `Fin`
addition is modular, there are no offset ranges (ghost cells, stencils centred at 0), and no unboxed index type
for hot loops and stored indices.

Direction (Tomáš, 2026-11-16): indices are integers.

* `Idx lo hi`: an `i : Int` with `lo ≤ i < hi`. An index type like `Fin n`, with any lower bound.
* `Idx32 lo hi`, `Idx64 lo hi`: the same index held in an `Int32`/`Int64`.
* `A[i, j]` works for `i j : Int64` (with bound proofs), for `i : Idx 0 m`, `j : Idx 0 n`, and for
  `i : Idx64 0 m`, `j : Idx64 0 n` (no proofs).

This plan adds all of that **next to** the `Fin`/`Nat` indexing, and measures what replacing `Fin n` by
`Idx 0 n` in `R^[n]` would cost. The replacement itself is not in this plan: it is a separate plan, written after
Tomáš reads the report of Phase 4. The report is `ai/notes/int_index_findings.md`; its recommendation (section 6) is to
replace partly: phases R1 to R7, the flip of `R^[n]` last (see the Phase 4 record).

Base: master `edd7fb8`. Never `lake update`, never `lake clean`, never build Mathlib.

## Decisions already taken

1. **`getElem` is strict.** `x[-1]` is the entry at index −1: it type checks only when the index type is
   `Idx lo hi` with `lo ≤ -1`. No wraparound, no Python-style negative indices, no branch on the sign of an index.
2. **Reverse access is `x[n - 1 - i]`** with integer arithmetic. Whether the slice form `x[:-1:]&[i]` compiles to
   the same code is measured in Phase 3 and reported; nothing is built on it.
3. **Numeral elaboration is not touched.** No change of default-instance priorities of `OfNat`. `x[0]` may
   elaborate with a `Nat` literal and `x[-1]` with an `Int` literal; both must work.
4. **`Fin n` and `Nat` indexing keep working unchanged in this plan.** No existing public statement changes.

5. **`Idx32 lo hi` and `Idx64 lo hi` have `Int` bounds.** A value is an `Idx lo hi` that fits the width; it indexes
   tensors over `Idx lo hi` (and over `Fin n` with `lo = 0`, `hi = n`) without a proof.

## Rules

1. **Additive.** Existing declarations keep their names, statements and instances, with one exception: the class
   `UntypedIndex` (Phase 2, owner decision of 2026-11-16: `idx'` became an input and `equiv` was replaced by the
   partial inverse `ofRaw`; approved for this class only, see the Phase 2 record). No downstream edits; SciLean,
   SciLeanFEM, SciLeanFMM, SciLeanAMR, NumLeanSparse and NumLeanOpenCL must build unchanged against the result
   (checked in Phase 4 by reading their uses of `UntypedIndex` and raw indexing, not by building them).
2. **Generic constructions.** One definition of the index types over the integer type where the code allows it;
   `Idx32`/`Idx64` do not get two copies of every lemma. No `abbrev` for callback or index types in APIs.
3. **Reuse before define.** Search NumLean, Mathlib (`Int`, `Finset.Ico`, `Int.toNat`, `Int64.toInt` lemmas) and
   core before adding a helper. `Scalar/Integers.lean` already has the packed integer arrays; `Index/Range.lean`
   and `Loop/` already have the range and loop machinery. Extend them, do not parallel them.
4. **Naming.** Standalone type names (`Idx`, `Idx32`, `Idx64`; the last two are notations for `IdxOf Int32 lo hi`,
   `IdxOf Int64 lo hi`), dot-notation operations (`Idx.toFin`, `IdxOf.toIdx`), no history words. Laws that hold
   universally stay in the definitions' lemma files; no new `Lawful*` class unless a non-lawful instance exists.
5. **Simp normal form (this plan).** Unchanged for `Fin`-indexed tensors: accessors simp to `x[i]` with `i : Nat`.
   For `Idx`-indexed tensors the normal form is `x[i]` with `i : Int`. A raw `Nat` index into an `Idx`-indexed
   tensor and a raw `Int` index into a `Fin`-indexed tensor are accepted and simp to the normal form of the
   tensor's index type. Never a simp lemma from `getElem` back to a typed accessor.
   The normal form concerns NumLean containers only (`Tensor`, `SmallTensor`, views, whatever indexes through
   `UntypedIndex`): the lemmas are stated on their `GetElem` instances. `Array`, `Vector`, `ByteArray` and Mathlib's
   `Matrix` keep their `Nat`/`Fin` indexing; no simp lemma of this plan rewrites an index of those types.
6. **Run-time representation.** `Idx32`/`Idx64` values are unboxed in compiled code and an access through them
   does not allocate; an IR test pins it (`ai/skills/lean-performance/codegen-checks.md`). `Idx` over `Int` is
   the specification-level type and may be boxed.
7. **Kernels, not flat loops.** Whole-array work stays in the tensor kernels (host/device split, batched calls).
   Element access by integer index is for code that is index arithmetic by nature (stencils, assembly,
   neighbour lookups, sparse patterns). The benchmark of Phase 3 measures the cost of the access, it does not
   recommend the style for dense algebra.
8. **Benchmark budget.** A stencil loop written with `Idx64`/`Int64` indices is within 1.10× of the same loop
   written with the fastest indexing NumLean has today, and the ratio to the C baseline (`Benchmarks/CBaseline`)
   is reported. A larger ratio is a finding to fix in the phase or to record with its cause, not to hide.
9. Float facts are not involved. No `sorry`, `axiom`, `native_decide`.
10. **Overflow is a hypothesis of the signature, not of the type** (owner decision, 2026-11-16). Nothing in the logic
    bounds a tensor size. A read like `x[i + 1]` or `x[n.toInt64 - 1 - i]` with machine-integer indices takes a
    hypothesis such as `n < 2^63` (`2^31` at `Int32`; the tensor's own size, e.g. `n + 2 < 2^63` for `Float^[n + 2]`)
    in the signature of the test, stencil or loop; the body has no proof term, `idx_bounds` uses the hypothesis. The
    bound is never put into `Idx32`/`Idx64`. Phase 3 loops supply it from their range-fits proof (`hfits`); it covers
    reads up to the end of the range, a read further past it (`x[i + 2]` on `Float^[n + 2]`) takes its own hypothesis.

## Phase 1: `Idx lo hi` [done]

The specification-level index type, as an index type of tensors.

- `NumLean/Index/Idx.lean`: `structure Idx (lo hi : Int)` with `val : Int`, `lo ≤ val`, `val < hi`. `DecidableEq`,
  order, `ToString`, coercion to `Int`, `Fintype`. Construction from an `Int` with proofs by `omega`-style
  `get_elem_tactic` obligations; `OfNat`/literal support where a bound proof can be found by `decide`/`omega`.
- `IndexType (Idx lo hi) (hi - lo).toNat` (`toFin i = (i - lo).toNat`), `TensorIndexType` at rank one, so
  `R^[Idx lo hi]` and products `R^[Idx (-1) (n + 1), Idx 0 m]` are tensors. Check that the instance index
  `(hi - lo).toNat` does not block `simp`/defeq the way `flatLength 2 1` did; for literal bounds and for
  `Idx 0 ↑n` the length must reduce to a numeral, respectively to `n`, by a simp lemma or a dedicated instance
  (decide which in the phase and record why).
- `Idx 0 ↑n ≃ Fin n` (`Idx.toFin`, `Fin.toIdx`), and the transfer of sums: `∑ i : Idx lo hi, f i` as
  `∑ k ∈ Finset.Ico lo hi, …` and as the `Fin` sum.
- Index arithmetic: `i + k`, `i - k`, `hi - 1 - i` (reverse) as functions `Idx lo hi → Idx lo' hi'` with the
  shifted bounds, plus the forms with a proof obligation (`⟨i.val + 1, _⟩`). No modular arithmetic.
- `UntypedIndex (Idx lo hi) Int (fun i => lo ≤ i ∧ i < hi)`, so `x[i]` works for `i : Int` with the bound proof
  found by `get_elem_tactic` (extend it with `omega` on the two bounds if it does not already close them).
- Tests (`Tests/Index/Idx.lean`): a 1D three-point stencil on `R^[Idx (-1) (n + 1)]` writing `R^[Idx 0 n]` with
  `x[i - 1]`, `x[i]`, `x[i + 1]` and no explicit proof terms; `x[-1]` accepted on `Idx (-1) n` and rejected on
  `Idx 0 n`; reverse `x[n - 1 - i]`; `getElem_ofFn`-style simp lemmas fire.

**Exit criterion:** the tests above build with no explicit bound proofs in the stencil bodies; `R^[Idx lo hi]`
supports the existing tensor API that is generic in the index type (construction `⊞`, `getElem`/`setElem`,
element-wise algebra, sums) without new instances per operation; nothing existing changed.

### Phase 1 record

Done (gate passed). Every item above is built and tested, or replaced by a decision recorded below (`OfNat`, the length); where the text of the phase differs, this record wins.

- **What exists.** `Index/Idx.lean` (tier 1): `Idx lo hi` with `CoeOut` to `Int`, `ToString`, `LE`/`LT`, `LinearOrder`,
  `Idx.ofInt` (bounds by `get_elem_tactic`), `Idx.toFin`, `Fin.toIdx`, `Idx.equivFin`, the raw arithmetic and
  `Idx.addInt`/`subInt`/`rev`. `Index/IdxLemmas.lean` (tier 2): the lemmas, the computable `Idx.instFintype`
  (`Fintype.ofEquiv` along `Idx.equivIco : Idx lo hi ≃ {k : Int // k ∈ Finset.Ico lo hi}`), `Idx.card_eq`
  (`Fintype.card (Idx lo hi) = (hi - lo).toNat`), and the sum transfers `Idx.sum_val_eq_sum_Ico`,
  `Idx.sum_eq_sum_Ico`, `Idx.sum_eq_sum_fin`. `Index/Instances/Idx.lean`: `Idx.instIndexType`,
  `Idx.instTensorIndexType`, `Idx.instRowMajor`, `Idx.instUntypedIndex`, with `toFin`/`fromFin` written out
  (simp lemmas `Idx.val_fromFin`, `Idx.indexType_toFin_val`; write `IndexType.toFin` in `namespace Idx`, where the
  bare `toFin` is `Idx.toFin`). `Tactic/IdxBounds.lean`: `idx_bounds`. `Tensor/BasicLemmas.lean` has a section `Idx`
  (it now imports `Index.Instances.Idx`, so everything downstream of it rebuilds). Tests: `Tests/Index/Idx.lean`.
- **No `OfNat (Idx lo hi)`.** An instance could only check its bound by a type-class argument that
  reduces `decide`, and type-class resolution does not evaluate it. Probe with
  `class IsTrue (b : Bool)` and `instance : IsTrue true`: `IsTrue (decide ((3 : Int) < 5))` is not
  found, and neither is `IsTrue (Nat.ble 3 5)` (both `failed to synthesize`). So literals are raw
  indices (`x[3]`, `x[-1]`) or `Idx.ofInt 3` with the bound found by `get_elem_tactic`.
- `Idx.lean` builds the `LinearOrder` from the `LE`, `LT`, decidability and derived `DecidableEq`
  instances (`toDecidableEq := inferInstance`), so the `DecidableEq` reached through `LinearOrder` is
  the derived one; `Tests/Index/Idx.lean` checks it with `with_reducible_and_instances rfl`. A new order on an
  index type must do the same, not use a `linearOrderOfVal`-style builder that leaves `toDecidableEq` to default.
- `toString` of an `Idx` cannot be tested with `decide` (`Nat.repr` does not reduce); the test uses
  `#eval` with `public meta import NumLean`.
- **Arithmetic is raw `Int`.** `i + k` and `i - k` (`k : Int` or `Nat`) are `Int`: the bounds of a typed
  `i + k` would depend on the value `k`, and `HAdd` cannot express that. There are two right operands because
  inside `x[·]` the index has no expected type, so the literal in `i + 1` elaborates as `Nat`, while `i + k` with
  `k : Int` uses the `Int` instance; with an `Int` leaf elsewhere, `binop%` coerces `i` through `CoeOut`
  (`n - 1 - i` with `n : Int` is `n - 1 - ↑i`). The typed shifts have names: `Idx.addInt : Idx lo hi → Idx (lo + k)
  (hi + k)`, `Idx.subInt`, `Idx.rev` (value `lo + hi - 1 - i`, `hi - 1 - i` at `lo = 0`). The forms with a proof
  obligation are `Idx.ofInt (i + 1)` and the anonymous constructor.
  Where the instances fire: `i + 1` (a numeral, no `Int` leaf) uses the `Nat` instance; `i + k` with an `Int`
  variable, or any sum or equation with an `Int` leaf, makes `binop%` coerce `i` (`↑i + k`) and the `Int` instance
  is reached only by `HAdd.hAdd i k`. For that reason the simp lemmas `Idx.hAdd_int` etc. state their left side with
  `HAdd.hAdd` (with `+` the statement would be `↑i + k = ↑i + k`), and the tests check the instances by `#check`
  output and by `rfl`/`simp only` on `HAdd.hAdd` terms, which fail if an instance is removed.
- **No default instance, no `Nat - Idx`.** The raw instances are not `@[default_instance]`: tried, it captures
  unrelated numerals and `(5 - 0 : Int).toNat` stops elaborating (a test keeps that `rfl`). `HSub Nat (Idx lo hi) Int`
  is not provided: `n - 1 - i` with `n : Nat` would compute `n - 1` in `Nat`; write `(n : Int) - 1 - i` or `i.rev`.
  No `+`/`-` between two `Idx`, and no modular operation.
- **The length stays `(hi - lo).toNat`.** `IndexType (Idx lo hi) (hi - lo).toNat` is the only instance: no
  dedicated `IndexType (Idx 0 ↑n) n`, no simp lemma on the length. Instance search accepts `5` for `(5 - 0).toNat`
  and for `(4 - (-1)).toNat`, and `n` for `(↑n - 0).toNat`, so `HasFlatRepr (Float^[Idx 0 n]) (Buffer Float) n`
  and `… (Float^[Idx 0 n, Idx 0 m]) … (n * m)` hold by `inferInstance`; a symbolic lower bound gives
  `((n : Int) + 1 - -1).toNat * m` (stated in `Tests/Index/Idx.lean`), which `simp` normalises with Mathlib's
  simp set. A dedicated `Idx 0 ↑n` instance would not be reducibly equal to the generic one
  (`((n : Int) - 0).toNat = n` is not `with_reducible rfl`), so every `Idx` lemma would need a second copy
  (rule 2). The entries of `Tensor.ofFn` and `x + y` at `Idx 0 ↑n`, at literal bounds and of a nested
  `Tensor (ℝ^[Idx 0 n]) (Idx 0 m)` are reached by `simp` (the `flatLength` scenario does not occur).
- Floats have no `getElem_add`/`getElem_smul` (no `LawfulRingOps Float64`), at `Fin n` as at `Idx`; the tests of
  those laws are at `ℝ`, the operations at `Float` only elaborate.
- Raw `x[k]`, `k : Int`: `UntypedIndex (Idx lo hi) Int (fun k => lo ≤ k ∧ k < hi)`; `x[-1]` is accepted on
  `Float^[Idx (-1) n]` with `n` symbolic and rejected on `Float^[Idx 0 n]`.
- **Bounds by `idx_bounds`** (`NumLean/Tactic/IdxBounds.lean`), the most recent `get_elem_tactic_extensible`
  rule (it imports `TBounds` and `GetTensorElem`, so it is tried before them). It fails at once when neither the
  target nor a local of type `Idx _ _` mentions `Idx` (the check is a scan for constants of the `Idx` namespace,
  before any `simp`/`omega`); otherwise `try simp only` with the arithmetic lemmas (which also reduces the tuple
  projections of product domains), the bounds `lo_le`/`lt_hi` of every `Idx` local and every `Idx.val e` of the
  target, and `omega`. Order matters: on `-1 ≤ i - 1 ∧ i - 1 < n + 1` `tbounds` fails only after its
  `ring_nf at *; nlinarith` fallback (about 770 in the unit of `maxHeartbeats`), while `idx_bounds` takes about
  120; a test pins `get_elem_tactic` on that goal under `maxHeartbeats 400`. No body of the stencil, reverse, `Idx.ofInt` or
  `setElem` tests has a proof term.
- **Indexing by an `Idx` of other bounds** is generic, through `Int`: `Idx.instGetElemOfInt` and
  `Idx.instSetElemOfInt` (low priority, `Index/Instances/Idx.lean`) give `GetElem coll (Idx lo hi)` from
  `GetElem coll Int` (domain `dom xs i.val`), like core's `Fin n` from `Nat`; simp lemmas
  `Idx.getElem_eq_getElem_val`, `Idx.setElem_eq_setElem_val`. A tensor's own index type keeps `Tensor`'s direct
  instance (tested: the simp lemma does not rewrite it, and `getElem_ofFn`, `getElem_add`, `getElem_set_eq` still
  fire). `x[i]` for `i : Idx 0 n` on `R^[Idx (-1) (n + 1)]` reads `x[i.val]`. Phase 2 may replace this generic
  instance by an `UntypedIndex (Idx lo hi) (Idx lo' hi')` once the raw type is an input.
- **Limitation: products with a typed component of other bounds.** `x[i, j]` with `i : Idx 0 n`, `j : Idx 0 m`
  into `R^[Idx (-1) (n + 1), Idx 0 m]` does not elaborate: the index `Idx 0 n × Idx 0 m` goes through the product
  `UntypedIndex`, whose raw type is an out-parameter (`Int × Int` is found, not `Idx 0 n × Idx 0 m`), and the generic
  instance above is only for a single `Idx`. Raw components elaborate: `x[i - 1, j]`, `x[(i : Int), j]`. Tested with
  `fail_if_success`; Phase 2 (raw type as an input) is where it can be fixed.
- `getElem` after `setElem` at a raw `Int` index is covered by the simp lemmas `Tensor.getElem_setElem_int_eq`/`_ne`
  (below). Checked with `simp`: `(setElem x (k : Int) v h)[k]'h = v` on `ℝ^[Idx lo hi]` (tested), and the
  cross-bounds `(setElem x i v)[i] = v` and `(setElem x i v)[j] = x[j]` (for `i ≠ j`) with `x : ℝ^[Idx (-1) (n + 1)]`,
  `i j : Idx 0 n`, which go through `Idx.setElem_eq_setElem_val` and `Idx.getElem_eq_getElem_val`.
- **Simp normal form of raw `Int` indices.** A tensor's own typed index stays typed: at `x : Tensor X (Idx lo hi)`
  the entry `x[i]` with `i : Idx lo hi` is the direct instance, and the generic `Tensor.getElem_ofFn`,
  `getElem_add`, `getElem_set_eq` and the others keep firing; `Idx.getElem_eq_getElem_val` does not touch it. This
  is the same as `Fin` tensors today, where `getElem_fin_eq_getElem_nat` is not simp. Raw `Int` is the normal form
  of every other access: raw indices, and `Idx` indices of other bounds (turned into `x[(i : Int)]` by
  `Idx.getElem_eq_getElem_val`). Its lemmas, in `NumLean/Tensor/BasicLemmas.lean` and stated for `Idx lo hi` and
  `Int` only: `Tensor.getElem_ofFn_int`, `getElem_replicate_int`, `getElem_setElem_int_eq`, `getElem_setElem_int_ne`
  (simp), and the bridge `getElem_int_eq_getElem_idx` (`rfl`, not simp: rule 5 forbids a simp lemma from `getElem`
  back to a typed accessor). A statement generic over `UntypedIndex` would also fire on `Fin` tensors read at a raw
  `Nat` and change the simp behaviour of existing proofs. The stencil `(stencil n x)[i]` simplifies to
  `x[↑i - 1] - 2 * x[↑i] + x[↑i + 1]` by `simp [stencil]` (test in `Tests/Index/Idx.lean`).

## Phase 2: raw indices of several types [done]

Status: all items below are done (steps s1–s8, see the record); the names that differ from the text are in the record
(`IdxOf.toIdx` for `Idx64.toIdx`, per-width typed shifts `addInt64`/`rev64`/… for `addInt`/`rev`, `ofRaw` for `equiv`).

Before the phase, `UntypedIndex (idx) (idx' : outParam) (dom : outParam)` gave each index type one raw type
(`Fin n ↦ Nat`).

- Make `idx'` an input of `UntypedIndex` (`dom` stays an out-parameter), so one index type accepts several raw
  types. The `GetElem`/`SetElem` instances of `Tensor` and `SmallTensor` and the product instance follow. Check
  every use in NumLean and the elaboration of: `x[0]`, `x[i]` with `i` a metavariable-typed numeral expression,
  `x[i, 0, j]` with mixed typed and raw components, the slice notation `x[a:b]&`. The reflexive low-priority
  instance must not start matching raw types. If instance resolution gets stuck or slower, measure it on the
  existing tests and report before choosing another encoding (a second class is the fallback).
- Instances. For `Fin n`: raw `Nat` (existing), `Int`, `Int32`, `Int64`, `USize` if absent. For `Idx lo hi`: raw
  `Int` (Phase 1), `Nat`, `Int32`, `Int64`. Domains are stated on the integer value: `lo ≤ i.toInt ∧ i.toInt < hi`.
- Simp lemmas between raw forms, per rule 5 (`x[(k : Nat)]` on an `Idx` tensor to `x[(↑k : Int)]`,
  `x[(i : Int64)]` to `x[i.toInt]`, …), and `getElem` of `ofFn`/`⊞`/`setElem` for each. Phase 1 has these for raw
  `Int` only (`Tensor.getElem_ofFn_int`, `getElem_replicate_int`, `getElem_setElem_int_eq`/`_ne`, in
  `Tensor/BasicLemmas.lean`, stated for `Idx lo hi` and `Int`, not generic over `UntypedIndex`, because a generic one
  would fire on `Fin` tensors read at a raw `Nat`); the other raw types follow the same pattern.
- Left to this phase by Phase 1 (see its record): replace `Idx.instGetElemOfInt`/`instSetElemOfInt` by an
  `UntypedIndex (Idx lo hi) (Idx lo' hi')` instance if the raw type becomes an input; make the product `x[i, j]` with
  a typed component of other bounds elaborate (it is pinned by `fail_if_success` in `Tests/Index/Idx.lean`; turn that
  test into a positive one); extend `idx_bounds` (or add a sibling rule) for machine-integer arithmetic.
- `Idx32 lo hi`, `Idx64 lo hi` (`NumLean/Index/IdxMachine.lean` or generic in the integer type, rule 2): a machine
  integer `val` with `lo ≤ val.toInt < hi`, **bounds `lo hi : Int`**, so a value is exactly an `Idx lo hi` that
  fits the width: `Idx64.toIdx : Idx64 lo hi → Idx lo hi` is injective and `A[i]` for `A : R^[Idx lo hi]` (and
  for `A : R^[n]` with `lo = 0`, `hi = n`) needs no proof. They are indices *into* tensors, not index types *of*
  tensors: no `IndexType` instance in this plan (the cardinality is that of `Idx lo hi` only when the range fits
  the width; record what an instance would need).
- Machine arithmetic and bounds. `i + 1 : Int64` wraps, so `x[i + 1]` needs `(i + 1).toInt = i.toInt + 1`. Provide
  the lemmas that make this automatic from the bounds at hand (`i.toInt < hi` with `hi` itself a tensor size
  gives no overflow for `+ 1`; general `i + k`, `i - k`, `n - 1 - i` under range hypotheses) and wire them into
  the bound-proof tactic, so the common stencil forms need no manual proof. Shifts between `Idx64` types as in
  Phase 1.
- Tests (`Tests/Index/RawIndex.lean`): `A[i, j]` for `A : R^[m, n]` and for `A : R^[Idx 0 m, Idx 0 n]` with
  (a) `i j : Int64` and hypotheses, (b) `i : Idx 0 m`, `j : Idx 0 n`, (c) `i : Idx64 0 m`, `j : Idx64 0 n`,
  (d) `Nat` and `Int` literals; the stencil of Phase 1 with `Int64` and with `Idx64` indices.

**Exit criterion:** the three forms of `A[i, j]` elaborate on both kinds of tensor; all existing tests and
benchmarks build unchanged (no edit outside the `UntypedIndex` instances and their direct uses); stencil bodies
with `Int64`/`Idx64` arithmetic need no manual overflow proofs for `± 1` and `n - 1 - i`.

### Phase 2 record

Owner decisions of 2026-11-16:

1. **`UntypedIndex` is changed in place (option A).** `class UntypedIndex (idx : Type u) (idx' : Type v)
   (dom : outParam (idx' → Prop))` with `ofRaw : (i : idx') → dom i → idx` and `ofRaw_injective`; `equiv` and
   `dom_equiv` are gone. One class, one pair of `Tensor` `GetElem`/`SetElem` instances, one product instance
   (componentwise `ofRaw`, no `Equiv`, no closures). This is an exception to rule 1 (beyond changing parameter
   modes) for this class only. Raw `Nat` reads stay `rfl`-equal to `Fin` reads (`Tests/Index/RawIndex.lean`).
2. **Overflow.** Nothing in the logic bounds a tensor size. Reads like `x[i + 1]` and `x[n - 1 - i]` with
   machine-integer indices (`Int64`, `Idx64 0 n`) take a hypothesis such as `n < 2^63` in the signatures of the
   tests and stencils; the bodies stay proof-free (the bound tactic uses the hypothesis). Phase 3 loops supply it
   from their range-fits proof. The bound is **not** part of the `Idx64` type.

s1 (the class). Instances: `UntypedIndex.instRefl` (low priority, `ofRaw i _ := i`), `instUntypedIndexFinNatLt`
(`Fin n`, raw `Nat`, `ofRaw i h := ⟨i, h⟩`), `instUntypedIndexProdAndFstSnd`, `Idx.instUntypedIndex` (raw `Int`);
the names are unchanged. The two low-priority instances of `Tensor` call `UntypedIndex.ofRaw (idx := I) i h`
(the `idx` must be given: the expected type of `.intro` is otherwise unknown). `Tensor/BasicLemmas.lean` and
every existing test and benchmark are unchanged. `SmallTensor` is unaffected: its `GetElem`/`SetElem` instances
are direct (it does not use `UntypedIndex`). The module no longer imports `Mathlib.Logic.Equiv`.

Elaboration (`Tests/Index/RawIndex.lean`, no bound proofs in the bodies): `x[0]` on `Float^[n]` is the `Fin`/`Nat`
instance with domain `0 < n`; `x[k]'h` and `setElem x k v h` are `rfl` to the `Fin n` read and write; `x[1 + 1]`
and `x[2 * k]` (numerals whose type is a metavariable when `GetElem` is elaborated, defaulting to `Nat`);
`x[i, 0, j]` with `i j : Fin _`; `x[-1]` and `x[k]` (`k : Int`) on `Float^[Idx (-1) n]`; `x[a:b]&` and `A[:, i]&`;
and the reflexive instance does not match a raw type (a `Nat` read on a `Fin` tensor is the `Fin`/`Nat` instance,
`with_reducible rfl`). **`x[3]` on `Float^[Idx 0 5]` does not elaborate, before or after:** the numeral defaults to
`Nat` and `Idx` has no raw `Nat` instance (`x[(3 : Int)]` and `x[-1]` do; the before state was checked on a
model with an out-parameter raw type). s2 adds the `Nat` instance; the test pins the failure and becomes positive then.

Timings (`lake env lean --profile -Dprofiler.threshold=0`, sum of the `typeclass inference of …` lines, then wall
time). Before: `Tests/Tensor/TensorNotation` 6712 ms / 24.9 s, `Tests/Tensor/NestedTensorElaboration` 3203 ms /
12.4 s, `Tests/Index/Idx` 3242 ms / 14.9 s, `Benchmarks/ProdIndexBenchmark` 60.6 ms / 8.4 s. After: 2884 ms /
11.9 s, 1267 ms / 4.4 s, 1988 ms / 6.5 s, 63.7 ms / 3.6 s. The runs of the "before" state were made while the
machine was busy, so the absolute numbers are not comparable; what is comparable is that the number of
`GetElem` resolutions is the same in every file (32, 72, 119, 3) and their time is not larger (77 → 30 ms, 57 →
22 ms, 118 → 79 ms, 5.8 → 4.5 ms). No resolution got stuck and none got slower: the encoding stays.

s3 (an `Idx` of other bounds). `Idx.instGetElemOfInt`/`instSetElemOfInt` are replaced by one instance,
`Idx.instUntypedIndexIdx : UntypedIndex I (Idx lo hi) (fun i => dom i.val)` from `[UntypedIndex I Int dom]`
(`ofRaw i h := ofRaw i.val h`), at priority `low - 1`, below the reflexive instance (`low`): a product component of
the tensor's own `Idx lo hi` keeps the reflexive instance with domain `True`, and a component of other bounds goes
through `Int`. It also gives `x[i]` for `i : Idx 0 m` on `R^[m]`. `Idx.getElem_eq_getElem_val` and
`Idx.setElem_eq_setElem_val` (simp, `rfl`) moved to `Tensor/BasicLemmas.lean` and are stated for `Tensor X I`
with `[UntypedIndex I Int dom]`; they do not match a read at the tensor's own index type (section `DirectInstance`
of `Tests/Index/Idx.lean` passes unchanged). The `fail_if_success` product test of `Tests/Index/Idx.lean` is
positive now (`x[i, j]` with `i : Idx 0 n`, `j : Idx 0 m` on `Float^[Idx (-1) (n + 1), Idx 0 m]`); the remaining
`Idx.instGetElemOfInt` mention in that file's section comment is stale (that file is edited only for that test).
Tests: `Tests/Index/RawIndex.lean`, section `IdxRaw`.

s4 (simp normal form of the raw indices, rule 5; `Tensor/BasicLemmas.lean`). Not generic over `UntypedIndex`. For
`Tensor X (Idx lo hi)` the normal form is raw `Int`: `getElem_nat_eq_getElem_int`, `getElem_int64_eq_getElem_int`,
`getElem_int32_eq_getElem_int` and the `setElem_…` analogues (all simp, all `rfl`); the Phase-1 lemmas then finish.
For `Tensor X (Fin n)` the normal form is raw `Nat`: `getElem_int_eq_getElem_nat` (`k.toNat`), `getElem_int64_eq_getElem_int_fin`
and `getElem_int32_eq_getElem_int_fin` (to `Int`, then to `Nat`), `getElem_usize_eq_getElem_nat` (`i.toNat`) and the
`setElem_…` analogues (simp, `rfl`). **The raw-`Nat` lemmas on `Fin` tensors are simp** (`getElem_ofFn_nat`,
`getElem_replicate_nat`, `getElem_setElem_nat_eq`, `getElem_setElem_nat_ne`); no existing proof broke, none was edited.
`getElem_nat_eq_getElem_fin` is the non-simp bridge. `BasicLemmas.lean` now imports `Index.Instances.UntypedIndex`
(the `Fin`/`Int` instances). Two points for users of the lemmas: simp rewrites `k.toInt.toNat` of a machine integer to
`k.toNatClampNeg` (a core simp lemma), so that is the `Nat` of a machine read of a `Fin` tensor; and the side
condition of `getElem_setElem_nat_ne` for a machine integer is on the integer value, not on the machine integers
(`k.toInt ≠ k'.toInt` with `simp (disch := (simp only [Int64.toNatClampNeg]; omega))`, `k.toNat ≠ k'.toNat` for `USize`),
because `k ≠ k'` on `Int64` does not give it without the injectivity of `toInt`. Tests: section `NormalForm` of
`Tests/Index/RawIndex.lean`, every raw type on both kinds of tensor.

s5 (`Idx64`, `Idx32`; rule 2 settled: **one structure generic in the integer type**). `NumLean/Index/IdxMachine.lean`:
`structure IdxOf (α : Type) (lo hi : Int) {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom] where val : α;
mem : dom val`. The bound is the domain of the raw type `α` of `Idx lo hi` (the s2 instances), so at `Int64` the
field `mem` is `lo ≤ val.toInt ∧ val.toInt < hi`; no class of "machine integers with `toInt`" is needed (the
fallback was not used) and there is one copy of the API. `Idx64 lo hi` and `Idx32 lo hi` are notations (`syntax`
+ `macro_rules`, not `abbrev`s) for `IdxOf Int64 lo hi` and `IdxOf Int32 lo hi`; the app unexpander
`IdxOf.unexpand` prints them back (`i : Idx64 0 ↑m`). Names: **`IdxOf.toIdx`** (`i.toIdx`, `UntypedIndex.ofRaw
i.val i.mem`) replaces the plan's `Idx64.toIdx`; `IdxOf.ofVal k` (bound by `get_elem_tactic`, like `Idx.ofInt`);
`CoeOut (IdxOf α lo hi) α`; `DecidableEq` derived. `IdxMachineLemmas.lean`: `IdxOf.toIdx_injective` (from
`ofRaw_injective`), `toIdx_inj`, `val_injective`, `val_ofVal`, and at `Int64`/`Int32` the bounds
`lo_le_int64`/`lt_hi_int64`/`lo_le_int32`/`lt_hi_int32` and `val_toIdx_int64`/`val_toIdx_int32`
(`((i.toIdx : Idx lo hi) : Int) = i.val.toInt`, simp, `rfl`). These four are per type: there is no common
`toInt` class in core. Indexing: `IdxOf.instUntypedIndex : UntypedIndex I (IdxOf α lo hi) (fun i => dom i.val)`
from `[UntypedIndex I α dom]` (default priority: no other instance has a raw `IdxOf`), so `A[i, j]` with
`i : Idx64 0 m`, `j : Idx64 0 n` works on `R^[m, n]` (raw `Int64` of `Fin`) and on `R^[Idx 0 m, Idx 0 n]`, and an
`Idx64` of other bounds reads an `Idx` tensor. `idx_bounds` adds `e.mem` (beta-reduced) for every local
`e : IdxOf _ _ _` and its fast-fail scan accepts `IdxOf` (the error message is unchanged). The simp lemmas
`IdxOf.getElem_eq_getElem_val`, `IdxOf.setElem_eq_setElem_val` (`Tensor/BasicLemmas.lean`, `rfl`) take a read at
an `Idx64` to the raw `Int64` read, and the s4 lemmas finish (raw `Nat` `i.val.toNatClampNeg` on `Fin m`, raw
`Int` `i.val.toInt` on `Idx 0 m`). Run-time: `IdxOf Int64 lo hi` is a structure with one data field and a proof
field; a function taking an `Idx64 0 10` compiles to a `u64` parameter (checked with `trace.compiler.ir.result`;
the IR test is Phase 3's).

**No `IndexType` instance.** An instance `IndexType (IdxOf Int64 lo hi) (hi - lo).toNat` would need every integer
of `[lo, hi)` to be an `Int64`, i.e. `-2^63 ≤ lo` and `hi ≤ 2^63` (when `lo < hi`): `fromFin` builds
`Int64.ofInt (lo + k)` and needs `(Int64.ofInt (lo + k)).toInt = lo + k`. That is a fits hypothesis the instance
cannot take as an argument (it would be a `Fact`-style class argument, `[Fact (-2^63 ≤ lo ∧ hi ≤ 2^63)]`, found
only for literal bounds by `decide`), or bounds restricted by the type (`lo hi : Int64`, which reverses decision
5). Without it the cardinality of `IdxOf Int64 lo hi` is that of `[lo, hi) ∩ [-2^63, 2^63)`.

s6 (machine-integer arithmetic in the bound proofs). `idx_bounds` itself is extended, no sibling rule: its
fast-fail check also accepts a target that mentions `Int64.toInt` or `Int32.toInt` (the message is unchanged); it
adds the width range `Int64.le_toInt e`, `Int64.toInt_lt e` (and the `Int32` ones) for every machine integer under a
`toInt` of the target and its operands under `+ - *` and negation; when the target has a `toInt`, it runs
`simp (disch := omega) only` with the core lemmas `Int64.toInt_add`/`sub`/`mul`/`neg`/`zero`/`one`/`ofNat`/`ofNat'`,
`Int64.size`, `Nat.toInt64`, the `Int32` ones and `Int.bmod_eq_of_le`, then `omega`. No new lemma: core has
them all. Costs: the `x[i + 1]` goal at `Int64` takes about 460 heartbeats (pinned at 1000 in
`Tests/Index/RawIndex.lean`); the Phase-1 `Idx` goal is unchanged (about 140, pinned at 400). Tests (section
`MachineStencil`): the three-point stencil on `Float^[Idx (-1) (n + 1)]` and the forward stencil
`x[i] - 2 * x[i + 1] + x[i + 2]` on `Float^[n + 2]` with `i : Int64`, the reverse `x[n.toInt64 - 1 - i]` on
`Float^[n]`, the reverse `x[m - 1 - i]` with `m : Int64` (no size hypothesis), the same at `Int32`, the stencil
and the reverse at `Idx64 0 n` (`x[i.val ± 1]`), and the rejection of `x[i + 1]` without the size hypothesis.
The size hypothesis is that of the tensor's size: `n < 2^63` for `Float^[n]` and `Float^[Idx (-1) (n + 1)]`, but
`n + 2 < 2^63` for `Float^[n + 2]`, since `i + 2` with `i < n` overflows for `n = 2^63 - 1`.

s7 (arithmetic on `Idx32`/`Idx64`, typed shifts). `i + k` and `i - k` for `i : IdxOf α lo hi` are raw machine
integers: `HAdd/HSub (IdxOf α lo hi) α α` (generic in `[Add α]`/`[Sub α]`, `i.val + k`) and, because a numeral inside
`x[·]` is a `Nat`, `HAdd/HSub (IdxOf Int64 lo hi) Nat Int64` (`i.val + k.toInt64`) and the `Int32` ones (`k.toInt32`);
`#check i + 1` prints `i + 1 : Int64` (`IdxMachine.lean`, pinned by `#guard_msgs`). With a right operand `k : Int64`
`binop%` coerces `i` to `i.val` itself. Not default instances. Simp lemmas `IdxOf.hAdd_val`, `hSub_val`, `hAdd_nat_int64`,
`hSub_nat_int64`, `hAdd_nat_int32`, `hSub_nat_int32` (`rfl`, in `IdxMachineLemmas.lean`) are in the first `simp only` of
`idx_bounds`, which also collects the `mem` of every `IdxOf.val e` of the target, not only of locals (so `x[i.rev64]`
works). Typed shifts, **per width**, because `IdxOf` is one structure for both widths and core has no common `toInt`
class (a dot-name `i.addInt` cannot be per width): `IdxOf.addInt64 i k h : Idx64 (lo + k.toInt) (hi + k.toInt)`,
`subInt64`, `rev64` and `addInt32`, `subInt32`, `rev32`; the side conditions are auto-params proved by `get_elem_tactic`
(`-2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63`, `-2^63 ≤ lo ∧ hi ≤ 2^63` for `rev64`, whose `lo + hi - 1` itself need not fit),
with the helper lemmas `toInt_add_int64`, `toInt_sub_int64`, `toInt_ofInt_sub_int64` (and `int32`). Commutation with
`toIdx`: `IdxOf.toIdx_addInt64`, `toIdx_subInt64`, `toIdx_rev64` and the `Int32` ones, values `val_addInt64`, ….
Known limit: a read at `x[i.addInt64 1]` on a tensor over `Idx 1 (n + 1)` is not proved by `idx_bounds`, because the
hypothesis `0 + (1 : Int64).toInt ≤ …` keeps `(1 : Int64).toInt` as an atom (the machine `simp` runs on the goal only).
Tests: section `IdxArithmetic` of `Tests/Index/RawIndex.lean` (stencil at `Idx64`/`Idx32`, `n.toInt64 - 1 - i` and
`i.rev64` on `Float^[n]` and `Float^[Idx 0 n]`, no proof in any body).

s8 (closing the phase). **What exists.** `NumLean/Index/UntypedIndex.lean` (class, reflexive and product instances),
`NumLean/Index/Instances/UntypedIndex.lean` (`Fin n` at raw `Int`, `Int64`, `Int32`, `USize`:
`instUntypedIndexFinInt`, `…Int64`, `…Int32`, `…USize`), `NumLean/Index/Instances/Idx.lean` (`Idx lo hi` at `Int`, `Nat`,
`Int64`, `Int32`: `Idx.instUntypedIndex`, `instUntypedIndexNat`, `…Int64`, `…Int32`, and `Idx.instUntypedIndexIdx`),
`NumLean/Index/IdxMachine.lean` and `IdxMachineLemmas.lean` (`IdxOf`, `Idx64`, `Idx32`, `toIdx`, arithmetic, typed
shifts), `NumLean/Tactic/IdxBounds.lean` (machine arithmetic), `NumLean/Tensor/BasicLemmas.lean` (the simp lemmas
of s4, s5). `Tests/Index/RawIndex.lean` has the full matrix: section `ExitCriterion` holds (a) `Int64` with
hypotheses, (b) `Idx 0 m`, (c) `Idx64 0 m`, (d) `Nat`/`Int` literals, each on `Float^[m, n]` and on
`Float^[Idx 0 m, Idx 0 n]`; the other sections have the other raw types, `setElem`, the normal form, and the stencils
(`stencilInt64`, `forwardInt64`, `reverseInt64`, `stencilIdx64`, `reverseIdx64`, the `Int32` ones). `x[0]` on a `Fin`
tensor is pinned as the raw `Nat` read, `x[-1]` on `Float^[Idx (-1) n]` as the raw `Int` read, and `x[3]` on
`Float^[Idx 0 5]` is the `Nat` read now (it did not elaborate before s2).

**Design of `IdxOf`/`Idx32`/`Idx64`.** One structure generic in the raw type `α`, with the bound as the domain of
the `UntypedIndex (Idx lo hi) α dom` instance of `α` (s5), so a single API serves both widths; `Idx64`/`Idx32` are
notations with an unexpander. The cost is that dot-names cannot differ per width (typed shifts are `addInt64`/
`addInt32`, the width bounds are per-type lemmas). The bound on the tensor size is not part of the type (owner
decision 2).

**Priorities.** `UntypedIndex.instRefl` is `low`; `Idx.instUntypedIndexIdx` is `low - 1`, so a component of the
tensor's own type keeps the reflexive instance and a component of other bounds goes through its value; the
instances at a concrete raw type (`Nat`, `Int`, `Int64`, `Int32`, `USize`, `IdxOf`) have default priority and are
chosen by the raw type, so the reflexive instance never matches a raw type (pinned in section `Refl`).

**Simp normal form.** `Idx lo hi` tensors: raw `Int`; `Fin n` tensors: raw `Nat`, with `Int64`/`Int32` going through
`toInt` to `toNatClampNeg` and `USize` through `toNat` (s4). The raw-`Nat` lemmas of `Fin` tensors (`getElem_ofFn_nat`,
…) are simp; none of the existing proofs broke.

**Machine arithmetic in bounds.** `idx_bounds` adds the width range of every machine integer under a `toInt`, then
rewrites `toInt` of `+ - *` with core lemmas, discharging the no-overflow side conditions by `omega` from the
hypotheses in scope, then `omega` (s6, s7). The spelling of `n - 1 - i` with a `Nat` size is `n.toInt64 - 1 - i`
(`n.toInt32` at `Int32`) with `n < 2^63` (`2^31`) in the signature; with the size itself an `Int64` (`m - 1 - i`) no
hypothesis is needed. Limit: `(1 : Int64).toInt` in hypotheses introduced by typed shifts stays an atom
(`x[i.addInt64 1]` on a tensor over `Idx 1 (n + 1)`).

**Timings (s8 repeat of the s1 profile).** Sum of the `typeclass inference of GetElem …` lines of
`lean --profile -Dprofiler.threshold=0` at the end of the phase: `Tests/Tensor/TensorNotation` 40 resolutions / 49 ms,
`Tests/Tensor/NestedTensorElaboration` 72 / 19 ms, `Tests/Index/Idx` 120 / 69 ms, `Benchmarks/ProdIndexBenchmark` 6 / 9 ms
(s1 after: 32 / 30 ms, 72 / 22 ms, 119 / 79 ms, 3 / 4.5 ms; the counts differ by the `Nat`/`Int` reads and the
`Idx` of other bounds now elaborated). The machine had load average 13 during this run, so the numbers are
only an order of magnitude; no resolution is stuck. Wall times: 20.7 s, 18.9 s, 12.4 s, 7.4 s. The build of
`NumLeanAll Tests` and of every `lean_exe` (8074 jobs) passes with no warnings.

**Diff against the phase base.** Pre-existing files changed: `NumLean/Index/UntypedIndex.lean` and
`Instances/Idx.lean` (the instances), `Tensor/Basic.lean` (the two `ofRaw` instances), `Tensor/BasicLemmas.lean`
(additive lemmas; the `Idx.getElem_eq_getElem_val` pair moved there), `Tactic/IdxBounds.lean` (extension),
`Tests/Index/Idx.lean` (the one flipped test), `NumLean/Index.lean`, `Tests.lean`, `AGENTS.md` (generated). No
benchmark changed.

**An `IndexType` instance on `Idx64`** would need the fits hypothesis recorded under s5.

**Left to Phase 3.** The code of `ofRaw` for machine integers goes through `Int64.toNatClampNeg` (`Fin`) and
`Int64.toInt` (`Idx`): whether it compiles to the plain machine read (no clamp, no big number) is for the IR tests
of Phase 3; the loops that supply `n < 2^63` (rule 10); the benchmark of the stencils. Rule 6 (unboxed indices, no
allocation per access) is checked here only by the parameter type (`u64`); the IR test that pins it is Phase 3's.

**Gate (Phase 2 passed).** Exit criterion checked against section `ExitCriterion`; `lake build NumLeanAll Tests`
clean, `Benchmarks/ProdIndexBenchmark` elaborates. Stencils with `Idx64` arithmetic: `stencilIdx64`,
`stencilIdx64Arith`, `reverseIdx64Arith` (`i ± 1`, `n.toInt64 - 1 - i`), and the `Int32` stencil `stencilIdx32Arith` and
`reverseRev32` (`i.rev32`). Open, non-blocking:
(1) `idx_bounds` does not prove `x[i.addInt64 1]` on `Idx 1 (n + 1)`; fix: also simplify the hypotheses it adds
with the machine `simp` set, so that `(1 : Int64).toInt` is not an atom. (2) The section comment at
`Tests/Index/Idx.lean:263` still names the removed `Idx.instGetElemOfInt`; edit it when that file is next touched.

## Phase 3: loops, code generation, benchmark [done]

- Loops that hand out the new indices. The main use of `Idx32`/`Idx64` is a loop over a tensor whose extent is
  known to fit the width (`hi - lo < 2 ^ 31`, `< 2 ^ 63`). Extend `Index/Range.lean` and `Loop/`; the `Rco` native
  step is reused. Two forms:
  - the loop over an integer range yielding `Idx64 lo hi` (`Idx32`) takes the proof that the range fits as an
    argument found automatically: by `decide`/`omega` for literal or statically bounded extents, from a
    hypothesis in scope otherwise. No fallback, no run-time check;
  - the `for_all` forms over a tensor's index range do one run-time check per loop
    (`if h : n < 2 ^ 63 then` machine-integer loop `else` loop over `Idx`/`Int`), with the body written once,
    generic in the index representation, and specialised in both branches. This is the guarded fast path that
    sizes above `USize.size` have today: no new trusted code, and `check_trusted` output is listed in the phase
    record if it changes. Check in the IR that the specialised `Int64` body is unboxed.
  Both forms put the rule-10 size hypothesis in the body's context, so that bodies reading at `i + 1` or
  `n.toInt64 - 1 - i` stay proof-free (the Phase 2 stencils show the form): taken from the range-fits proof in the
  first form, from the `h : n < 2 ^ 63` of the run-time check in the second. The bound is not in the `Idx64` type.
  The loop over `Idx lo hi` (`Int`) exists as the specification-level form.
  *Done (s1 to s4, `Loop/IdxRange.lean`, `Loop/Internal/RcoNative.lean`).* Spelling `for_all [h :] (i : Idx64 lo hi) in a...b`
  (`Idx32`; `for_all_fast` too) for form 1 and `for_all (i : Idx lo hi) in a...b` for form 2, the type's bounds and the
  range's written separately. The fits Prop is `hfits : -2^63 ≤ a ∧ b < 2^63` (`2^31` at `Idx32`), visible in the body,
  not `lo ≤ hi` (the upper bound is clamped to `max a b`). In form 2 `hfits` covers reads up to `b` only: `x[i ± 1]` on
  `Float^[Idx (-1) (n + 1)]` needs nothing, `x[i + 2]` on `Float^[n + 2]` or `x[i + k]` needs a hypothesis in scope
  (rule 10), and `x[n.toInt64 - 1 - i]` is a form-1 body. A named membership `h :` is rejected in form 2.
- IR tests (`Tests/IR/IdxIR.lean`): `Idx64`/`Idx32` unboxed; `A[i, j]` with `Idx64` indices on `Float64` tensors
  compiles to offset arithmetic and one read, no `Int`/`Nat` big-number calls, no allocation; the loop counter is
  a machine integer.
  *Done (s2, s3, s4, s6), by interpretation:* "no `Int`/`Nat` big-number calls" is met as no `Int` operation, with the row-major
  `Nat.mul`/`Nat.add` of `Tensor.get` allowed by count against the `Fin` read (a `USize` offset would remove it; not done).
  Reads of `Idx`-indexed tensors keep an `Int` offset (finding (i) of the record, for Phase 4).
- `Benchmarks/IdxStencilBenchmark.lean`: 1D three-point and 2D five-point stencils, sizes from cache-resident to
  out-of-cache, written with (1) today's fastest NumLean indexing, (2) `Int64` raw indices, (3) `Idx64`, (4) `Idx`
  over `Int`, against a C baseline. Budget: rule 8 for (2) and (3).
  *Done (s5, s7).* Style (1) is `Fin` (`fin`; `nat` and `flat` are the other candidates). Gated run, 8 rounds
  (`perf/kernels/idx_stencil.jsonl`): rule 8 holds in every cell (at most 1.072 for (2), 1.090 for (3)); ratios to C 2.5 to 17
  (1D), 15 to 53 (2D), caused by C vectorisation and the `Nat` offset of `Tensor.get`, recorded with the generated C.
  Budget lines are 1.5 times the worst gated ratio.
- Measure and report (no API built on it): does `x[:-1:]&[i]` (reverse slice then access) allocate a `Layout` or
  a view per access, and how it compares with `x[n - 1 - i]`.
  *Done (s6).* It cannot be written (no step in the slice syntax, no negative stride, no `GetElem` on views); the nearest
  slice-then-read builds a `Layout` and a `View` per access (340 to 384 ns) or copies the slice, against about 1.3 ns
  (gated) for `x[n.toInt64 - 1 - i]` and 1.8 to 1.9 ns for `x[i.rev]`. `x[i.rev64]` is about 2.6 times `x[n.toInt64 - 1 - i]` and
  1.9 times `x[i.rev]` (not inlined, `Int` arithmetic on the bounds).

**Exit criterion:** IR tests pass; benchmark table in the phase record with the ratios of rule 8 met or each
miss explained with its cause in the IR.

### Phase 3 record

**s1: `RcoNativeStep` for `Int64` and `Int32`.** `instRcoNativeStepInt64` and `instRcoNativeStepInt32`
(`Loop/Internal/RcoNative.lean`, `@[always_inline, inline]` like the `UInt64` one): `next i := i + 1`,
`measure xs i := (xs.upper.toInt - i.toInt).toNat`; the laws come from one lemma per type,
`int64_toInt_add_one_of_lt` / `int32_toInt_add_one_of_lt` (`i < j` gives `(i + 1).toInt = i.toInt + 1`, by
`toInt_add` and `Int.bmod_eq_of_le`, so `i < j` excludes overflow). `LawfulRcoNativeStep`, `LawfulFold` and
`LawfulForAllIn'` for `Std.Rco Int64`/`Int32` are found by `inferInstance` (core has `IsLinearOrder` and
`LawfulOrderLT` for both); nothing imports `Index/*`. Tests: section `Int64`/`Int32` of
`Tests/Loop/ForAllNotation.lean` (`for_all` and `for_all_fast`: negative-to-positive sums, empty and reversed
ranges, a range ending at `maxValue` with no wraparound, two and three mutable variables, instance examples).
No new trusted code.

**s2: reads and writes at `Int64`/`Int32`/`Idx64`/`Idx32` without `Int`; `Tests/IR/IdxIR.lean`.** The run-time
body of `instUntypedIndexFinInt64` (`Int32`) was `i.toNatClampNeg = i.toInt.toNat`, a boxed `Int`. A proved
compile-time replacement, no statement or definition changed: `instUntypedIndexFinInt64Impl` /
`instUntypedIndexFinInt32Impl` (`Index/Instances/UntypedIndex.lean`, not instances) with `ofRaw i h :=
⟨i.toUInt64.toNat, _⟩` (`toUInt32`), and `@[csimp] instUntypedIndexFinInt64_eq_impl` / `…Int32_eq_impl`, from
`int64_toNat_toUInt64_of_toInt_nonneg` / `int32_…` (core's `Int64.toNat_toUInt64_of_le` and `le_iff_toInt_le`).
The `rfl` tests of `Tests/Index/RawIndex.lean` are unchanged (`@[csimp]` acts on compiled code only).

*Interpretation of "offset arithmetic, no `Int`/`Nat` big-number calls".* No `Int` operation at all
(`Int64.toInt`, `Int32.toInt`, `Int.toNat`, `Int.sub`, `Int.ofNat` absent); the row-major offset of `Tensor.get`
is `Nat.mul`/`Nat.add` on `tobj` (scalar fast path for small values), the same instructions as the read at `Fin`
indices, and is allowed by count: `assertHotPath` with only `Nat.mul`/`Nat.add` allowed, and `countIn` of each
equal to that of the `Fin` reference `readFinRef` (one each). The indices enter through `UInt64.toNat`
(`UInt32.toNat`). Checked for `A[i, j]` on `Float64^[m, n]` with `Idx64`, raw `Int64` with bound hypotheses,
`Idx32`, and `setElem A (i, j) v` with `Idx64`; `Idx64`/`Idx32` are `u64`/`u32` in parameters and results.

*Finding (for Phase 4): `Idx` tensors.* `A[i, j]` with `Idx64` on `Float64^[Idx 0 m, Idx 0 n]` has no float
boxing, closure or constructor, but computes in `Int`: `Idx.instIndexType` has the size `(hi - lo).toNat` and
the offset `toFin i = (i.val - lo).toNat`, and the raw `Int64` index of `Idx` goes through `i.toInt`
(`Int64.toInt` ×2, `Int.sub` ×3, `Int.toNat` ×3, `Int.ofNat` per read; IR excerpt in the docstring of
`Tests/IR/IdxIR.lean`, which pins it). Removing it needs a run-time offset path for `Idx` (an offset computed on
the machine integer, not through `IndexType.toFin` on `Int`): a design change, not done here.

Trusted code: `grep -rn 'unsafe\|implemented_by\|lcProof\|@\[extern' NumLean` gives 406 lines before and after;
nothing new.

**s3: form 1, `for_all (i : Idx64 lo hi) in lo...hi` (`Loop/IdxRange.lean`).** Spelling:
`for_all [h :] (i : Idx64 lo hi) in a...b do body`, also `for_all_fast` and `Idx32`; the type's bounds and the
range's are written separately and must agree up to definitional unfolding (`⟨j, _⟩ : Idx64 lo hi` must
typecheck). A `macro_rules` for the kind `doForAll`, declared after `expandDoForAll` and so tried first,
expands it to the loop over `IdxOf.rcoInt64 a b : Std.Rco Int64` (`Int64.ofInt a...Int64.ofInt (max a b)`), with
the body `have hfits : -2^63 ≤ (a : Int) ∧ (b : Int) < 2^63 := by first | omega | fail "…"`,
`let i : Idx64 lo hi := ⟨j, IdxOf.mem_rcoInt64 hfits h⟩`, then the user's body (`2^31` and `rcoInt32` for
`Idx32`). The fits Prop is `-2^63 ≤ a ∧ b < 2^63`, not `lo ≤ hi`: the upper bound of the range is clamped to
`max a b`, so `hi ≤ lo` gives an empty range even when `a` itself does not fit (only the two bounds that can
wrap are constrained). `hfits` is visible in the body (unhygienic name); the membership proof is `h` if named.
`omega` covers literal extents and hypotheses in scope (`hn : n < 2^63`); otherwise the loop is rejected with
a message naming the missing hypothesis. No run-time check, no fallback. Tests: `Tests/Loop/IdxForAll.lean`
(sums with both keywords, signed and empty ranges, two mutable variables, `Idx32`; the 1D stencil from
`Float^[Idx (-1) (n + 1)]`, forward on `Float^[n + 2]`, reverse, literal extent, 2D five-point with nested loops,
all with proof-free bodies; `hfits` used in a body; rejection without the size hypothesis; bit-for-bit
agreement with the same loops over `Fin`). IR (`Tests/IR/IdxIR.lean`, `forwardLoopIdx64`): the specialised
`foldRcoNativeLoop` has a `u64` counter (`Int64.add`, `Int64.decLt`), passes `assertHotPath` with nothing
allowed and has no `Int` operation; outside the loop, per call, `Int64.ofInt` ×2, `Int.decLe` ×1 (the clamp)
and `Int.ofNat` of the bounds. With `for_all_fast`, mutable variables of a state of several variables that are
initialised by numerals need a type annotation (`let mut count : Nat := 0`), as in the existing `for_all_fast`
tests over `UInt64` (the `MProd` instance search runs before the numeral defaults).

**s4: form 2, `for_all (i : Idx lo hi) in a...b` (`Loop/IdxRange.lean`).** Spelling:
`for_all (i : Idx lo hi) in a...b do body` and `for_all_fast`; a named membership `h :` is rejected with an
error (its type differs between the branches). A `macro_rules` (declared after the form-1 rule, so tried first;
other binders fall through) expands it to a do-level
`if hfits : -2^63 ≤ (a : Int) ∧ (b : Int) < 2^63 then` (loop over `IdxOf.rcoInt64 a b` with
`let i : Idx64 lo hi := ⟨j, IdxOf.mem_rcoInt64 hfits h⟩`) `else` (loop over `(a...b : Std.Rco Int)`, the
`instRcoNativeStepInt` loop and the specification-level form, with `let i : Idx lo hi := ⟨k, h.1, h.2⟩`), the
body syntax duplicated in both branches; the check runs once per loop and the mutable variables are updated in
both. *Contract:* the body must elaborate with `i : Idx64 lo hi` and with `i : Idx lo hi`: `x[i]`, `x[i ± 1]`,
`x[i + k]` (`k : Nat`) typecheck at both, `x[n.toInt64 - 1 - i]` does not (a form-1 body). The machine branch
gets only `hfits`, the fits of `[a, b)`: reads up to `b` (`x[i + 1]`, `x[i - 1]` on `Float^[Idx (-1) (n + 1)]`)
need no hypothesis; reads further past `b` (`x[i + 2]` on `Float^[n + 2]`, `x[i + k]` for a variable `k`)
need one in scope (`hk : n + k < 2^63`), like form 1. Tests (`Tests/Loop/IdxForAll.lean`, section `Form2`): the
three-point stencil on `Float^[Idx (-1) (n + 1)]` and a sum of squares on `Float^[n]`, with no size hypothesis
and no proof term, bit-for-bit equal to form 1 and to `Fin`; `for_all_fast` with two mutable variables and
`x[i + k]`; the range `Idx (2^63) (2^63 + 3)`, which does not fit, run through the `Int` branch (`#guard`);
`fail_if_success` on the body `x[n.toInt64 - 1 - i]` and on a named membership. IR (`Tests/IR/IdxIR.lean`,
`reduceSqForm2`): the family has two specialised `foldRcoNativeLoop` copies; the machine one (`Int64.decLt`)
has a `u64` counter, an unboxed `float` accumulator, passes `assertHotPath` with nothing allowed and has no
`Int` operation; the `Int` one (`Int.decLt`, `Int.add`, `Int.toNat`) is separate. The check itself
(`Int.decLe`/`Int.decLt` against `∓2^63`, partly folded into initialisation constants) is in the function
body, once per call.

Trusted code: `check_trusted` does not exist in this repository; the grep of "Trusted run-time code" in
`AGENTS.md`, `grep -rn 'unsafe\|implemented_by\|lcProof\|@\[extern' NumLean`, gives 406 lines before and after
s4 (and at s1–s3): no new trusted code.

**s6: reverse access (`Reverse access`).** Nothing is built on this; it is a measurement and a statement of what is missing.

*`x[:-1:]&[i]` cannot be written today*, for three reasons. (1) The slice syntax of
`Tensor/Internal/Notation/Slice.lean` has the axis forms `:`, `lo:`, `:hi`, `lo:hi` (and `-k` bounds, `x[-1:]&` is the
last element, `x[:-1]&` is all but the last): no step, so `x[:-1:]&` and `x[::-1]&` do not parse (`unexpected token
':'`), and a slice always elaborates to `FinHTupleMap.contiguous1D`. (2) A layout is a `FinHTupleMap`, an
`HTupleMap Nat` (offset and strides in `Nat`, `Index/HTupleMap.lean`, `Index/Layout.lean`) with bounds: no negative
stride exists. (3) `View`/`InjectiveView` (`Tensor/View.lean`) have no `GetElem`: `(x[0:n]&)[i]` fails with
`failed to synthesize GetElem (InjectiveView ..)`; a view is read through `View.extract` (a fresh tensor) or
`v.data[v.index i]` (`View.index`, `Tensor/ViewLemmas.lean`, the form of `View.getElem_extract`). A reverse view needs a
signed stride (or a signed offset plus a direction) in the layout map, so that `i ↦ n - 1 - i` is `offset + i * (-1)`
with the bounds proof still `inBounds`, and `GetElem` on views (the index through the layout, as `Tensor` does for
`UntypedIndex`). Both are API changes, not done here.

*What the nearest expressible slice-then-read costs.* `Tests/IR/IdxIR.lean` section (g) pins it. The two forms, on
`x : Float64^[n]` with the slice `x[a:a + len]&` rebuilt at each access:

- `v.data[v.index i]` (`v := (x[a:a + len]&).toView`): **no copy, but a `Layout` and a `View` are built per access**, and
  the index is evaluated through the generic `HTupleMap.eval` on heap tuples. The IR of one access (`sliceReadIndexed`):

  ```
  let x_7 : obj := ctor_1[NumLean.HTuple.leaf] x_1;
  let x_9 : obj := ctor_1[NumLean.HTuple.leaf] x_8;
  let x_10 : obj := NumLean.FinHTupleMap.contiguous1D._redArg x_2;   -- the layout
  let x_11 : obj := ctor_0[NumLean.Tensor.View.mk] x_4 x_10;          -- the view
  let x_12 : tobj := NumLean.Tensor.View.index._at_.sliceReadIndexed.spec_0._redArg ...
      -- toFinHTuple, HTupleMap.eval, fromFinHTuple on heap tuples
  let x_13 : float := NumLean.Bytes.ureadFloat x_4 ...                -- the one read
  ```
- `(x[a:a + len]&).extract[i]`: **a copy of the whole slice per access**: `View.extract` is `gatherStrided`
  (`ByteArray.emptyWithCapacity`, `ArrayType.gatherStrided`, `Buffer.ofUFn`), `len` entries, one allocation, and the
  layout objects as above.

Neither is optimised away: the hot-path preset is violated by both (the test asserts it). Scratch measurement (a
`@[noinline]` sum loop of `len = n` accesses with the slice rebuilt at each one, linked against the benchmark's
objects; ungated, load about 4, cpu 11): `v.data[v.index i]` costs **340 to 384 ns per access** (n = 2^16, 2^10), the
`extract` form **1456 ns per access** at `n = 1024` (about 1.4 ns per copied entry, so linear in the slice), against
**2.2 to 3.0 ns** for `x[i.rev]` and **1.0 to 1.2 ns** for `x[n.toInt64 - 1 - i]` in the same loop. So a reverse slice
built per access is 100 to 400 times the read it replaces; built once outside the loop it would cost the `View.index`
evaluation per access (not measured separately, it is the body of the call above).

*The reverse reads that exist* (section (f) `Reverse`, on `Float64^[n]`): `x[i.rev]`, `x[n.toInt64 - 1 - i]`
(`hn : n < 2^63`) and `x[i.rev64]`. All three: no allocation, no float boxing, no closure, one `ureadFloat`.
`x[i.rev]` is `Nat.add` and `Nat.sub` on scalars, `x[n.toInt64 - 1 - i]` is `Int64.ofNat n` and two `Int64.sub`: no `Int`
call. **`x[i.rev64]` does `Int` arithmetic per access**: `IdxOf.rev64` computes `Int64.ofInt (lo + hi - 1) - i.val`
(`IdxMachine.lean`), the compiler neither inlines it nor hoists the bounds, so each read calls it:

```
def revIdx64._redArg (x_1 : tobj) (x_2 : @& tobj) (x_3 : u64) : float :=     -- x_1 = (0 : Int), x_2 = n, x_3 = i
  let x_5 : tobj := Int.ofNat x_1;                         -- n as an Int
  let x_6 : u64 := NumLean.IdxOf.rev64._redArg x_4 x_5 x_3;  -- a call, not inlined
  let x_7 : tobj := UInt64.toNat x_6; ... ureadFloat ...
def NumLean.IdxOf.rev64._redArg (x_1 : @& tobj) (x_2 : @& tobj) (x_3 : u64) : u64 :=
  let x_4 : tobj := Int.add x_1 x_2;                        -- lo + hi
  let x_6 : tobj := Int.sub x_4 x_5;                        -- - 1
  let x_7 : u64 := Int64.ofInt x_6;
  let x_8 : u64 := Int64.sub x_7 x_3;
```

The `Int`s are small scalars, so these are the inline fast paths of `lean_int_add`/`lean_int_sub` and not big-number
code, but they are in the loop: the generated C of `Rev.idx64` calls `lp_NumLean_NumLean_IdxOf_rev64___redArg(...)` in every
iteration. Fix, if wanted (not done, an API-level change): a `@[inline]` `rev64` with `lo + hi - 1` as a machine constant
when `lo` and `hi` are literals or loop-invariant, or `x[n.toInt64 - 1 - i]` as the recommended spelling (the Phase 2
stencil does so). **Benchmark** (`reverse1d_*` in `Benchmarks/IdxStencilBenchmark.lean`, `y[i] = x[n - 1 - i]`, ns per
point, `--lines 5`, ungated): `reverse1d_fin` 3.4 / 3.2 / 3.5 / 2.4, `reverse1d_int64` 2.5 / 2.2 / 2.4 / 1.7,
`reverse1d_idx64` 6.4 / 6.1 / 6.7 / 4.8 at `n = 2^10, 2^14, 2^18, 2^24`; ratios to the C loop (which is vectorised) 14.3 / 9.5 /
5.8 / 2.2 (`fin`), 10.3 / 6.6 / 4.0 / 1.6 (`int64`), 27.1 / 18.3 / 11.1 / 4.4 (`idx64`). So `Idx64` with `rev64` is about 2.6
times `x[n.toInt64 - 1 - i]` and 1.9 times `x[i.rev]` per point; the guards of the three agree with each other and with the C side.
(Ungated, at s6; the budget lines were recalibrated from the gated run of s7, `idx_stencil.budget`.)

**s7: the measurement, and what Phase 3 contains.**

*What exists, by name.*
- `RcoNativeStep Int64` and `RcoNativeStep Int32` (`Loop/Internal/RcoNative.lean`, `instRcoNativeStepInt64/Int32`, with
  `int64_toInt_add_one_of_lt`/`int32_toInt_add_one_of_lt`); `LawfulRcoNativeStep`, `LawfulFold` and `LawfulForAllIn'` of
  `Std.Rco Int64`/`Int32` come from `instLawfulRcoNativeStep`.
- `IdxOf.rcoInt64`/`rcoInt32` (the range `Int64.ofInt lo...Int64.ofInt (max lo hi)`) and `IdxOf.mem_rcoInt64`/`mem_rcoInt32`
  (`Loop/IdxRange.lean`).
- The two loop forms, both `for_all` and `for_all_fast`. Form 1: `for_all (i : Idx64 lo hi) in a...b` (and `Idx32`), a machine
  loop, the fits proof `hfits : -2^63 ≤ a ∧ b < 2^63` found by `omega` at compile time (an error naming the missing
  hypothesis otherwise) and visible in the body. Form 2: `for_all (i : Idx lo hi) in a...b`, one run-time
  `if hfits : -2^63 ≤ a ∧ b < 2^63 then` machine loop `else` `Int` loop, the body written once and elaborated in both.
- The run-time bodies `instUntypedIndexFinInt64Impl`/`instUntypedIndexFinInt32Impl` with `@[csimp]`
  `instUntypedIndexFinInt64_eq_impl`/`…Int32…` (`Index/Instances/UntypedIndex.lean`): `Int64`/`Int32` reads of `Fin` tensors
  without an `Int` call.
- `Tests/Loop/ForAllNotation.lean` (sections `Int64`, `Int32`), `Tests/Loop/IdxForAll.lean` (the two forms, the stencils,
  the `fail_if_success` cases), and `Tests/IR/IdxIR.lean`, whose sections pin: (a) `Idx64`/`Idx32` are `u64`/`u32`, no
  `obj`; (b) reads and writes of `Float64^[m, n]` at `Idx64`, raw `Int64`, `Idx32` compile to the `Fin` read's one `Nat.mul`
  and one `Nat.add` and one `ureadFloat`/`uwriteFloat`, no `Int` call; (c) a read of `Float64^[Idx 0 m, Idx 0 n]` at `Idx64`
  has no boxing or closure but pins the `Int` offset path (2 `Int64.toInt`, 3 `Int.toNat`); (d) the form-1 loop: `u64`
  counter, nothing of the hot-path preset, no `Int` operation, the bound conversion outside the loop; (e) the form-2
  family: a machine copy with the same properties and a separate `Int` copy; (f) `Reverse`: the three reverse reads;
  (g) slice then read allocates.
- `Benchmarks/IdxStencilBenchmark.lean` (`lean_exe idxStencilBenchmark`), `Benchmarks/CBaseline/idx_stencil.c` and
  `idx_stencil.budget`; the record of the run is `perf/kernels/idx_stencil.jsonl`.

*The measurement.* `scripts/c_baseline.sh --bench idx_stencil --rounds 8 --lean 'env LD_LIBRARY_PATH=.lake/build/lib
.lake/build/bin/idxStencilBenchmark --lines' --c-src Benchmarks/CBaseline/idx_stencil.c --budget
Benchmarks/CBaseline/idx_stencil.budget`, cpu 11. **All 8 rounds passed the gate (gated: true)**: both threads of the core
at most 3 percent busy over 3 s at every round, 1-minute load 1.0 to 3.3 at the gates (4.4 at most during the run);
exit 0, every kernel within its budget; the guards (checksums of the outputs) of the four styles and of C are equal. The
line of the record has `dirty: true`: the working tree of this step was not yet committed. ns per output point, median over
the 8 rounds; (1) is `fin` (the candidates `nat` and `flat` are in the module docstring), (2) raw `Int64` from the `Int64`
loop, (3) `Idx64` form 1, (4) `Idx` over `Int`; the rule-8 columns are (2)/(1) and (3)/(1) against 1.10.

1D three-point stencil `y[i] = (x[i] - 2 * x[i + 1]) + x[i + 2]`:

| n | (1) | (2) | (3) | (4) | C | (2)/(1) | (3)/(1) | (1)/C | (2)/C | (3)/C | (4)/C |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 1024 | 1.77 | 1.81 | 1.79 | 7.46 | 0.105 | 1.020 | 1.007 | 16.9 | 17.2 | 17.0 | 71.1 |
| 16384 | 1.68 | 1.70 | 1.70 | 7.46 | 0.166 | 1.012 | 1.011 | 10.1 | 10.2 | 10.2 | 44.8 |
| 262144 | 1.63 | 1.67 | 1.66 | 7.27 | 0.322 | 1.021 | 1.016 | 5.1 | 5.2 | 5.2 | 22.6 |
| 16777216 | 1.65 | 1.70 | 1.69 | 7.05 | 0.659 | 1.033 | 1.026 | 2.5 | 2.6 | 2.6 | 10.7 |

2D five-point stencil on `A : Float^[m + 2, m + 2]` into `B : Float^[m, m]`:

| m | (1) | (2) | (3) | (4) | C | (2)/(1) | (3)/(1) | (1)/C | (2)/C | (3)/C | (4)/C |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 32 | 11.40 | 12.05 | 12.42 | 23.63 | 0.233 | 1.057 | 1.090 | 48.9 | 51.7 | 53.3 | 101.3 |
| 128 | 10.66 | 11.42 | 11.51 | 22.74 | 0.273 | 1.072 | 1.080 | 39.0 | 41.8 | 42.1 | 83.2 |
| 512 | 10.72 | 11.39 | 11.52 | 22.86 | 0.344 | 1.062 | 1.075 | 31.2 | 33.1 | 33.5 | 66.5 |
| 2048 | 10.73 | 11.39 | 11.56 | 22.86 | 0.733 | 1.062 | 1.078 | 14.6 | 15.5 | 15.8 | 31.2 |

Reverse copy `y[i] = x[n - 1 - i]` (s6; (1) is `x[i.rev]`, (2) `x[n.toInt64 - 1 - i]`, (3) `x[i.rev64]`):

| n | (1) | (2) | (3) | C | (2)/(1) | (3)/(1) | (1)/C | (2)/C | (3)/C |
|---|---|---|---|---|---|---|---|---|---|
| 1024 | 1.94 | 1.38 | 3.63 | 0.140 | 0.711 | 1.876 | 13.9 | 9.9 | 26.0 |
| 16384 | 1.83 | 1.30 | 3.52 | 0.189 | 0.711 | 1.931 | 9.7 | 6.9 | 18.6 |
| 262144 | 1.90 | 1.32 | 3.63 | 0.331 | 0.692 | 1.906 | 5.8 | 4.0 | 11.0 |
| 16777216 | 1.77 | 1.26 | 3.44 | 0.680 | 0.711 | 1.948 | 2.6 | 1.8 | 5.1 |

**Rule 8 is met in every cell of the two stencils**: (2)/(1) is at most 1.072 and (3)/(1) at most 1.090 (2D, m = 32); the
1D loops are within 1.033. There is no miss to explain for the stencils. The reverse copy is not a stencil of rule 8; its
miss of `Idx64` (`rev64`, about 2.6 times `Int64`, 1.9 times `x[i.rev]`) is the s6 finding. Style (4), `Idx` over `Int`, is 4 times (1D) and 2 times (2D)
the others: the `Int` loop copy (`Int.add`, `Int.toNat` per step, section (e)) and the `Int` offset path of section (c);
it is the specification-level form and is not in rule 8.

*One fix made while measuring.* The first 8-round run (not kept) showed (2)/(1) and (3)/(1) at 0.69 to 0.73 in 2D, i.e.
the raw loops faster than "today's fastest". The cause was in the benchmark, not in the library: the 2D candidates of
style 1 read through a local `fun rd`, which the compiler lifts to a lambda (`…D2_fin_spec__0___redArg___lam__0`) and the loop
calls out of line five times per point. The reads are `@[inline]` functions (`D2.rdFin`, `D2.rdFlat`) now, the loops have no
lambda, the candidates were re-timed (module docstring) and the run above is the second one. So the table compares
the new indices with the best of the three NumLean spellings, not with a handicapped one.

*Ratios to C* (reported, not a rule-8 limit): 1D 2.5 to 17 for (1) to (3), falling with the size; 2D 15 to 53. Cause, from
the C the Lean compiler generates for the loops (`.lake/build/ir/Benchmarks/IdxStencilBenchmark.c`); it is the same in all three
styles, which is why they agree:
- C is vectorised (0.1 to 0.7 ns per point in cache) and the Lean loops are scalar; at `n = 2^24`, where memory
  bandwidth limits both, the ratio is 2.5. The 1D loop of (2)/(3) body, per iteration: `lean_int64_dec_lt`, two
  `lean_uint64_once` (the constants `1` and `2` of `i + 1`, `i + 2` are `Int64.ofNat` closed terms, an initialisation
  flag test each time), four `lean_uint64_to_nat` + `lean_unbox` (the index to a `usize` offset, section (b)), three
  `memcpy` reads, and `lean_sarray_ensure_exclusive` before the one write. No allocation, no `Int`, no boxing:
  ```
  v_146 = lean_int64_add(v_i, v_145);                       v_147 = lean_uint64_to_nat(v_i);
  v_148 = lean_unbox(v_147); lean_dec(v_147); v_150 = lean_usize_shift_left(v_148, 3);
  v_151 = ({ double v_; __builtin_memcpy(&v_, lean_sarray_cptr(v_x) + v_150, 8); v_; });  ... (x3)
  v_y = ({ ... b_ = lean_sarray_ensure_exclusive(b_); __builtin_memcpy(lean_sarray_cptr(b_) + o_, &v_, 8); b_; });
  ```
- In 2D every read is the row-major offset of `Tensor.get` in `Nat`: the loop of (2) has 4 `lean_nat_mul`, 7 `lean_nat_add`
  and 6 `lean_uint64_to_nat` per output point (the stride `n + 2` is recomputed in the loop body, the product
  at each read), and `Fin` (1) has the same, which is the s2 finding that the machine reads equal the `Fin` read:
  ```
  v_1013 = lean_nat_add(v_n, 2);            v_1016 = lean_nat_mul(v_1013, v_1014);
  v_1017 = lean_nat_add(v_1015, v_1016);    v_1018 = lean_unbox(v_1017);   -- one read: stride * i + j
  ```
None of this is local to the code of this phase: the loops carry nothing the compiler can hoist (the s3 test pins that no
`Int` operation or conversion is inside them), and the offsets are those of the existing `Tensor.get`. What would
close the gap is outside Phase 3: an offset computed on `USize` for products of `Fin`/machine indices (no `Nat`
arithmetic per read) and `Int64` literals as `u64` constants instead of `once` cells. Recorded, not done.

*Findings carried into Phase 4.* (i) The `Idx`-tensor `Int` offset (s2, section (c) of the IR test): `A[i, j]` on
`Float^[Idx 0 m, Idx 0 n]` computes the size `(hi - lo).toNat` and the offset `(v - lo).toNat` in `Int` at each read, 2
`Int64.toInt` and 3 `Int.toNat`; a tensor over `Fin` read at `Idx64` has none. Removing it needs a run-time offset
path for `Idx` (design change). (ii) Reverse access (s6): `x[:-1:]&[i]` is not expressible (no step in the slice syntax, no
negative stride in `FinHTupleMap`, no `GetElem` on views), the nearest slice-then-read allocates a `Layout` and a `View` per
access (340 to 384 ns) or copies the slice (1456 ns at n = 1024), against 1 to 3 ns for `x[n.toInt64 - 1 - i]`/`x[i.rev]`;
`x[i.rev64]` does `Int.add`, `Int.sub`, `Int64.ofInt` per read (about 2.6 times the `Int64` spelling, 1.9 times `x[i.rev]`). (iii) The two loop
forms put the size hypothesis in the body as `hfits`; a read past the range (`x[i + 2]` on `Float^[n + 2]`) still needs
its own hypothesis (s4).

*Trusted code.* The grep of AGENTS.md ("Trusted run-time code": `unsafe`, `implemented_by`, `lcProof`, `@[extern`) over
`NumLean/` gives 406 lines at the phase base `d1c596a` and 406 now: unchanged. (`check_trusted` does not exist in this
repository.) The `@[csimp]` theorems of s2 are proved and are not in that list; the loops, the macros and the benchmark
add no `unsafe`.

*Rule 1 (additive).* `git diff d1c596a..HEAD` on files that existed at the base: `AGENTS.md` (+1 line, the new module),
`NumLean/Index/Instances/UntypedIndex.lean` (+66, the two run-time bodies, two `@[csimp]` theorems, two lemmas, the module
docstring section), `NumLean/Loop.lean` (+1 import), `NumLean/Loop/ForAll.lean` (+4 -1: a docstring sentence and pointer),
`NumLean/Loop/Internal/RcoNative.lean` (+68 -2: the two instances and two lemmas; the two `-` lines are docstrings that now
also name `Int64` and `Int32`), `NumLean/Loop/Range.lean` (+1 -1, a docstring), `Tests.lean` (+2 imports),
`Tests/Loop/ForAllNotation.lean` (+178, new sections only), `lakefile.lean` (+5, the `lean_exe`), and this note. New files:
`NumLean/Loop/IdxRange.lean`, `Tests/Loop/IdxForAll.lean`, `Tests/IR/IdxIR.lean`, `Benchmarks/IdxStencilBenchmark.lean`,
`Benchmarks/CBaseline/idx_stencil.{c,budget}`, `perf/kernels/idx_stencil.jsonl`. No existing declaration, theorem or test
was changed or removed.

*Builds.* `lake build NumLeanAll Tests idxStencilBenchmark` completes with no warnings and without rebuilding
Mathlib; the log has only the info lines of `Tests/Algebra/VectorSpaceDiamonds.lean`.

## Phase 4: documentation and the report on replacing `Fin n` [done]

- Docstrings and a section in `NumLean/README.md` (short) on integer indices; `AGENTS.md` regenerated.
- Carry in the findings of the Phase 3 record ("Findings carried into Phase 4"): the `Int` offset of `Idx`-indexed
  tensors, reverse access (no signed stride, no `GetElem` on views, `rev64`), the `Nat` row-major offset of `Tensor.get`
  (a `USize` offset would close part of the gap to C), and `Int64` literals as `once` cells.
- `ai/notes/int_index_findings.md`, the input for the decision on `R^[n] := Tensor R (Idx 0 n)`:
  1. Inventory by name and count: declarations of NumLean whose statement or definition mentions `Fin` as a
     tensor index (`Tensor`, `SmallTensor`, `FinHTuple`, `Layout`, kernels, Mathlib bridge), split into
     "generic in the index type already", "mechanical", "needs redesign".
  2. A trial, in `Tests/Index/IdxTrial.lean` only: a local notation for `Idx 0 n`-indexed tensors, one algorithm
     with its Mathlib specification ported to it (a matrix-vector product statement against `Matrix`/
     `EuclideanSpace`, and one iterative algorithm of `Algorithms/`), to show what statements and proofs look
     like: which `Fin` API of Mathlib was missed (`Fin.sum_univ_succ`, `![…]`, `decide`), what replaced it, how
     the `@[numlean_transfer]` set changes.
     *(Phase 4, part 1 of the trial: `@[numlean_transfer]` does not exist in NumLean; the set actually used is the bridge lemmas `linearEquivFun_apply`, `matrixEquiv_apply`, `matrixEquiv_mulVec`, `toRealVec_apply`, `toRealMatrix_apply`, `toRealVec_eq_linearEquivFun`, `toRealMatrix_eq_matrixEquiv`, `toEuclidean_eq_toLp_linearEquivFun`, `Idx.sum_eq_sum_fin`, `Idx.sum_eq_sum_Ico`; all except the last two hold unchanged at `Idx` because they are generic in the index type, and the last two are Phase 1's `Idx` counterparts, so no new transfer lemma is needed, only reindexing along `Idx.equivFin` for Mathlib objects stated at `Fin`.)*
  3. What the simp normal form `x[i]`, `i : Int` costs: lemmas to restate, lemmas that become simpler.
     Count separately the boundary lemmas between a tensor and its `Vector`/`Array` specification (`toVector`,
     `ofFn`, kernel refinements), where an `Int` index meets a `Nat` index and a cast `(i - lo).toNat` appears.
  4. Downstream: for each of SciLean, SciLeanFEM, SciLeanFMM, SciLeanAMR, NumLeanSparse, NumLeanOpenCL, the count
     of `Fin`-as-tensor-index sites and raw `Nat` indexing sites (read only, from the checkouts in `~/scilean/`).
  5. Stored indices: NumLeanSparse's `IndexInteger` is unsigned (`UInt32`/`UInt64`/`Nat`). State what a signed
     class (`Int32`/`Int64`/`Int`) shared by index arithmetic and stored index arrays would look like, and what
     changes at the NumLeanSparse merge. Proposal only.
  6. A recommendation: replace, replace partly (which layers), or keep both, with the phases a replacement plan
     would have.

*(Phase 4, done: items 1 to 6 are answered in `ai/notes/int_index_findings.md`, with the Phase 3 findings carried into its section "Run-time findings from Phase 3".)*

**Exit criterion:** the findings note answers 1–6 with numbers; the trial file builds; no existing public statement
changed in the whole plan (the gate checks the diff of existing files against rule 1).

### Phase 4 record

**What exists.**
- `NumLean/README.md`: the section `# Integer indices` (30 lines: `Idx`, `Idx64`/`Idx32`, raw indices through
  `UntypedIndex`, the two loop forms, the run-time advice) and the extended `Index/` and `Loop/` bullets.
- Docstrings that carry the Phase 3 findings: `Loop.lean`, `Tensor/Basic.lean`, `Index/IdxMachine.lean` (`rev64`/`rev32`),
  `Index/Instances/Idx.lean` (`Idx.instIndexType`). `AGENTS.md` regenerated (`scripts/lint-layout.sh --agents` gives no diff).
- `Tests/Index/IdxTrial.lean` (in `Tests.lean`): part 1, the local notation `R^ᶻ[n]` and the matrix-vector product against `Matrix` and
  `EuclideanSpace`; part 2, `sumExp` and `logSumExpNaive` over `Idx 0 n` with their exact values. No `NumLean/` file changed for it.
- `ai/notes/int_index_findings.md`: the summary, sections 1 to 6, the section "Run-time findings from Phase 3", and the appendix with the
  scan scripts. Answers: (1) 1480 of 5366 declarations mention `Fin` (G 165, M 131, R 866, X 318); (2) the trial and the missing
  lemmas; (3) 28 simp lemmas restated, 43 declarations simpler, 157 boundary theorems of which 8 carry the cast; (4) 8648 sites,
  about 800 raw `Nat` reads, 0 uses of `UntypedIndex` in the six repositories; (5) the class `IndexIntOps`, 56 per-width declarations
  become 25; (6) recommendation: replace partly, flip `R^[n]` last, seven phases R1 to R7 with gate.

**Result of the report** (`ai/notes/int_index_findings.md`, sections 1 to 6; the decisions below are the recommendation, not yet taken).
- *Recommendation: replace partly.* `R^[n]` is `Tensor R (Fin n)` and `R^[Idx 0 n]` already works through the generic API; only the default meaning
  of `R^[n]` would flip, and nothing measured requires it (43 declarations get simpler, 28 simp lemmas are restated, 173 declarations and 4 simp
  lemmas change at the flip, 4.2 times slower `Idx` read path today). Phases of the replacement plan: **R1** `IndexIntOps`/`LawfulIndexIntOps`
  in `Index/IndexInt.lean` (instances `Int32`, `Int64`, `Int`; `toUSize` replaces the `@[csimp]` bodies; one `IdxOf.rev` with an `@[inline]` body;
  56 per-width declarations become 25); **R2** the run-time offset path of `Idx` on `USize` (IR test, style (5) of the benchmark within 1.10 of `Fin`);
  **R3** the loop and sum API at `Idx` (`Fold.sum_entries_rcoInt_eq_sum_idx`, `Fold.finViewInt`, `Fold.fold_rcoInt_eq_sum_idx`, `Fold.fold_hom`,
  a range loop handing out `Idx lo hi`, `Idx.sum_univ_succ`); **R4** the `Fin` bridge at `Idx` (numerals, a literal syntax replacing `![…]`, a simp set);
  then the gate (R2 style (5) in rule 8, the trial re-run without its private helper, the count of 173 re-run on the master of that day);
  **R5** the flip; **R6** the downstream migration, NumLeanSparse first; **R7** the NumLeanSparse merge (`IndexInteger` on `IndexIntOps`, beside R3 and R4
  once R1 is done). R1 to R4 stand without the flip; if the gate fails the end state is "keep both".
- *Trial.* `@[numlean_transfer]` does not exist; the bridge lemmas are generic in the index type, so no new transfer lemma is needed. Missing at `Idx`:
  the sum lemma over `Std.Rco Int` (proved privately in the trial), `Fin.sum_univ_succ`-style lemmas, numerals and `![…]`.
- *Downstream.* 8648 `Fin`-as-index sites over the six repositories, about 800 raw `Nat` reads, 0 uses of `UntypedIndex`, `Idx`, `Idx64`, `Idx32`
  (rule 1 holds); five repositories pin NumLean `68922ed0` (with `STensor`), NumLeanSparse pins `edd7fb83`.
- *Stored indices.* `IndexIntOps` is the proposal for the signed class shared by index arithmetic and NumLeanSparse's `IndexInteger` (option: signed
  and unsigned in two steps, the second gated by an IR check of the signed stored arrays). Proposal only; no Lean file changed.
- *Decisions only Tomáš can take* (findings 6.5): (1) flip `R^[n]` after R4, or stay at "keep both"; (2) whether `IndexIntOps` is a NumLean tier-1
  class before the NumLeanSparse merge (recommended: yes); (3) whether the `USize` offset of R2 may add a law to `ArrayType` (recommended: only if
  `Tensor`'s `size_data` does not already give it); (4) whether `Idx 0 n` gets `OfNat` (R4 reverses the Phase 1 decision); (5) reverse access as views
  with a signed stride (recommended: no). R1 changes `IdxOf` and the per-width lemma names, an API change of Phase 2 declarations that rule 1 does not cover,
  and R5 ends the rule "no existing statement changes": each needs its own approval in the replacement plan.

**Open items of earlier gates (non-blocking, Phase 2 gate).**
1. `idx_bounds` does not prove `x[i.addInt64 1]` on a tensor over `Idx 1 (n + 1)` (`(1 : Int64).toInt` stays an atom in the hypotheses
   that typed shifts add): **still open**. Not touched in Phase 4 (documentation and report only); the fix is described in the Phase 2 gate.
2. The section comment of `Tests/Index/Idx.lean` that named the removed `Idx.instGetElemOfInt`: **closed** in phase-4/s1
   (`grep instGetElemOfInt` over `NumLean/` and `Tests/` finds nothing).

**Rule 1 audit.** `git diff --diff-filter=M edd7fb8..HEAD` lists 17 files that existed at `edd7fb8` (585 insertions, 62 deletions in
all); the others in `git diff --name-status edd7fb8..HEAD` are new (19 files: the `Idx*` sources, `Loop/IdxRange.lean`, `Tactic/IdxBounds.lean`,
the tests, the benchmark and its C baseline and budget, the record `perf/kernels/idx_stencil.jsonl`, and the two notes). Each modified file:

| file | +/- | why it is allowed |
|---|---|---|
| `NumLean/Index/UntypedIndex.lean` | +30 -47 | **the approved exception** (owner decision of 2026-11-16, Phase 2): `idx'` became an input, `equiv` and `dom_equiv` were replaced by `ofRaw` and `ofRaw_injective`; the instances `instRefl`, `Fin n` and the product instance were rewritten for it; the two `Mathlib.Logic.Equiv` imports went. The downstream check holds: no repository uses the class (findings, 4.3) |
| `NumLean/Tensor/Basic.lean` | +6 -3 | the bodies of the two `UntypedIndex` instances of `GetElem` and `SetElem` use `ofRaw` instead of `equiv.invFun` (a consequence of the exception; the statements and instance types are the same); the rest is a docstring |
| `NumLean/Tensor/BasicLemmas.lean` | +225 -1 | additive: 28 new theorems (26 simp lemmas and 2 bridges, findings 3.4); the one removed line is a module docstring line, reworded |
| `NumLean/Loop/Internal/RcoNative.lean` | +68 -2 | additive: two instances and two lemmas for `Int64`/`Int32`; the two removed lines are docstrings that now also name `Int64` and `Int32` |
| `NumLean/Loop/ForAll.lean` | +4 -1 | docstring only |
| `NumLean/Loop/Range.lean` | +1 -1 | docstring only |
| `NumLean/Loop.lean` | +3 -1 | one new import and docstring text |
| `NumLean/Index.lean` | +11 -3 | new imports of the new modules and docstring text |
| `NumLean/Tactic.lean` | +3 -0 | one new import and its docstring bullet |
| `NumLean/README.md` | +35 -2 | documentation: the new section and two folder bullets |
| `AGENTS.md` | +5 -1 | generated: the new modules, `Index/Instances/` 4 files to 6 |
| `Tests.lean` | +5 -0 | five new test imports |
| `Tests/Loop/ForAllNotation.lean` | +178 -0 | new sections only |
| `lakefile.lean` | +5 -0 | the `lean_exe idxStencilBenchmark` |
| `ai/notes/fmm_gaps_plan.md`, `gradbench_primals_plan.md`, `special_functions_step3_plan.md` | +2 -0 each | not part of this plan: the archive marker of commit `1e41654` ("Archive obsolete and finished plan notes"), a line each in notes about other work |

No existing theorem, definition or test was removed or weakened, apart from the exception. The public declarations that existed at `edd7fb8`
and are in these files keep their names and statements: the instances of `UntypedIndex` and of `GetElem`/`SetElem` keep their names (the
`Fin n` and product instances were anonymous at `edd7fb8` and carry the explicit names `instUntypedIndexFinNatLt` and
`instUntypedIndexProdAndFstSnd` at HEAD (`NumLean/Index/UntypedIndex.lean`); the two old anonymous headers, put in a scratch file outside the
repository with a stub class, generate exactly those names (`#check @instUntypedIndexFinNatLt`, `#check @instUntypedIndexProdAndFstSnd`), so no
name changed, as the Phase 2 record says).

**New files: forbidden tokens.** The files of `git diff --name-only --diff-filter=AM edd7fb8..HEAD` that are `.lean` or `.c` were searched with `grep -w`
for the words that rule 9 and the program's check reject (the unproved-goal placeholders, the added assumptions, the native decision procedure and the
unbounded heartbeat option): **no match** (`Tests/Index/IdxTrial.lean` included). The notes are not Lean; the findings note has no match either.

**Build.** `lake build NumLeanAll Tests` passes (4022 jobs, Mathlib not rebuilt). The log has `info:` lines (the instance-name output of
`Tests/Algebra/VectorSpaceDiamonds.lean` and `Tests/Mathlib/AdjointSpace.lean`) and no `warning` line, so there is no new warning; I did not
diff it against a baseline log.

**Left open by the Phase 4 gate (non-blocking).** The docstring of `rev32` (`Index/IdxMachine.lean`) compares against `x[n.toInt64 - 1 - i]`, a
64-bit spelling, where an `Int32` spelling (`n.toInt32 - 1 - i`) fits; to fix when R1 merges `rev64`/`rev32`. The gate read only the end of the
build log, not every warning line. The scans of the findings note are lexical (the raw `Nat` read count of section 4 is an upper bound; the sample of
section 1 was not repeated after the last rule change), and the note says so.
