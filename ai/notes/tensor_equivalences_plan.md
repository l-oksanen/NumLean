# Cleanup C3: Tensor ↔ Mathlib equivalences (2026-10-24)

Owner decision of 2026-10-22 (Tomáš): NumLean's cleanup lane is C1 → G2a/G2b → C2 → G1 (all merged)
→ **C3 (this note)** → C4, one PR each. C3 makes the maps between NumLean tensors and Mathlib types
(`Fin n → X`, `Matrix`, `EuclideanSpace`, flat storage) one consistent family: one canonical map per
coordinate system, everything else derived from it with a one-line bridge, one copy of each lemma.

This note is the brief for every step; read it fully before touching code. Read also
`NumLean/Interfaces/README.md` and `NumLean/Data/Tensor/Algebra/{ToRn,Equiv,Lawful}.lean`. Never
`lake update`, never `lake clean`, never build Mathlib (it is cached). STensor v2
(`stensor_v2_plan.md`) and special functions step 3 may run in parallel; they do not touch
`Data/Tensor/Algebra/`. If either merges while this plan runs, follow master.

## Inventory (on master `9e4b9d0`, after G1)

Files: `NumLean/Data/Tensor/Algebra/{ToRn,Equiv,Lawful,MatrixRounding,Rounding}.lean`,
`Tests/{MatrixRounding,TensorNormedInstances,TensorRounding,ToReal}.lean`. Re-check this table in
step 1 of Phase 1; it is from a grep, not a proof.

| Map | Where | Type | Coordinates |
|---|---|---|---|
| `toRn` | ToRn.lean:76 | `→ EuclideanSpace ℝ (Fin (nI*nX))` from raw storage, `ToReal K` | storage |
| `toCn` | ToRn.lean:123 | `→ EuclideanSpace ℂ (Fin (nI*nX))` | storage |
| `toRnIsometryEquiv` | Lawful.lean:569 | `≃ᵢ` by `ofBijective` (no inverse formula, not linear) | storage |
| `flatK` | Lawful.lean:365 | `→ PiLp 2 (Fin (nI*nX) → K)`, lemmas under `LawfulRCOps` | storage |
| `flatKIsometryEquiv` | Lawful.lean:451 | `≃ᵢ` by `ofBijective`, used only for `CompleteSpace` | storage |
| `toEuclid` | ToRn.lean:64 | `abbrev` for `WithLp.toLp 2` | – |
| `euclideanToFun`/`euclideanInvFun` | Lawful.lean:667,672 | pair index `Fin nI × Fin nX`, unused `[RCLike K]` | **dead** |
| `toEuclidean`/`fromEuclidean` | Lawful.lean:694,698 | `↔ EuclideanSpace X (Fin nI)` | entries |
| `euclideanEquiv` | Lawful.lean:720 | `≃ₗᵢ[K]`, Mathlib `RCLike K`, re-proves add/smul | entries |
| `finvecEquiv` | Equiv.lean:112 | `≃ₗ[K] (Fin nI → X)`, full lawful ring/module stack | entries |
| `matrixEquiv` | Lawful.lean:780, lemmas in Equiv.lean | `Tensor X (I×J) ≃ₗ[K] Matrix (Fin nI) (Fin nJ) X` | entries |
| `toRealVec`/`toRealMatrix` | ToRn.lean:172,176 | `→ Fin nI → ℝ` / `Matrix … ℝ`, `ToReal R` | entries |
| `toComplexVec`/`toComplexMatrix` | ToRn.lean:201,205 | complex analogues | entries |
| `requiv` | RCLike/Basic.lean:544 | `R ≃ ℝ`, not a `RingEquiv` | scalar |

Problems found by the PR #5 sweep (2026-10-22, `PersonalManager/workflows/drafts/pr5-sweep/tensor-equivalences.md`),
still present:

- **The same map twice, with no bridge:**
  - `toRn` is `flatK` at `K := ℝ` (two lemma families, two `≃ᵢ`).
  - `toRealVec` is `toRn` at `nX = 1`.
  - `toEuclidean` is `toLp ∘ finvecEquiv`.
  - `toRealVec` is `finvecEquiv ∘ map toReal`, proved by a detour through `Tensor ℝ I` with `Array ℝ` storage.
- **Duplicate lemmas:**
  - `toEuclidean_matVecMul`/`finvecEquiv_vecMatMul` and `toEuclidean_vecMatMul`/`finvecEquiv_matVecMul`.
  - `euclideanEquiv_matMul` = `finvecEquiv_matMul`; both are `@[simp]` and both are about `matrixEquiv`.
  - Lawful.lean has a block of 18 `private theorem`s that copies Equiv.lean's public lemmas under the same names.
- **Wrong names:** `finvecEquiv_vecMatMul` states `A *ᵥ x` (Mathlib `mulVec`), and `finvecEquiv_matVecMul` states `x ᵥ* A` (swapped). NumLean's `*ᵥ` and Mathlib's `*ᵥ` appear in one statement. `K` is an index type in Equiv.lean's `MatrixEquiv` section and the scalar everywhere else. There are five naming schemes.
- **Assumptions too strong:**
  - There is no plain `Equiv`.
  - `euclideanEquiv` needs Mathlib `RCLike`.
  - The `flatK` lemmas sit under `LawfulRCOps`.
  - The isometry equivs are not linear, although linearity is proven.
- **Missing pieces:** no `fromRn` (it is built inline in `toRn_surjective`), and no `Equiv` packaging of the storage coordinates.

## Design (fixed)

1. **Two coordinate systems, one plain `Equiv` each; everything else is derived from them.**
   - **Entry coordinates, indexed by the tensor's own index type `I`** (`IndexType I n` extends
     `Fintype I`, so Mathlib's `Matrix I J X` and `EuclideanSpace K I` apply directly):
     `Tensor.equivFun : Tensor X I ≃ (I → X)` with `toFun x := fun i => x[i]` and `invFun := Tensor.ofFn`.
     It needs only what `ofFn` needs. This removes every `fromFin`/`toFin` from statements:
     `(A.matVecMul v)[i] = ∑ j, A[i, j] * v[j]` and `matrixEquiv A i j = A[i, j]` read the same.
     A `Fin nI`-indexed version is used only where a theorem really needs `Fin` (none known); it is
     derived by composing with `IndexType.equivFin`, never its own lemma family.
   - **Storage coordinates:** `Tensor.flatEquiv : Tensor X I ≃ (Fin (nI * nX) → K)` from
     `ArrayType`/`HasFlatRepr` (only what the map needs).
2. **Derived maps (unbundled function primary, bundled `…Equiv`; Mathlib's `WithLp.equiv`/`WithLp.linearEquiv` naming):**

   | Name | Definition | Needs | Replaces |
   |---|---|---|---|
   | `Tensor.linearEquivFun` | `≃ₗ[K] (I → X)`, `toEquiv = equivFun` | the ring/module stack, minimal | `finvecEquiv` |
   | `Tensor.matrixEquiv` | `Tensor X (I × J) ≃ₗ[K] Matrix I J X` built from `linearEquivFun` on `I × J` and `Equiv.curry` | same | same name; the one owner of the `mulVec`/`vecMul`/`mul` lemmas |
   | `x.toEuclidean` / `Tensor.euclideanEquiv` | `toLp 2 ∘ equivFun` / `≃ₗᵢ[K] EuclideanSpace X I` = `linearEquivFun ≪≫ₗ (WithLp.linearEquiv …).symm` plus the norm identity | NumLean's own real/complex classes, not Mathlib `RCLike` on the NumLean scalar, if possible | `toEuclidean`/`fromEuclidean`/`euclideanEquiv`, the dead `euclideanToFun`/`InvFun` |
   | `x.toRn` / `Tensor.fromRn` | `toLp 2 ∘ (toReal ∘ ·) ∘ flatEquiv`, and an explicit inverse formula | `ToReal K` (+ what the inverse needs) | `toRn`, the inline inverse in `toRn_surjective` |
   | `Tensor.toRnIsometryEquiv` | `≃ᵢ`, or `≃ₗᵢ[ℝ]` when the scalar model is exact, with `invFun := fromRn` | `LawfulROps K` | `toRnIsometryEquiv`, `flatKIsometryEquiv` (`CompleteSpace` goes through this), `flatK` |
   | `x.toCn` | the complex analogue of `toRn` | `RCOps R K`, `ToReal R` | `toCn` |
   | `x.toRealVec` / `A.toRealMatrix` (+ complex) | `(toReal ∘ ·) ∘ equivFun` / `Matrix.of` of the same | `ToReal R` | same names, now indexed by `I`, `J` |

   One-line bridges, each a theorem:
   - `toRealVec` against `toRn` at `nX = 1`
   - `toEuclidean = toLp ∘ linearEquivFun`
   - `toRealVec = linearEquivFun ∘ map toReal`
   - `toCn` against `toRn` for real data

   The planner may change a name only to follow the naming rules below, and must record why.
3. **One copy of each lemma.**
   - The swapped names become `matrixEquiv_mulVec`/`matrixEquiv_vecMul`/`matrixEquiv_mul` (Mathlib vocabulary). NumLean's `matVecMul`/`vecMatMul` appear only on the tensor side.
   - Delete the private duplicate block in Lawful.lean and the duplicate `euclideanEquiv_matMul`.
   - The `toEuclidean_*` wrappers become `simp` consequences of the `matrixEquiv` lemmas, or are deleted.
4. **Minimal assumptions per declaration.**
   - Plain `Equiv`s need no algebra.
   - Linear equivs need only the module stack.
   - An isometry is a linear isometry wherever linearity is already proven.
   - Use `variable` sections per assumption level, so a declaration cannot pick up a stronger section than it needs.
5. **No transitional code.** Old names are deleted, not deprecated or aliased; every user in NumLean
   moves in the same phase. Downstream projects are not edited; they get a removed/renamed table.
6. **Readable statements** (`workflows/projects/NumLean.json` rules):
   - State bounds with `‖x.toRn‖`, `x.toRealVec`, `matrixEquiv A`, not index sums.
   - Rounding theorems in `Rounding.lean`/`MatrixRounding.lean` move to the new vocabulary where a spelled-out sum or a hand-built coordinate function stands in for a canonical map.
7. **Out of scope:**
   - Making Mathlib types instances of the ops classes (the "single spec" refinement, `projects/NumLean.md` decision A).
   - Upgrading `requiv` to a `RingEquiv`; only if a semilinear `toRn` turns out to be needed, and then ask.
   - `STensor` maps; STensor v2 states its own ℝ specs.

Naming rules (owner, 2026-10-24):
- Operations live in the value's namespace and are used by dot notation (`x.toRn`, `A.toRealMatrix`).
- The unbundled function is primary; the bundled version is `…Equiv`.
- No `…Linear` suffixes, and no `Foo`/`foo` twins.
- Theorem names follow Mathlib from the definition names.
- Conventional Mathlib terms win over invented ones (`mulVec`, `equivFun`).

## Phase 1: Canonical maps, derived maps, all users moved [done]
Workflow-step-build: changed

- Items 1, 2, 5. Rewrite `ToRn.lean`, `Equiv.lean`, and the map section of `Lawful.lean` around
  `equivFun`/`flatEquiv`; move every user in `NumLean/` and `Tests/` to the new names and `I`-indexing,
  in the same phase. File layout is the planner's choice (e.g. one `Algebra/Equiv.lean` for the maps,
  lemmas next to their owners), using `scripts/mv` for moves.
- The `CompleteSpace`/`InnerProductSpace` instances of `ℝ^[I]`/`ℂ^[I]` keep working, now built from
  the derived isometry; `Tests/TensorNormedInstances.lean` checks it. The `#assert_no_instance` bridge
  regression test stays green.

Phase 1 decisions (planner):

1. Layout, with no file moves. `ToRn.lean` holds the algebra-free maps (`equivFun`, `flatEquiv`,
   `toRn`, `fromRn`, `toCn`, `toRealVec`/`toRealMatrix`/`toComplexVec`/`toComplexMatrix`) and their
   bridges. `Lawful.lean` holds the instances and the lawful facts about the storage maps (`toRn`
   algebra and norm, `toRnIsometryEquiv`). `Equiv.lean` holds the bundled entry-coordinate
   equivalences (`linearEquivFun`, `matrixEquiv`, `toEuclidean`/`euclideanEquiv`) with the
   `mulVec`/`vecMul`/`mul` lemmas. Why: `Lawful.lean` needs `flatEquiv`/`toRn`, the bundled
   equivalences need `Lawful.lean`'s instances, and `scripts/mv` only rewrites lines that start with
   `import`, not the `public import` lines used here.
2. `instCompleteSpace` stays one instance for real and complex `K` over `R`. It is proved inside the
   instance from `flatEquiv`, through a local isometry onto `PiLp 2 (fun _ : Fin (nI * nX) => K)`
   with the bridged structure on `K`, because complex scalars have no `ToReal K` and so `toRn`
   cannot reach them. At real scalars `toRnIsometryEquiv.completeSpace` gives the same `Prop`
   (tested).
3. `toRnIsometryEquiv` stays `≃ᵢ`, with `invFun := fromRn`. `Tensor X I` is a `K`-module, not an
   `ℝ`-module, and an `ℝ`-semilinear version would need `requiv` as a `RingEquiv`, which is out of
   scope.
4. The existing maps keep their instance arguments in Phase 1; trimming is Phase 2.
5. The inventory was re-checked and is accurate. In addition, `Lawful.lean` has private copies of
   `Equiv.lean`'s layout lemmas (`memRangeNatCastIdLeaf`, `rowMajorCast*`), which are deleted when
   the entry maps move.
6. `euclideanEquiv : Tensor X I ≃ₗᵢ[K] EuclideanSpace X I` keeps Mathlib `RCLike K` (the norm identity
   uses `PiLp.norm_eq_of_L2`) and is `noncomputable` through `instRCOpsOfRCLike`. It is
   `linearEquivFun.trans (WithLp.linearEquiv 2 K (I → X)).symm` plus `norm_map'`. `toEuclidean`
   (`WithLp.toLp 2 (equivFun x)`) is algebra-free; there is no standalone `fromEuclidean`.
   Trimming the `RCLike` assumption is Phase 2.
7. `matrixEquiv := linearEquivFun ≪≫ₗ LinearEquiv.curry K X I J ≪≫ₗ Matrix.ofLinearEquiv K`.
   `matrixEquiv_apply` (`matrixEquiv A i j = A[i, j]`) and `linearEquivFun_apply` are `rfl`.
   `getElem_matVecMul`/`getElem_vecMatMul`/`getElem_matMul` are the public `I`-indexed entry
   formulas; the `Fin`-indexed `*_fin` versions are `private`.
8. The bridges are theorems: `toRealVec_eq_toRn` (`nX = 1`), `toCn_apply_eq_toRn` (real data, under
   `LawfulRoundingROps`), `toRealVec_eq_linearEquivFun`, `toRealMatrix_eq_matrixEquiv`,
   `toEuclidean_eq_toLp_linearEquivFun` (`rfl`). `toRealVec_eq_linearEquivFun` and
   `toRealMatrix_eq_matrixEquiv` are proved by `ext; simp`, not `rfl`, because `Array.ofFn` does not
   unfold.
9. `MatrixRounding.lean` is `I`-indexed: public bounds take `i : I`, `k : K` and `IsFinite` hypotheses
   on `(A *ᵥ x)[i]`, with no `fromFin`. Its private entry lemmas stay `Fin`-indexed and are applied at
   `IndexType.toFin i`; reindexing goes through the private helper `sum_fromFin`
   (`Equiv.sum_comp (IndexType.equivFin).symm`), and `card_index : Fintype.card I = nI` serves the `√`
   terms.

State at the end of Phase 1 (gate passed): `ToRn.lean` has `equivFun`, `flatEquiv`, `toRn`, `fromRn`,
`toCn`, `toRealVec`/`toRealMatrix`/`toComplexVec`/`toComplexMatrix`; `Lawful.lean` has
`flatEquiv_zero/add/neg/sub/smul`, `toRn_fromRn`, `fromRn_toRn`, and `toRnIsometryEquiv` with
`invFun := fromRn` (simp lemmas by `rfl`); `Equiv.lean` has `linearEquivFun`, `matrixEquiv`,
`toEuclidean`, `euclideanEquiv`, `matrixEquiv_mulVec`/`_vecMul`/`_mul`, `toEuclidean_matVecMul`/
`_vecMatMul`. Removed: `finvecEquiv`(+lemmas), `flatK` family, `flatKIsometryEquiv`,
`euclideanToFun`/`InvFun`, `toEuclid`, Lawful's `toEuclidean`/`fromEuclidean`/`matrixEquiv`/
`euclideanEquiv`, the private layout-lemma copies, and `finvecEquiv_{vecMatMul,matVecMul,matMul}`
(replaced by the `matrixEquiv_*` lemmas). `Tests/{ToReal,MatrixRounding,TensorNormedInstances}.lean`
are ported; `Tests/TensorNormedInstances.lean` also checks `CompleteSpace` transported along
`euclideanEquiv` and `toRnIsometryEquiv` (use `toRnIsometryEquiv.completeSpace`, without `.symm`).
`lake build NumLeanAll Tests` passes with no warnings; the grep for the removed names is empty.

Carried to Phase 2 (item 6, statements): `matVecMul_euclidean_error_le` spells
`(WithLp.toLp 2 … : EuclideanSpace ℝ I)` in full (use `toEuclidean` or an `EuclideanSpace` vocabulary
lemma), and some simp lemmas still carry `(K := K)` in their statements.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; none of the
removed names (`finvecEquiv`, `flatK`, `flatKIsometryEquiv`, `euclideanToFun`, `euclideanInvFun`,
`fromEuclidean` as a standalone def, `toEuclid`) occurs in `NumLean/` or `Tests/` (grep in the gate).

## Phase 2: Lemma consolidation, assumptions, statements, docs

- Items 3, 4, 6. One lemma per fact, at its owner; assumption levels trimmed (show for each map
  the instance arguments before and after in the plan note); rounding statements in the new vocabulary.
- `#print axioms` guards for the bridges, `matrixEquiv_mulVec`/`_vecMul`/`_mul`, `euclideanEquiv`'s
  norm identity and the `toRnIsometryEquiv` inverse.
- Docs:
  - Interfaces/README section "Coordinates": the two coordinate systems, the derived-maps table, which map to use for what (exact reference for bounds: `toRn`; BLAS references: `toRealVec`/`toRealMatrix`; Mathlib linear algebra: `matrixEquiv`/`linearEquivFun`).
  - Plan note: a removed/renamed-names table, and a downstream section for the users outside NumLean: `SciLeanFMM/Spec/Laplace2D/{KernelSpec,TensorSpec,OpsSpec}.lean` and `SciLeanFEM/Assembly/Internal/Spec/Solve.lean`, with the replacement per occurrence. Do not edit those repos.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; axiom guards
pass; no two `@[simp]` lemmas with the same statement in `Data/Tensor/Algebra/` (the gate review checks this).
