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

## Phase 2: Lemma consolidation, assumptions, statements, docs [done]

- Items 3, 4, 6 (done). One lemma per fact, at its owner; assumption levels trimmed (show for each map
  the instance arguments before and after in the plan note); rounding statements in the new vocabulary.
- `#print axioms` guards for the bridges, `matrixEquiv_mulVec`/`_vecMul`/`_mul`, `euclideanEquiv`'s
  norm identity and the `toRnIsometryEquiv` inverse.
- Docs:
  - Interfaces/README section "Coordinates": the two coordinate systems, the derived-maps table, which map to use for what (exact reference for bounds: `toRn`; BLAS references: `toRealVec`/`toRealMatrix`; Mathlib linear algebra: `matrixEquiv`/`linearEquivFun`).
  - Plan note: a removed/renamed-names table, and a downstream section for the users outside NumLean: `SciLeanFMM/Spec/Laplace2D/{KernelSpec,TensorSpec,OpsSpec}.lean` and `SciLeanFEM/Assembly/Internal/Spec/Solve.lean`, with the replacement per occurrence. Do not edit those repos.

Phase 2 decisions (planner):

1. The storage-map facts that need no tensor ops live in `ToRn.lean`: `toRn_fromRn`, `fromRn_toRn`,
   `toRn_injective`, `toRn_surjective` (under `[ROps K] [ToReal K] [LawfulROps K]`), `flatEquiv_zero`
   (`[Zero K]`, from `zero_def`) and `toRn_zero`. `toRn_zero` is stated under `LawfulRoundingROps K`
   (it only needs `toReal 0 = 0`), so it now also holds at `Float`/`Float32`. `Lawful.lean` keeps what
   needs the tensor ops: `flatEquiv_add/neg/sub/smul`, `toRn_add/neg/sub/smul`, the norm and the
   isometry.
2. `toRn_apply` and `toCn_apply` go through `flatEquiv` (`toRn x k = toReal (flatEquiv x k)`,
   `toCn x k = RCOps.toComplex (flatEquiv x k)`; both `@[simp]`, `rfl`); `flatEquiv_apply` then reaches
   the storage and `flatEquiv_apply'` is the one lemma for the flat view `x.flat[k]`. The primed copies
   `toRn_apply'`/`toCn_apply'` and the unused `flatEquiv_symm_get` (`simp` proves it) were removed.
3. `toReal_rnorm` (`toReal (RNorm.rnorm x) = ‖toRn x‖`) was folded into `norm_toRn`; it differed
   from it by the `rfl` lemma `norm_def`. No user outside the file.
4. The `toEuclidean_*` wrappers (`toEuclidean_matVecMul`, `toEuclidean_vecMatMul`) were deleted.
   Making `toEuclidean_eq_toLp_linearEquivFun` a `simp` lemma would rewrite `toEuclidean` away, which
   breaks it as a normal form, so the Euclidean forms are derived on demand:
   `rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]`.
5. `linearEquivFun`, `matrixEquiv` (and their apply lemmas) and `euclideanEquiv` take
   `[AddCommMonoid X] [Module K X] [HasFlatRepr.LawfulAdd X Ks] [HasFlatRepr.LawfulSMul K X Ks]`
   instead of `[AddCommGroup X]` and `HasFlatRepr.LawfulAddGroupOps`: the proofs use only
   `getElem_add` and `getElem_smul`. The scalar side stays what `instModule : Module K (Tensor X I)`
   takes. `Lawful.lean` has `variable` sections per assumption level (a zero-only level, a
   `[RingOps K] [Star K] [TensorRingOps Ks K]` level, then `LawfulTensorRingOps`, then `LawfulRingOps`),
   so a lemma cannot pick up a stronger level than it needs.
6. `euclideanEquiv` keeps `[RCLike K]`: `HasFlatRepr.LawfulInner`, the only law linking `‖·‖` on `X`
   to its flat components, is stated over Mathlib's `RCLike K`. Trimming it would change that interface
   class, which is outside C3. The docstring says so.
7. `norm_toEuclidean : ‖x.toEuclidean‖ = ‖x‖` was added (`@[simp]`, from `PiLp.norm_eq_of_L2` and
   `norm_eq_sqrt_sum`; it needs neither `LawfulAdd` nor `LawfulSMul`), and `euclideanEquiv`'s
   `norm_map'` is built from it.
8. `matVecMul_euclidean_error_le` reads
   `‖toLp 2 ((A *ᵥ x).toRealVec - A.toRealMatrix *ᵥ x.toRealVec)‖ ≤ γ * ‖toLp 2 (|A.toRealMatrix| *ᵥ |x.toRealVec|)‖ + √nI * ε`
   (with `open WithLp`, the `let N u η γ ε` header unchanged), instead of the two
   `(WithLp.toLp 2 … : EuclideanSpace ℝ I)` ascriptions. The remaining statements of `Rounding.lean` and
   `MatrixRounding.lean` already used `‖toRn x‖`, `toRealVec`, `toRealMatrix`. `MatrixRounding.lean`
   has `variable` sections per level and no `omit`.
9. `Tests/TensorEquivAxioms.lean` holds the `#guard_axioms` for the bridges (`toRealVec_eq_toRn`,
   `toCn_apply_eq_toRn`, `toRealVec_eq_linearEquivFun`, `toRealMatrix_eq_matrixEquiv`,
   `toEuclidean_eq_toLp_linearEquivFun`, `linearEquivFun_toEquiv`), the products
   (`matrixEquiv_mulVec/_vecMul/_mul`, `getElem_matVecMul/_vecMatMul/_matMul`), the Euclidean norm
   identity (`euclideanEquiv`, `norm_toEuclidean`) and the storage inverse (`toRnIsometryEquiv`,
   `toRnIsometryEquiv_symm_apply`, `toRn_fromRn`, `fromRn_toRn`). It is imported by `Tests.lean`.
10. `NumLean/Interfaces/README.md` has the section "Coordinates" (the two coordinate systems, the
    derived-maps table, which map to use for what); the module docstrings of `ToRn.lean`, `Lawful.lean`,
    `Equiv.lean` and `MatrixRounding.lean` agree with it.

State at the end of Phase 2 (gate passed): items 3, 4 and 6 are done, plus the axiom guards and the
docs. `lake build NumLeanAll Tests` passes with no warnings; the grep for the removed names (including
the Phase 2 ones) is empty; no two `@[simp]` lemmas in `Data/Tensor/Algebra/` state the same fact (read
by the gate, not by a `#check` file). The tables below record the assumption changes and the removed
names.

Carried forward (small, none blocks the phase):
- The Normed tier of `Lawful.lean` (`reK_*`, `star_inner`, `inner_eq_dot`, `norm_eq_sqrt_sum`) still
  uses `omit … in`. It predates Phase 2, and the declarations take only what they need.
- The README "derived maps" table: the `toCn` row leaves out `FieldOps R`, and the
  `toRnIsometryEquiv` row leaves out `HasDefaultFlatRepr K Ks` (not a common tensor argument for the
  table's purpose); both should be added when the README is next touched.
- `MatrixRounding.lean` still uses `K` as an index type (`L` is the name used in `Equiv.lean`),
  and has a number of lines over 100 bytes, some of them older docstrings.
- `Equiv.lean` has a few lines over 100 bytes by byte count (probably multi-byte characters).

### Phase 2: instance arguments before and after

The "before" column is the end of Phase 1 (`223aa8f`, which per Phase 1 decision 4 keeps the instance
arguments of master `9e4b9d0` for the maps that existed there); "after" is the tree at the end of
Phase 2. Both were read from `#check`-style listings of the instance-implicit binders of the compiled
declarations (a scratch file against each tree, not committed), not from memory. The arguments common to
every tensor are left out: `HasDefaultFlatRepr X Ks`, `ArrayType Ks K`, `HasFlatRepr X Ks nX`,
`IndexType I nI` (with `R`/`Rs` for `X`/`Ks` and `J`/`L` for further indices in the `R`-statements).
"Same" means the list is unchanged; a lemma that only moved between files is "same" too. Where the
order of the binders changed but not the set, the row says so.

| Map or lemma group | Before | After |
|---|---|---|
| `equivFun`, `flatEquiv`, `toEuclidean` | none | same |
| `flatEquiv_zero` | `RingOps K` | `Zero K` |
| `flatEquiv_add/neg/sub` | `HasDefaultFlatRepr K Ks`, `RingOps K`, `Star K`, `LawfulRingOps K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K` | same set (`LawfulRingOps K` now declared last, in its own level) |
| `flatEquiv_smul` | `HasDefaultFlatRepr K Ks`, `RingOps K`, `Star K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K` | same |
| `toRn`, `fromRn` | `ToReal K` | same |
| `toRn_fromRn`, `fromRn_toRn`, `toRn_injective`, `toRn_surjective` | `ROps K`, `ToReal K`, `LawfulROps K` (no tensor ops) | same; the lemmas moved from `Lawful.lean` to `ToRn.lean` |
| `toRn_zero` | `ROps K`, `ToReal K`, `LawfulROps K` | `ROps K`, `ToReal K`, `LawfulRoundingROps K` (also holds at floats) |
| `toRn_add/neg/sub/smul` | `HasDefaultFlatRepr K Ks`, `ROps K`, `ToReal K`, `LawfulROps K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K` | same set, with `HasDefaultFlatRepr K Ks` placed before `TensorRingOps Ks K` (which depends on it) |
| `toCn` | `FieldOps R`, `RCOps R K`, `ToReal R` | same |
| `toCn_apply_eq_toRn` | `ROps K`, `ToReal K`, `LawfulRoundingROps K` | same |
| `toRealVec`, `toRealMatrix` | `ToReal R` | same |
| `toComplexVec`, `toComplexMatrix` | `FieldOps R'`, `RCOps R' R`, `ToReal R'` | same |
| `linearEquivFun`, `matrixEquiv` | `HasDefaultFlatRepr K Ks`, `CommRing K`, `Star K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K`, `AddCommGroup X`, `Module K X`, `HasFlatRepr.LawfulAddGroupOps X Ks` | the same scalar side; `AddCommMonoid X`, `Module K X`, `HasFlatRepr.LawfulAdd X Ks`, `HasFlatRepr.LawfulSMul K X Ks` |
| `matrixEquiv_mulVec`, `_vecMul`, `_mul` | `CommRing R`, `Star R`, `TensorRingOps Rs R`, `LawfulTensorRingOps Rs R` | same |
| `euclideanEquiv` | `HasDefaultFlatRepr K Ks`, `RCLike K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K`, `NormedAddCommGroup X`, `InnerProductSpace K X`, `HasFlatRepr.LawfulAddGroupOps X Ks`, `HasFlatRepr.LawfulInner X Ks` | the same, with `HasFlatRepr.LawfulAdd X Ks` and `HasFlatRepr.LawfulSMul K X Ks` in place of `LawfulAddGroupOps` (`RCLike K` kept, decision 6) |
| `norm_toEuclidean` (new) | – | `HasDefaultFlatRepr K Ks`, `RCLike K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K`, `NormedAddCommGroup X`, `InnerProductSpace K X`, `HasFlatRepr.LawfulInner X Ks` |
| `toRnIsometryEquiv`, `norm_toRn` | `HasDefaultFlatRepr K Ks`, `ROps K`, `ToReal K`, `LawfulROps K`, `TensorRingOps Ks K`, `LawfulTensorRingOps Ks K` | same set (order as for `toRn_add`) |

The flat-data lemmas of `Lawful.lean` (`get_data_*`, `getElem_add/sub/smul/neg/axpy`,
`nsmul_eq_smul`, `zsmul_eq_smul`) have the section levels of decision 5 and no `omit … in`;
`get_data_zero` needs only `[Zero K]`, and `lt_size_data_of`, `getElem_zero`, `getElem_one` do not take
`HasDefaultFlatRepr K Ks`.

### Phase 2: removed, renamed and retyped names

Phase 1 (from `git diff 9e4b9d0 223aa8f -- NumLean Tests`):

| Old | Replacement |
|---|---|
| `finvecEquiv` | `Tensor.linearEquivFun` |
| `finvecEquiv_zero/add/neg/sub/smul` | the linear-equivalence lemmas `map_zero`, `map_add`, `map_neg`, `map_sub`, `map_smul` of `linearEquivFun`, or `getElem_zero/add/neg/sub/smul` entrywise |
| `finvecEquiv_vecMatMul` (stated `A *ᵥ x` with Mathlib `mulVec`) | `matrixEquiv_mulVec` |
| `finvecEquiv_matVecMul` (stated `x *ᵥ A` with `vecMul`) | `matrixEquiv_vecMul` |
| `finvecEquiv_matMul`, `euclideanEquiv_matMul` | `matrixEquiv_mul` (the index type of the second factor is now `L`, not `K`) |
| `toEuclidean_matVecMul`, `toEuclidean_vecMatMul` (kept in Phase 1) | removed in Phase 2, see below |
| `getElem_matVecMul_fin`, `getElem_vecMatMul_fin`, `getElem_matMul_fin` (public) | now `private`; use the `I`-indexed `getElem_matVecMul`, `getElem_vecMatMul`, `getElem_matMul` |
| `toRealVec_eq_finvecEquiv` | `toRealVec_eq_linearEquivFun` |
| `flatK` | `flatEquiv` (the coordinates in `Fin (nI * nX) → K`); for the `ℓ²` point use `WithLp.toLp 2 (flatEquiv x)` |
| `norm_flatK` | `norm_toRn` at real scalars; for a general `K` the `√(∑ ‖xₖ‖²)` form is `toReal_rnorm_eq_sqrt_sum` |
| `flatK_injective`, `flatK_surjective` | `flatEquiv.injective`, `flatEquiv.surjective` |
| `flatK_zero/add/neg/sub/smul` | `flatEquiv_zero/add/neg/sub/smul` (equalities in `Fin (nI * nX) → K`, not `PiLp`) |
| `flatKIsometryEquiv` | `flatEquiv` for the coordinates, `toRnIsometryEquiv` at real scalars; `CompleteSpace` is `instCompleteSpace` |
| `euclideanToFun`, `euclideanInvFun`, `getComp_euclideanInvFun` (dead, pair index `Fin nI × Fin nX`) | none; the component form of `euclideanEquiv.symm v` is `Tensor.ofFn (WithLp.ofLp v)` (`euclideanEquiv_symm_apply`) |
| `toEuclidean` (to `EuclideanSpace X (Fin nI)`) | `Tensor.toEuclidean`, now to `EuclideanSpace X I` |
| `fromEuclidean` | `euclideanEquiv.symm` or `Tensor.ofFn (WithLp.ofLp v)` |
| `toEuclid v` (`abbrev` for `WithLp.toLp 2 v`), `toEuclid_apply` | `WithLp.toLp 2 v` |
| retyped, same name: `toRealVec`, `toRealMatrix`, `toComplexVec`, `toComplexMatrix` | now `I`-indexed: `Tensor R I → I → ℝ`, `Tensor R (I × J) → Matrix I J ℝ` (and `ℂ`) |
| retyped, same name: `matrixEquiv`, `toRealMatrix_eq_matrixEquiv` | `Matrix I J X` (was `Matrix (Fin nI) (Fin nJ) X`); the bridge no longer needs `(K := ℝ) (Ks := Array ℝ)` |
| retyped, same name: `euclideanEquiv` | targets `EuclideanSpace X I`, is `linearEquivFun.trans (WithLp.linearEquiv 2 K (I → X)).symm` plus the norm identity |
| retyped, same name: `toRnIsometryEquiv` | `invFun := fromRn` (so `toRnIsometryEquiv.symm w = fromRn w` by `rfl`); was `Equiv.ofBijective toRn …` |
| moved, same name: `data_ext` | `Lawful.lean` → `ToRn.lean` |

Phase 2:

| Old | Replacement |
|---|---|
| `toRn_apply'` | `toRn_apply` then `flatEquiv_apply'`: `rw [toRn_apply, flatEquiv_apply']` |
| `toCn_apply'` | `toCn_apply` then `flatEquiv_apply'` |
| `flatEquiv_symm_get` | `simp` (`flatEquiv_symm_apply_data`, `ArrayType.get_ofFn`) |
| `toReal_rnorm` (`toReal (RNorm.rnorm x) = ‖toRn x‖`) | `(norm_toRn x).symm` with `norm_def` (`toReal (RNorm.rnorm x) = ‖x‖` by `rfl`) |
| `toEuclidean_matVecMul` | `rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_mulVec]` |
| `toEuclidean_vecMatMul` | `rw [toEuclidean_eq_toLp_linearEquivFun, matrixEquiv_vecMul]` |
| (assumption change) `toRn_zero` under `LawfulROps K` | the same name under `LawfulRoundingROps K` |
| (assumption change) `linearEquivFun`, `matrixEquiv`, `euclideanEquiv` with `AddCommGroup X` and `LawfulAddGroupOps` | `AddCommMonoid X`, `LawfulAdd`, `LawfulSMul`; `LawfulAddGroupOps` extends both through `LawfulAddMonoidOps`, so every old instance still applies |

### Phase 2: downstream users (not edited)

Read from `/home/tskrivan/scilean`, as of 2026-10-24, line numbers from a fresh grep. The
replaced statements were checked by elaborating them in a scratch file (not committed) against this
tree at `ℂ` and `ℝ` scalars with `Array` storage; the instance arguments of the trimmed binders are
satisfied there. The downstream packages themselves were not built.

| File:line | Occurrence | Replacement |
|---|---|---|
| `SciLeanFMM/SciLeanFMM/Spec/Laplace2D/TensorSpec.lean:21–22` | local `abbrev matrixEquiv` := `Tensor.matrixEquiv A` at `Fin m × Fin n` | no change (`Matrix (Fin m) (Fin n) ℂ` is `Matrix I J X` at `I := Fin m`, `J := Fin n`) |
| `TensorSpec.lean:27–30` | `NumLean.Tensor.getElem_matVecMul_fin (R := ℂ) (I := Fin m) (J := Fin n) (A := A) (x := x) i` (now private) | `NumLean.Tensor.getElem_matVecMul (R := ℂ) (I := Fin m) (J := Fin n) A x i`, which states the goal directly (drop the `simpa [IndexType.fromFin]`) |
| `TensorSpec.lean:35–38` | `NumLean.Tensor.getElem_matMul_fin (R := ℂ) (I := Fin m) (J := Fin n) (K := Fin k) (A := A) (B := B) i r` (now private) | `NumLean.Tensor.getElem_matMul (R := ℂ) (I := Fin m) (J := Fin n) (L := Fin k) (A := A) (B := B) i r` |
| `TensorSpec.lean:43` | `finvecEquiv (A *ᵥ x) = (matrixEquiv A).mulVec (finvecEquiv x)` | `linearEquivFun (A *ᵥ x) = (matrixEquiv A).mulVec (linearEquivFun x)` (qualify as `Tensor.linearEquivFun`) |
| `TensorSpec.lean:44–45` | `NumLean.Tensor.finvecEquiv_vecMatMul (R := ℂ) (I := Fin m) (J := Fin n) (A := A) (x := x)` | `NumLean.Tensor.matrixEquiv_mulVec` with the same named arguments |
| `TensorSpec.lean:51–52` | `NumLean.Tensor.finvecEquiv_matMul (R := ℂ) (I := Fin m) (J := Fin n) (K := Fin k) (A := A) (B := B)` | `NumLean.Tensor.matrixEquiv_mul (R := ℂ) (I := Fin m) (J := Fin n) (L := Fin k) (A := A) (B := B)` |
| `TensorSpec.lean:55–56` | local `@[simp] theorem finvecEquiv_apply … := rfl` | delete it and use `Tensor.linearEquivFun_apply` (`(linearEquivFun x) i = x[i]`, `@[simp]`, `rfl`), or rename the local lemma `linearEquivFun_apply` |
| `SciLeanFMM/SciLeanFMM/Spec/Laplace2D/KernelSpec.lean:231` | `apply Tensor.finvecEquiv.injective` | `apply Tensor.linearEquivFun.injective` |
| `KernelSpec.lean:228–229, 248` | `matrixEquiv A`, `matrixEquiv_entry` (local, `OpsSpec`) | no change |
| `SciLeanFMM/SciLeanFMM/Spec/Laplace2D/OpsSpec.lean:24–25` | local `matrixEquiv_entry … := rfl` | duplicates `Tensor.matrixEquiv_apply`; optional: delete and use that. No change needed |
| `OpsSpec.lean:175, 186, 248, 259, 366, 377` | `finvecEquiv (scale… )` in `hinput`/`houtput` statements | `Tensor.linearEquivFun (scale… )` |
| `OpsSpec.lean:177, 250, 368` | `simpa [… , finvecEquiv_apply]` | `simpa [… , Tensor.linearEquivFun_apply]` (or the local lemma renamed as in `TensorSpec.lean:55`) |
| `OpsSpec.lean:190, 263, 381` | `apply Tensor.finvecEquiv.injective` | `apply Tensor.linearEquivFun.injective` |
| `OpsSpec.lean:126–382` (other `matrixEquiv …` uses, `tensor_mulVec_matrixEquiv`) | `matrixEquiv`, `matrixEquiv_entry`, `tensor_mulVec_matrixEquiv` (local) | no change |
| `SciLeanFEM/SciLeanFEM/Assembly/Internal/Spec/Solve.lean:103` | `Module.Finite.equiv (Tensor.finvecEquiv (K := ℝ) (I := Fin A.n) (X := ℝ)).symm` | `Module.Finite.equiv (Tensor.linearEquivFun (K := ℝ) (I := Fin A.n) (X := ℝ)).symm` |

No other occurrence of a removed or renamed name (`finvecEquiv*`, `*_fin`, `flatK*`, `toEuclid`,
`fromEuclidean`, `euclideanToFun`, `toRn_apply'`, `toReal_rnorm`, `toEuclidean_matVecMul`) is in these four
files. Other trees under `/home/tskrivan/scilean/SciLeanFMM/.agentcall/fmm-laplace3d-plan-phase-*`
carry copies of the same Laplace2D specs (`FastMultipoleMethod/Spec/Laplace2D/{TensorSpec,KernelSpec,OpsSpec}.lean`
and `Spec/Flat/Laplace2D/ErrorBound.lean`); they are other plans' worktrees, were not read for this
table, and need the same replacements if they build against this NumLean.

**Exit criterion:** `lake build NumLeanAll Tests` passes with no new warnings; no `sorry`; axiom guards
pass; no two `@[simp]` lemmas with the same statement in `Data/Tensor/Algebra/` (the gate review checks this).
