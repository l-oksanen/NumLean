import Benchmarks.SmallTensor.Common

/-!
FEM-style quadrature-point kernel on linear tetrahedra, in four versions (Phase 3 benchmark of
the small-tensor v2 plan in `ai/notes/`, rebuilt from PR #11's FEM quadrature benchmark; versions
1–3 are PR #11's, version 4 is written on this plan's `SmallTensor` API).

Input: `n` elements, packed, 12 scalars each (node `a = 0 … 3` at `12 e + 3 a`, coordinates
`x y z`), and a table of `Q = 4` quadrature points: for each point `q` the reference gradients
`∇̂Nₐ(ξ_q)` of the four nodes (`12 q + 3 a`) and the weight `w_q` (at `48 + q`). The table is a
synthetic one (the P1 gradients perturbed per point, so that every point has its own Jacobian).

Per element `e` and point `q`:
* `J = Σₐ xₐ ⊗ ∇̂Nₐ(ξ_q)`, `J i j = ((x₀ᵢ d₀ⱼ + x₁ᵢ d₁ⱼ) + x₂ᵢ d₂ⱼ) + x₃ᵢ d₃ⱼ`;
* `det J` (cofactor expansion along the first row), `J⁻¹ = adj J * (1 / det J)`;
* the physical gradients `gₐ = J⁻ᵀ ∇̂Nₐ(ξ_q)` (`matvec`);
* `accₐ := accₐ + (w_q · det J) • gₐ`, starting from `0`; after the last point the four `accₐ`
  are written to the packed output (`n` × 12 scalars).

**One "element" of the ns-per-element figure is one (element, quadrature point) pair**: the time
of one repetition divided by `n · Q`.

Versions, with the same arithmetic in the same order, so the output buffers agree bit for bit:
1. today's `Float^[3]`/`Float^[3,3]`: node coordinates and the four accumulators are `Float^[3]`
   values (`⊞ i => …`), `J` and `J⁻ᵀ` are `Float^[3,3]` values (`⊞ i j => …`) read with `J[i, j]`,
   `gₐ` is the library's `Tensor.matVecMul`, the accumulation `acc + s • g` the library's tensor
   `+` and `•`; the reference gradients are a precomputed `Array (Float^[3])`;
2. the structures `F3`/`F9` of `Benchmarks/SmallTensor/Common.lean` returned by value from
   `@[noinline]` per-point kernels (`jacobian`, `det`, `inv`ᵀ, `matvec`, the accumulation), with the
   four accumulators carried through the point loop as `F3` structures;
3. `F3`/`F9` read from the packed buffers with `HasFlatRepr.get`, every operation `@[inline]`, and
   the point loop's state passed as 12 scalars;
4. the `SmallTensor` API: `V4.femQuad` on `Tensor (SmallTensor Float h(4, 3)) (Fin n)` (a view of the
   same node buffer), with no hand-written offsets and no closed forms: `X[e]` read once per
   element, a `Fin.foldl` over the points with an `SmallTensor Float h(4, 3)` accumulator starting at
   `0`, per point `J = Xeᵀ Dq` (`transpose`, `matMul`), `acc + (w[q] * J.det) • Dq.matMul J.inv`
   (the generic `det` and `inv` of `NumLean/Data/SmallTensor/Det.lean`), and `out.set e acc` after the
   last point. The table is split outside the timed region into the reference gradients
   (`Tensor (SmallTensor Float h(4, 3)) (Fin Q)`) and the weights (`Float^[Q]`). The four `gₐ` are the
   rows of `D J⁻¹`, whose products `D a j * J⁻¹ j i` are those of version 3's `J⁻ᵀ i j * dₐ j`
   with the factors swapped; the entries of `inv` are `minor * (-r)` where version 3 has
   `cofactor * r` with `minor = -cofactor`, which IEEE gives bit for bit. The nodes of the
   element are read once, before the point loop (as in versions 1 and 2; version 3 reads them at
   every point).

Inputs are built outside the timed region; every repetition rewrites the whole output, which is
threaded through the repetitions (so it stays exclusive) and enters the checksum. The versions are
timed alternately within each trial (`timeRotating`), the minimum over the trials is reported.

Run it pinned to an idle odd P-core thread:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/smallTensorFemBenchmark [trials [n [reps]]]`
(default: 11 trials, `n = 4096` elements, 20 repetitions).

`smallTensorFemBenchmark --lines [trials [n [reps [seed]]]]` is the machine-readable mode read by
`scripts/c_baseline.sh`: it times only version 4 (`V4.run`, the `SmallTensor` API) and prints on stdout
exactly one line `small_tensor_fem n ns_per_op` (ns per (element, quadrature point) pair, the minimum over
the trials) and nothing else there; the checksum of the output goes to stderr as
`guard small_tensor_fem <bits>`. The seed of the inputs is the argument `seed` (default 1), read at run
time, not the clock. The C baseline `Benchmarks/CBaseline/small_tensor_fem.c` has the same arguments,
generates the same inputs, runs version 3's arithmetic and prints the same line and guard.
-/

open NumLean NumLean.Tensor

namespace Benchmarks.SmallTensor.FemQuad

/-- Number of quadrature points. -/
def Q : Nat := 4

/-! ### Shared per-point arithmetic (on `F3`/`F9`) -/

/-- `J = Σₐ xₐ ⊗ dₐ`, `J i j = ((x₀ᵢ d₀ⱼ + x₁ᵢ d₁ⱼ) + x₂ᵢ d₂ⱼ) + x₃ᵢ d₃ⱼ`. -/
@[inline] def jacobian (x0 x1 x2 x3 d0 d1 d2 d3 : F3) : F9 :=
  ⟨x0.x * d0.x + x1.x * d1.x + x2.x * d2.x + x3.x * d3.x,
   x0.x * d0.y + x1.x * d1.y + x2.x * d2.y + x3.x * d3.y,
   x0.x * d0.z + x1.x * d1.z + x2.x * d2.z + x3.x * d3.z,
   x0.y * d0.x + x1.y * d1.x + x2.y * d2.x + x3.y * d3.x,
   x0.y * d0.y + x1.y * d1.y + x2.y * d2.y + x3.y * d3.y,
   x0.y * d0.z + x1.y * d1.z + x2.y * d2.z + x3.y * d3.z,
   x0.z * d0.x + x1.z * d1.x + x2.z * d2.x + x3.z * d3.x,
   x0.z * d0.y + x1.z * d1.y + x2.z * d2.y + x3.z * d3.y,
   x0.z * d0.z + x1.z * d1.z + x2.z * d2.z + x3.z * d3.z⟩

/-- `acc + s • g`. -/
@[inline] def axpy (acc : F3) (s : Float) (g : F3) : F3 := acc.add (F3.smul s g)

/-! ### Inputs -/

/-- A deterministic pseudo-random number in `[0, 1)` (64-bit LCG, the top 53 bits). -/
def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def unit (s : UInt64) : Float := Float.ofNat (s >>> 11).toNat / 9007199254740992.0

/-- `n` tetrahedra: the reference vertices `0, e₁, e₂, e₃`, each perturbed by up to `0.1`, shifted
by a per-element offset. -/
def mkNodes (n : Nat) (seed : UInt64) : Buffer Float := Id.run do
  let mut s := seed
  let mut b : Array Float := Array.mkEmpty (12 * n)
  let ref : Array Float := #[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  for e in [0:n] do
    let off := Float.ofNat (e % 97)
    for k in [0:12] do
      s := lcg s
      b := b.push (ref[k]! + 0.1 * unit s + off)
  return Buffer.ofArray b

/-- The quadrature table: `∇̂Nₐ(ξ_q)` at `12 q + 3 a` (the P1 gradients `(-1,-1,-1)`, `e₁`, `e₂`,
`e₃`, each component perturbed by `0.01 (q + 1) (a + c + 1)`), then the weights `1/24` at
`48 + q`. -/
def mkTable : Buffer Float := Id.run do
  let p1 : Array Float := #[-1, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 1]
  let mut b : Array Float := #[]
  for q in [0:Q] do
    for a in [0:4] do
      for c in [0:3] do
        b := b.push (p1[3 * a + c]! + 0.01 * Float.ofNat ((q + 1) * (a + c + 1)))
  for _ in [0:Q] do
    b := b.push (1.0 / 24.0)
  return Buffer.ofArray b

/-- A checksum that also sees permutations: `Σₖ out[k] · (1 + k mod 7)`. -/
def checksum (out : Buffer Float) : Float := Id.run do
  let mut acc := 0.0
  for k in [0:out.size] do
    acc := acc + out.get! k * Float.ofNat (1 + k % 7)
  return acc

/-! ### Version 1: `Float^[3]` / `Float^[3,3]` -/

namespace V1

/-- Three scalars of `xs` from offset `off`. -/
@[inline] def read3 (xs : Buffer Float) (off : Nat) (h : off + 3 ≤ ArrayType.size xs) : Float^[3] :=
  ⊞ i => ArrayType.get xs (off + i.val) (by omega)

/-- `a[0], a[1], a[2]` written at `off, off + 1, off + 2`. -/
@[inline] def write3 (out : Buffer Float) (off : Nat) (a : Float^[3])
    (h : off + 3 ≤ ArrayType.size out) : Buffer Float :=
  ArrayType.set (ArrayType.set (ArrayType.set out off a[0] (by omega)) (off + 1) a[1]
    (by simp; omega)) (off + 2) a[2] (by simp; omega)

theorem size_write3 (out : Buffer Float) (off : Nat) (a : Float^[3])
    (h : off + 3 ≤ ArrayType.size out) : ArrayType.size (write3 out off a h) = ArrayType.size out := by
  simp [write3]

/-- One quadrature point: the four accumulators updated. -/
def point (x0 x1 x2 x3 d0 d1 d2 d3 : Float^[3]) (w : Float)
    (acc : Float^[3] × Float^[3] × Float^[3] × Float^[3]) :
    Float^[3] × Float^[3] × Float^[3] × Float^[3] :=
  let J : Float^[3, 3] := ⊞ i j =>
    x0[i] * d0[j] + x1[i] * d1[j] + x2[i] * d2[j] + x3[i] * d3[j]
  let det := J[0, 0] * (J[1, 1] * J[2, 2] - J[1, 2] * J[2, 1]) -
    J[0, 1] * (J[1, 0] * J[2, 2] - J[1, 2] * J[2, 0]) +
    J[0, 2] * (J[1, 0] * J[2, 1] - J[1, 1] * J[2, 0])
  let r := 1 / det
  -- `(J⁻¹)ᵀ i j = (J⁻¹) j i = (J[i+1, j+1] J[i+2, j+2] - J[i+1, j+2] J[i+2, j+1]) / det`
  let JinvT : Float^[3, 3] := ⊞ i j =>
    (J[i + 1, j + 1] * J[i + 2, j + 2] - J[i + 1, j + 2] * J[i + 2, j + 1]) * r
  let s := w * det
  let (a0, a1, a2, a3) := acc
  (a0 + s • Tensor.matVecMul JinvT d0, a1 + s • Tensor.matVecMul JinvT d1,
   a2 + s • Tensor.matVecMul JinvT d2, a3 + s • Tensor.matVecMul JinvT d3)

/-- One repetition: every element, every point; the output rewritten. -/
def run (xs : Buffer Float) (dN : Array (Float^[3])) (ws : Array Float) (n : Nat)
    (out : Buffer Float) : Buffer Float :=
  go 0 out
where
  go (e : Nat) (out : Buffer Float) : Buffer Float :=
    if h : e < n ∧ 12 * e + 12 ≤ ArrayType.size xs ∧ 12 * e + 12 ≤ ArrayType.size out then
      let x0 := read3 xs (12 * e) (by omega)
      let x1 := read3 xs (12 * e + 3) (by omega)
      let x2 := read3 xs (12 * e + 6) (by omega)
      let x3 := read3 xs (12 * e + 9) (by omega)
      let z : Float^[3] := ⊞ _ => 0
      let acc := qloop x0 x1 x2 x3 0 (z, z, z, z)
      let (a0, a1, a2, a3) := acc
      let o := 12 * e
      let out := write3 (write3 (write3 (write3 out o a0 (by omega)) (o + 3) a1
        (by simp [size_write3]; omega)) (o + 6) a2 (by simp [size_write3]; omega)) (o + 9) a3
        (by simp [size_write3]; omega)
      go (e + 1) out
    else out
  termination_by n - e
  qloop (x0 x1 x2 x3 : Float^[3]) (q : Nat)
      (acc : Float^[3] × Float^[3] × Float^[3] × Float^[3]) :
      Float^[3] × Float^[3] × Float^[3] × Float^[3] :=
    if q < Q then
      qloop x0 x1 x2 x3 (q + 1)
        (point x0 x1 x2 x3 dN[4 * q]! dN[4 * q + 1]! dN[4 * q + 2]! dN[4 * q + 3]! ws[q]! acc)
    else acc
  termination_by Q - q

end V1

/-! ### Version 2: structures returned by value from `@[noinline]` kernels -/

namespace V2

@[noinline] def jacobianK (x0 x1 x2 x3 d0 d1 d2 d3 : F3) : F9 := jacobian x0 x1 x2 x3 d0 d1 d2 d3
@[noinline] def detK (J : F9) : Float := J.det
@[noinline] def invTK (J : F9) (d : Float) : F9 := (J.inv d).transpose
@[noinline] def matvecK (M : F9) (v : F3) : F3 := M.matvec v
@[noinline] def axpyK (acc : F3) (s : Float) (g : F3) : F3 := axpy acc s g

def run (xs : Buffer Float) (tab : Buffer Float) (n : Nat) (out : Buffer Float) : Buffer Float :=
  go 0 out
where
  go (e : Nat) (out : Buffer Float) : Buffer Float :=
    if h : e < n ∧ 12 * e + 12 ≤ ArrayType.size xs ∧ 12 * e + 12 ≤ ArrayType.size out then
      let x0 : F3 := HasFlatRepr.get xs (12 * e) (by omega)
      let x1 : F3 := HasFlatRepr.get xs (12 * e + 3) (by omega)
      let x2 : F3 := HasFlatRepr.get xs (12 * e + 6) (by omega)
      let x3 : F3 := HasFlatRepr.get xs (12 * e + 9) (by omega)
      let (a0, a1, a2, a3) := qloop x0 x1 x2 x3 0 F3.zero F3.zero F3.zero F3.zero
      let o := 12 * e
      let out1 := HasFlatRepr.set out o a0 (by omega)
      let out2 := HasFlatRepr.set out1 (o + 3) a1 (by simp [out1, HasFlatRepr.size_set]; omega)
      let out3 := HasFlatRepr.set out2 (o + 6) a2
        (by simp [out2, out1, HasFlatRepr.size_set]; omega)
      go (e + 1) (HasFlatRepr.set out3 (o + 9) a3
        (by simp [out3, out2, out1, HasFlatRepr.size_set]; omega))
    else out
  termination_by n - e
  qloop (x0 x1 x2 x3 : F3) (q : Nat) (a0 a1 a2 a3 : F3) : F3 × F3 × F3 × F3 :=
    if hq : q < Q ∧ 12 * q + 12 ≤ ArrayType.size tab ∧ 48 + q < ArrayType.size tab then
      let d0 : F3 := HasFlatRepr.get tab (12 * q) (by omega)
      let d1 : F3 := HasFlatRepr.get tab (12 * q + 3) (by omega)
      let d2 : F3 := HasFlatRepr.get tab (12 * q + 6) (by omega)
      let d3 : F3 := HasFlatRepr.get tab (12 * q + 9) (by omega)
      let w := ArrayType.get tab (48 + q) hq.2.2
      let J := jacobianK x0 x1 x2 x3 d0 d1 d2 d3
      let det := detK J
      let JinvT := invTK J det
      let s := w * det
      qloop x0 x1 x2 x3 (q + 1) (axpyK a0 s (matvecK JinvT d0)) (axpyK a1 s (matvecK JinvT d1))
        (axpyK a2 s (matvecK JinvT d2)) (axpyK a3 s (matvecK JinvT d3))
    else (a0, a1, a2, a3)
  termination_by Q - q

end V2

/-! ### Version 3: structures read from packed buffers, inlined, scalar loop state -/

namespace V3

/-- One quadrature point on the inlined structures; the continuation receives the 12 updated
accumulator components (so that nothing is returned as a structure). -/
@[inline] def point {α : Type} (x0 x1 x2 x3 d0 d1 d2 d3 : F3) (w : Float)
    (a0 a1 a2 a3 : F3) (k : Float → Float → Float → Float → Float → Float → Float → Float →
      Float → Float → Float → Float → α) : α :=
  let J := jacobian x0 x1 x2 x3 d0 d1 d2 d3
  let det := J.det
  let JinvT := (J.inv det).transpose
  let s := w * det
  let b0 := axpy a0 s (JinvT.matvec d0)
  let b1 := axpy a1 s (JinvT.matvec d1)
  let b2 := axpy a2 s (JinvT.matvec d2)
  let b3 := axpy a3 s (JinvT.matvec d3)
  k b0.x b0.y b0.z b1.x b1.y b1.z b2.x b2.y b2.z b3.x b3.y b3.z

def run (xs : Buffer Float) (tab : Buffer Float) (n : Nat) (out : Buffer Float) : Buffer Float :=
  go 0 out
where
  go (e : Nat) (out : Buffer Float) : Buffer Float :=
    if h : e < n ∧ 12 * e + 12 ≤ ArrayType.size xs ∧ 12 * e + 12 ≤ ArrayType.size out then
      let o := 12 * e
      go (e + 1) (qloop o (by omega) 0 0 0 0 0 0 0 0 0 0 0 0 0 out (by omega))
    else out
  termination_by n - e
  /-- The point loop of the element at `o`; its state is the 12 accumulator components, and it
  writes them to `out` after the last point. -/
  qloop (o : Nat) (ho : o + 12 ≤ ArrayType.size xs) (q : Nat)
      (a0x a0y a0z a1x a1y a1z a2x a2y a2z a3x a3y a3z : Float)
      (out : Buffer Float) (hout : o + 12 ≤ ArrayType.size out) : Buffer Float :=
    if hq : q < Q ∧ 12 * q + 12 ≤ ArrayType.size tab ∧ 48 + q < ArrayType.size tab then
      let x0 : F3 := HasFlatRepr.get xs o (by omega)
      let x1 : F3 := HasFlatRepr.get xs (o + 3) (by omega)
      let x2 : F3 := HasFlatRepr.get xs (o + 6) (by omega)
      let x3 : F3 := HasFlatRepr.get xs (o + 9) (by omega)
      let d0 : F3 := HasFlatRepr.get tab (12 * q) (by omega)
      let d1 : F3 := HasFlatRepr.get tab (12 * q + 3) (by omega)
      let d2 : F3 := HasFlatRepr.get tab (12 * q + 6) (by omega)
      let d3 : F3 := HasFlatRepr.get tab (12 * q + 9) (by omega)
      let w := ArrayType.get tab (48 + q) hq.2.2
      point x0 x1 x2 x3 d0 d1 d2 d3 w ⟨a0x, a0y, a0z⟩ ⟨a1x, a1y, a1z⟩ ⟨a2x, a2y, a2z⟩
        ⟨a3x, a3y, a3z⟩ fun b0x b0y b0z b1x b1y b1z b2x b2y b2z b3x b3y b3z =>
          qloop o ho (q + 1) b0x b0y b0z b1x b1y b1z b2x b2y b2z b3x b3y b3z out hout
    else
      let out1 := HasFlatRepr.set out o (⟨a0x, a0y, a0z⟩ : F3) (by omega)
      let out2 := HasFlatRepr.set out1 (o + 3) (⟨a1x, a1y, a1z⟩ : F3)
        (by simp [out1, HasFlatRepr.size_set]; omega)
      let out3 := HasFlatRepr.set out2 (o + 6) (⟨a2x, a2y, a2z⟩ : F3)
        (by simp [out2, out1, HasFlatRepr.size_set]; omega)
      HasFlatRepr.set out3 (o + 9) (⟨a3x, a3y, a3z⟩ : F3)
        (by simp [out3, out2, out1, HasFlatRepr.size_set]; omega)
  termination_by Q - q

end V3

/-! ### Version 4: the `SmallTensor` API -/

namespace V4

/-- The element loop (`Fin.foldl n`) over the nodes `X[e]`, read once per element; the point loop
(`Fin.foldl Q`) with an `SmallTensor Float h(4, 3)` accumulator starting at `0`; per point the Jacobian
`J = Xeᵀ Dq` and `acc + (w[q] * det J) • Dq J⁻¹`; after the last point `out.set e acc`. -/
def femQuad {n Q : Nat} (X : Tensor (SmallTensor Float h(4, 3)) (Fin n))
    (D : Tensor (SmallTensor Float h(4, 3)) (Fin Q)) (w : Float^[Q])
    (out : Tensor (SmallTensor Float h(4, 3)) (Fin n)) : Tensor (SmallTensor Float h(4, 3)) (Fin n) :=
  Fin.foldl n (fun out e =>
    let Xe := X[e]
    let acc := Fin.foldl Q (fun (acc : SmallTensor Float h(4, 3)) q =>
      let Dq := D[q]
      let J := Xe.transpose.matMul Dq
      acc + (w[q] * J.det) • Dq.matMul J.inv) 0
    out.set e acc) out

/-- One repetition on the buffers of versions 2 and 3: `X` is a view of `xs` (no copy), `D` and
`w` are the two parts of the table, split outside the timed region; the output buffer is
rewritten in place. -/
def run {n : Nat} (X : Tensor (SmallTensor Float h(4, 3)) (Fin n))
    (D : Tensor (SmallTensor Float h(4, 3)) (Fin Q)) (w : Float^[Q]) (out : Buffer Float) :
    Buffer Float :=
  if h : ArrayType.size out = n * 12 then (femQuad X D w ⟨out, h⟩).data else out

end V4

/-! ### Driver -/

/-- The inputs of the timed region: version 1's gradients and weights as arrays, and version 4's
views (`X` over the node buffer, the reference gradients `D` and the weights `w`). -/
structure Inputs (n : Nat) where
  xs : Buffer Float
  tab : Buffer Float
  dN : Array (Float^[3])
  ws : Array Float
  X : Tensor (SmallTensor Float h(4, 3)) (Fin n)
  D : Tensor (SmallTensor Float h(4, 3)) (Fin Q)
  w : Float^[Q]

/-- The inputs for `n` elements from `seed`; the nodes as a tensor over `xs` (the same buffer),
the table split into the reference gradients (a tensor of `Q` matrices `4 × 3`) and the weights. -/
def mkInputs (n : Nat) (seed : UInt64) : IO (Inputs n) := do
  let xs := mkNodes n seed
  let tab := mkTable
  let dN : Array (Float^[3]) := Id.run do
    let mut a := #[]
    for k in [0:4 * Q] do
      a := a.push (⊞ (i : Fin 3) => tab.get! (3 * k + i.val))
    return a
  let ws : Array Float := (List.range Q).toArray.map fun q => tab.get! (48 + q)
  let some X := (if h : ArrayType.size xs = n * 12 then
      some (⟨xs, h⟩ : Tensor (SmallTensor Float h(4, 3)) (Fin n)) else none)
    | throw (IO.userError "node buffer of the wrong size")
  let tabD : Buffer Float := Buffer.ofArray ((List.range (12 * Q)).toArray.map tab.get!)
  let some D := (if h : ArrayType.size tabD = Q * 12 then
      some (⟨tabD, h⟩ : Tensor (SmallTensor Float h(4, 3)) (Fin Q)) else none)
    | throw (IO.userError "table of the wrong size")
  let w : Float^[Q] := ⊞ (q : Fin Q) => ws[q.val]!
  return { xs, tab, dN, ws, X, D, w }

/-- `--lines [trials [n [reps [seed]]]]`: version 4 alone, one line on stdout. -/
def mainLines (args : List String) : IO Unit := do
  let trials := (args[0]? >>= String.toNat?).getD 11
  let n := (args[1]? >>= String.toNat?).getD 4096
  let reps := (args[2]? >>= String.toNat?).getD 20
  let seed := (args[3]? >>= String.toNat?).getD 1
  let inp ← mkInputs n seed.toUInt64
  let out0 : Buffer Float := Buffer.ofArray (Array.replicate (12 * n) 0)
  let (ns, outs) ← timeRotating reps trials #[out0] #[V4.run inp.X inp.D inp.w]
  IO.println s!"small_tensor_fem {n} {ns[0]! / Float.ofNat (n * Q)}"
  IO.eprintln s!"guard small_tensor_fem {(checksum outs[0]!).toBits}"

def main (args : List String) : IO Unit := do
  if args.head? == some "--lines" then
    mainLines args.tail
    return
  let trials := (args[0]? >>= String.toNat?).getD 11
  let n := (args[1]? >>= String.toNat?).getD 4096
  let reps := (args[2]? >>= String.toNat?).getD 20
  let loadStart ← loadavg
  IO.println s!"smallTensorFemBenchmark: n = {n} elements, Q = {Q} points, {reps} repetitions, \
    {trials} trials"
  IO.println s!"load at start: {loadStart}"
  -- inputs (outside the timed region; the seed comes from the clock, so nothing is a constant)
  let seed := (← IO.monoNanosNow).toUInt64 % 1000 + 1
  let { xs, tab, dN, ws, X, D, w } ← mkInputs n seed
  let out0 : Buffer Float := Buffer.ofArray (Array.replicate (12 * n) 0)
  let steps : Array (Buffer Float → Buffer Float) :=
    #[V1.run xs dN ws n, V2.run xs tab n, V3.run xs tab n, V4.run X D w]
  let (ns, outs) ← timeRotating reps trials #[out0, out0, out0, out0] steps
  let loadEnd ← loadavg
  let points := Float.ofNat (n * Q)
  let names := #["1 Float^[3]/Float^[3,3]", "2 structures, by value",
    "3 structures, packed, scalar state", "4 SmallTensor API"]
  IO.println s!"{padRight 38 "version"}{padRight 14 "ns/(el, pt)"}{padRight 12 "vs 3"}checksum (bits)"
  for v in [0:4] do
    let c := checksum outs[v]!
    IO.println s!"{padRight 38 names[v]!}{padRight 14 (fmt (ns[v]! / points))}\
      {padRight 12 (fmt (ns[v]! / ns[2]!))}{c} ({c.toBits})"
  let same := (outs.map fun o => (checksum o).toBits).all (· == (checksum outs[0]!).toBits)
  IO.println s!"checksums equal: {same}"
  IO.println s!"load at end: {loadEnd}"

end Benchmarks.SmallTensor.FemQuad

def main (args : List String) : IO Unit := Benchmarks.SmallTensor.FemQuad.main args
