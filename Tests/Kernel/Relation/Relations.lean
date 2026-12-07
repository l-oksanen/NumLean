/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Util
public meta import Tests.Kernel.Util

/-!
# Gathers through a relation with its transpose: adjoints without scatter

Every kernel here is per-element (one writer per output element, a fixed order of additions). An adjoint is
written as a gather over the **backward** enumeration of the relation its primal reads through
(`NumLean/Kernel/Relation/Rel.lean`).

**The grid** (no index array). `varLap`: the Laplacian `∇·(κ∇u)` on a grid of `ny x nx` nodes with one coefficient
per cell (`κ : [ny - 1, nx - 1]`); the coefficient of a face is the mean of its two cells, a cell outside the grid
has `κ = 0` (no flux through the boundary). As a gather: slot `(sy, sx)` of the node `i` reads the cell
`i + (sy - 1, sx - 1)` and the two neighbours of `i` along that cell,

    y i = ∑ (sy, sx), κ[cell] * ½ (u[i + (0, 2 sx - 1)] + u[i + (2 sy - 1, 0)] - 2 u[i]).

* `varLapAdjU`: the adjoint with respect to `u`, a gather over the backward enumerations of the two node shifts
  (the shifts by the negated offsets; the weight `κ[cell]` is read at the destination the enumeration returns);
* `varLapAdjKappa`: the adjoint with respect to `κ`, a launch over the **cells**: a gather over the backward
  enumeration of the node-to-cell shift.

**The table** (an unstructured mesh). `p1Apply`: the action of the P1 stiffness matrix with one coefficient per
triangle, one work item per node: a gather over the transpose of the connectivity (a row of `ptr`/`items` per
node, its length varies). `p1AdjKappa`: its adjoint with respect to the coefficient, a launch over the triangles
that gathers through the connectivity itself.

Each kernel is run on host tensors (the interpreter) in `Float64` and compared with a plain Lean reference that
mirrors its order of operations (bit for bit), and with a textbook reference written as the loop one would write
by hand (for the adjoints: the **scatter-add** loop), within rounding. The transpose identities
`⟨J v, w⟩ = ⟨v, Jᵀ w⟩` are checked on the results. The same launches on device tensors, bit for bit against the
host, and the integer widths of the launches are tested in NumLeanOpenCL.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Relations

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang

/-! ### The grid shift with two axes on points, the specification side of `shiftIdx` -/

/-- One axis: the index `i + off` of an axis with `m` points, or nothing outside. -/
def shift1 (m : Nat) (off : Int) (i : Nat) : Option (Fin m) :=
  if h : 0 ≤ (i : Int) + off ∧ (i : Int) + off < m then some ⟨((i : Int) + off).toNat, by omega⟩ else none

/-- Two axes: the point `(iy + dy, ix + dx)` of the grid `my x mx`, or nothing outside. -/
def shiftPt (my mx : Nat) (dy dx : Int) (iy ix : Nat) : Option (Fin my × Fin mx) :=
  (shift1 my dy iy).bind fun jy => (shift1 mx dx ix).map fun jx => (jy, jx)

/-- An optional point of a grid `my x mx` as a row-major position: `-1` for nothing. -/
def enc2 {my mx : Nat} : Option (Fin my × Fin mx) → Int
  | some j => ((j.1.val * mx + j.2.val : Nat) : Int)
  | none => -1

theorem shift1_eq_some_iff (m : Nat) (off : Int) (i : Nat) (j : Fin m) :
    shift1 m off i = some j ↔ (j.val : Int) = i + off := by
  unfold shift1
  split
  · rw [Option.some.injEq, Fin.ext_iff]
    simp only
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem shiftPt_eq_some_iff (my mx : Nat) (dy dx : Int) (iy ix : Nat) (j : Fin my × Fin mx) :
    shiftPt my mx dy dx iy ix = some j ↔ (j.1.val : Int) = iy + dy ∧ (j.2.val : Int) = ix + dx := by
  obtain ⟨jy, jx⟩ := j
  simp only [shiftPt, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩
    exact ⟨(shift1_eq_some_iff _ _ _ _).mp ha, (shift1_eq_some_iff _ _ _ _).mp hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨jy, (shift1_eq_some_iff _ _ _ _).mpr h1, jx, (shift1_eq_some_iff _ _ _ _).mpr h2, rfl, rfl⟩

/-- The forward enumeration of `Rel.shift2` is `shiftPt`. -/
theorem shift2_fwd (ny nx my mx s : Nat) (off : Nat → Int × Int) (i : Fin ny × Fin nx) (k : Nat) :
    (Rel.shift2 ny nx my mx s off).fwd i k = shiftPt my mx (off k).1 (off k).2 i.1.val i.2.val :=
  Option.ext fun j => by rw [Rel.Lemmas.shift2_fwd_eq_some_iff, shiftPt_eq_some_iff]

/-- The backward enumeration of `Rel.shift2` is `shiftPt` by the negated offsets. -/
theorem shift2_bwd (ny nx my mx s : Nat) (off : Nat → Int × Int) (j : Fin my × Fin mx) (k : Nat) :
    (Rel.shift2 ny nx my mx s off).bwd j k
      = (shiftPt ny nx (-(off k).1) (-(off k).2) j.1.val j.2.val).map fun i => (i, k) := by
  rw [Rel.Lemmas.shift2_bwd, shift2_fwd]

/-- **The kernel side is the specification side**: on the row-major position of the point `(iy, ix)`, `shiftFlat`
is the encoding of `shiftPt`. -/
theorem shiftFlat_eq_enc2 (nx my mx : Nat) (dy dx : Int) (iy ix : Nat) (hix : ix < nx) :
    Rel.shiftFlat ((iy * nx + ix : Nat) : Int) nx my mx dy dx = enc2 (shiftPt my mx dy dx iy ix) := by
  have hd : ((iy * nx + ix : Nat) : Int).tdiv (nx : Int) = (iy : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hix, Nat.zero_add]
  have hm : ((iy * nx + ix : Nat) : Int).tmod (nx : Int) = (ix : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
    norm_cast
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hix]
  unfold Rel.shiftFlat
  rw [hd, hm]
  unfold shiftPt shift1
  by_cases hy : 0 ≤ (iy : Int) + dy ∧ (iy : Int) + dy < my
  · by_cases hx : 0 ≤ (ix : Int) + dx ∧ (ix : Int) + dx < mx
    · rw [ite_eq_left ⟨Int.natCast_nonneg _, hy.1, hy.2, hx.1, hx.2⟩, dite_eq_left hy, dite_eq_left hx]
      simp only [Option.bind_some, Option.map_some, enc2]
      push_cast
      rw [Int.toNat_of_nonneg hy.1, Int.toNat_of_nonneg hx.1]
    · rw [ite_eq_right (fun h => hx ⟨h.2.2.2.1, h.2.2.2.2⟩), dite_eq_left hy, dite_eq_right hx]
      rfl
  · rw [ite_eq_right (fun h => hy ⟨h.2.1, h.2.2.1⟩), dite_eq_right hy]
    rfl


/-! ### The grid kernels -/

/-- `y = ∇·(κ∇u)`: nodes `[ny, nx]`, cells `[my, mx] = [ny - 1, nx - 1]`. -/
def varLap : ElemKernel .real := kernel% [kappa[my, mx], u[ny, nx]] =>
  let mut acc : real := 0
  for sy in [0:2] do
    for sx in [0:2] do
      -- forward enumerations: the cell of the slot, and the neighbours along it
      let c := shiftIdx(gid, nx, my, mx, sy - 1, sx - 1)
      let jx := shiftIdx(gid, nx, ny, nx, 0, 2 * sx - 1)
      let jy := shiftIdx(gid, nx, ny, nx, 2 * sy - 1, 0)
      acc := acc + kappa[c] * (0.5 * (u[jx] + u[jy] - 2.0 * u[gid]))
  return acc

/-- The adjoint of `u ↦ varLap κ u`: `ū j = ∑ i, w i ∂(y i)/∂(u j)`, as a gather. The node `j` is read as an
x-neighbour by `ix = j - (0, 2 sx - 1)` and as a y-neighbour by `iy = j - (2 sy - 1, 0)` (backward enumerations),
each through the slot `(sy, sx)`, with the weight `½ κ[cell of that slot of the reader]`; and by itself. -/
def varLapAdjU : ElemKernel .real := kernel% [kappa[my, mx], w[ny, nx]] =>
  let mut acc : real := 0
  for sy in [0:2] do
    for sx in [0:2] do
      let ix := shiftIdx(gid, nx, ny, nx, 0, 1 - 2 * sx)
      let iy := shiftIdx(gid, nx, ny, nx, 1 - 2 * sy, 0)
      let cx := shiftIdx(ix, nx, my, mx, sy - 1, sx - 1)
      let cy := shiftIdx(iy, nx, my, mx, sy - 1, sx - 1)
      let c := shiftIdx(gid, nx, my, mx, sy - 1, sx - 1)
      acc := acc + (0.5 * (kappa[cx] * w[ix] + kappa[cy] * w[iy]) - kappa[c] * w[gid])
  return acc

/-- The adjoint of `κ ↦ varLap κ u`: `κ̄ c = ∑ i, w i ∂(y i)/∂(κ c)`, a launch over the cells. The cell `c` is read
through the slot `(sy, sx)` by the node `i = c - (sy - 1, sx - 1)` (backward enumeration). -/
def varLapAdjKappa : ElemKernel .real := kernel% [w[ny, nx], u] @[_cy < _my, _cx < mx] =>
  let mut acc : real := 0
  for sy in [0:2] do
    for sx in [0:2] do
      let i := shiftIdx(gid, mx, ny, nx, 1 - sy, 1 - sx)
      let jx := shiftIdx(i, nx, ny, nx, 0, 2 * sx - 1)
      let jy := shiftIdx(i, nx, ny, nx, 2 * sy - 1, 0)
      acc := acc + w[i] * (0.5 * (u[jx] + u[jy] - 2.0 * u[i]))
  return acc

/-! ### The same three kernels with multi-index loads

On a grid the kernel side of the relation needs no function at all: with the indices of the work item, the forward
enumeration is `(iy + dy, ix + dx)`, the backward one `(jy - dy, jx - dx)`, and a multi-index load is zero outside
an axis. These kernels do the floating-point operations of the three above in the same order (bit for bit, for
finite inputs), without the division and the remainder of `shiftIdx`. -/

def varLapM : ElemKernel .real := kernel% [kappa[_my, _mx], u[_ny, _nx]] @[iy < _oy, ix < _ox] =>
  let mut acc : real := 0
  for sy in [0:2] do
    for sx in [0:2] do
      acc := acc + kappa[iy + sy - 1, ix + sx - 1]
        * (0.5 * (u[iy, ix + 2 * sx - 1] + u[iy + 2 * sy - 1, ix] - 2.0 * u[iy, ix]))
  return acc

def varLapAdjUM : ElemKernel .real := kernel% [kappa[_my, _mx], w[_ny, _nx]] @[iy < _oy, ix < _ox] =>
  let mut acc : real := 0
  for sy in [0:2] do
    for sx in [0:2] do
      -- the readers of this node: `(iy, rx)` as its x-neighbour, `(ry, ix)` as its y-neighbour
      let rx := ix - (2 * sx - 1)
      let ry := iy - (2 * sy - 1)
      acc := acc + (0.5 * (kappa[iy + sy - 1, rx + sx - 1] * w[iy, rx] + kappa[ry + sy - 1, ix + sx - 1] * w[ry, ix])
        - kappa[iy + sy - 1, ix + sx - 1] * w[iy, ix])
  return acc

def varLapAdjKappaM : ElemKernel .real := kernel% [w[_ny, _nx], u[_ny2, _nx2]] @[cy < _my, cx < _mx] =>
  let mut acc : real := 0
  for sy in [0:2] do
    for sx in [0:2] do
      -- the node that reads this cell through the slot `(sy, sx)`
      let iy := cy + 1 - sy
      let ix := cx + 1 - sx
      acc := acc + w[iy, ix] * (0.5 * (u[iy, ix + 2 * sx - 1] + u[iy + 2 * sy - 1, ix] - 2.0 * u[iy, ix]))
  return acc

/-! ### References in plain Lean -/

def getA (a : Array Float) (i : Int) : Float := if 0 ≤ i ∧ i.toNat < a.size then a[i.toNat]! else 0

/-- `varLap` with the operations in the kernel's order. -/
def varLapMirror (ny nx : Nat) (kappa u : Array Float) : Array Float :=
  let my : Int := (ny - 1 : Nat)
  let mx : Int := (nx - 1 : Nat)
  Array.ofFn fun (g : Fin (ny * nx)) => Id.run do
    let mut acc : Float := 0
    for sy in [0:2] do
      for sx in [0:2] do
        let c := Rel.shiftFlat g.val nx my mx ((sy : Int) - 1) ((sx : Int) - 1)
        let jx := Rel.shiftFlat g.val nx ny nx 0 (2 * (sx : Int) - 1)
        let jy := Rel.shiftFlat g.val nx ny nx (2 * (sy : Int) - 1) 0
        acc := acc + getA kappa c * (0.5 * (getA u jx + getA u jy - 2.0 * getA u g.val))
    return acc

def varLapAdjUMirror (ny nx : Nat) (kappa w : Array Float) : Array Float :=
  let my : Int := (ny - 1 : Nat)
  let mx : Int := (nx - 1 : Nat)
  Array.ofFn fun (g : Fin (ny * nx)) => Id.run do
    let mut acc : Float := 0
    for sy in [0:2] do
      for sx in [0:2] do
        let ix := Rel.shiftFlat g.val nx ny nx 0 (1 - 2 * (sx : Int))
        let iy := Rel.shiftFlat g.val nx ny nx (1 - 2 * (sy : Int)) 0
        let cx := Rel.shiftFlat ix nx my mx ((sy : Int) - 1) ((sx : Int) - 1)
        let cy := Rel.shiftFlat iy nx my mx ((sy : Int) - 1) ((sx : Int) - 1)
        let c := Rel.shiftFlat g.val nx my mx ((sy : Int) - 1) ((sx : Int) - 1)
        acc := acc + (0.5 * (getA kappa cx * getA w ix + getA kappa cy * getA w iy) - getA kappa c * getA w g.val)
    return acc

def varLapAdjKappaMirror (ny nx : Nat) (w u : Array Float) : Array Float :=
  let mx : Int := (nx - 1 : Nat)
  Array.ofFn fun (g : Fin ((ny - 1) * (nx - 1))) => Id.run do
    let mut acc : Float := 0
    for sy in [0:2] do
      for sx in [0:2] do
        let i := Rel.shiftFlat g.val mx ny nx (1 - (sy : Int)) (1 - (sx : Int))
        let jx := Rel.shiftFlat i nx ny nx 0 (2 * (sx : Int) - 1)
        let jy := Rel.shiftFlat i nx ny nx (2 * (sy : Int) - 1) 0
        acc := acc + getA w i * (0.5 * (getA u jx + getA u jy - 2.0 * getA u i))
    return acc

/-- The four faces of a node: the offset of the neighbour, and the offsets of the two cells of the face (a cell
`(cy, cx)` has the nodes `(cy, cx) … (cy + 1, cx + 1)`). -/
def faces : Array ((Int × Int) × (Int × Int) × (Int × Int)) :=
  #[((0, 1), (-1, 0), (0, 0)), ((0, -1), (-1, -1), (0, -1)), ((1, 0), (0, -1), (0, 0)), ((-1, 0), (-1, -1), (-1, 0))]

/-- The position of `(y, x)` in a grid `ny x nx`, or `none` outside. -/
def pos (ny nx : Nat) (y x : Int) : Option Nat :=
  if 0 ≤ y ∧ y < ny ∧ 0 ≤ x ∧ x < nx then some (y.toNat * nx + x.toNat) else none

/-- The textbook loops, written face by face without the relation. The triples `(i, j, c)`: the node `i`, its
neighbour `j` across a face, and a cell `c` of that face; each stands for the term `½ κ[c] (u[j] - u[i])` of
`y[i]`. -/
def terms (ny nx : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for iy in [0:ny] do
    for ix in [0:nx] do
      for ((dy, dx), c1, c2) in faces do
        if let some j := pos ny nx (iy + dy) (ix + dx) then
          for (cy, cx) in [c1, c2] do
            if let some c := pos (ny - 1) (nx - 1) (iy + cy) (ix + cx) then
              out := out.push (iy * nx + ix, j, c)
  return out

/-- The forward operator, term by term. -/
def varLapText (ny nx : Nat) (kappa u : Array Float) : Array Float := Id.run do
  let mut y : Array Float := Array.replicate (ny * nx) 0
  for (i, j, c) in terms ny nx do
    y := y.modify i (· + 0.5 * kappa[c]! * (u[j]! - u[i]!))
  return y

/-- The adjoint with respect to `u` as reverse mode writes it: a **scatter-add** into the neighbours. -/
def adjUScatter (ny nx : Nat) (kappa w : Array Float) : Array Float := Id.run do
  let mut ub : Array Float := Array.replicate (ny * nx) 0
  for (i, j, c) in terms ny nx do
    ub := ub.modify j (· + 0.5 * kappa[c]! * w[i]!)
    ub := ub.modify i (· - 0.5 * kappa[c]! * w[i]!)
  return ub

/-- The adjoint with respect to `κ` as reverse mode writes it: a scatter-add into the cells. -/
def adjKappaScatter (ny nx : Nat) (w u : Array Float) : Array Float := Id.run do
  let mut kb : Array Float := Array.replicate ((ny - 1) * (nx - 1)) 0
  for (i, j, c) in terms ny nx do
    kb := kb.modify c (· + 0.5 * (u[j]! - u[i]!) * w[i]!)
  return kb

def maxDiff (a b : Array Float) : Float :=
  if a.size != b.size then 1e300 else (Array.zipWith (fun x y => (x - y).abs) a b).foldl max 0

def dotA (a b : Array Float) : Float := (Array.zipWith (· * ·) a b).foldl (· + ·) 0

def gridTest (ny nx : Nat) : IO Unit := do
  let (my, mx) := (ny - 1, nx - 1)
  let field (seed : Nat) : Float64^[ny, nx] := Tensor.ofFn fun ij => Util.g64 seed (ij.1.val * nx + ij.2.val)
  let cells (seed : Nat) (base : Float) : Float64^[my, mx] :=
    Tensor.ofFn fun ij => base + Util.g64 seed (ij.1.val * mx + ij.2.val)
  let u := field 3
  let w := field 11
  let v := field 29
  let kappa := cells 5 1.5
  let dk := cells 17 0
  -- forward
  let yH : Float64^[ny, nx] := varLap.run () (↑kappa, ↑u, ()) _
  let y := yH.data.toArray
  check (mism64 y (varLapMirror ny nx kappa.data.toArray u.data.toArray) == 0)
    s!"varLap {ny}x{nx} differs from its mirror"
  let e1 := maxDiff y (varLapText ny nx kappa.data.toArray u.data.toArray)
  check (e1 ≤ 1e-13) s!"varLap {ny}x{nx} differs from the textbook loop by {e1}"
  -- the adjoint with respect to u
  let aH : Float64^[ny, nx] := varLapAdjU.run () (↑kappa, ↑w, ()) _
  let a := aH.data.toArray
  check (mism64 a (varLapAdjUMirror ny nx kappa.data.toArray w.data.toArray) == 0)
    s!"varLapAdjU {ny}x{nx} differs from its mirror"
  let e2 := maxDiff a (adjUScatter ny nx kappa.data.toArray w.data.toArray)
  check (e2 ≤ 1e-13) s!"varLapAdjU {ny}x{nx} differs from the scatter-add loop by {e2}"
  -- the adjoint with respect to kappa
  let bH : Float64^[my, mx] := varLapAdjKappa.run () (↑w, ↑u, ()) _
  let b := bH.data.toArray
  check (mism64 b (varLapAdjKappaMirror ny nx w.data.toArray u.data.toArray) == 0)
    s!"varLapAdjKappa {ny}x{nx} differs from its mirror"
  let e3 := maxDiff b (adjKappaScatter ny nx w.data.toArray u.data.toArray)
  check (e3 ≤ 1e-13) s!"varLapAdjKappa {ny}x{nx} differs from the scatter-add loop by {e3}"
  -- the kernels with multi-index loads compute the same bits
  let yM : Float64^[ny, nx] := varLapM.run () (↑kappa, ↑u, ()) _
  let aM : Float64^[ny, nx] := varLapAdjUM.run () (↑kappa, ↑w, ()) _
  let bM : Float64^[my, mx] := varLapAdjKappaM.run () (↑w, ↑u, ()) _
  check (mism64 yM.data.toArray y == 0 && mism64 aM.data.toArray a == 0 && mism64 bM.data.toArray b == 0)
    s!"grid {ny}x{nx}: a kernel with multi-index loads differs from its shiftIdx form"
  -- the transpose identities: ⟨J v, w⟩ = ⟨v, Jᵀ w⟩
  let jv : Float64^[ny, nx] := varLap.run () (↑kappa, ↑v, ()) _
  let lhsU := dotA jv.data.toArray w.data.toArray
  let rhsU := dotA v.data.toArray a
  let dU := (lhsU - rhsU).abs / (lhsU.abs + 1e-300)
  check (dU ≤ 1e-12) s!"varLap {ny}x{nx}: ⟨J_u v, w⟩ = {lhsU}, ⟨v, J_uᵀ w⟩ = {rhsU}"
  let jk : Float64^[ny, nx] := varLap.run () (↑dk, ↑u, ()) _
  let lhsK := dotA jk.data.toArray w.data.toArray
  let rhsK := dotA dk.data.toArray b
  let dK := (lhsK - rhsK).abs / (lhsK.abs + 1e-300)
  check (dK ≤ 1e-12) s!"varLap {ny}x{nx}: ⟨J_κ δκ, w⟩ = {lhsK}, ⟨δκ, J_κᵀ w⟩ = {rhsK}"

#eval gridTest 11 8
#eval gridTest 2 2
#eval gridTest 2 9

/-! ### The unstructured mesh -/

/-- The action of the P1 stiffness matrix with one coefficient per triangle, `y = A(κ) u`, one work item per
**node**: a gather over the backward enumeration of the connectivity `tri` (the items `ptr[gid] … ptr[gid + 1] - 1`
of the node; an item `p = 3 e + a` says that the node is the local node `a` of the triangle `e`). The number of
slots varies with the node. Every work item computes the element matrices of the triangles around its node. -/
def p1Apply : ElemKernel .real :=
  kernel% [X : real[2], tri[_nt, _three] : int, ptr : int, items : int, kappa, u] =>
    let mut acc : real := 0
    for q in [ptr[gid] : ptr[gid + 1]] do
      let p := items[q]
      let e := p / 3
      let a := p % 3
      let p0 := X[tri[e, 0]]
      let p1 := X[tri[e, 1]]
      let p2 := X[tri[e, 2]]
      let J : real[2, 2] := [[p1[0] - p0[0], p2[0] - p0[0]], [p1[1] - p0[1], p2[1] - p0[1]]]
      let Ji := inv(J)
      let G : real[3, 2] := [[0.0 - Ji[0, 0] - Ji[1, 0], 0.0 - Ji[0, 1] - Ji[1, 1]], [Ji[0, 0], Ji[0, 1]],
        [Ji[1, 0], Ji[1, 1]]]
      let K : real[3, 3] := (abs(det(J)) * 0.5) * matmul(G, transpose(G))
      let ue : real[3] := vec(u[tri[e, 0]], u[tri[e, 1]], u[tri[e, 2]])
      let r := matvec(K, ue)
      acc := acc + kappa[e] * r[a]
    return acc

/-- `p1Apply` with the transpose of the connectivity as **one input**, `back : rel[3]`, and the loop over the row
of the node: the same kernel (the notation expands to the loop of `p1Apply`). -/
def p1ApplyR : ElemKernel .real :=
  kernel% [X : real[2], tri[_nt, _three] : int, back : rel[3], kappa, u] =>
    let mut acc : real := 0
    for (e, a) in back[gid] do
      let p0 := X[tri[e, 0]]
      let p1 := X[tri[e, 1]]
      let p2 := X[tri[e, 2]]
      let J : real[2, 2] := [[p1[0] - p0[0], p2[0] - p0[0]], [p1[1] - p0[1], p2[1] - p0[1]]]
      let Ji := inv(J)
      let G : real[3, 2] := [[0.0 - Ji[0, 0] - Ji[1, 0], 0.0 - Ji[0, 1] - Ji[1, 1]], [Ji[0, 0], Ji[0, 1]],
        [Ji[1, 0], Ji[1, 1]]]
      let K : real[3, 3] := (abs(det(J)) * 0.5) * matmul(G, transpose(G))
      let ue : real[3] := vec(u[tri[e, 0]], u[tri[e, 1]], u[tri[e, 2]])
      let r := matvec(K, ue)
      acc := acc + kappa[e] * r[a]
    return acc

/-- The adjoint of `κ ↦ A(κ) u`: `κ̄ e = ∑ a, w[tri[e, a]] (K_e u_e)[a]`, one work item per **triangle**: a gather
over the forward enumeration of the connectivity (three slots). -/
def p1AdjKappa : ElemKernel .real := kernel% [X : real[2], tri[_nt, _three] : int, w, u] =>
  let p0 := X[tri[gid, 0]]
  let p1 := X[tri[gid, 1]]
  let p2 := X[tri[gid, 2]]
  let J : real[2, 2] := [[p1[0] - p0[0], p2[0] - p0[0]], [p1[1] - p0[1], p2[1] - p0[1]]]
  let Ji := inv(J)
  let G : real[3, 2] := [[0.0 - Ji[0, 0] - Ji[1, 0], 0.0 - Ji[0, 1] - Ji[1, 1]], [Ji[0, 0], Ji[0, 1]],
    [Ji[1, 0], Ji[1, 1]]]
  let K : real[3, 3] := (abs(det(J)) * 0.5) * matmul(G, transpose(G))
  let ue : real[3] := vec(u[tri[gid, 0]], u[tri[gid, 1]], u[tri[gid, 2]])
  let we : real[3] := vec(w[tri[gid, 0]], w[tri[gid, 1]], w[tri[gid, 2]])
  return dot(we, matvec(K, ue))

def meshTest : IO Unit := do
  -- the mesh of `IntBuffers.lean`: a perturbed grid, each cell cut along a diagonal that depends on the cell
  let nx := 9
  let ny := 7
  let nn := nx * ny
  let coord (i c : Nat) : Float64 :=
    Float.ofNat (if c == 0 then i % nx else i / nx) + 0.2 * Util.g64 (c * 777) i
  let X : Tensor (SmallTensor Float64 h(2)) (Fin nn) := Tensor.ofFn fun i =>
    SmallTensor.ofFn1 fun (c : Fin 2) => coord i.val c.val
  let nt := 2 * (nx - 1) * (ny - 1)
  let nodes (t : Nat) : Array Nat :=
    let cell := t / 2
    let n0 := (cell / (nx - 1)) * nx + cell % (nx - 1)
    if cell % 2 == 0 then (if t % 2 == 0 then #[n0, n0 + 1, n0 + nx + 1] else #[n0, n0 + nx + 1, n0 + nx])
    else (if t % 2 == 0 then #[n0, n0 + 1, n0 + nx] else #[n0 + 1, n0 + nx + 1, n0 + nx])
  let conn : Array Int32 := (Array.range nt).flatMap fun t => (nodes t).map Int32.ofNat
  -- the transpose is built once, and checked once: after this no launch checks anything
  let T := Table.transpose nt 3 nn conn
  check T.check "the transpose of the connectivity fails the check"
  let nnz := T.items.size
  check (nnz == 3 * nt) s!"{nnz} items for {nt} triangles"
  -- the checker rejects wrong transposes: an item moved to another row, an item twice, an item missing
  let swapped := { T with items := (T.items.set! 0 T.items[nnz - 1]!).set! (nnz - 1) T.items[0]! }
  let twice := { T with items := T.items.set! 1 T.items[0]! }
  let short := { T with ptr := T.ptr.set! nn (T.ptr[nn]! - 1) }
  check (!swapped.check && !twice.check && !short.check) "the checker accepts a wrong transpose"
  let tri : Tensor Int32 (Fin nt × Fin 3) := Tensor.ofFn fun ta => conn[ta.1.val * 3 + ta.2.val]!
  let ptr : Tensor Int32 (Fin (nn + 1)) := Tensor.ofFn fun i => T.ptr[i.val]!
  let items : Tensor Int32 (Fin nnz) := Tensor.ofFn fun i => T.items[i.val]!
  let kappa : Float64^[nt] := Tensor.ofFn fun i => 1.5 + Util.g64 5 i.val
  let dk : Float64^[nt] := Tensor.ofFn fun i => Util.g64 17 i.val
  let u : Float64^[nn] := Tensor.ofFn fun i => Util.g64 3 i.val
  let w : Float64^[nn] := Tensor.ofFn fun i => Util.g64 11 i.val
  let applyH (k : Float64^[nt]) (v : Float64^[nn]) : Array Float :=
    (p1Apply.run () (↑X, AnyBuf.ofInt32 tri, AnyBuf.ofInt32 ptr, AnyBuf.ofInt32 items, ↑k, ↑v, ()) (Fin nn) :
      Float64^[nn]).data.toArray
  -- the ranges of the index buffers are checked once, where the data is made: `items < 3 nt`, `ptr ≤ nnz`,
  -- `tri < nn`
  let some triR := AnyBuf.ofInt32In? (R := Float64) tri 0 (nn - 1) | throw (IO.userError "tri is out of range")
  let some ptrR := AnyBuf.ofInt32In? (R := Float64) ptr 0 nnz | throw (IO.userError "ptr is out of range")
  let some itemsR := AnyBuf.ofInt32In? (R := Float64) items 0 (3 * nt - 1)
    | throw (IO.userError "items is out of range")
  check ((AnyBuf.ofInt32In? (R := Float64) items 0 (3 * nt - 2)).isNone) "a range that does not hold is accepted"
  let yR : Float64^[nn] := p1Apply.run () (↑X, triR, ptrR, itemsR, ↑kappa, ↑u, ()) (Fin nn)
  let y := applyH kappa u
  check (mism64 y yR.data.toArray == 0) "p1Apply with ranged index buffers differs"
  -- the same with the transpose as one input `back : rel[3]` and the buffers of the table (ranges checked once)
  let some connB := T.connBuf? (R := Float64) | throw (IO.userError "the connectivity is out of range")
  let some ptrB := T.ptrBuf? (R := Float64) | throw (IO.userError "the pointer is out of range")
  let some itemsB := T.itemsBuf? (R := Float64) | throw (IO.userError "the items are out of range")
  let relIns : Ins Float64 p1ApplyR.sig.bufs := (↑X, connB, ptrB, itemsB, ↑kappa, ↑u, ())
  let yRel : Float64^[nn] := p1ApplyR.run () relIns (Fin nn)
  check (mism64 y yRel.data.toArray == 0) "p1ApplyR (the relation as one input) differs from p1Apply"
  let bH : Float64^[nt] := p1AdjKappa.run () (↑X, AnyBuf.ofInt32 tri, ↑w, ↑u, ()) (Fin nt)
  let b := bH.data.toArray
  -- the textbook loops over the triangles: K = (b_i b_j + c_i c_j) / 4A, scattered into the nodes
  let uA := u.data.toArray
  let wA := w.data.toArray
  let mut yRef : Array Float := Array.replicate nn 0
  let mut bRef : Array Float := Array.replicate nt 0
  for t in [0:nt] do
    let ns := nodes t
    let p (a : Nat) : Float64 × Float64 := (coord ns[a]! 0, coord ns[a]! 1)
    let bb := #[(p 1).2 - (p 2).2, (p 2).2 - (p 0).2, (p 0).2 - (p 1).2]
    let cc := #[(p 2).1 - (p 1).1, (p 0).1 - (p 2).1, (p 1).1 - (p 0).1]
    let area := (((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) - ((p 2).1 - (p 0).1) * ((p 1).2 - (p 0).2)).abs / 2
    for a in [0:3] do
      let mut r : Float := 0
      for c in [0:3] do
        r := r + (bb[a]! * bb[c]! + cc[a]! * cc[c]!) / (4 * area) * uA[ns[c]!]!
      yRef := yRef.modify ns[a]! (· + kappa.data.toArray[t]! * r)
      bRef := bRef.modify t (· + wA[ns[a]!]! * r)
  let e1 := maxDiff y yRef
  let e2 := maxDiff b bRef
  check (e1 ≤ 1e-12) s!"p1Apply differs from the scatter assembly by {e1}"
  check (e2 ≤ 1e-12) s!"p1AdjKappa differs from the textbook loop by {e2}"
  -- ⟨J_κ δκ, w⟩ = ⟨δκ, J_κᵀ w⟩, and the symmetry in u: ⟨A u, w⟩ = ⟨u, A w⟩
  let lhsK := dotA (applyH dk u) wA
  let rhsK := dotA dk.data.toArray b
  let dK := (lhsK - rhsK).abs / (lhsK.abs + 1e-300)
  check (dK ≤ 1e-12) s!"p1: ⟨J_κ δκ, w⟩ = {lhsK}, ⟨δκ, J_κᵀ w⟩ = {rhsK}"
  let lhsU := dotA y wA
  let rhsU := dotA uA (applyH kappa w)
  let dU := (lhsU - rhsU).abs / (lhsU.abs + 1e-300)
  check (dU ≤ 1e-12) s!"p1: ⟨A u, w⟩ = {lhsU}, ⟨u, A w⟩ = {rhsU}"

#eval meshTest

end NumLean.Tests.KernelLang.Relations
