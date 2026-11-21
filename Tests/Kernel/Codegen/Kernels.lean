module

public import NumLean
public meta import NumLean
public import NumLean.Kernel.Codegen.Print
public meta import NumLean.Kernel.Codegen.Print

/-!
# Kernels for the tests of the code generator

Small kernels that together use every construct the lowering has a case for; `Tests/Kernel/Codegen/Text.lean`
pins the text of some, `Tests/Kernel/Codegen/HostCheck.lean` compiles the host text of all and compares with the
interpreter.

* `zooReal`: the real operations, comparisons, `select`, `if`, loads outside their buffers;
* `zooInt`: the integer operations (a quotient and a remainder by a parameter that is `0` or `-1` in some
  launches, by literals, `min`/`max`), a loop, an integer as a real;
* `zooVec`: small arrays: a parameter, a buffer and an output of vectors, a component set and read at a computed
  index, the dot product, componentwise arithmetic;
* `spmv`, `hashed`, `meshK`: buffers of integers (loop bounds and indices read from them), a buffer of `u32` with
  the primitives of `Lib/UInt.lean`, a buffer and an output of small arrays with `inv`, `det`, `matmul`;
* `mixedAxes`: the position on the axes of a launch, read for two different numbers of axes (so it is computed
  from `gid` by divisions);
* `twoSteps`: a work-group of 2 x 3 work items with a shared array, a loop of the group, a private small array
  and a private variable that lives across the steps.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Codegen

open NumLean.KernelLang NumLean NumLean.Tensor

/-- Real operations on two loads that are outside their buffers for some work items. -/
def zooReal : ElemKernel .real := kernel% (a : real) (m : int) [x, y] =>
  let u := x[gid - 1]
  let v := y[gid + m]
  let mut acc := min(u, v) + max(u, a) * 0.1
  acc := acc + sqrt(abs(u)) + exp(v * 0.25) - log(abs(a) + 1.5) + sin(u) * cos(v)
  if u < v && !(a == u) || v <= 0.0 then
    acc := -acc / 3.0
  return select(u != v, acc, real(gid) + 0.001)

/-- Integer operations; `d` is `0` or `-1` in some launches. -/
def zooInt : ElemKernel .real := kernel% (m d : int) [x] =>
  let i := gid - 3
  let q := i / d + i % d
  let r := (i * m) / 7 + (i * m) % 7 - (0 - i) / 2 + i / (-1) + i % 0
  let s := min(i, d) * 2 + max(i * i, m)
  let mut c := 0
  for k in [i : i + 3] do
    c := c + k * k
  return real(q) + real(r) * 0.5 + real(s) * 0.25 + real(c) + x[q]

/-- Small arrays. -/
def zooVec : ElemKernel (.vec 3) := kernel% (s : real[3]) (j : int) [p : real[3]] : real[3] =>
  let mut v := p[gid] * 2.0 + s
  v[j] := dot(v, s)
  let w := sqrt(abs(v)) - s
  v[gid % 3] := v[(gid + 1) % 3] + w[2]
  return v

/-- `y = A x` for `A` in CSR form: row `gid` has the entries `rowptr[gid] … rowptr[gid + 1] - 1`. -/
def spmv : ElemKernel .real := kernel% [rowptr : int, col : int, val, x] =>
  let mut acc : real := 0
  for k in [rowptr[gid] : rowptr[gid + 1]] do
    acc := acc + val[k] * x[col[k]]
  return acc

/-- A table of unsigned integers: every entry mixed with the index. -/
def hashed : ElemKernel .real := kernel% [t : u32] =>
  let h := (t[gid] ^^^ u32(gid)) * 2654435761
  return ureal(h >>> 8)

/-- The stiffness matrix of every triangle of a mesh: `tri[t, a]` is node `a` of triangle `t`. -/
def meshK : ElemKernel (.mat 3 3) := kernel% [X : real[2], tri[_nt, _three] : int] : real[3, 3] =>
  let p0 := X[tri[gid, 0]]
  let p1 := X[tri[gid, 1]]
  let p2 := X[tri[gid, 2]]
  let J : real[2, 2] := [[p1[0] - p0[0], p2[0] - p0[0]], [p1[1] - p0[1], p2[1] - p0[1]]]
  let Ji := inv(J)
  let G : real[3, 2] := [[0.0 - Ji[0, 0] - Ji[1, 0], 0.0 - Ji[0, 1] - Ji[1, 1]], [Ji[0, 0], Ji[0, 1]],
    [Ji[1, 0], Ji[1, 1]]]
  return (abs(det(J)) * 0.5) * matmul(G, transpose(G))

/-- The position read on three axes and on two: neither can be the counters of the loops. -/
def mixedAxes : ElemKernel .real where
  sig := { params := [], bufs := [.real] }
  body := .ret (.rbin .add
    (.toReal (.ibin .add (.ibin .mul (.gaxis 3 1) (.litInt 100))
      (.ibin .add (.ibin .mul (.gaxis 3 0) (.litInt 10000)) (.ibin .add (.gaxis 3 2) (.ibin .mul (.gaxis 2 1) (.odim 2))))))
    (.load .here (.ibin .add (.gaxis 2 0) .gid)))

/-- A work-group of 2 x 3 work items: every work item stores its entry of `x` to the shared array, then, in a
loop of the group, adds the entry of its neighbour (cyclically) to a private sum and to a private vector. -/
def twoSteps : Kernel :=
  kernel% (rounds gxn : int) [x] -> [out] shared [buf[6]] items [ty < 2, tx < 3] groups [gy, gx] =>
    let base := (gy * gxn + gx) * 6
    let mut acc : real := 0
    let mut hist : real[2] := vec(0.0, 0.0)
    buf[lid] := x[base + lid]
    syncgroup
    for t in [0:rounds] do
      acc := acc + buf[(lid + t) % 6]
      hist[t % 2] := hist[t % 2] + acc * real(ty * 3 + tx + 1)
      syncgroup
    out[base + lid] := acc + hist[0] - hist[1]

end NumLean.Tests.KernelLang.Codegen
