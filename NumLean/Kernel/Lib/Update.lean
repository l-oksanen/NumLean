module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.StoreKernel.Run

/-!
# Updates in place through strided layouts

Store kernels whose first input buffer is the output (`StoreKernel.runInPlace`): the work item `i` of `n` updates
one entry of `y`, at the position `yo + i * ys` (an offset and a stride), from the entry it holds.

* `axpyS`: `y[yo + i ys] := a * x[xo + i xs] + y[yo + i ys]`, by one fused multiply-add;
* `scalS`: `y[yo + i ys] := a * y[yo + i ys]`;
* `mulS`: `y[yo + i ys] := y[yo + i ys] * x[xo + i xs]`;
* `axpySelfS`: `d[t + i ts] := a * d[s + i ss] + d[t + i ts]`: source and destination in one buffer;
* `gemvS`: `y := alpha A x + beta y` by rows, `A` with an offset and two strides;
* `gerS`: `A := alpha x yᵀ + A`, one work item per entry.

The launches are independent when the stride of the destination is not zero, and may store into the buffer they
read (`StoreKernel.InPlace`): a work item reads the output only at its own destination; for `axpySelfS` also at
its source, which must not be a destination. The theorems are in `Lib/UpdateLemmas.lean`.

`axpyS.built`, `scalS.built`, `mulS.built`, `axpySelfS.built`, `gemvS.built`, `gerS.built` are the kernels of
these store kernels (`StoreKernel.toKernel`) as constants, built once: a launch with
`StoreKernel.runInPlaceWith k k.built rfl` hands the backend the same kernel object every time.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- `y[yo + i ys] := a * x[xo + i xs] + y[yo + i ys]` for the work items `i`, fused. Buffers: `y`, then `x`. -/
def axpyS : StoreKernel where
  sig := { params := [.real, .int, .int, .int, .int], bufs := [.real, .real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there (.there .here)))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there .here)))))))))
  val := (kernel% (slot loc : int) (a : real) (xo xs yo ys : int) [y, x] => return fma(a, x[xo + gid * xs], y[loc])).body

/-- `y[yo + i ys] := a * y[yo + i ys]`. Buffer: `y`. -/
def scalS : StoreKernel where
  sig := { params := [.real, .int, .int], bufs := [.real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there .here)))) (.ibin .mul .gid (.param (.there (.there (.there (.there .here)))))))
  val := (kernel% (slot loc : int) (a : real) (yo ys : int) [y] => return a * y[loc]).body

/-- `y[yo + i ys] := y[yo + i ys] * x[xo + i xs]`. Buffers: `y`, then `x`. -/
def mulS : StoreKernel where
  sig := { params := [.int, .int, .int, .int], bufs := [.real, .real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there .here))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there .here))))))))
  val := (kernel% (slot loc : int) (xo xs yo ys : int) [y, x] => return y[loc] * x[xo + gid * xs]).body

/-- `d[t + i ts] := a * d[s + i ss] + d[t + i ts]`, fused: source and destination are entries of the one buffer
`d`. -/
def axpySelfS : StoreKernel where
  sig := { params := [.real, .int, .int, .int, .int], bufs := [.real] }
  count := .ret (.litInt 1)
  -- the destination `t + gid * ts`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there (.there .here)))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there .here)))))))))
  val := (kernel% (slot loc : int) (a : real) (so ss dt ts : int) [d] => return fma(a, d[so + gid * ss], d[loc])).body

/-- The fused sum of the first `n` products `f k * g k`, in the order of `k`, from `0`: the row sum of `gemvS`. -/
def Update.fmaSum {R : Type} [ROps R] (f g : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => ROps.fma (f n) (g n) (Update.fmaSum f g n)

/-- **The matrix-vector product in place**: `y[yo + i ys] := alpha * (∑ₖ A[ao + i ar + k ac] * x[xo + k xs]) +
beta * y[yo + i ys]` for the rows `i`; `K` is the number of columns, the sum is a fused fold in the order of `k`
and the result one more fused multiply-add. Buffers: `y`, `A`, `x`. -/
def gemvS : StoreKernel where
  sig := { params := [.real, .real, .int, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .real, .real] }
  count := .ret (.litInt 1)
  -- the destination `yo + gid * ys`
  dest := .ret (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))) (.ibin .mul .gid (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))))
  val := (kernel% (slot loc : int) (alpha beta : real) (K ao ar ac xo xs yo ys : int) [y, A, x] =>
    let mut acc : real := 0
    for k in [0:K] do
      acc := fma(A[ao + gid * ar + k * ac], x[xo + k * xs], acc)
    return fma(alpha, acc, beta * y[loc])).body

/-- The destination of the work item `g = i J + j` of `gerS`: `ao + i ar + j ac`. -/
def Update.gerDest (J ao ar ac : Int) (g : Nat) : Int := ao + (g : Int).tdiv J * ar + (g : Int).tmod J * ac

/-- **The rank-one update in place**: `A[ao + i ar + j ac] := (alpha * x[xo + i xs]) * y[yo + j ys] +
A[ao + i ar + j ac]`, fused, for the work items `gid = i J + j` (`J` is the number of columns). Buffers: `A`,
`x`, `y`. -/
def gerS : StoreKernel where
  sig := { params := [.real, .int, .int, .int, .int, .int, .int, .int, .int], bufs := [.real, .real, .real] }
  count := .ret (.litInt 1)
  -- the destination `ao + (gid / J) * ar + (gid % J) * ac`
  dest := .ret (.ibin .add (.ibin .add (.param (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))) (.ibin .mul (.ibin .div .gid (.param (.there (.there (.there .here))))) (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))))
    (.ibin .mul (.ibin .mod .gid (.param (.there (.there (.there .here))))) (.param (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))))))))
  val := (kernel% (slot loc : int) (alpha : real) (J xo xs yo ys ao ar ac : int) [A, x, y] =>
    return fma(alpha * x[xo + (gid / J) * xs], y[yo + (gid % J) * ys], A[loc])).body

/-! ### The kernels, built once

A backend keeps what it knows about a kernel by the kernel object, and `StoreKernel.toKernel` builds a new one at every
call. `X.built` is the kernel of `X` as one object: a launch is `X.runInPlaceWith X.built rfl …`, which is
`X.runInPlace …` by `rfl`. -/

/-- **The kernel of `axpyS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def axpyS.built : Kernel := axpyS.toKernel

/-- **The kernel of `scalS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def scalS.built : Kernel := scalS.toKernel

/-- **The kernel of `mulS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def mulS.built : Kernel := mulS.toKernel

/-- **The kernel of `axpySelfS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def axpySelfS.built : Kernel := axpySelfS.toKernel

/-- **The kernel of `gemvS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def gemvS.built : Kernel := gemvS.toKernel

/-- **The kernel of `gerS`** (`StoreKernel.toKernel`), built once: the same object at every launch. -/
def gerS.built : Kernel := gerS.toKernel

end NumLean.KernelLang
