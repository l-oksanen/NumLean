# NumLean

NumLean is a Lean 4 library of multi-dimensional numerical arrays (`Tensor`, written `R^[n]`, `R^[m, n]`). Its most
distinctive feature is that programs are written once, generic in the scalar type `R`: prove their mathematical
properties at `R := ℝ`, run them at `R := Float`, and relate the two by rounding error bounds.

## Features

- `R^[n₁, ..., nᵣ]`: multi-dimensional arrays with basic linear algebra, slicing and reshaping.
- `R^[[n₁, ..., nᵣ]]`: small multi-dimensional arrays, optimized for small sizes `nᵢ` and rank `r`.
- A kernel language: a small language for writing efficient kernels on tensors, compiled to C on the CPU (and to
  OpenCL on a GPU, by NumLeanOpenCL).
- Formal guarantees: under assumptions on `R`, linear isometries between `R^[n₁, ..., nᵣ]` and Mathlib's
  `EuclideanSpace ℝ (Fin n₁ × ... × Fin nᵣ)`, and `R^[m, n] ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ`, with many operations
  commuting with them; rounding error bounds relating operations on `Float^[n₁, ..., nᵣ]` and `ℝ^[n₁, ..., nᵣ]`.
- Sparse matrices (experimental).

## References

- [User manual](https://scilean.github.io/manual/Part-I___-Arrays-_LPAR_NumLean_RPAR_/#part-arrays)
- [Reference documentation](https://scilean.github.io/reference/NumLean.html)
- [Announcement blog post](https://scilean.github.io/blog/001)
- [Performance comparisons](https://scilean.github.io/benchmarks/blas/)
- Related projects: [NumLeanAD](https://github.com/scilean/NumLeanAD), [NumLeanOpenCL](https://github.com/scilean/NumLeanOpenCL), [SciLean](https://github.com/scilean/SciLean)

## Usage

The easiest way to start is to fork the [example project](https://github.com/scilean/SciLeanExample). To build the library on its own:

```sh
git clone https://github.com/scilean/NumLean
cd NumLean
lake exe cache get
lake build
```

Once it is built, you can tune it to your hardware:

```sh
taskset -c 3 lake exe numleanTune host         # writes ~/.cache/numlean/host/<cpu>/tuning-v2.txt
NUMLEAN_TUNING_HOST=native lake build          # or NUMLEAN_TUNING_HOST=/path/to/tuning-v2.txt
```

The tuner runs a few benchmarks and records which implementation is fastest at which size; the second command
rebuilds the library with that table.

## Soundness

All theorems are proved to the usual Lean standard. But this library is about running programs, so we also trust
that the compiled code agrees with the semantics that Lean's kernel checks: every declaration with `extern` or
`implemented_by` extends that trust (the list is `docs/TRUSTED.md`).

We take a practical stance here. A formally sound program that takes years to finish is no better than an unsound
one that never terminates, so in rare circumstances a program may stop with an error rather than fall back to a
sound but extremely slow implementation.

The same trust covers NumLeanAD and NumLeanOpenCL, which run NumLean's compiled code. NumLeanOpenCL also assumes that
the device computes floating-point operations as the host does; for the elementary functions (`exp`, `log`, `sin`, …)
this fails in the last bit on some arguments.

The repository [NumLeanNativeFalse](https://github.com/scilean/NumLeanNativeFalse) collects adversarial attacks on the
soundness of the compiled code; its current results are on the
[website](https://scilean.github.io/nativefalse/).

## More information

This README is short on purpose: nobody reads them anyway. The rest is in `docs/`, starting with `docs/README.md`;
your AI already knows, because `AGENTS.md` points there.
