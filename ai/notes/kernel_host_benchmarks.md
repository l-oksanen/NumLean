# Performance of the host tensor algebra: generic loops, compiled kernels, the dispatch, OpenBLAS

The time of one call of every method of `TensorRingOps` (`NumLean/Interface/TensorAlgebra.lean`) for `Float32` on
`Buffer Float32` and `Float64` on `Buffer Float64`, on one thread, by

* **generic**: the instance that instance resolution finds (`instTensorRingOpsOfArrayType`, NumLean's Lean loops);
* **compiled**: `Host.tensorRingOps32`, `Host.tensorRingOps64` (`NumLean/Kernel/Host/Ring.lean`): every call
  launches a compiled C kernel;
* **auto**: `Host.tensorRingOpsAuto32`, `Host.tensorRingOpsAuto64` (`NumLean/Kernel/Host/Auto.lean`): a dispatch
  on the size and the layout of the call between the generic loop and the compiled kernel (`Host.choice32`,
  `Host.choice64`);
* **OpenBLAS**: the routine of the same operation, where BLAS has one.

The tables below are generated. They are the state **after** the work on the per-call cost of the compiled
kernels (the launches on the operands, the kernels of `axpySelf`, `ger` and `gemv`, the dispatch by layout); the
section "Before and after" at the end compares with the first run (commit `cc62ebbc` has that run in full).

## How to re-run

```
Tests/Kernel/Host/table.sh --fresh          # everything, about 7 minutes; rewrites the generated section below
Tests/Kernel/Host/table.sh op=axpy,dot      # a part: its lines replace the earlier ones, the tables are rewritten
Tests/Kernel/Host/table.sh --no-run         # only the tables again, from the lines of the earlier runs
```

The filters are `op=`, `prec=` (`f32`, `f64`), `layout=` (`contig`, `strided`, `colmajor`), `impl=` (`generic`,
`compiled`, `auto`, `openblas`), `maxn=`, `minn=`; a number is `REPS`. `CORE=k` chooses the core. The files:

| file | what |
|---|---|
| `Tests/Kernel/Host/TableBench.lean` | the Lean program: one line `op layout prec n impl ns` per measurement on stdout |
| `Tests/Kernel/Host/TableLayouts.lean` | the strided and column-major layouts with their proofs |
| `Tests/Kernel/Host/TableOpenBLAS.c` | the same sizes and layouts with OpenBLAS, the same lines with `impl = openblas` |
| `Tests/Kernel/Host/table.py` | the lines to markdown: the summary tables and one table per layout, operation, precision |
| `Tests/Kernel/Host/table.sh` | builds both programs, runs them pinned to one core, rewrites the generated section |

The lines of the runs are kept in `.lake/build/host-tests/table-raw.txt` (not committed).

## What is measured

**Sizes.** Vectors (`sum`, `dot`, `axpy`, `axpySelf`, `scal`, `mul`): `n` = 1, 4, 16, 64, 256, 1000, 10^4, 10^5,
10^6, 10^7 entries. Matrices `n x n` (`gemv`, `gemvNew`, `ger`, `gemm`, `gemmNew`): `n` = 4, 16, 64, 288, 1000,
2000; the matrix products have no batch. A generic `gemm` whose predicted time is above 20 s per call is skipped
(`-`); in the run below none was.

**Layouts.** Three per operation; every operand of a call has the layout of the row (the exceptions are stated).

| layout | vectors | matrices | OpenBLAS |
|---|---|---|---|
| `contig` | `Layout.rowMajor h(n)`: the `n` entries of a tensor of `n` | `Layout.rowMajor h(n, n)`; the vectors contiguous | `inc = 1`, `lda = n`, `CblasRowMajor` |
| `strided` | every second entry of a tensor of `2n` (`i ↦ 2i`) | the first `n` columns of an `n x 2n` row-major matrix (`(i, j) ↦ 2n i + j`: the row stride is twice the width); the vectors every second entry | `inc = 2`, `lda = 2n`, `CblasRowMajor` |
| `colmajor` | the 2-axis shape `(n/4, 4)` (`(n, 1)` for `n < 4`) read column-major (`(i, j) ↦ i + (n/4) j`): `n` entries, a layout that does not normalise to one axis | `Layout.colMajor h(n, n)` (`(i, j) ↦ i + n j`: the storage of the transpose) for every matrix operand; the vectors contiguous | matrices: `CblasColMajor`, `lda = n`; vector operations: the contiguous call (to BLAS the `n` entries are a contiguous vector) |

* `axpySelf` adds a slice of a tensor to a disjoint slice of the same tensor: the first half to the second half of
  a tensor of `2n` (`contig`); every second entry of the first half to every second entry of the second half of a
  tensor of `4n` (`strided`); the column-major layout in the first half to the same in the second half of a tensor
  of `2n` (`colmajor`). OpenBLAS: `axpy(n, a, d, inc, d + half, inc)`.
* `gemvNew` and `gemmNew` return a fresh row-major tensor (the Lean side allocates it in the call); OpenBLAS
  writes a contiguous output that exists, with `beta = 0`. For `gemmNew` in `colmajor`, `A` and `B` are read
  column-major and the output is row-major: OpenBLAS is called `CblasRowMajor` with `Trans` for both operands.
* `gemv` and `gemm` have `beta = 0.5` (`some`), every operation `alpha = 0.001`.
* OpenBLAS has no routine for `sum` (`asum` adds absolute values) and none for `mul` (the entry-wise product):
  `-`. `scal` is called with the factors 2 and 0.5 in turn (OpenBLAS returns at once for the factor 1).

**Method.** A measurement is the time of a loop of calls divided by their number; the number is found by doubling
until a loop takes 2 ms, and then set so that a loop takes about 25 ms (one call when a call is longer). A row is
the best of `REPS` measurements (5). A call of more than 1 s is measured twice, of more than 5 s once. The updates
run in place on a tensor that only the loop holds, the state goes from one measurement to the next (there is no
copy inside a measurement), and the sizes are hidden from the compiler (`IO.rand 0 0` is added). The three Lean
implementations run the same code, specialised to a different instance of `TensorRingOps`; for one size they are
measured one after the other. The compiled kernels cannot run under `#eval`, so the program is compiled and linked
by `Tests/Kernel/Host/run.sh`.

**Caveats.**

* Other agents may have been building on the machine while the run below was made (see the load average in the
  generated section). The programs are pinned to one core, and the best of 5 is kept, which removes most of the
  noise of short measurements; the rows at `n = 10^6`, `10^7` and the large matrices depend on the memory
  bandwidth and the shared cache, and those can be off by tens of percent. Read ratios near 1 as "equal".
* The results of the implementations differ in bits (the kernels fuse and reorder), so nothing is compared; the
  checksums are on stderr (`.lake/build/host-tests/table-log.txt`).
* A time of 2 to 3 ns per call is the cost of the call itself; at such sizes the loop of the measurement is a
  visible part of it.

## The tables

<!-- BEGIN GENERATED TABLES (Tests/Kernel/Host/table.sh) -->

The last run: `Tests/Kernel/Host/table.sh --fresh`, 2026-11-21 21:55 UTC, commit `38ae77e8`.

* CPU: AMD Ryzen 9 9950X3D 16-Core Processor, pinned to the core 3 (`taskset -c 3`), one thread; Linux 7.0.0-43-generic.
* Best of 5 measurements per row.
* Lean: Lean 4.36.0; the C that Lean generates is compiled by `leanc` (clang version 23.1.1) with Lake's release flags (`-O3 -DNDEBUG`) and the `moreLeancArgs` of the lakefile: `"-mfma", "-ffp-contract=off"`. No `-march=native`, no `-ffast-math`.
* OpenBLAS: OpenBLAS 0.3.26 NO_LAPACKE DYNAMIC_ARCH NO_AFFINITY Cooperlake MAX_THREADS=64, 1 thread(s); the C program by `cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` with `-O2`.
* Load average (1, 5, 15 min) of the machine at the start: 2.29 3.07 3.12; at the end: 5.74 4.20 3.45. The machine has 32 hardware threads; a load well above 1 means that other work (builds of other agents) ran at the same time.

### Crossover: from which size the compiled kernel is faster than the generic loop

Per operation and precision: the smallest measured `n` from which `compiled` is faster than `generic` at every measured size, for each layout (`never`: slower at the largest size). For the contiguous layout: the work at which the two are equal, interpolated (linearly in the logarithms) between the last size where `compiled` is slower and the first where it is faster, and **the recommended threshold: twice that work**, to two digits. The unit of work is that of `Host.Thresholds`: entries for the operations on vectors, `n^2` for `gemv`, `gemvNew`, `ger`, `n^3` for `gemm`, `gemmNew`.

| operation | precision | crossover `n`, contig | strided | colmajor | break-even work, contig | recommended threshold |
|---|---|---:|---:|---:|---:|---:|
| `sum` | f32 | 256 | 1 000 | never | 140 | 270 |
| `sum` | f64 | 256 | never | never | 140 | 280 |
| `dot` | f32 | 256 | never | never | 160 | 320 |
| `dot` | f64 | 256 | never | never | 170 | 340 |
| `axpy` | f32 | 64 | 256 | 100 000 | 52 | 100 |
| `axpy` | f64 | 64 | 256 | 10 000 | 62 | 120 |
| `axpySelf` | f32 | 64 | 256 | 10 000 | 55 | 110 |
| `axpySelf` | f64 | 64 | 256 | 10 000 | 61 | 120 |
| `scal` | f32 | 256 | 256 | 10 000 | 65 | 130 |
| `scal` | f64 | 256 | 256 | 10 000 | 66 | 130 |
| `mul` | f32 | 256 | 256 | 10 000 000 | 86 | 170 |
| `mul` | f64 | 256 | 1 000 | 100 000 | 100 | 210 |
| `gemv` | f32 | 64 | 288 | 288 | 4 000 | 8 000 |
| `gemv` | f64 | 288 | 288 | 1 000 | 4 700 | 9 400 |
| `gemvNew` | f32 | 64 | 288 | 288 | 1 800 | 3 600 |
| `gemvNew` | f64 | 64 | 288 | 2 000 | 2 300 | 4 600 |
| `ger` | f32 | 16 | 16 | 16 | 82 | 160 |
| `ger` | f64 | 16 | 16 | 16 | 94 | 190 |
| `gemm` | f32 | 16 | 64 | 64 | 2 600 | 5 200 |
| `gemm` | f64 | 16 | 64 | 64 | 2 800 | 5 600 |
| `gemmNew` | f32 | 16 | 64 | 64 | 280 | 560 |
| `gemmNew` | f64 | 16 | 64 | 64 | 310 | 630 |

### Where the compiled kernel is slower than the generic loop

Every measured `n` with `compiled` slower than `generic`, with the ratio `compiled / generic` in parentheses. A row is absent when `compiled` is faster at every size.

| operation | precision | layout | `n` (compiled / generic) |
|---|---|---|---|
| `sum` | f32 | contig | 1 (88.2), 4 (12.5), 16 (9.60), 64 (2.75) |
| `sum` | f32 | strided | 1 (82.2), 4 (12.6), 16 (10.6), 64 (4.17), 256 (1.27) |
| `sum` | f32 | colmajor | 1 (82.5), 4 (114), 16 (79.6), 64 (20.8), 256 (6.02), 1 000 (3.46), 10 000 (2.74), 100 000 (2.68), 1 000 000 (2.67), 10 000 000 (2.65) |
| `sum` | f64 | contig | 1 (95.5), 4 (12.3), 16 (9.79), 64 (2.92) |
| `sum` | f64 | strided | 1 (93.4), 4 (12.3), 16 (10.7), 64 (4.52), 256 (1.30), 10 000 000 (1.69) |
| `sum` | f64 | colmajor | 1 (85.4), 4 (116), 16 (79.6), 64 (21.0), 256 (5.98), 1 000 (3.44), 10 000 (2.74), 100 000 (2.68), 1 000 000 (2.68), 10 000 000 (2.67) |
| `dot` | f32 | contig | 1 (149), 4 (17.0), 16 (8.55), 64 (2.68) |
| `dot` | f32 | strided | 1 (143), 4 (17.1), 16 (10.0), 64 (4.67), 256 (2.19), 1 000 (1.48), 10 000 (1.29), 100 000 (1.27), 1 000 000 (1.27), 10 000 000 (1.56) |
| `dot` | f32 | colmajor | 1 (93.0), 4 (130), 16 (97.6), 64 (27.5), 256 (7.45), 1 000 (3.87), 10 000 (2.83), 100 000 (2.73), 1 000 000 (2.69), 10 000 000 (2.75) |
| `dot` | f64 | contig | 1 (142), 4 (17.1), 16 (8.61), 64 (2.71) |
| `dot` | f64 | strided | 1 (140), 4 (17.3), 16 (9.91), 64 (4.61), 256 (2.19), 1 000 (1.48), 10 000 (1.37), 100 000 (1.38), 1 000 000 (1.35), 10 000 000 (2.24) |
| `dot` | f64 | colmajor | 1 (91.5), 4 (124), 16 (97.6), 64 (27.3), 256 (7.36), 1 000 (3.87), 10 000 (2.84), 100 000 (2.74), 1 000 000 (2.71), 10 000 000 (2.76) |
| `axpy` | f32 | contig | 1 (126), 4 (8.50), 16 (3.37) |
| `axpy` | f32 | strided | 1 (122), 4 (8.67), 16 (3.40), 64 (1.20) |
| `axpy` | f32 | colmajor | 1 (96.8), 4 (94.3), 16 (51.3), 64 (13.9), 256 (4.69), 1 000 (1.92), 10 000 (1.01) |
| `axpy` | f64 | contig | 1 (130), 4 (8.85), 16 (2.61) |
| `axpy` | f64 | strided | 1 (131), 4 (8.13), 16 (3.34), 64 (1.20) |
| `axpy` | f64 | colmajor | 1 (99.0), 4 (95.0), 16 (49.7), 64 (13.1), 256 (4.53), 1 000 (1.87) |
| `axpySelf` | f32 | contig | 1 (114), 4 (7.38), 16 (3.26) |
| `axpySelf` | f32 | strided | 1 (111), 4 (7.25), 16 (3.25), 64 (1.32) |
| `axpySelf` | f32 | colmajor | 1 (67.0), 4 (73.5), 16 (39.9), 64 (10.9), 256 (3.75), 1 000 (1.57) |
| `axpySelf` | f64 | contig | 1 (117), 4 (7.34), 16 (2.86) |
| `axpySelf` | f64 | strided | 1 (114), 4 (7.27), 16 (3.16), 64 (1.30) |
| `axpySelf` | f64 | colmajor | 1 (68.6), 4 (71.9), 16 (41.7), 64 (11.2), 256 (3.82), 1 000 (1.59) |
| `scal` | f32 | contig | 1 (101), 4 (6.81), 16 (2.94), 64 (1.02) |
| `scal` | f32 | strided | 1 (97.6), 4 (7.01), 16 (3.18), 64 (1.36) |
| `scal` | f32 | colmajor | 1 (75.3), 4 (73.0), 16 (46.9), 64 (12.1), 256 (4.45), 1 000 (1.76) |
| `scal` | f64 | contig | 1 (99.2), 4 (6.87), 16 (2.78), 64 (1.03) |
| `scal` | f64 | strided | 1 (98.6), 4 (7.07), 16 (3.34), 64 (1.34) |
| `scal` | f64 | colmajor | 1 (78.2), 4 (77.0), 16 (48.2), 64 (12.9), 256 (4.44), 1 000 (1.69) |
| `mul` | f32 | contig | 1 (130), 4 (9.50), 16 (3.37), 64 (1.28) |
| `mul` | f32 | strided | 1 (128), 4 (9.69), 16 (3.98), 64 (1.88) |
| `mul` | f32 | colmajor | 1 (98.7), 4 (93.2), 16 (59.4), 64 (15.2), 256 (5.38), 1 000 (2.18), 10 000 (1.15), 100 000 (1.05), 1 000 000 (1.02) |
| `mul` | f64 | contig | 1 (134), 4 (9.56), 16 (3.76), 64 (1.38) |
| `mul` | f64 | strided | 1 (134), 4 (9.57), 16 (4.09), 64 (1.87), 256 (1.00) |
| `mul` | f64 | colmajor | 1 (104), 4 (97.7), 16 (60.5), 64 (15.2), 256 (5.33), 1 000 (2.14), 10 000 (1.05) |
| `gemv` | f32 | contig | 4 (58.7), 16 (8.92) |
| `gemv` | f32 | strided | 4 (49.4), 16 (9.46), 64 (1.83) |
| `gemv` | f32 | colmajor | 4 (59.9), 16 (9.71), 64 (1.80) |
| `gemv` | f64 | contig | 4 (59.0), 16 (8.98), 64 (1.07) |
| `gemv` | f64 | strided | 4 (49.0), 16 (9.29), 64 (1.93) |
| `gemv` | f64 | colmajor | 4 (58.6), 16 (9.43), 64 (1.95), 288 (1.02) |
| `gemvNew` | f32 | contig | 4 (12.3), 16 (3.59) |
| `gemvNew` | f32 | strided | 4 (11.3), 16 (4.13), 64 (1.39) |
| `gemvNew` | f32 | colmajor | 4 (11.9), 16 (3.95), 64 (1.36) |
| `gemvNew` | f64 | contig | 4 (13.4), 16 (4.01) |
| `gemvNew` | f64 | strided | 4 (11.7), 16 (4.37), 64 (1.55) |
| `gemvNew` | f64 | colmajor | 4 (13.7), 16 (4.74), 64 (1.58), 288 (1.02), 1 000 (1.00) |
| `ger` | f32 | contig | 4 (3.08) |
| `ger` | f32 | strided | 4 (2.63) |
| `ger` | f32 | colmajor | 4 (3.14) |
| `ger` | f64 | contig | 4 (3.00) |
| `ger` | f64 | strided | 4 (2.66) |
| `ger` | f64 | colmajor | 4 (3.02) |
| `gemm` | f32 | contig | 4 (17.2) |
| `gemm` | f32 | strided | 4 (44.9), 16 (2.51) |
| `gemm` | f32 | colmajor | 4 (45.1), 16 (2.55) |
| `gemm` | f64 | contig | 4 (17.0) |
| `gemm` | f64 | strided | 4 (45.0), 16 (2.64) |
| `gemm` | f64 | colmajor | 4 (44.8), 16 (2.62) |
| `gemmNew` | f32 | contig | 4 (2.00) |
| `gemmNew` | f32 | strided | 4 (11.5), 16 (1.95) |
| `gemmNew` | f32 | colmajor | 4 (11.5), 16 (2.00) |
| `gemmNew` | f64 | contig | 4 (2.03) |
| `gemmNew` | f64 | strided | 4 (11.2), 16 (2.00) |
| `gemmNew` | f64 | colmajor | 4 (11.1), 16 (1.99) |

### Where `auto` is not the faster of the two

Every measurement with `auto` more than 1.5 times the faster of `generic` and `compiled`: the threshold sends the call to the slower branch (or the measurement is noisy).

| operation | precision | layout | `n` (auto / best: the faster one) |
|---|---|---|---|
| `sum` | f32 | strided | 100 000 (1.50: compiled), 1 000 000 (1.51: compiled) |
| `scal` | f32 | strided | 256 (1.68: compiled) |
| `scal` | f64 | strided | 256 (1.67: compiled) |

### Layout `contig`: contiguous row-major

**`sum`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 192 ns | 2.19 ns | - | **88.2** |
| 4 | 2.19 ns | 27.3 ns | 2.20 ns | - | **12.5** |
| 16 | 2.86 ns | 27.4 ns | 2.99 ns | - | **9.60** |
| 64 | 10.1 ns | 27.7 ns | 10.0 ns | - | **2.75** |
| 256 | 69.4 ns | 29.4 ns | 31.3 ns | - | 0.42 |
| 1 000 | 338 ns | 44.4 ns | 47.1 ns | - | 0.13 |
| 10 000 | 3.57 us | 248 ns | 250 ns | - | 0.070 |
| 100 000 | 35.9 us | 2.34 us | 2.33 us | - | 0.065 |
| 1 000 000 | 361 us | 24.8 us | 24.7 us | - | 0.069 |
| 10 000 000 | 3.62 ms | 255 us | 253 us | - | 0.070 |

**`sum`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 208 ns | 2.20 ns | - | **95.5** |
| 4 | 2.20 ns | 27.0 ns | 2.21 ns | - | **12.3** |
| 16 | 2.79 ns | 27.3 ns | 2.92 ns | - | **9.79** |
| 64 | 9.37 ns | 27.4 ns | 9.01 ns | - | **2.92** |
| 256 | 69.1 ns | 30.7 ns | 32.7 ns | - | 0.44 |
| 1 000 | 338 ns | 48.2 ns | 50.6 ns | - | 0.14 |
| 10 000 | 3.57 us | 365 ns | 365 ns | - | 0.10 |
| 100 000 | 36.1 us | 2.53 us | 2.54 us | - | 0.070 |
| 1 000 000 | 363 us | 54.5 us | 54.6 us | - | 0.15 |
| 10 000 000 | 3.63 ms | 529 us | 531 us | - | 0.15 |

**`dot`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 325 ns | 2.19 ns | 2.33 ns | **149** |
| 4 | 2.20 ns | 37.4 ns | 2.23 ns | 2.81 ns | **17.0** |
| 16 | 4.40 ns | 37.6 ns | 4.80 ns | 4.49 ns | **8.55** |
| 64 | 14.1 ns | 37.8 ns | 14.3 ns | 4.25 ns | **2.68** |
| 256 | 72.4 ns | 44.1 ns | 46.5 ns | 9.15 ns | 0.61 |
| 1 000 | 342 ns | 77.7 ns | 79.9 ns | 21.8 ns | 0.23 |
| 10 000 | 3.59 us | 506 ns | 507 ns | 344 ns | 0.14 |
| 100 000 | 36.0 us | 4.60 us | 4.62 us | 3.00 us | 0.13 |
| 1 000 000 | 363 us | 56.6 us | 55.6 us | 57.1 us | 0.16 |
| 10 000 000 | 3.65 ms | 612 us | 583 us | 793 us | 0.17 |

**`dot`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 310 ns | 2.19 ns | 2.88 ns | **142** |
| 4 | 2.20 ns | 37.8 ns | 2.22 ns | 3.37 ns | **17.1** |
| 16 | 4.41 ns | 38.0 ns | 5.25 ns | 3.66 ns | **8.61** |
| 64 | 14.4 ns | 39.0 ns | 14.4 ns | 5.74 ns | **2.71** |
| 256 | 72.2 ns | 47.4 ns | 49.8 ns | 14.2 ns | 0.66 |
| 1 000 | 342 ns | 83.9 ns | 84.6 ns | 41.3 ns | 0.25 |
| 10 000 | 3.59 us | 587 ns | 585 ns | 678 ns | 0.16 |
| 100 000 | 36.3 us | 10.9 us | 11.5 us | 10.1 us | 0.30 |
| 1 000 000 | 370 us | 98.0 us | 97.7 us | 102 us | 0.27 |
| 10 000 000 | 4.07 ms | 1.64 ms | 1.60 ms | 2.43 ms | 0.40 |

**`axpy`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 274 ns | 2.20 ns | 3.62 ns | **126** |
| 4 | 2.58 ns | 21.9 ns | 2.74 ns | 3.97 ns | **8.50** |
| 16 | 7.50 ns | 25.2 ns | 7.24 ns | 7.47 ns | **3.37** |
| 64 | 28.5 ns | 23.0 ns | 24.0 ns | 5.11 ns | 0.80 |
| 256 | 99.3 ns | 27.9 ns | 29.3 ns | 13.1 ns | 0.28 |
| 1 000 | 372 ns | 46.9 ns | 48.1 ns | 23.7 ns | 0.13 |
| 10 000 | 3.74 us | 391 ns | 394 ns | 372 ns | 0.10 |
| 100 000 | 38.1 us | 3.55 us | 3.57 us | 3.76 us | 0.093 |
| 1 000 000 | 388 us | 56.8 us | 54.7 us | 60.3 us | 0.15 |
| 10 000 000 | 3.84 ms | 613 us | 612 us | 847 us | 0.16 |

**`axpy`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19 ns | 284 ns | 2.20 ns | 3.69 ns | **130** |
| 4 | 2.53 ns | 22.4 ns | 2.70 ns | 4.01 ns | **8.85** |
| 16 | 8.48 ns | 22.1 ns | 7.39 ns | 4.06 ns | **2.61** |
| 64 | 25.0 ns | 24.3 ns | 24.5 ns | 6.72 ns | 0.97 |
| 256 | 99.1 ns | 34.4 ns | 35.5 ns | 14.3 ns | 0.35 |
| 1 000 | 372 ns | 71.5 ns | 72.9 ns | 41.8 ns | 0.19 |
| 10 000 | 3.78 us | 741 ns | 743 ns | 728 ns | 0.20 |
| 100 000 | 38.9 us | 11.0 us | 12.0 us | 10.5 us | 0.28 |
| 1 000 000 | 377 us | 104 us | 104 us | 102 us | 0.28 |
| 10 000 000 | 4.17 ms | 2.42 ms | 2.33 ms | 4.07 ms | 0.58 |

**`axpySelf`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.20 ns | 251 ns | 2.23 ns | 3.24 ns | **114** |
| 4 | 2.90 ns | 21.4 ns | 3.08 ns | 3.87 ns | **7.38** |
| 16 | 7.18 ns | 23.4 ns | 7.35 ns | 7.45 ns | **3.26** |
| 64 | 24.7 ns | 21.5 ns | 23.9 ns | 4.50 ns | 0.87 |
| 256 | 88.3 ns | 26.0 ns | 29.0 ns | 8.42 ns | 0.29 |
| 1 000 | 340 ns | 44.8 ns | 47.5 ns | 23.7 ns | 0.13 |
| 10 000 | 3.44 us | 391 ns | 390 ns | 342 ns | 0.11 |
| 100 000 | 36.4 us | 3.60 us | 3.60 us | 3.97 us | 0.099 |
| 1 000 000 | 368 us | 56.6 us | 56.5 us | 60.1 us | 0.15 |
| 10 000 000 | 3.54 ms | 519 us | 562 us | 889 us | 0.15 |

**`axpySelf`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.20 ns | 257 ns | 2.23 ns | 3.49 ns | **117** |
| 4 | 2.82 ns | 20.7 ns | 3.09 ns | 4.03 ns | **7.34** |
| 16 | 7.20 ns | 20.6 ns | 7.41 ns | 4.04 ns | **2.86** |
| 64 | 24.0 ns | 23.1 ns | 24.6 ns | 7.12 ns | 0.96 |
| 256 | 90.5 ns | 34.0 ns | 37.0 ns | 10.5 ns | 0.38 |
| 1 000 | 335 ns | 68.6 ns | 71.8 ns | 30.8 ns | 0.20 |
| 10 000 | 3.66 us | 750 ns | 753 ns | 721 ns | 0.20 |
| 100 000 | 36.7 us | 10.9 us | 11.3 us | 10.9 us | 0.30 |
| 1 000 000 | 370 us | 104 us | 104 us | 105 us | 0.28 |
| 10 000 000 | 4.28 ms | 2.65 ms | 2.55 ms | 3.43 ms | 0.62 |

**`scal`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 221 ns | 2.19 ns | 3.37 ns | **101** |
| 4 | 2.25 ns | 15.3 ns | 2.35 ns | 4.09 ns | **6.81** |
| 16 | 5.36 ns | 15.8 ns | 5.52 ns | 3.93 ns | **2.94** |
| 64 | 16.7 ns | 16.9 ns | 16.8 ns | 4.60 ns | **1.02** |
| 256 | 72.0 ns | 20.2 ns | 21.9 ns | 8.44 ns | 0.28 |
| 1 000 | 221 ns | 34.0 ns | 35.4 ns | 14.7 ns | 0.15 |
| 10 000 | 2.56 us | 231 ns | 243 ns | 133 ns | 0.090 |
| 100 000 | 25.9 us | 2.70 us | 2.70 us | 1.68 us | 0.10 |
| 1 000 000 | 260 us | 29.1 us | 29.1 us | 30.7 us | 0.11 |
| 10 000 000 | 2.55 ms | 287 us | 286 us | 363 us | 0.11 |

**`scal`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 216 ns | 2.20 ns | 3.52 ns | **99.2** |
| 4 | 2.24 ns | 15.4 ns | 2.45 ns | 3.99 ns | **6.87** |
| 16 | 5.69 ns | 15.8 ns | 5.65 ns | 3.97 ns | **2.78** |
| 64 | 17.6 ns | 18.1 ns | 18.8 ns | 5.52 ns | **1.03** |
| 256 | 71.5 ns | 25.0 ns | 26.6 ns | 10.6 ns | 0.35 |
| 1 000 | 259 ns | 54.1 ns | 55.4 ns | 32.1 ns | 0.21 |
| 10 000 | 2.61 us | 563 ns | 562 ns | 365 ns | 0.22 |
| 100 000 | 26.2 us | 5.40 us | 5.62 us | 4.21 us | 0.21 |
| 1 000 000 | 262 us | 60.9 us | 58.4 us | 64.2 us | 0.23 |
| 10 000 000 | 2.61 ms | 663 us | 664 us | 1.56 ms | 0.25 |

**`mul`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 283 ns | 2.20 ns | - | **130** |
| 4 | 2.27 ns | 21.6 ns | 2.54 ns | - | **9.50** |
| 16 | 6.52 ns | 22.0 ns | 6.46 ns | - | **3.37** |
| 64 | 18.5 ns | 23.7 ns | 18.8 ns | - | **1.28** |
| 256 | 73.3 ns | 29.9 ns | 32.0 ns | - | 0.41 |
| 1 000 | 264 ns | 54.7 ns | 56.3 ns | - | 0.21 |
| 10 000 | 2.60 us | 478 ns | 482 ns | - | 0.18 |
| 100 000 | 26.0 us | 4.54 us | 4.55 us | - | 0.18 |
| 1 000 000 | 261 us | 63.3 us | 63.3 us | - | 0.24 |
| 10 000 000 | 3.00 ms | 497 us | 600 us | - | 0.17 |

**`mul`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 293 ns | 2.20 ns | - | **134** |
| 4 | 2.33 ns | 22.3 ns | 2.58 ns | - | **9.56** |
| 16 | 6.63 ns | 24.9 ns | 6.32 ns | - | **3.76** |
| 64 | 18.8 ns | 26.0 ns | 19.0 ns | - | **1.38** |
| 256 | 71.8 ns | 38.2 ns | 40.0 ns | - | 0.53 |
| 1 000 | 249 ns | 90.0 ns | 91.4 ns | - | 0.36 |
| 10 000 | 2.63 us | 936 ns | 937 ns | - | 0.36 |
| 100 000 | 26.5 us | 11.2 us | 11.4 us | - | 0.42 |
| 1 000 000 | 268 us | 115 us | 116 us | - | 0.43 |
| 10 000 000 | 3.47 ms | 2.68 ms | 2.60 ms | - | 0.77 |

**`gemv`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.8 ns | 690 ns | 12.4 ns | 11.5 ns | **58.7** |
| 16 | 82.5 ns | 735 ns | 83.2 ns | 29.9 ns | **8.92** |
| 64 | 956 ns | 934 ns | 987 ns | 120 ns | 0.98 |
| 288 | 25.2 us | 3.73 us | 3.69 us | 2.27 us | 0.15 |
| 1 000 | 354 us | 37.8 us | 38.0 us | 31.7 us | 0.11 |
| 2 000 | 1.45 ms | 161 us | 164 us | 113 us | 0.11 |

**`gemv`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.8 ns | 697 ns | 12.2 ns | 17.5 ns | **59.0** |
| 16 | 83.1 ns | 747 ns | 82.3 ns | 31.3 ns | **8.98** |
| 64 | 988 ns | 1.06 us | 979 ns | 208 ns | **1.07** |
| 288 | 25.2 us | 5.83 us | 5.87 us | 4.70 us | 0.23 |
| 1 000 | 353 us | 63.8 us | 63.6 us | 68.6 us | 0.18 |
| 2 000 | 1.45 ms | 272 us | 271 us | 306 us | 0.19 |

**`gemvNew`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 26.7 ns | 329 ns | 28.2 ns | 16.9 ns | **12.3** |
| 16 | 105 ns | 378 ns | 109 ns | 30.2 ns | **3.59** |
| 64 | 986 ns | 570 ns | 612 ns | 120 ns | 0.58 |
| 288 | 24.7 us | 3.30 us | 3.35 us | 2.26 us | 0.13 |
| 1 000 | 343 us | 37.3 us | 37.5 us | 31.8 us | 0.11 |
| 2 000 | 1.42 ms | 159 us | 160 us | 131 us | 0.11 |

**`gemvNew`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 27.1 ns | 362 ns | 27.7 ns | 17.6 ns | **13.4** |
| 16 | 104 ns | 419 ns | 107 ns | 30.7 ns | **4.01** |
| 64 | 1.00 us | 701 ns | 709 ns | 221 ns | 0.70 |
| 288 | 24.7 us | 5.35 us | 5.36 us | 4.66 us | 0.22 |
| 1 000 | 344 us | 62.6 us | 61.2 us | 68.3 us | 0.18 |
| 2 000 | 1.43 ms | 295 us | 272 us | 304 us | 0.21 |

**`ger`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.4 ns | 41.3 ns | 13.8 ns | 15.3 ns | **3.08** |
| 16 | 128 ns | 58.4 ns | 59.2 ns | 101 ns | 0.46 |
| 64 | 1.60 us | 242 ns | 256 ns | 245 ns | 0.15 |
| 288 | 32.4 us | 3.54 us | 3.61 us | 3.59 us | 0.11 |
| 1 000 | 372 us | 41.4 us | 41.3 us | 42.8 us | 0.11 |
| 2 000 | 1.51 ms | 163 us | 163 us | 164 us | 0.11 |

**`ger`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.3 ns | 39.9 ns | 13.8 ns | 16.1 ns | **3.00** |
| 16 | 127 ns | 68.3 ns | 66.9 ns | 56.1 ns | 0.54 |
| 64 | 1.65 us | 362 ns | 375 ns | 403 ns | 0.22 |
| 288 | 30.9 us | 6.64 us | 6.58 us | 6.95 us | 0.22 |
| 1 000 | 368 us | 81.2 us | 80.8 us | 81.4 us | 0.22 |
| 2 000 | 1.52 ms | 329 us | 329 us | 377 us | 0.22 |

**`gemm`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.4 ns | 730 ns | 42.7 ns | 21.5 ns | **17.2** |
| 16 | 1.33 us | 943 ns | 1.34 us | 59.8 ns | 0.71 |
| 64 | 61.6 us | 4.75 us | 4.64 us | 1.67 us | 0.077 |
| 288 | 7.23 ms | 174 us | 174 us | 163 us | 0.024 |
| 1 000 | 401 ms | 6.60 ms | 6.60 ms | 6.59 ms | 0.016 |
| 2 000 | 3.20 s | 51.8 ms | 52.1 ms | 52.4 ms | 0.016 |

**`gemm`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.8 ns | 727 ns | 42.5 ns | 21.7 ns | **17.0** |
| 16 | 1.28 us | 966 ns | 1.32 us | 69.9 ns | 0.75 |
| 64 | 63.6 us | 8.36 us | 6.12 us | 3.40 us | 0.13 |
| 288 | 10.0 ms | 345 us | 350 us | 392 us | 0.034 |
| 1 000 | 430 ms | 13.5 ms | 13.7 ms | 15.5 ms | 0.031 |
| 2 000 | 3.23 s | 108 ms | 109 ms | 120 ms | 0.033 |

**`gemmNew`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 121 ns | 242 ns | 126 ns | 13.3 ns | **2.00** |
| 16 | 1.40 us | 396 ns | 414 ns | 53.7 ns | 0.28 |
| 64 | 60.9 us | 3.93 us | 3.95 us | 1.65 us | 0.065 |
| 288 | 7.19 ms | 169 us | 169 us | 161 us | 0.023 |
| 1 000 | 402 ms | 6.54 ms | 6.54 ms | 6.58 ms | 0.016 |
| 2 000 | 3.20 s | 51.5 ms | 51.8 ms | 53.1 ms | 0.016 |

**`gemmNew`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 124 ns | 252 ns | 126 ns | 14.2 ns | **2.03** |
| 16 | 1.39 us | 444 ns | 469 ns | 66.8 ns | 0.32 |
| 64 | 63.0 us | 5.17 us | 5.22 us | 3.35 us | 0.082 |
| 288 | 10.1 ms | 336 us | 337 us | 392 us | 0.033 |
| 1 000 | 431 ms | 13.3 ms | 13.4 ms | 15.3 ms | 0.031 |
| 2 000 | 3.23 s | 106 ms | 107 ms | 120 ms | 0.033 |

### Layout `strided`: strided (every second entry of the vectors; an `n x n` sub-matrix of an `n x 2n` matrix)

**`sum`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.32 ns | 191 ns | 2.20 ns | - | **82.2** |
| 4 | 2.20 ns | 27.6 ns | 2.20 ns | - | **12.6** |
| 16 | 2.85 ns | 30.1 ns | 3.01 ns | - | **10.6** |
| 64 | 10.0 ns | 41.7 ns | 10.1 ns | - | **4.17** |
| 256 | 69.1 ns | 87.5 ns | 69.1 ns | - | **1.27** |
| 1 000 | 336 ns | 261 ns | 336 ns | - | 0.78 |
| 10 000 | 3.57 us | 2.42 us | 3.57 us | - | 0.68 |
| 100 000 | 36.0 us | 23.9 us | 35.9 us | - | 0.66 |
| 1 000 000 | 360 us | 238 us | 359 us | - | 0.66 |
| 10 000 000 | 3.59 ms | 2.43 ms | 3.59 ms | - | 0.67 |

**`sum`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19 ns | 204 ns | 2.21 ns | - | **93.4** |
| 4 | 2.19 ns | 27.0 ns | 2.20 ns | - | **12.3** |
| 16 | 2.78 ns | 29.8 ns | 2.91 ns | - | **10.7** |
| 64 | 9.32 ns | 42.1 ns | 9.17 ns | - | **4.52** |
| 256 | 68.8 ns | 89.6 ns | 68.8 ns | - | **1.30** |
| 1 000 | 336 ns | 269 ns | 336 ns | - | 0.80 |
| 10 000 | 3.57 us | 2.65 us | 3.57 us | - | 0.74 |
| 100 000 | 36.3 us | 28.3 us | 36.4 us | - | 0.78 |
| 1 000 000 | 359 us | 263 us | 360 us | - | 0.73 |
| 10 000 000 | 4.08 ms | 6.88 ms | 4.01 ms | - | **1.69** |

**`dot`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.27 ns | 325 ns | 2.21 ns | 2.28 ns | **143** |
| 4 | 2.21 ns | 37.6 ns | 2.23 ns | 2.27 ns | **17.1** |
| 16 | 4.37 ns | 43.8 ns | 5.55 ns | 4.75 ns | **10.0** |
| 64 | 14.1 ns | 65.9 ns | 14.3 ns | 13.5 ns | **4.67** |
| 256 | 72.0 ns | 157 ns | 72.0 ns | 48.9 ns | **2.19** |
| 1 000 | 340 ns | 503 ns | 340 ns | 195 ns | **1.48** |
| 10 000 | 3.59 us | 4.62 us | 3.59 us | 2.09 us | **1.29** |
| 100 000 | 36.5 us | 46.1 us | 36.3 us | 21.4 us | **1.27** |
| 1 000 000 | 362 us | 458 us | 361 us | 224 us | **1.27** |
| 10 000 000 | 4.00 ms | 6.23 ms | 4.01 ms | 3.00 ms | **1.56** |

**`dot`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.20 ns | 307 ns | 2.21 ns | 3.01 ns | **140** |
| 4 | 2.20 ns | 37.9 ns | 2.24 ns | 3.59 ns | **17.3** |
| 16 | 4.49 ns | 44.5 ns | 6.35 ns | 6.17 ns | **9.91** |
| 64 | 14.4 ns | 66.2 ns | 14.3 ns | 14.5 ns | **4.61** |
| 256 | 71.9 ns | 158 ns | 71.9 ns | 49.5 ns | **2.19** |
| 1 000 | 340 ns | 502 ns | 340 ns | 189 ns | **1.48** |
| 10 000 | 3.59 us | 4.92 us | 3.59 us | 1.87 us | **1.37** |
| 100 000 | 38.1 us | 52.6 us | 37.9 us | 24.3 us | **1.38** |
| 1 000 000 | 376 us | 506 us | 378 us | 267 us | **1.35** |
| 10 000 000 | 5.22 ms | 11.7 ms | 5.10 ms | 6.45 ms | **2.24** |

**`axpy`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.24 ns | 272 ns | 2.21 ns | 3.81 ns | **122** |
| 4 | 2.58 ns | 22.4 ns | 2.70 ns | 3.86 ns | **8.67** |
| 16 | 7.47 ns | 25.4 ns | 6.66 ns | 6.55 ns | **3.40** |
| 64 | 28.8 ns | 34.5 ns | 24.0 ns | 15.6 ns | **1.20** |
| 256 | 98.9 ns | 73.2 ns | 103 ns | 52.8 ns | 0.74 |
| 1 000 | 370 ns | 231 ns | 237 ns | 199 ns | 0.62 |
| 10 000 | 3.82 us | 2.05 us | 2.05 us | 1.98 us | 0.54 |
| 100 000 | 38.1 us | 20.7 us | 20.8 us | 20.2 us | 0.54 |
| 1 000 000 | 384 us | 207 us | 207 us | 208 us | 0.54 |
| 10 000 000 | 4.13 ms | 2.96 ms | 2.93 ms | 3.75 ms | 0.72 |

**`axpy`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19 ns | 288 ns | 2.20 ns | 3.61 ns | **131** |
| 4 | 2.72 ns | 22.1 ns | 3.05 ns | 4.20 ns | **8.13** |
| 16 | 7.48 ns | 25.0 ns | 6.73 ns | 7.57 ns | **3.34** |
| 64 | 28.6 ns | 34.4 ns | 24.4 ns | 15.9 ns | **1.20** |
| 256 | 99.1 ns | 72.7 ns | 101 ns | 53.0 ns | 0.73 |
| 1 000 | 370 ns | 237 ns | 240 ns | 199 ns | 0.64 |
| 10 000 | 3.71 us | 2.14 us | 2.14 us | 2.15 us | 0.58 |
| 100 000 | 38.9 us | 24.9 us | 24.8 us | 25.2 us | 0.64 |
| 1 000 000 | 395 us | 250 us | 253 us | 218 us | 0.63 |
| 10 000 000 | 7.16 ms | 6.96 ms | 6.95 ms | 8.82 ms | 0.97 |

**`axpySelf`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 246 ns | 2.24 ns | 3.35 ns | **111** |
| 4 | 2.84 ns | 20.6 ns | 3.03 ns | 3.85 ns | **7.25** |
| 16 | 7.18 ns | 23.3 ns | 7.33 ns | 7.51 ns | **3.25** |
| 64 | 24.3 ns | 32.1 ns | 23.6 ns | 15.7 ns | **1.32** |
| 256 | 88.9 ns | 67.4 ns | 97.1 ns | 52.7 ns | 0.76 |
| 1 000 | 329 ns | 216 ns | 218 ns | 199 ns | 0.66 |
| 10 000 | 3.54 us | 2.01 us | 2.02 us | 1.98 us | 0.57 |
| 100 000 | 36.5 us | 20.4 us | 20.4 us | 20.1 us | 0.56 |
| 1 000 000 | 362 us | 205 us | 206 us | 208 us | 0.57 |
| 10 000 000 | 4.20 ms | 3.19 ms | 3.24 ms | 3.83 ms | 0.76 |

**`axpySelf`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 251 ns | 2.23 ns | 3.38 ns | **114** |
| 4 | 2.82 ns | 20.5 ns | 3.09 ns | 4.26 ns | **7.27** |
| 16 | 7.38 ns | 23.3 ns | 7.40 ns | 6.51 ns | **3.16** |
| 64 | 24.6 ns | 32.0 ns | 24.5 ns | 15.8 ns | **1.30** |
| 256 | 88.8 ns | 67.3 ns | 97.7 ns | 52.4 ns | 0.76 |
| 1 000 | 334 ns | 215 ns | 219 ns | 199 ns | 0.64 |
| 10 000 | 3.64 us | 2.15 us | 2.16 us | 2.15 us | 0.59 |
| 100 000 | 37.4 us | 24.6 us | 24.6 us | 25.2 us | 0.66 |
| 1 000 000 | 374 us | 257 us | 257 us | 218 us | 0.69 |
| 10 000 000 | 8.00 ms | 7.86 ms | 7.84 ms | 9.51 ms | 0.98 |

**`scal`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 213 ns | 2.21 ns | 3.15 ns | **97.6** |
| 4 | 2.25 ns | 15.8 ns | 2.49 ns | 3.72 ns | **7.01** |
| 16 | 5.45 ns | 17.3 ns | 5.46 ns | 5.59 ns | **3.18** |
| 64 | 17.1 ns | 23.3 ns | 16.3 ns | 11.2 ns | **1.36** |
| 256 | 71.4 ns | 43.4 ns | 73.0 ns | 36.7 ns | 0.61 |
| 1 000 | 238 ns | 140 ns | 138 ns | 141 ns | 0.59 |
| 10 000 | 2.61 us | 1.11 us | 1.11 us | 1.30 us | 0.42 |
| 100 000 | 26.1 us | 10.8 us | 10.8 us | 12.7 us | 0.42 |
| 1 000 000 | 260 us | 109 us | 109 us | 129 us | 0.42 |
| 10 000 000 | 2.57 ms | 1.11 ms | 1.11 ms | 1.67 ms | 0.43 |

**`scal`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 215 ns | 2.21 ns | 3.35 ns | **98.6** |
| 4 | 2.23 ns | 15.8 ns | 2.45 ns | 3.84 ns | **7.07** |
| 16 | 5.26 ns | 17.6 ns | 5.67 ns | 6.74 ns | **3.34** |
| 64 | 17.1 ns | 23.0 ns | 16.9 ns | 12.0 ns | **1.34** |
| 256 | 70.7 ns | 42.5 ns | 71.2 ns | 38.4 ns | 0.60 |
| 1 000 | 244 ns | 133 ns | 134 ns | 145 ns | 0.55 |
| 10 000 | 2.62 us | 1.22 us | 1.22 us | 1.42 us | 0.47 |
| 100 000 | 26.6 us | 13.4 us | 13.5 us | 14.8 us | 0.51 |
| 1 000 000 | 264 us | 123 us | 123 us | 150 us | 0.47 |
| 10 000 000 | 4.71 ms | 4.51 ms | 4.51 ms | 5.02 ms | 0.96 |

**`mul`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 280 ns | 2.20 ns | - | **128** |
| 4 | 2.30 ns | 22.3 ns | 2.58 ns | - | **9.69** |
| 16 | 6.30 ns | 25.1 ns | 6.35 ns | - | **3.98** |
| 64 | 18.4 ns | 34.6 ns | 18.8 ns | - | **1.88** |
| 256 | 74.2 ns | 73.0 ns | 72.3 ns | - | 0.98 |
| 1 000 | 263 ns | 233 ns | 265 ns | - | 0.89 |
| 10 000 | 2.61 us | 2.05 us | 2.62 us | - | 0.78 |
| 100 000 | 26.3 us | 20.7 us | 26.5 us | - | 0.79 |
| 1 000 000 | 264 us | 208 us | 265 us | - | 0.79 |
| 10 000 000 | 3.35 ms | 2.96 ms | 3.36 ms | - | 0.88 |

**`mul`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 292 ns | 2.21 ns | - | **134** |
| 4 | 2.32 ns | 22.3 ns | 2.56 ns | - | **9.57** |
| 16 | 6.11 ns | 25.0 ns | 6.27 ns | - | **4.09** |
| 64 | 18.6 ns | 34.7 ns | 18.7 ns | - | **1.87** |
| 256 | 73.1 ns | 73.2 ns | 75.0 ns | - | **1.00** |
| 1 000 | 238 ns | 236 ns | 265 ns | - | 0.99 |
| 10 000 | 2.65 us | 2.12 us | 2.66 us | - | 0.80 |
| 100 000 | 28.3 us | 25.0 us | 28.5 us | - | 0.88 |
| 1 000 000 | 276 us | 253 us | 279 us | - | 0.92 |
| 10 000 000 | 7.58 ms | 7.06 ms | 7.25 ms | - | 0.93 |

**`gemv`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 14.5 ns | 718 ns | 14.3 ns | 22.8 ns | **49.4** |
| 16 | 86.7 ns | 821 ns | 85.4 ns | 36.1 ns | **9.46** |
| 64 | 944 ns | 1.73 us | 938 ns | 142 ns | **1.83** |
| 288 | 24.4 us | 18.5 us | 24.8 us | 2.52 us | 0.76 |
| 1 000 | 356 us | 215 us | 220 us | 35.4 us | 0.60 |
| 2 000 | 1.45 ms | 852 us | 875 us | 136 us | 0.59 |

**`gemv`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 14.6 ns | 718 ns | 14.3 ns | 21.2 ns | **49.0** |
| 16 | 87.3 ns | 811 ns | 85.0 ns | 37.0 ns | **9.29** |
| 64 | 996 ns | 1.93 us | 1.02 us | 247 ns | **1.93** |
| 288 | 25.1 us | 21.7 us | 25.3 us | 4.29 us | 0.86 |
| 1 000 | 355 us | 246 us | 252 us | 67.8 us | 0.69 |
| 2 000 | 1.45 ms | 1.00 ms | 1.04 ms | 312 us | 0.69 |

**`gemvNew`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 31.6 ns | 356 ns | 30.4 ns | 24.6 ns | **11.3** |
| 16 | 110 ns | 453 ns | 113 ns | 34.4 ns | **4.13** |
| 64 | 965 ns | 1.34 us | 973 ns | 126 ns | **1.39** |
| 288 | 24.1 us | 18.0 us | 24.1 us | 2.44 us | 0.75 |
| 1 000 | 346 us | 214 us | 214 us | 35.2 us | 0.62 |
| 2 000 | 1.41 ms | 852 us | 852 us | 137 us | 0.60 |

**`gemvNew`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 32.1 ns | 376 ns | 30.3 ns | 23.4 ns | **11.7** |
| 16 | 110 ns | 480 ns | 109 ns | 35.5 ns | **4.37** |
| 64 | 1.02 us | 1.58 us | 1.03 us | 238 ns | **1.55** |
| 288 | 24.6 us | 21.1 us | 24.6 us | 4.24 us | 0.86 |
| 1 000 | 346 us | 246 us | 246 us | 67.6 us | 0.71 |
| 2 000 | 1.42 ms | 997 us | 995 us | 312 us | 0.70 |

**`ger`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 16.7 ns | 43.8 ns | 16.0 ns | 18.5 ns | **2.63** |
| 16 | 136 ns | 121 ns | 125 ns | 101 ns | 0.89 |
| 64 | 1.59 us | 990 ns | 985 ns | 244 ns | 0.62 |
| 288 | 31.9 us | 18.1 us | 18.1 us | 3.38 us | 0.57 |
| 1 000 | 371 us | 211 us | 211 us | 39.9 us | 0.57 |
| 2 000 | 1.47 ms | 826 us | 825 us | 149 us | 0.56 |

**`ger`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 16.5 ns | 43.9 ns | 15.9 ns | 18.3 ns | **2.66** |
| 16 | 133 ns | 123 ns | 121 ns | 57.2 ns | 0.92 |
| 64 | 1.60 us | 1.06 us | 1.06 us | 421 ns | 0.66 |
| 288 | 30.8 us | 18.4 us | 18.4 us | 4.84 us | 0.60 |
| 1 000 | 363 us | 216 us | 216 us | 71.1 us | 0.60 |
| 2 000 | 1.46 ms | 860 us | 858 us | 410 us | 0.59 |

**`gemm`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.3 ns | 1.90 us | 42.6 ns | 21.0 ns | **44.9** |
| 16 | 1.32 us | 3.33 us | 1.33 us | 58.0 ns | **2.51** |
| 64 | 60.1 us | 26.5 us | 26.6 us | 1.70 us | 0.44 |
| 288 | 9.48 ms | 611 us | 610 us | 166 us | 0.064 |
| 1 000 | 401 ms | 11.8 ms | 11.8 ms | 6.58 ms | 0.029 |
| 2 000 | 3.07 s | 73.0 ms | 73.0 ms | 52.0 ms | 0.024 |

**`gemm`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.5 ns | 1.91 us | 42.4 ns | 14.8 ns | **45.0** |
| 16 | 1.28 us | 3.37 us | 1.29 us | 80.5 ns | **2.64** |
| 64 | 87.5 us | 28.5 us | 28.5 us | 4.73 us | 0.33 |
| 288 | 13.1 ms | 780 us | 779 us | 392 us | 0.060 |
| 1 000 | 401 ms | 18.7 ms | 18.6 ms | 15.1 ms | 0.046 |
| 2 000 | 3.30 s | 129 ms | 129 ms | 120 ms | 0.039 |

**`gemmNew`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 120 ns | 1.38 us | 124 ns | 13.1 ns | **11.5** |
| 16 | 1.41 us | 2.74 us | 1.41 us | 52.9 ns | **1.95** |
| 64 | 59.3 us | 24.9 us | 25.0 us | 1.66 us | 0.42 |
| 288 | 9.65 ms | 587 us | 587 us | 165 us | 0.061 |
| 1 000 | 402 ms | 11.6 ms | 11.6 ms | 6.55 ms | 0.029 |
| 2 000 | 3.07 s | 71.5 ms | 71.4 ms | 52.5 ms | 0.023 |

**`gemmNew`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 124 ns | 1.39 us | 125 ns | 13.9 ns | **11.2** |
| 16 | 1.39 us | 2.78 us | 1.41 us | 70.3 ns | **2.00** |
| 64 | 86.0 us | 26.7 us | 26.7 us | 4.63 us | 0.31 |
| 288 | 13.1 ms | 757 us | 756 us | 391 us | 0.058 |
| 1 000 | 401 ms | 18.4 ms | 18.4 ms | 15.2 ms | 0.046 |
| 2 000 | 3.30 s | 127 ms | 126 ms | 120 ms | 0.038 |

### Layout `colmajor`: column-major (vectors: the shape `(n/4, 4)` read column-major; matrices: the storage of the transpose)

**`sum`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.98 ns | 246 ns | 3.32 ns | - | **82.5** |
| 4 | 3.20 ns | 365 ns | 3.66 ns | - | **114** |
| 16 | 7.65 ns | 609 ns | 7.75 ns | - | **79.6** |
| 64 | 33.8 ns | 704 ns | 34.0 ns | - | **20.8** |
| 256 | 186 ns | 1.12 us | 193 ns | - | **6.02** |
| 1 000 | 788 ns | 2.72 us | 794 ns | - | **3.46** |
| 10 000 | 8.07 us | 22.1 us | 8.08 us | - | **2.74** |
| 100 000 | 80.9 us | 217 us | 80.9 us | - | **2.68** |
| 1 000 000 | 810 us | 2.16 ms | 809 us | - | **2.67** |
| 10 000 000 | 8.16 ms | 21.6 ms | 8.10 ms | - | **2.65** |

**`sum`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.90 ns | 247 ns | 3.51 ns | - | **85.4** |
| 4 | 3.31 ns | 384 ns | 3.83 ns | - | **116** |
| 16 | 7.62 ns | 606 ns | 7.71 ns | - | **79.6** |
| 64 | 33.6 ns | 704 ns | 33.9 ns | - | **21.0** |
| 256 | 188 ns | 1.12 us | 196 ns | - | **5.98** |
| 1 000 | 790 ns | 2.71 us | 796 ns | - | **3.44** |
| 10 000 | 8.09 us | 22.1 us | 8.09 us | - | **2.74** |
| 100 000 | 81.0 us | 217 us | 81.1 us | - | **2.68** |
| 1 000 000 | 811 us | 2.17 ms | 812 us | - | **2.68** |
| 10 000 000 | 8.11 ms | 21.7 ms | 8.12 ms | - | **2.67** |

**`dot`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 4.01 ns | 373 ns | 4.30 ns | 2.27 ns | **93.0** |
| 4 | 4.52 ns | 585 ns | 5.28 ns | 2.41 ns | **130** |
| 16 | 9.69 ns | 945 ns | 10.0 ns | 4.39 ns | **97.6** |
| 64 | 37.9 ns | 1.04 us | 38.5 ns | 4.08 ns | **27.5** |
| 256 | 198 ns | 1.47 us | 205 ns | 8.97 ns | **7.45** |
| 1 000 | 802 ns | 3.10 us | 807 ns | 20.6 ns | **3.87** |
| 10 000 | 8.13 us | 23.0 us | 8.13 us | 341 ns | **2.83** |
| 100 000 | 81.4 us | 222 us | 81.5 us | 3.45 us | **2.73** |
| 1 000 000 | 827 us | 2.23 ms | 824 us | 55.0 us | **2.69** |
| 10 000 000 | 8.15 ms | 22.4 ms | 8.15 ms | 658 us | **2.75** |

**`dot`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.93 ns | 360 ns | 4.25 ns | 2.85 ns | **91.5** |
| 4 | 4.50 ns | 560 ns | 4.85 ns | 3.32 ns | **124** |
| 16 | 9.56 ns | 934 ns | 9.76 ns | 3.58 ns | **97.6** |
| 64 | 38.1 ns | 1.04 us | 38.0 ns | 5.67 ns | **27.3** |
| 256 | 198 ns | 1.46 us | 208 ns | 13.9 ns | **7.36** |
| 1 000 | 802 ns | 3.11 us | 809 ns | 39.5 ns | **3.87** |
| 10 000 | 8.14 us | 23.1 us | 8.14 us | 650 ns | **2.84** |
| 100 000 | 82.2 us | 225 us | 82.2 us | 10.3 us | **2.74** |
| 1 000 000 | 832 us | 2.25 ms | 834 us | 95.6 us | **2.71** |
| 10 000 000 | 8.24 ms | 22.8 ms | 8.27 ms | 2.18 ms | **2.76** |

**`axpy`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.74 ns | 265 ns | 3.16 ns | 3.59 ns | **96.8** |
| 4 | 3.94 ns | 371 ns | 5.29 ns | 3.98 ns | **94.3** |
| 16 | 10.8 ns | 552 ns | 13.0 ns | 7.00 ns | **51.3** |
| 64 | 41.5 ns | 577 ns | 40.4 ns | 4.65 ns | **13.9** |
| 256 | 147 ns | 687 ns | 159 ns | 10.9 ns | **4.69** |
| 1 000 | 552 ns | 1.06 us | 583 ns | 24.8 ns | **1.92** |
| 10 000 | 5.61 us | 5.65 us | 5.84 us | 368 ns | **1.01** |
| 100 000 | 57.2 us | 52.3 us | 64.5 us | 3.82 us | 0.91 |
| 1 000 000 | 589 us | 540 us | 616 us | 58.4 us | 0.92 |
| 10 000 000 | 6.12 ms | 5.06 ms | 7.05 ms | 726 us | 0.83 |

**`axpy`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.74 ns | 272 ns | 3.19 ns | 3.64 ns | **99.0** |
| 4 | 3.92 ns | 373 ns | 4.40 ns | 3.98 ns | **95.0** |
| 16 | 11.0 ns | 547 ns | 11.6 ns | 4.33 ns | **49.7** |
| 64 | 43.8 ns | 574 ns | 43.2 ns | 8.16 ns | **13.1** |
| 256 | 150 ns | 681 ns | 157 ns | 16.0 ns | **4.53** |
| 1 000 | 566 ns | 1.06 us | 578 ns | 41.1 ns | **1.87** |
| 10 000 | 5.78 us | 5.73 us | 5.92 us | 711 ns | 0.99 |
| 100 000 | 64.1 us | 56.8 us | 62.0 us | 10.6 us | 0.89 |
| 1 000 000 | 650 us | 562 us | 636 us | 100 us | 0.86 |
| 10 000 000 | 7.22 ms | 5.76 ms | 7.01 ms | 3.02 ms | 0.80 |

**`axpySelf`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.41 ns | 228 ns | 3.64 ns | 3.14 ns | **67.0** |
| 4 | 4.43 ns | 325 ns | 4.68 ns | 3.83 ns | **73.5** |
| 16 | 12.2 ns | 485 ns | 11.8 ns | 7.01 ns | **39.9** |
| 64 | 46.7 ns | 506 ns | 45.9 ns | 4.59 ns | **10.9** |
| 256 | 166 ns | 622 ns | 173 ns | 6.70 ns | **3.75** |
| 1 000 | 628 ns | 988 ns | 619 ns | 24.9 ns | **1.57** |
| 10 000 | 6.34 us | 5.55 us | 6.29 us | 338 ns | 0.88 |
| 100 000 | 63.9 us | 51.9 us | 63.5 us | 3.46 us | 0.81 |
| 1 000 000 | 646 us | 515 us | 641 us | 50.3 us | 0.80 |
| 10 000 000 | 6.75 ms | 5.04 ms | 6.49 ms | 709 us | 0.75 |

**`axpySelf`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.45 ns | 237 ns | 3.67 ns | 3.41 ns | **68.6** |
| 4 | 4.55 ns | 327 ns | 4.69 ns | 3.97 ns | **71.9** |
| 16 | 12.0 ns | 503 ns | 12.0 ns | 4.00 ns | **41.7** |
| 64 | 47.2 ns | 527 ns | 44.6 ns | 7.06 ns | **11.2** |
| 256 | 166 ns | 635 ns | 175 ns | 11.9 ns | **3.82** |
| 1 000 | 628 ns | 998 ns | 635 ns | 31.8 ns | **1.59** |
| 10 000 | 6.50 us | 5.47 us | 6.50 us | 658 ns | 0.84 |
| 100 000 | 66.4 us | 54.3 us | 66.4 us | 10.2 us | 0.82 |
| 1 000 000 | 663 us | 534 us | 665 us | 98.0 us | 0.81 |
| 10 000 000 | 6.87 ms | 5.79 ms | 6.92 ms | 3.03 ms | 0.84 |

**`scal`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.64 ns | 199 ns | 3.34 ns | 3.32 ns | **75.3** |
| 4 | 3.59 ns | 262 ns | 5.33 ns | 3.66 ns | **73.0** |
| 16 | 8.49 ns | 398 ns | 9.73 ns | 3.68 ns | **46.9** |
| 64 | 34.3 ns | 414 ns | 36.5 ns | 4.64 ns | **12.1** |
| 256 | 109 ns | 483 ns | 114 ns | 8.35 ns | **4.45** |
| 1 000 | 409 ns | 719 ns | 414 ns | 18.3 ns | **1.76** |
| 10 000 | 4.31 us | 3.70 us | 4.17 us | 130 ns | 0.86 |
| 100 000 | 40.6 us | 31.3 us | 40.6 us | 1.67 us | 0.77 |
| 1 000 000 | 412 us | 325 us | 421 us | 30.5 us | 0.79 |
| 10 000 000 | 4.17 ms | 3.12 ms | 4.07 ms | 359 us | 0.75 |

**`scal`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.68 ns | 209 ns | 3.10 ns | 3.40 ns | **78.2** |
| 4 | 3.54 ns | 272 ns | 3.92 ns | 3.71 ns | **77.0** |
| 16 | 8.18 ns | 394 ns | 8.67 ns | 3.59 ns | **48.2** |
| 64 | 31.7 ns | 408 ns | 32.7 ns | 7.94 ns | **12.9** |
| 256 | 107 ns | 475 ns | 114 ns | 11.0 ns | **4.44** |
| 1 000 | 416 ns | 704 ns | 403 ns | 32.9 ns | **1.69** |
| 10 000 | 4.22 us | 3.54 us | 4.08 us | 356 ns | 0.84 |
| 100 000 | 41.9 us | 33.5 us | 42.1 us | 4.11 us | 0.80 |
| 1 000 000 | 432 us | 332 us | 417 us | 63.4 us | 0.77 |
| 10 000 000 | 4.08 ms | 3.07 ms | 4.02 ms | 1.08 ms | 0.75 |

**`mul`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.61 ns | 258 ns | 2.87 ns | - | **98.7** |
| 4 | 3.83 ns | 357 ns | 5.32 ns | - | **93.2** |
| 16 | 8.85 ns | 525 ns | 9.63 ns | - | **59.4** |
| 64 | 36.0 ns | 546 ns | 35.9 ns | - | **15.2** |
| 256 | 123 ns | 663 ns | 129 ns | - | **5.38** |
| 1 000 | 465 ns | 1.01 us | 464 ns | - | **2.18** |
| 10 000 | 4.81 us | 5.53 us | 4.74 us | - | **1.15** |
| 100 000 | 48.7 us | 51.3 us | 48.1 us | - | **1.05** |
| 1 000 000 | 514 us | 524 us | 503 us | - | **1.02** |
| 10 000 000 | 5.66 ms | 4.95 ms | 5.43 ms | - | 0.87 |

**`mul`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.58 ns | 269 ns | 2.91 ns | - | **104** |
| 4 | 3.59 ns | 351 ns | 3.90 ns | - | **97.7** |
| 16 | 8.78 ns | 532 ns | 9.14 ns | - | **60.5** |
| 64 | 36.3 ns | 553 ns | 36.2 ns | - | **15.2** |
| 256 | 123 ns | 654 ns | 130 ns | - | **5.33** |
| 1 000 | 463 ns | 992 ns | 463 ns | - | **2.14** |
| 10 000 | 4.94 us | 5.19 us | 4.90 us | - | **1.05** |
| 100 000 | 52.5 us | 51.1 us | 52.3 us | - | 0.97 |
| 1 000 000 | 529 us | 498 us | 519 us | - | 0.94 |
| 10 000 000 | 6.67 ms | 5.28 ms | 6.61 ms | - | 0.79 |

**`gemv`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.8 ns | 705 ns | 12.3 ns | 15.4 ns | **59.9** |
| 16 | 82.1 ns | 797 ns | 82.6 ns | 16.0 ns | **9.71** |
| 64 | 931 ns | 1.67 us | 938 ns | 89.8 ns | **1.80** |
| 288 | 24.7 us | 18.9 us | 24.9 us | 2.01 us | 0.76 |
| 1 000 | 409 us | 397 us | 402 us | 34.0 us | 0.97 |
| 2 000 | 1.64 ms | 1.37 ms | 1.86 ms | 115 us | 0.83 |

**`gemv`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.8 ns | 692 ns | 12.2 ns | 14.4 ns | **58.6** |
| 16 | 83.1 ns | 783 ns | 81.8 ns | 28.3 ns | **9.43** |
| 64 | 939 ns | 1.83 us | 959 ns | 176 ns | **1.95** |
| 288 | 34.8 us | 35.4 us | 34.7 us | 3.77 us | **1.02** |
| 1 000 | 438 us | 430 us | 506 us | 68.7 us | 0.98 |
| 2 000 | 2.18 ms | 1.93 ms | 2.02 ms | 261 us | 0.88 |

**`gemvNew`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 26.9 ns | 320 ns | 28.4 ns | 15.5 ns | **11.9** |
| 16 | 104 ns | 411 ns | 110 ns | 16.3 ns | **3.95** |
| 64 | 959 ns | 1.30 us | 966 ns | 85.8 ns | **1.36** |
| 288 | 24.3 us | 18.6 us | 24.4 us | 2.00 us | 0.77 |
| 1 000 | 403 us | 398 us | 395 us | 34.0 us | 0.99 |
| 2 000 | 1.60 ms | 1.53 ms | 1.64 ms | 115 us | 0.96 |

**`gemvNew`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 27.3 ns | 374 ns | 28.4 ns | 14.5 ns | **13.7** |
| 16 | 100 ns | 475 ns | 105 ns | 24.8 ns | **4.74** |
| 64 | 951 ns | 1.50 us | 963 ns | 242 ns | **1.58** |
| 288 | 34.1 us | 34.8 us | 34.1 us | 3.76 us | **1.02** |
| 1 000 | 431 us | 433 us | 500 us | 68.8 us | **1.00** |
| 2 000 | 2.09 ms | 1.97 ms | 1.99 ms | 267 us | 0.95 |

**`ger`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.5 ns | 42.3 ns | 13.7 ns | 15.4 ns | **3.14** |
| 16 | 128 ns | 59.4 ns | 59.8 ns | 97.7 ns | 0.46 |
| 64 | 1.58 us | 238 ns | 247 ns | 254 ns | 0.15 |
| 288 | 32.4 us | 3.59 us | 3.56 us | 3.09 us | 0.11 |
| 1 000 | 435 us | 42.6 us | 42.6 us | 39.7 us | 0.098 |
| 2 000 | 1.72 ms | 180 us | 172 us | 137 us | 0.10 |

**`ger`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.3 ns | 40.0 ns | 13.8 ns | 15.8 ns | **3.02** |
| 16 | 127 ns | 68.6 ns | 70.8 ns | 52.1 ns | 0.54 |
| 64 | 1.58 us | 371 ns | 380 ns | 348 ns | 0.24 |
| 288 | 36.9 us | 6.59 us | 6.54 us | 5.61 us | 0.18 |
| 1 000 | 449 us | 81.3 us | 87.7 us | 68.5 us | 0.18 |
| 2 000 | 3.63 ms | 394 us | 395 us | 310 us | 0.11 |

**`gemm`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.2 ns | 1.90 us | 42.5 ns | 20.9 ns | **45.1** |
| 16 | 1.32 us | 3.37 us | 1.32 us | 58.8 ns | **2.55** |
| 64 | 60.2 us | 26.2 us | 26.3 us | 1.65 us | 0.44 |
| 288 | 6.96 ms | 608 us | 607 us | 162 us | 0.087 |
| 1 000 | 405 ms | 12.0 ms | 12.0 ms | 6.54 ms | 0.030 |
| 2 000 | 3.36 s | 98.3 ms | 91.7 ms | 51.8 ms | 0.029 |

**`gemm`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.5 ns | 1.90 us | 42.6 ns | 20.5 ns | **44.8** |
| 16 | 1.28 us | 3.35 us | 1.29 us | 69.3 ns | **2.62** |
| 64 | 61.4 us | 28.4 us | 28.4 us | 3.37 us | 0.46 |
| 288 | 10.6 ms | 794 us | 796 us | 388 us | 0.075 |
| 1 000 | 425 ms | 20.0 ms | 19.0 ms | 15.0 ms | 0.047 |
| 2 000 | 3.94 s | 162 ms | 162 ms | 119 ms | 0.041 |

**`gemmNew`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 120 ns | 1.38 us | 131 ns | 29.6 ns | **11.5** |
| 16 | 1.39 us | 2.79 us | 1.41 us | 54.8 ns | **2.00** |
| 64 | 59.4 us | 24.7 us | 24.8 us | 1.69 us | 0.42 |
| 288 | 6.93 ms | 586 us | 586 us | 169 us | 0.085 |
| 1 000 | 408 ms | 11.6 ms | 11.6 ms | 6.63 ms | 0.028 |
| 2 000 | 3.23 s | 86.7 ms | 88.3 ms | 52.2 ms | 0.027 |

**`gemmNew`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 124 ns | 1.37 us | 124 ns | 16.7 ns | **11.1** |
| 16 | 1.39 us | 2.76 us | 1.40 us | 72.0 ns | **1.99** |
| 64 | 60.5 us | 26.7 us | 26.7 us | 3.45 us | 0.44 |
| 288 | 10.6 ms | 754 us | 755 us | 396 us | 0.071 |
| 1 000 | 431 ms | 22.6 ms | 18.6 ms | 15.2 ms | 0.052 |
| 2 000 | 3.70 s | 158 ms | 133 ms | 120 ms | 0.043 |

<!-- END GENERATED TABLES -->

## Before and after

`Float64`, contiguous layout, one call. "compiled before" is the first full run (the launches read their operands
from tuples and lists; `axpySelf` and `ger` gathered their operands; the launch of the reductions interpreted the
plan of the kernel); "compiled now" and "auto now" are the run of the generated section.

| operation | n | generic | compiled before | compiled now | auto now | OpenBLAS |
|---|---:|---:|---:|---:|---:|---:|
| `sum` | 4 | 2.2 ns | 659 ns | 27 ns | 2.21 ns | - |
| `sum` | 64 | 9.37 ns | 660 ns | 27.4 ns | 9.01 ns | - |
| `sum` | 1000 | 338 ns | 662 ns | 48.2 ns | 50.6 ns | - |
| `sum` | 100000 | 36.1 us | 4.19 us | 2.53 us | 2.54 us | - |
| `dot` | 4 | 2.2 ns | 978 ns | 37.8 ns | 2.22 ns | 3.37 ns |
| `dot` | 64 | 14.4 ns | 966 ns | 39 ns | 14.4 ns | 5.74 ns |
| `dot` | 1000 | 342 ns | 1.00 us | 83.9 ns | 84.6 ns | 41.3 ns |
| `dot` | 100000 | 36.3 us | 12.0 us | 10.9 us | 11.5 us | 10.1 us |
| `axpy` | 4 | 2.53 ns | 175 ns | 22.4 ns | 2.7 ns | 4.01 ns |
| `axpy` | 64 | 25 ns | 169 ns | 24.3 ns | 24.5 ns | 6.72 ns |
| `axpy` | 1000 | 372 ns | 214 ns | 71.5 ns | 72.9 ns | 41.8 ns |
| `axpy` | 100000 | 38.9 us | 11.6 us | 11 us | 12 us | 10.5 us |
| `axpySelf` | 4 | 2.82 ns | 493 ns | 20.7 ns | 3.09 ns | 4.03 ns |
| `axpySelf` | 64 | 24 ns | 514 ns | 23.1 ns | 24.6 ns | 7.12 ns |
| `axpySelf` | 1000 | 335 ns | 856 ns | 68.6 ns | 71.8 ns | 30.8 ns |
| `axpySelf` | 100000 | 36.7 us | 45.6 us | 10.9 us | 11.3 us | 10.9 us |
| `scal` | 4 | 2.24 ns | 135 ns | 15.4 ns | 2.45 ns | 3.99 ns |
| `scal` | 64 | 17.6 ns | 138 ns | 18.1 ns | 18.8 ns | 5.52 ns |
| `scal` | 1000 | 259 ns | 171 ns | 54.1 ns | 55.4 ns | 32.1 ns |
| `scal` | 100000 | 26.2 us | 5.91 us | 5.4 us | 5.62 us | 4.21 us |
| `mul` | 4 | 2.33 ns | 170 ns | 22.3 ns | 2.58 ns | - |
| `mul` | 64 | 18.8 ns | 168 ns | 26 ns | 19 ns | - |
| `mul` | 1000 | 249 ns | 237 ns | 90 ns | 91.4 ns | - |
| `mul` | 100000 | 26.5 us | 11.6 us | 11.2 us | 11.4 us | - |
| `gemv` | 4 | 11.8 ns | 1.70 us | 697 ns | 12.2 ns | 17.5 ns |
| `gemv` | 64 | 988 ns | 2.09 us | 1.06 us | 979 ns | 208 ns |
| `gemv` | 1000 | 353 us | 60.9 us | 63.8 us | 63.6 us | 68.6 us |
| `gemvNew` | 4 | 27.1 ns | 1.38 us | 362 ns | 27.7 ns | 17.6 ns |
| `gemvNew` | 64 | 1 us | 1.77 us | 701 ns | 709 ns | 221 ns |
| `gemvNew` | 1000 | 344 us | 58.9 us | 62.6 us | 61.2 us | 68.3 us |
| `ger` | 4 | 13.3 ns | 1.02 us | 39.9 ns | 13.8 ns | 16.1 ns |
| `ger` | 64 | 1.65 us | 5.59 us | 362 ns | 375 ns | 403 ns |
| `ger` | 1000 | 368 us | 1.11 ms | 81.2 us | 80.8 us | 81.4 us |
| `gemm` | 4 | 42.8 ns | 772 ns | 727 ns | 42.5 ns | 21.7 ns |
| `gemm` | 64 | 63.6 us | 8.62 us | 8.36 us | 6.12 us | 3.4 us |
| `gemm` | 1000 | 430 ms | 13.6 ms | 13.5 ms | 13.7 ms | 15.5 ms |
| `gemmNew` | 4 | 124 ns | 255 ns | 252 ns | 126 ns | 14.2 ns |
| `gemmNew` | 64 | 63 us | 5.68 us | 5.17 us | 5.22 us | 3.35 us |
| `gemmNew` | 1000 | 431 ms | 13.4 ms | 13.3 ms | 13.4 ms | 15.3 ms |

What changed, in the order of its effect:

* **The launch of a kernel on its operands** (`X.launch<p>`, `X.launchIn<p>`, written by `@[kernel_extern]`): the
  straight-line test of the launch and one call of the C, no tuple, list, closure or boxed scalar
  (`Tests/Kernel/Host/DirectIR.lean`). A launch of `scalS` on 4 scalars: 60 ns before, 9 ns now; `axpyN 1`:
  149 ns before, 17 ns now (`Tests/Kernel/Host/DirectMain.lean`). Through the structure a call of a vector
  operation costs 15 to 40 ns, where it cost 135 to 980 ns. It serves a shape of one axis (contiguous or
  strided), and the rank-one update of a matrix.
* **`axpySelf`**: one launch in place of `axpySelfN` (no gather): 45.6 us before, 10.9 us now at `n = 10^5`; it was
  slower than the generic loop at every size.
* **`ger`** of a matrix: one launch by rows or by columns, no gather and no division per entry: 1.11 ms before,
  81 us now at `n = 1000` (OpenBLAS: 81 us); it was 3 times slower than the generic loop at every size.
* **`gemv`** of a matrix through strides or column-major: a kernel that reads `A` and `x` through their layouts
  (no gather, no division per entry): 6 to 7.6 times slower than the generic loop before, parity to 0.6 now from
  `n = 288`.
* **A fresh output** starts from one bulk fill (`Host.Compiled.zeroT`) in the place of a loop of stores.

## The integers of the C: 64 bits

The time of a call with the C text that has 32-bit integers divided by the time with the text that has 64-bit
integers (launches on the operands, both precisions; the two texts are the same kernel):

| | `n = 64` | `n = 1000` | `n = 10^5` |
|---|---:|---:|---:|
| `sum`, contiguous | 1.7 | 6.2 to 6.5 | 10.8 to 11.1 |
| `dot`, contiguous | 1.5 | 3.8 to 4.0 | 2.7 to 5.6 |
| `axpy`, `axpySelf`, `scal`, `mul`, contiguous | 1.00 to 1.06 | 1.01 to 1.03 | 0.99 to 1.11 |
| `axpy`, `axpySelf`, `scal`, `mul`, strided | 1.05 to 1.13 | 1.05 to 1.21 | 0.99 to 1.21 |
| `sum`, `dot`, strided | 0.88 to 1.03 | 0.63 to 0.87 | 0.60 to 0.86 |
| `ger`, `gemvNew` | 0.93 to 1.16 | 0.92 to 1.13 | |

So **the text with 64-bit integers is the default of the host** (`Host.Compiled.runAt`, `runInPlace`:
`Verdict.to64`; the launches on the operands). The only rows where 32-bit integers win are the strided sums and
dot products, which the dispatch sends to the generic loop. The cause is in the lowering (`Kernel/Codegen/`, not
changed here): the 32-bit text computes an index with the wrap of the semantics,
`(int32_t)((uint32_t)a + (uint32_t)b)`, and the C compiler cannot see that `x[off + e]` for consecutive `e` are
consecutive memory. What the lowering should emit instead: when the launch runs without bounds tests (the copy
under the flag `all_in`, for which `Kernel.launchInBounds` has proved every index of a load or a store inside its
buffer, so no index expression of that copy wraps), the index arithmetic as plain signed arithmetic in `ptrdiff_t`
(`(ptrdiff_t)a + (ptrdiff_t)b`, no cast back to 32 bits between the operations), and the wrapping form only in
the copy with bounds tests.

## The dispatch

`Host.Choice.ofThresholds one strided many` (`NumLean/Kernel/Host/Auto.lean`). The size is compared first: below
the threshold `one` of the method the generic loop runs and the layout is not looked at (the cost of the decision
at `n = 4` is within the noise of the measurement: 0 to 0.4 ns). From it on the layout is classified by a walk
over its strides:

| method | `one` (f32 and f64) | measured break-even, contiguous | what runs the compiled kernel from `one` on | other layouts |
|---|---:|---:|---|---|
| `sum` | 320 | 140 | consecutive memory, one axis | several axes of consecutive memory: from 4 000; else generic |
| `dot` | 384 | 160 to 170 | consecutive memory, one axis | several axes of consecutive memory: from 7 000; else generic |
| `axpy` | 128 | 52 to 62 | consecutive memory, one axis | strided, one axis: from 512; several axes of consecutive memory: from 2 000; else generic |
| `axpySelf` | 128 | 55 to 61 | as `axpy` | as `axpy` |
| `scal` | 160 | 65 | as `axpy` | strided, one axis: from 384; else as `axpy` |
| `mul` | 256 | 86 to 100 | consecutive memory, one axis | several axes of consecutive memory: from 2 000; else generic |
| `gemv` | 10 000 (`rows * cols`) | 4 000 to 4 700 | a matrix and a vector of consecutive memory | other matrices: from 150 000; not a matrix: generic unless consecutive memory |
| `gemvNew` | 5 000 | 1 800 to 2 300 | as `gemv` | as `gemv` |
| `ger` | 256 | 82 to 94 | a matrix through any layout | not a matrix: generic |
| `gemm` | 6 000 (`i * j * k`) | 2 600 to 2 800 | no batch, operands row-major from position 0 | other layouts: from 60 000; a batch: generic |
| `gemmNew` | 1 000 | 280 to 310 | as `gemm` | as `gemm` |

The thresholds are about twice the break-even work (the margin: a measurement of other sizes, another CPU). In
the run of the generated section `auto` is never more than 1.16 times the generic loop (three measurements above
1.1, all memory-bound and inside the noise of the run: the two branches of two of them are the same code), and
it leaves a gain of the compiled kernel unused in the rows of the table "Where `auto` is not the faster of the
two" (strided `scal` between 256 and 384 entries; a strided `sum` at `Float32`, which the compiled kernel wins
by 1.5 from `10^5` on and loses below).

## Where the compiled kernel is still slower than the generic loop above the thresholds

The dispatch sends these to the generic loop; they are what a kernel is still missing for.

* **`sum` and `dot` through a strided layout of one axis**: 1.3 to 2.2 times slower (`Float64`); the general loop
  of the chunk kernels reads `x[off + e * stride]` and is not vectorised (with 32-bit integers it is 15 to 40 %
  faster than with 64-bit ones, still slower than the generic loop for `dot`).
* **`sum`, `dot` over a shape of several axes that is not consecutive memory** (column-major): 2.7 times slower;
  the chunk kernels compute the position of an entry from its row-major number by a division per axis.
* **`axpy`, `axpySelf`, `scal`, `mul` over such a shape**: slower below `10^4` entries (the launch normalises
  the axes: lists, about 0.3 to 0.5 us) and equal above.
* **`gemv` of a matrix that is not consecutive memory** at `Float64`: parity (0.98 to 1.02); the general loop of
  the matrix kernel is scalar.
* **`gemm` with a batch**: the entry-by-entry kernel `gemmBatch` was not measured against the generic loop.

Against OpenBLAS (one thread): level or ahead from `n = 10^5` for the vector operations and from `n = 1000` for
the matrix operations (`gemm` at `n = 1000`: 13.5 ms against 15.5 ms; `ger`: 81 us against 81 us); behind at
small and middle sizes, where a call of OpenBLAS costs 3 to 20 ns and a launch 15 to 40 ns (vectors) or 0.25 to
0.7 us (`gemv`, `gemm`, whose launches still read tuples: two to four launches per call).
