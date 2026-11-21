# Performance of the host tensor algebra: generic loops, compiled kernels, the dispatch, OpenBLAS

The time of one call of every method of `TensorRingOps` (`NumLean/Interface/TensorAlgebra.lean`) for `Float32` on
`Buffer Float32` and `Float64` on `Buffer Float64`, on one thread, by

* **generic**: the instance that instance resolution finds (`instTensorRingOpsOfArrayType`, NumLean's Lean loops);
* **compiled**: `Host.tensorRingOps32`, `Host.tensorRingOps64` (`NumLean/Kernel/Host/Ring.lean`): every call
  launches a compiled C kernel;
* **auto**: `Host.tensorRingOpsAuto32`, `Host.tensorRingOpsAuto64` (`NumLean/Kernel/Host/Auto.lean`): the generic
  loop below a threshold per method (`Host.thresholds32`, `Host.thresholds64`), the compiled kernel from it on;
* **OpenBLAS**: the routine of the same operation, where BLAS has one.

The tables below are generated. This is the state **before** the work on the per-call cost of the compiled kernels;
re-run the script after a change of the kernels and compare.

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

The last run: `Tests/Kernel/Host/table.sh --fresh 5`, 2026-11-21 21:12 UTC, commit `eac49c98`.

* CPU: AMD Ryzen 9 9950X3D 16-Core Processor, pinned to the core 3 (`taskset -c 3`), one thread; Linux 7.0.0-43-generic.
* Best of 5 measurements per row.
* Lean: Lean 4.36.0; the C that Lean generates is compiled by `leanc` (clang version 23.1.1) with Lake's release flags (`-O3 -DNDEBUG`) and the `moreLeancArgs` of the lakefile: `"-mfma", "-ffp-contract=off"`. No `-march=native`, no `-ffast-math`.
* OpenBLAS: OpenBLAS 0.3.26 NO_LAPACKE DYNAMIC_ARCH NO_AFFINITY Cooperlake MAX_THREADS=64, 1 thread(s); the C program by `cc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` with `-O2`.
* Load average (1, 5, 15 min) of the machine at the start: 4.03 4.20 3.24; at the end: 4.66 4.67 3.78. The machine has 32 hardware threads; a load well above 1 means that other work (builds of other agents) ran at the same time.

### Crossover: from which size the compiled kernel is faster than the generic loop

Per operation and precision: the smallest measured `n` from which `compiled` is faster than `generic` at every measured size, for each layout (`never`: slower at the largest size). For the contiguous layout: the work at which the two are equal, interpolated (linearly in the logarithms) between the last size where `compiled` is slower and the first where it is faster, and **the recommended threshold: twice that work**, to two digits. The unit of work is that of `Host.Thresholds`: entries for the operations on vectors, `n^2` for `gemv`, `gemvNew`, `ger`, `n^3` for `gemm`, `gemmNew`.

| operation | precision | crossover `n`, contig | strided | colmajor | break-even work, contig | recommended threshold |
|---|---|---:|---:|---:|---:|---:|
| `sum` | f32 | 10 000 | 10 000 | never | 2 000 | 4 000 |
| `sum` | f64 | 10 000 | never | never | 2 200 | 4 300 |
| `dot` | f32 | 10 000 | never | never | 3 500 | 7 000 |
| `dot` | f64 | 10 000 | never | never | 3 500 | 7 000 |
| `axpy` | f32 | 1 000 | 10 000 | 10 000 | 490 | 990 |
| `axpy` | f64 | 1 000 | never | 1 000 000 | 510 | 1 000 |
| `axpySelf` | f32 | never | never | never | never | none: keep the generic loop |
| `axpySelf` | f64 | never | never | never | never | none: keep the generic loop |
| `scal` | f32 | 1 000 | 10 000 | 10 000 | 590 | 1 200 |
| `scal` | f64 | 1 000 | 10 000 | 10 000 | 610 | 1 200 |
| `mul` | f32 | 1 000 | never | never | 940 | 1 900 |
| `mul` | f64 | 1 000 | 10 000 | never | 880 | 1 800 |
| `gemv` | f32 | 288 | never | never | 11 000 | 21 000 |
| `gemv` | f64 | 288 | never | never | 13 000 | 27 000 |
| `gemvNew` | f32 | 288 | never | never | 8 600 | 17 000 |
| `gemvNew` | f64 | 288 | never | never | 11 000 | 23 000 |
| `ger` | f32 | never | never | never | never | none: keep the generic loop |
| `ger` | f64 | never | never | never | never | none: keep the generic loop |
| `gemm` | f32 | 64 | 64 | 64 | 4 300 | 8 500 |
| `gemm` | f64 | 64 | 64 | 64 | 4 300 | 8 700 |
| `gemmNew` | f32 | 16 | 64 | 64 | 610 | 1 200 |
| `gemmNew` | f64 | 16 | 64 | 64 | 670 | 1 300 |

### Where the compiled kernel is slower than the generic loop

Every measured `n` with `compiled` slower than `generic`, with the ratio `compiled / generic` in parentheses. A row is absent when `compiled` is faster at every size.

| operation | precision | layout | `n` (compiled / generic) |
|---|---|---|---|
| `sum` | f32 | contig | 1 (175), 4 (289), 16 (222), 64 (61.7), 256 (8.94), 1 000 (1.85) |
| `sum` | f32 | strided | 1 (171), 4 (289), 16 (220), 64 (63.8), 256 (9.82), 1 000 (2.53) |
| `sum` | f32 | colmajor | 1 (147), 4 (216), 16 (123), 64 (33.6), 256 (8.44), 1 000 (3.98), 10 000 (2.79), 100 000 (2.68), 1 000 000 (2.68), 10 000 000 (2.63) |
| `sum` | f64 | contig | 1 (161), 4 (296), 16 (231), 64 (68.2), 256 (9.31), 1 000 (1.91) |
| `sum` | f64 | strided | 1 (157), 4 (287), 16 (227), 64 (68.2), 256 (9.98), 1 000 (2.57), 10 000 000 (2.03) |
| `sum` | f64 | colmajor | 1 (143), 4 (214), 16 (132), 64 (32.0), 256 (8.69), 1 000 (3.97), 10 000 (2.79), 100 000 (2.69), 1 000 000 (2.67), 10 000 000 (2.69) |
| `dot` | f32 | contig | 1 (242), 4 (437), 16 (214), 64 (67.4), 256 (13.5), 1 000 (2.96) |
| `dot` | f32 | strided | 1 (233), 4 (440), 16 (206), 64 (70.0), 256 (14.9), 1 000 (4.15), 10 000 (1.53), 100 000 (1.30), 1 000 000 (1.30), 10 000 000 (1.92) |
| `dot` | f32 | colmajor | 1 (144), 4 (227), 16 (162), 64 (43.9), 256 (10.8), 1 000 (4.71), 10 000 (2.88), 100 000 (2.75), 1 000 000 (2.72), 10 000 000 (2.74) |
| `dot` | f64 | contig | 1 (240), 4 (439), 16 (206), 64 (65.7), 256 (12.9), 1 000 (2.86) |
| `dot` | f64 | strided | 1 (233), 4 (423), 16 (197), 64 (67.1), 256 (14.8), 1 000 (4.17), 10 000 (1.62), 100 000 (1.43), 1 000 000 (1.38), 10 000 000 (2.44) |
| `dot` | f64 | colmajor | 1 (147), 4 (214), 16 (162), 64 (43.3), 256 (10.5), 1 000 (4.70), 10 000 (2.92), 100 000 (2.74), 1 000 000 (2.70), 10 000 000 (2.91) |
| `axpy` | f32 | contig | 1 (129), 4 (68.3), 16 (26.1), 64 (7.03), 256 (1.78) |
| `axpy` | f32 | strided | 1 (126), 4 (67.2), 16 (26.0), 64 (8.24), 256 (2.67), 1 000 (1.21) |
| `axpy` | f32 | colmajor | 1 (103), 4 (81.8), 16 (48.3), 64 (13.8), 256 (4.17), 1 000 (1.70) |
| `axpy` | f64 | contig | 1 (129), 4 (66.7), 16 (21.2), 64 (5.77), 256 (1.81) |
| `axpy` | f64 | strided | 1 (129), 4 (63.6), 16 (22.5), 64 (6.27), 256 (2.29), 1 000 (1.07), 10 000 000 (1.11) |
| `axpy` | f64 | colmajor | 1 (102), 4 (109), 16 (49.3), 64 (13.6), 256 (4.58), 1 000 (1.87), 10 000 (1.05), 100 000 (1.00) |
| `axpySelf` | f32 | contig | 1 (200), 4 (191), 16 (68.8), 64 (22.4), 256 (6.38), 1 000 (2.23), 10 000 000 (1.02) |
| `axpySelf` | f32 | strided | 1 (193), 4 (175), 16 (69.3), 64 (23.9), 256 (7.39), 1 000 (3.25), 10 000 (2.00), 100 000 (1.63), 1 000 000 (1.65), 10 000 000 (1.77) |
| `axpySelf` | f32 | colmajor | 1 (132), 4 (147), 16 (80.9), 64 (23.6), 256 (10.1), 1 000 (5.96), 10 000 (4.60), 100 000 (4.45), 1 000 000 (3.43), 10 000 000 (4.33) |
| `axpySelf` | f64 | contig | 1 (193), 4 (171), 16 (67.9), 64 (20.9), 256 (6.39), 1 000 (2.40), 10 000 (1.27), 100 000 (1.22), 1 000 000 (1.18), 10 000 000 (1.85) |
| `axpySelf` | f64 | strided | 1 (190), 4 (163), 16 (67.2), 64 (21.4), 256 (7.04), 1 000 (3.00), 10 000 (1.95), 100 000 (1.68), 1 000 000 (1.57), 10 000 000 (1.86) |
| `axpySelf` | f64 | colmajor | 1 (134), 4 (142), 16 (76.7), 64 (23.0), 256 (9.93), 1 000 (5.90), 10 000 (4.55), 100 000 (4.37), 1 000 000 (4.37), 10 000 000 (4.10) |
| `scal` | f32 | contig | 1 (98.6), 4 (65.6), 16 (26.1), 64 (8.06), 256 (2.03) |
| `scal` | f32 | strided | 1 (96.5), 4 (64.9), 16 (26.6), 64 (8.96), 256 (2.55), 1 000 (1.19) |
| `scal` | f32 | colmajor | 1 (70.2), 4 (72.7), 16 (50.2), 64 (15.3), 256 (5.30), 1 000 (2.04) |
| `scal` | f64 | contig | 1 (93.1), 4 (59.7), 16 (24.3), 64 (7.75), 256 (1.98) |
| `scal` | f64 | strided | 1 (90.1), 4 (55.7), 16 (25.5), 64 (8.19), 256 (2.31), 1 000 (1.05) |
| `scal` | f64 | colmajor | 1 (73.0), 4 (76.3), 16 (40.3), 64 (15.3), 256 (4.14), 1 000 (1.89) |
| `mul` | f32 | contig | 1 (138), 4 (85.6), 16 (29.3), 64 (9.35), 256 (2.86) |
| `mul` | f32 | strided | 1 (132), 4 (84.0), 16 (30.9), 64 (11.1), 256 (3.67), 1 000 (1.78), 10 000 000 (1.01) |
| `mul` | f32 | colmajor | 1 (117), 4 (110), 16 (64.0), 64 (15.5), 256 (5.68), 1 000 (2.32), 10 000 (1.23), 100 000 (1.15), 10 000 000 (1.07) |
| `mul` | f64 | contig | 1 (129), 4 (72.7), 16 (26.3), 64 (8.76), 256 (2.50) |
| `mul` | f64 | strided | 1 (126), 4 (72.6), 16 (26.8), 64 (9.58), 256 (3.18), 1 000 (1.50) |
| `mul` | f64 | colmajor | 1 (108), 4 (99.4), 16 (61.4), 64 (16.2), 256 (5.75), 1 000 (2.47), 10 000 (1.33), 100 000 (1.18), 1 000 000 (1.80), 10 000 000 (1.09) |
| `gemv` | f32 | contig | 4 (142), 16 (21.2), 64 (2.12) |
| `gemv` | f32 | strided | 4 (143), 16 (30.0), 64 (11.5), 288 (7.63), 1 000 (6.08), 2 000 (5.98) |
| `gemv` | f32 | colmajor | 4 (177), 16 (31.9), 64 (12.0), 288 (7.57), 1 000 (5.37), 2 000 (5.39) |
| `gemv` | f64 | contig | 4 (143), 16 (21.2), 64 (2.19) |
| `gemv` | f64 | strided | 4 (137), 16 (29.0), 64 (11.2), 288 (7.33), 1 000 (6.07), 2 000 (5.96) |
| `gemv` | f64 | colmajor | 4 (172), 16 (31.6), 64 (12.0), 288 (5.36), 1 000 (5.20), 2 000 (5.30) |
| `gemvNew` | f32 | contig | 4 (49.8), 16 (13.4), 64 (1.73) |
| `gemvNew` | f32 | strided | 4 (56.1), 16 (20.7), 64 (11.0), 288 (7.59), 1 000 (6.21), 2 000 (6.13) |
| `gemvNew` | f32 | colmajor | 4 (62.3), 16 (20.9), 64 (10.5), 288 (7.48), 1 000 (5.42), 2 000 (5.51) |
| `gemvNew` | f64 | contig | 4 (50.9), 16 (13.3), 64 (1.86) |
| `gemvNew` | f64 | strided | 4 (53.5), 16 (21.3), 64 (10.6), 288 (7.40), 1 000 (6.21), 2 000 (6.10) |
| `gemvNew` | f64 | colmajor | 4 (61.2), 16 (22.1), 64 (11.2), 288 (5.42), 1 000 (5.24), 2 000 (5.41) |
| `ger` | f32 | contig | 4 (74.3), 16 (9.90), 64 (3.46), 288 (2.93), 1 000 (2.96), 2 000 (2.97) |
| `ger` | f32 | strided | 4 (66.5), 16 (10.1), 64 (3.55), 288 (3.07), 1 000 (3.05), 2 000 (3.05) |
| `ger` | f32 | colmajor | 4 (81.7), 16 (10.6), 64 (3.50), 288 (2.97), 1 000 (2.52), 2 000 (2.60) |
| `ger` | f64 | contig | 4 (74.6), 16 (10.0), 64 (3.53), 288 (3.08), 1 000 (2.99), 2 000 (3.00) |
| `ger` | f64 | strided | 4 (64.4), 16 (9.74), 64 (3.43), 288 (2.95), 1 000 (2.96), 2 000 (2.97) |
| `ger` | f64 | colmajor | 4 (78.8), 16 (10.4), 64 (3.47), 288 (2.50), 1 000 (2.53), 2 000 (2.66) |
| `gemm` | f32 | contig | 4 (17.8), 16 (1.02) |
| `gemm` | f32 | strided | 4 (46.4), 16 (2.86) |
| `gemm` | f32 | colmajor | 4 (46.3), 16 (2.89) |
| `gemm` | f64 | contig | 4 (18.1), 16 (1.03) |
| `gemm` | f64 | strided | 4 (44.7), 16 (2.89) |
| `gemm` | f64 | colmajor | 4 (44.7), 16 (2.92) |
| `gemmNew` | f32 | contig | 4 (2.14) |
| `gemmNew` | f32 | strided | 4 (12.2), 16 (2.24) |
| `gemmNew` | f32 | colmajor | 4 (12.1), 16 (2.24) |
| `gemmNew` | f64 | contig | 4 (2.11) |
| `gemmNew` | f64 | strided | 4 (11.4), 16 (2.30) |
| `gemmNew` | f64 | colmajor | 4 (11.4), 16 (2.29) |

### Where `auto` is not the faster of the two

Every measurement with `auto` more than 1.5 times the faster of `generic` and `compiled`: the threshold sends the call to the slower branch (or the measurement is noisy).

| operation | precision | layout | `n` (auto / best: the faster one) |
|---|---|---|---|
| `sum` | f32 | colmajor | 10 000 (2.79: generic), 100 000 (2.68: generic), 1 000 000 (2.73: generic), 10 000 000 (2.63: generic) |
| `sum` | f64 | strided | 10 000 000 (2.02: generic) |
| `sum` | f64 | colmajor | 10 000 (2.80: generic), 100 000 (2.69: generic), 1 000 000 (2.77: generic), 10 000 000 (2.70: generic) |
| `dot` | f32 | strided | 10 000 (1.54: generic), 10 000 000 (1.89: generic) |
| `dot` | f32 | colmajor | 10 000 (2.89: generic), 100 000 (2.74: generic), 1 000 000 (2.74: generic), 10 000 000 (2.74: generic) |
| `dot` | f64 | strided | 10 000 (1.65: generic), 10 000 000 (2.27: generic) |
| `dot` | f64 | colmajor | 10 000 (2.93: generic), 100 000 (2.74: generic), 1 000 000 (2.68: generic), 10 000 000 (2.95: generic) |
| `axpy` | f32 | colmajor | 1 000 (1.72: generic) |
| `axpy` | f64 | colmajor | 1 000 (1.88: generic) |
| `axpySelf` | f32 | contig | 1 000 (2.21: generic) |
| `axpySelf` | f32 | strided | 1 000 (3.26: generic), 10 000 (2.02: generic), 100 000 (1.64: generic), 1 000 000 (1.65: generic), 10 000 000 (1.81: generic) |
| `axpySelf` | f32 | colmajor | 1 000 (5.96: generic), 10 000 (4.59: generic), 100 000 (4.44: generic), 1 000 000 (3.42: generic), 10 000 000 (4.34: generic) |
| `axpySelf` | f64 | contig | 1 000 (2.41: generic), 10 000 000 (1.89: generic) |
| `axpySelf` | f64 | strided | 1 000 (2.97: generic), 10 000 (2.15: generic), 100 000 (1.69: generic), 1 000 000 (1.57: generic), 10 000 000 (1.62: generic) |
| `axpySelf` | f64 | colmajor | 1 000 (5.89: generic), 10 000 (4.61: generic), 100 000 (4.37: generic), 1 000 000 (4.28: generic), 10 000 000 (4.10: generic) |
| `scal` | f32 | colmajor | 1 000 (2.06: generic) |
| `scal` | f64 | contig | 256 (2.36: generic) |
| `scal` | f64 | colmajor | 1 000 (1.90: generic) |
| `mul` | f32 | strided | 1 000 (1.78: generic) |
| `mul` | f32 | colmajor | 1 000 (2.34: generic) |
| `mul` | f64 | strided | 1 000 (1.50: generic) |
| `mul` | f64 | colmajor | 1 000 (2.48: generic) |
| `gemv` | f32 | strided | 288 (7.74: generic), 1 000 (6.22: generic), 2 000 (6.10: generic) |
| `gemv` | f32 | colmajor | 288 (7.61: generic), 1 000 (5.47: generic), 2 000 (5.41: generic) |
| `gemv` | f64 | strided | 288 (7.39: generic), 1 000 (6.26: generic), 2 000 (6.12: generic) |
| `gemv` | f64 | colmajor | 288 (5.52: generic), 1 000 (5.28: generic), 2 000 (5.44: generic) |
| `gemvNew` | f32 | strided | 288 (7.59: generic), 1 000 (6.21: generic), 2 000 (6.07: generic) |
| `gemvNew` | f32 | colmajor | 288 (7.44: generic), 1 000 (5.41: generic), 2 000 (5.41: generic) |
| `gemvNew` | f64 | strided | 288 (7.35: generic), 1 000 (6.20: generic), 2 000 (6.08: generic) |
| `gemvNew` | f64 | colmajor | 288 (5.44: generic), 1 000 (5.20: generic), 2 000 (5.40: generic) |
| `ger` | f32 | contig | 288 (2.93: generic), 1 000 (2.96: generic), 2 000 (2.97: generic) |
| `ger` | f32 | strided | 288 (3.05: generic), 1 000 (3.05: generic), 2 000 (3.04: generic) |
| `ger` | f32 | colmajor | 288 (2.96: generic), 1 000 (2.52: generic), 2 000 (2.57: generic) |
| `ger` | f64 | contig | 288 (3.00: generic), 1 000 (2.97: generic), 2 000 (3.01: generic) |
| `ger` | f64 | strided | 288 (2.95: generic), 1 000 (2.96: generic), 2 000 (2.96: generic) |
| `ger` | f64 | colmajor | 288 (2.50: generic), 1 000 (2.51: generic), 2 000 (2.64: generic) |
| `gemmNew` | f32 | contig | 16 (1.90: compiled) |
| `gemmNew` | f64 | contig | 16 (1.78: compiled) |

### Layout `contig`: contiguous row-major

**`sum`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 381 ns | 2.20 ns | - | **175** |
| 4 | 2.23 ns | 644 ns | 2.21 ns | - | **289** |
| 16 | 2.91 ns | 645 ns | 3.02 ns | - | **222** |
| 64 | 10.6 ns | 652 ns | 10.6 ns | - | **61.7** |
| 256 | 72.3 ns | 646 ns | 72.0 ns | - | **8.94** |
| 1 000 | 352 ns | 652 ns | 346 ns | - | **1.85** |
| 10 000 | 3.65 us | 878 ns | 883 ns | - | 0.24 |
| 100 000 | 38.1 us | 2.94 us | 2.96 us | - | 0.077 |
| 1 000 000 | 364 us | 28.4 us | 25.8 us | - | 0.078 |
| 10 000 000 | 3.61 ms | 250 us | 254 us | - | 0.069 |

**`sum`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19 ns | 353 ns | 2.21 ns | - | **161** |
| 4 | 2.22 ns | 659 ns | 2.26 ns | - | **296** |
| 16 | 2.85 ns | 657 ns | 3.73 ns | - | **231** |
| 64 | 9.68 ns | 660 ns | 11.0 ns | - | **68.2** |
| 256 | 71.6 ns | 666 ns | 71.2 ns | - | **9.31** |
| 1 000 | 347 ns | 662 ns | 346 ns | - | **1.91** |
| 10 000 | 3.66 us | 1.01 us | 1.02 us | - | 0.27 |
| 100 000 | 36.1 us | 4.19 us | 4.82 us | - | 0.12 |
| 1 000 000 | 363 us | 55.6 us | 55.6 us | - | 0.15 |
| 10 000 000 | 3.64 ms | 559 us | 560 us | - | 0.15 |

**`dot`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 529 ns | 2.21 ns | 2.32 ns | **242** |
| 4 | 2.24 ns | 977 ns | 2.24 ns | 2.79 ns | **437** |
| 16 | 4.62 ns | 990 ns | 4.89 ns | 4.40 ns | **214** |
| 64 | 14.7 ns | 992 ns | 14.9 ns | 4.10 ns | **67.4** |
| 256 | 74.1 ns | 1.00 us | 74.3 ns | 9.24 ns | **13.5** |
| 1 000 | 347 ns | 1.03 us | 350 ns | 20.7 ns | **2.96** |
| 10 000 | 3.64 us | 1.48 us | 1.47 us | 343 ns | 0.41 |
| 100 000 | 38.0 us | 5.80 us | 5.83 us | 3.26 us | 0.15 |
| 1 000 000 | 366 us | 57.9 us | 57.5 us | 54.9 us | 0.16 |
| 10 000 000 | 3.66 ms | 566 us | 517 us | 697 us | 0.15 |

**`dot`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19 ns | 527 ns | 2.23 ns | 2.85 ns | **240** |
| 4 | 2.23 ns | 978 ns | 2.25 ns | 3.35 ns | **439** |
| 16 | 4.68 ns | 965 ns | 5.04 ns | 3.59 ns | **206** |
| 64 | 14.7 ns | 966 ns | 15.3 ns | 5.85 ns | **65.7** |
| 256 | 74.0 ns | 958 ns | 73.7 ns | 14.1 ns | **12.9** |
| 1 000 | 351 ns | 1.00 us | 349 ns | 40.8 ns | **2.86** |
| 10 000 | 3.70 us | 1.55 us | 1.55 us | 656 ns | 0.42 |
| 100 000 | 36.6 us | 12.0 us | 12.1 us | 10.2 us | 0.33 |
| 1 000 000 | 370 us | 120 us | 101 us | 96.6 us | 0.32 |
| 10 000 000 | 4.44 ms | 1.78 ms | 1.68 ms | 2.21 ms | 0.40 |

**`axpy`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 281 ns | 2.21 ns | 3.75 ns | **129** |
| 4 | 2.54 ns | 174 ns | 2.67 ns | 3.97 ns | **68.3** |
| 16 | 7.22 ns | 188 ns | 7.16 ns | 7.03 ns | **26.1** |
| 64 | 24.7 ns | 174 ns | 24.2 ns | 4.67 ns | **7.03** |
| 256 | 100.0 ns | 178 ns | 97.8 ns | 11.6 ns | **1.78** |
| 1 000 | 375 ns | 202 ns | 204 ns | 24.7 ns | 0.54 |
| 10 000 | 3.74 us | 561 ns | 565 ns | 369 ns | 0.15 |
| 100 000 | 38.6 us | 4.72 us | 4.76 us | 3.44 us | 0.12 |
| 1 000 000 | 371 us | 64.5 us | 59.1 us | 55.7 us | 0.17 |
| 10 000 000 | 3.73 ms | 612 us | 571 us | 798 us | 0.16 |

**`axpy`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 285 ns | 2.23 ns | 3.67 ns | **129** |
| 4 | 2.62 ns | 175 ns | 2.77 ns | 4.03 ns | **66.7** |
| 16 | 7.79 ns | 166 ns | 8.29 ns | 4.05 ns | **21.2** |
| 64 | 29.2 ns | 169 ns | 30.5 ns | 6.24 ns | **5.77** |
| 256 | 101 ns | 183 ns | 98.7 ns | 14.5 ns | **1.81** |
| 1 000 | 379 ns | 214 ns | 217 ns | 41.9 ns | 0.56 |
| 10 000 | 3.75 us | 911 ns | 913 ns | 715 ns | 0.24 |
| 100 000 | 38.5 us | 11.6 us | 11.7 us | 10.6 us | 0.30 |
| 1 000 000 | 380 us | 108 us | 109 us | 101 us | 0.28 |
| 10 000 000 | 4.81 ms | 2.45 ms | 2.31 ms | 3.15 ms | 0.51 |

**`axpySelf`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.20 ns | 440 ns | 2.23 ns | 3.22 ns | **200** |
| 4 | 2.84 ns | 541 ns | 2.99 ns | 3.77 ns | **191** |
| 16 | 7.66 ns | 527 ns | 7.50 ns | 7.41 ns | **68.8** |
| 64 | 23.5 ns | 527 ns | 25.0 ns | 4.44 ns | **22.4** |
| 256 | 96.0 ns | 612 ns | 96.7 ns | 7.53 ns | **6.38** |
| 1 000 | 360 ns | 801 ns | 797 ns | 25.2 ns | **2.23** |
| 10 000 | 3.71 us | 3.46 us | 3.45 us | 343 ns | 0.93 |
| 100 000 | 37.9 us | 32.2 us | 32.2 us | 3.62 us | 0.85 |
| 1 000 000 | 367 us | 336 us | 343 us | 53.6 us | 0.91 |
| 10 000 000 | 3.64 ms | 3.72 ms | 3.73 ms | 776 us | **1.02** |

**`axpySelf`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 426 ns | 2.43 ns | 3.55 ns | **193** |
| 4 | 2.88 ns | 493 ns | 3.05 ns | 3.98 ns | **171** |
| 16 | 7.34 ns | 498 ns | 7.59 ns | 4.00 ns | **67.9** |
| 64 | 24.6 ns | 514 ns | 25.1 ns | 7.15 ns | **20.9** |
| 256 | 95.4 ns | 610 ns | 94.7 ns | 11.9 ns | **6.39** |
| 1 000 | 356 ns | 856 ns | 858 ns | 31.8 ns | **2.40** |
| 10 000 | 3.75 us | 4.75 us | 4.63 us | 714 ns | **1.27** |
| 100 000 | 37.3 us | 45.6 us | 45.8 us | 11.0 us | **1.22** |
| 1 000 000 | 374 us | 441 us | 462 us | 105 us | **1.18** |
| 10 000 000 | 4.27 ms | 7.89 ms | 8.08 ms | 3.22 ms | **1.85** |

**`scal`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 215 ns | 2.21 ns | 3.30 ns | **98.6** |
| 4 | 2.25 ns | 147 ns | 2.68 ns | 4.06 ns | **65.6** |
| 16 | 5.63 ns | 147 ns | 5.93 ns | 3.92 ns | **26.1** |
| 64 | 17.0 ns | 137 ns | 21.8 ns | 4.83 ns | **8.06** |
| 256 | 72.2 ns | 146 ns | 80.8 ns | 8.47 ns | **2.03** |
| 1 000 | 253 ns | 161 ns | 160 ns | 15.9 ns | 0.64 |
| 10 000 | 2.55 us | 389 ns | 388 ns | 131 ns | 0.15 |
| 100 000 | 27.1 us | 2.84 us | 2.84 us | 1.67 us | 0.10 |
| 1 000 000 | 263 us | 29.6 us | 29.6 us | 30.6 us | 0.11 |
| 10 000 000 | 2.54 ms | 294 us | 295 us | 360 us | 0.12 |

**`scal`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 203 ns | 2.23 ns | 3.42 ns | **93.1** |
| 4 | 2.27 ns | 135 ns | 2.62 ns | 3.96 ns | **59.7** |
| 16 | 5.48 ns | 133 ns | 5.89 ns | 3.97 ns | **24.3** |
| 64 | 17.8 ns | 138 ns | 19.6 ns | 5.26 ns | **7.75** |
| 256 | 72.9 ns | 144 ns | 172 ns | 10.7 ns | **1.98** |
| 1 000 | 254 ns | 171 ns | 172 ns | 33.0 ns | 0.67 |
| 10 000 | 2.64 us | 690 ns | 696 ns | 359 ns | 0.26 |
| 100 000 | 26.4 us | 5.91 us | 5.82 us | 3.93 us | 0.22 |
| 1 000 000 | 263 us | 62.0 us | 62.0 us | 63.6 us | 0.24 |
| 10 000 000 | 2.63 ms | 812 us | 813 us | 1.16 ms | 0.31 |

**`mul`, f32, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.18 ns | 301 ns | 2.20 ns | - | **138** |
| 4 | 2.35 ns | 201 ns | 2.71 ns | - | **85.6** |
| 16 | 6.85 ns | 201 ns | 7.36 ns | - | **29.3** |
| 64 | 20.9 ns | 196 ns | 23.2 ns | - | **9.35** |
| 256 | 73.5 ns | 210 ns | 77.5 ns | - | **2.86** |
| 1 000 | 240 ns | 228 ns | 231 ns | - | 0.95 |
| 10 000 | 2.64 us | 684 ns | 688 ns | - | 0.26 |
| 100 000 | 26.2 us | 5.19 us | 5.19 us | - | 0.20 |
| 1 000 000 | 264 us | 61.4 us | 64.7 us | - | 0.23 |
| 10 000 000 | 2.91 ms | 660 us | 662 us | - | 0.23 |

**`mul`, f64, `contig`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.19 ns | 283 ns | 2.20 ns | - | **129** |
| 4 | 2.33 ns | 170 ns | 2.54 ns | - | **72.7** |
| 16 | 6.41 ns | 169 ns | 6.26 ns | - | **26.3** |
| 64 | 19.2 ns | 168 ns | 19.3 ns | - | **8.76** |
| 256 | 74.1 ns | 185 ns | 74.5 ns | - | **2.50** |
| 1 000 | 262 ns | 237 ns | 242 ns | - | 0.91 |
| 10 000 | 2.65 us | 1.12 us | 1.13 us | - | 0.42 |
| 100 000 | 26.6 us | 11.6 us | 11.7 us | - | 0.44 |
| 1 000 000 | 269 us | 126 us | 107 us | - | 0.47 |
| 10 000 000 | 4.28 ms | 2.63 ms | 2.62 ms | - | 0.61 |

**`gemv`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.8 ns | 1.69 us | 12.2 ns | 12.0 ns | **142** |
| 16 | 82.7 ns | 1.76 us | 82.1 ns | 29.7 ns | **21.2** |
| 64 | 941 ns | 1.99 us | 949 ns | 118 ns | **2.12** |
| 288 | 24.8 us | 4.96 us | 4.99 us | 2.27 us | 0.20 |
| 1 000 | 353 us | 42.4 us | 39.3 us | 31.5 us | 0.12 |
| 2 000 | 1.45 ms | 160 us | 157 us | 114 us | 0.11 |

**`gemv`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.9 ns | 1.70 us | 12.1 ns | 17.4 ns | **143** |
| 16 | 83.0 ns | 1.76 us | 82.8 ns | 31.0 ns | **21.2** |
| 64 | 952 ns | 2.09 us | 967 ns | 207 ns | **2.19** |
| 288 | 24.9 us | 7.37 us | 7.41 us | 4.72 us | 0.30 |
| 1 000 | 351 us | 60.9 us | 59.7 us | 67.8 us | 0.17 |
| 2 000 | 1.45 ms | 228 us | 229 us | 303 us | 0.16 |

**`gemvNew`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 28.0 ns | 1.39 us | 28.4 ns | 16.4 ns | **49.8** |
| 16 | 107 ns | 1.44 us | 107 ns | 30.2 ns | **13.4** |
| 64 | 968 ns | 1.67 us | 972 ns | 119 ns | **1.73** |
| 288 | 24.1 us | 4.59 us | 4.58 us | 2.26 us | 0.19 |
| 1 000 | 342 us | 41.4 us | 38.2 us | 31.5 us | 0.12 |
| 2 000 | 1.41 ms | 156 us | 155 us | 130 us | 0.11 |

**`gemvNew`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 27.2 ns | 1.38 us | 28.4 ns | 17.4 ns | **50.9** |
| 16 | 108 ns | 1.44 us | 102 ns | 30.4 ns | **13.3** |
| 64 | 951 ns | 1.77 us | 960 ns | 226 ns | **1.86** |
| 288 | 24.1 us | 7.06 us | 7.10 us | 4.69 us | 0.29 |
| 1 000 | 342 us | 58.9 us | 59.0 us | 67.8 us | 0.17 |
| 2 000 | 1.42 ms | 227 us | 227 us | 302 us | 0.16 |

**`ger`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.4 ns | 992 ns | 13.9 ns | 15.2 ns | **74.3** |
| 16 | 129 ns | 1.27 us | 128 ns | 98.9 ns | **9.90** |
| 64 | 1.58 us | 5.46 us | 1.58 us | 236 ns | **3.46** |
| 288 | 31.1 us | 91.0 us | 91.0 us | 3.59 us | **2.93** |
| 1 000 | 368 us | 1.09 ms | 1.09 ms | 42.4 us | **2.96** |
| 2 000 | 1.47 ms | 4.36 ms | 4.36 ms | 163 us | **2.97** |

**`ger`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.6 ns | 1.02 us | 13.8 ns | 15.8 ns | **74.6** |
| 16 | 127 ns | 1.28 us | 129 ns | 56.8 ns | **10.0** |
| 64 | 1.58 us | 5.59 us | 1.58 us | 403 ns | **3.53** |
| 288 | 30.3 us | 93.5 us | 91.2 us | 6.92 us | **3.08** |
| 1 000 | 369 us | 1.11 ms | 1.10 ms | 80.9 us | **2.99** |
| 2 000 | 1.47 ms | 4.42 ms | 4.43 ms | 376 us | **3.00** |

**`gemm`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.7 ns | 761 ns | 43.1 ns | 21.1 ns | **17.8** |
| 16 | 1.29 us | 1.32 us | 1.34 us | 57.8 ns | **1.02** |
| 64 | 60.9 us | 5.79 us | 5.03 us | 1.66 us | 0.095 |
| 288 | 7.03 ms | 177 us | 178 us | 162 us | 0.025 |
| 1 000 | 403 ms | 6.60 ms | 6.60 ms | 6.58 ms | 0.016 |
| 2 000 | 3.20 s | 52.4 ms | 52.4 ms | 52.5 ms | 0.016 |

**`gemm`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.7 ns | 772 ns | 43.4 ns | 20.9 ns | **18.1** |
| 16 | 1.28 us | 1.31 us | 1.30 us | 71.0 ns | **1.03** |
| 64 | 60.8 us | 8.62 us | 6.56 us | 3.38 us | 0.14 |
| 288 | 9.88 ms | 348 us | 348 us | 392 us | 0.035 |
| 1 000 | 432 ms | 13.6 ms | 13.5 ms | 15.1 ms | 0.031 |
| 2 000 | 3.26 s | 108 ms | 108 ms | 120 ms | 0.033 |

**`gemmNew`, f32, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 118 ns | 253 ns | 120 ns | 13.2 ns | **2.14** |
| 16 | 1.40 us | 737 ns | 1.40 us | 52.8 ns | 0.53 |
| 64 | 59.5 us | 4.33 us | 4.36 us | 1.63 us | 0.073 |
| 288 | 7.02 ms | 173 us | 173 us | 161 us | 0.025 |
| 1 000 | 403 ms | 6.54 ms | 6.55 ms | 6.57 ms | 0.016 |
| 2 000 | 3.20 s | 52.1 ms | 52.0 ms | 52.5 ms | 0.016 |

**`gemmNew`, f64, `contig`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 121 ns | 255 ns | 121 ns | 13.5 ns | **2.11** |
| 16 | 1.38 us | 776 ns | 1.39 us | 66.3 ns | 0.56 |
| 64 | 60.3 us | 5.68 us | 5.68 us | 3.32 us | 0.094 |
| 288 | 9.94 ms | 339 us | 338 us | 390 us | 0.034 |
| 1 000 | 434 ms | 13.4 ms | 13.4 ms | 15.2 ms | 0.031 |
| 2 000 | 3.28 s | 107 ms | 107 ms | 121 ms | 0.033 |

### Layout `strided`: strided (every second entry of the vectors; an `n x n` sub-matrix of an `n x 2n` matrix)

**`sum`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.32 ns | 396 ns | 2.21 ns | - | **171** |
| 4 | 2.21 ns | 639 ns | 2.24 ns | - | **289** |
| 16 | 2.89 ns | 636 ns | 3.09 ns | - | **220** |
| 64 | 10.2 ns | 650 ns | 10.2 ns | - | **63.8** |
| 256 | 70.3 ns | 690 ns | 70.5 ns | - | **9.82** |
| 1 000 | 343 ns | 870 ns | 343 ns | - | **2.53** |
| 10 000 | 3.62 us | 3.03 us | 3.03 us | - | 0.84 |
| 100 000 | 36.9 us | 25.1 us | 25.0 us | - | 0.68 |
| 1 000 000 | 363 us | 255 us | 256 us | - | 0.70 |
| 10 000 000 | 3.65 ms | 2.68 ms | 2.56 ms | - | 0.73 |

**`sum`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.23 ns | 350 ns | 2.22 ns | - | **157** |
| 4 | 2.22 ns | 638 ns | 2.23 ns | - | **287** |
| 16 | 2.84 ns | 645 ns | 2.95 ns | - | **227** |
| 64 | 9.51 ns | 649 ns | 9.35 ns | - | **68.2** |
| 256 | 70.6 ns | 705 ns | 70.0 ns | - | **9.98** |
| 1 000 | 342 ns | 878 ns | 341 ns | - | **2.57** |
| 10 000 | 3.67 us | 3.27 us | 3.35 us | - | 0.89 |
| 100 000 | 36.6 us | 29.6 us | 29.6 us | - | 0.81 |
| 1 000 000 | 365 us | 288 us | 288 us | - | 0.79 |
| 10 000 000 | 4.15 ms | 8.41 ms | 8.40 ms | - | **2.03** |

**`dot`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.27 ns | 531 ns | 2.22 ns | 2.28 ns | **233** |
| 4 | 2.23 ns | 981 ns | 2.24 ns | 2.65 ns | **440** |
| 16 | 4.74 ns | 977 ns | 5.19 ns | 4.71 ns | **206** |
| 64 | 14.3 ns | 1.00 us | 14.6 ns | 13.7 ns | **70.0** |
| 256 | 72.8 ns | 1.08 us | 72.8 ns | 49.7 ns | **14.9** |
| 1 000 | 347 ns | 1.44 us | 345 ns | 196 ns | **4.15** |
| 10 000 | 3.65 us | 5.58 us | 5.61 us | 2.12 us | **1.53** |
| 100 000 | 37.4 us | 48.6 us | 48.6 us | 21.7 us | **1.30** |
| 1 000 000 | 370 us | 480 us | 482 us | 227 us | **1.30** |
| 10 000 000 | 4.57 ms | 8.78 ms | 8.62 ms | 2.84 ms | **1.92** |

**`dot`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 516 ns | 2.21 ns | 3.07 ns | **233** |
| 4 | 2.23 ns | 942 ns | 2.24 ns | 3.58 ns | **423** |
| 16 | 4.85 ns | 956 ns | 4.89 ns | 6.04 ns | **197** |
| 64 | 14.5 ns | 975 ns | 14.9 ns | 14.7 ns | **67.1** |
| 256 | 73.0 ns | 1.08 us | 73.1 ns | 50.8 ns | **14.8** |
| 1 000 | 345 ns | 1.44 us | 344 ns | 194 ns | **4.17** |
| 10 000 | 3.66 us | 5.92 us | 6.05 us | 1.88 us | **1.62** |
| 100 000 | 38.4 us | 54.9 us | 54.8 us | 24.4 us | **1.43** |
| 1 000 000 | 377 us | 520 us | 520 us | 268 us | **1.38** |
| 10 000 000 | 5.65 ms | 13.8 ms | 12.8 ms | 5.58 ms | **2.44** |

**`axpy`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.24 ns | 282 ns | 2.22 ns | 3.85 ns | **126** |
| 4 | 2.60 ns | 175 ns | 2.73 ns | 3.89 ns | **67.2** |
| 16 | 6.99 ns | 182 ns | 7.14 ns | 6.66 ns | **26.0** |
| 64 | 24.3 ns | 200 ns | 24.5 ns | 15.7 ns | **8.24** |
| 256 | 98.5 ns | 264 ns | 92.6 ns | 53.8 ns | **2.67** |
| 1 000 | 373 ns | 453 ns | 452 ns | 205 ns | **1.21** |
| 10 000 | 3.69 us | 2.74 us | 2.70 us | 1.99 us | 0.74 |
| 100 000 | 38.4 us | 26.7 us | 27.7 us | 20.2 us | 0.70 |
| 1 000 000 | 374 us | 256 us | 282 us | 211 us | 0.69 |
| 10 000 000 | 4.95 ms | 4.60 ms | 4.81 ms | 3.43 ms | 0.93 |

**`axpy`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 284 ns | 2.22 ns | 3.61 ns | **129** |
| 4 | 2.64 ns | 168 ns | 2.76 ns | 4.22 ns | **63.6** |
| 16 | 7.58 ns | 171 ns | 7.55 ns | 6.48 ns | **22.5** |
| 64 | 28.5 ns | 179 ns | 24.3 ns | 16.0 ns | **6.27** |
| 256 | 101 ns | 231 ns | 101 ns | 53.5 ns | **2.29** |
| 1 000 | 374 ns | 400 ns | 382 ns | 207 ns | **1.07** |
| 10 000 | 3.76 us | 2.38 us | 2.40 us | 2.21 us | 0.63 |
| 100 000 | 39.1 us | 26.2 us | 26.1 us | 25.2 us | 0.67 |
| 1 000 000 | 388 us | 228 us | 231 us | 219 us | 0.59 |
| 10 000 000 | 8.49 ms | 9.40 ms | 8.20 ms | 8.38 ms | **1.11** |

**`axpySelf`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.22 ns | 429 ns | 2.24 ns | 3.45 ns | **193** |
| 4 | 2.85 ns | 498 ns | 3.02 ns | 3.81 ns | **175** |
| 16 | 7.38 ns | 512 ns | 7.63 ns | 6.57 ns | **69.3** |
| 64 | 22.9 ns | 548 ns | 23.4 ns | 15.9 ns | **23.9** |
| 256 | 95.2 ns | 704 ns | 95.5 ns | 53.2 ns | **7.39** |
| 1 000 | 355 ns | 1.16 us | 1.16 us | 205 ns | **3.25** |
| 10 000 | 3.48 us | 6.97 us | 7.01 us | 1.99 us | **2.00** |
| 100 000 | 37.4 us | 60.9 us | 61.3 us | 20.3 us | **1.63** |
| 1 000 000 | 371 us | 611 us | 613 us | 211 us | **1.65** |
| 10 000 000 | 4.47 ms | 7.89 ms | 8.08 ms | 3.34 ms | **1.77** |

**`axpySelf`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.23 ns | 423 ns | 2.42 ns | 3.40 ns | **190** |
| 4 | 2.91 ns | 475 ns | 3.05 ns | 4.28 ns | **163** |
| 16 | 7.32 ns | 492 ns | 7.41 ns | 6.57 ns | **67.2** |
| 64 | 24.7 ns | 529 ns | 24.9 ns | 16.0 ns | **21.4** |
| 256 | 95.2 ns | 671 ns | 92.7 ns | 53.6 ns | **7.04** |
| 1 000 | 370 ns | 1.11 us | 1.10 us | 204 ns | **3.00** |
| 10 000 | 3.72 us | 7.25 us | 8.02 us | 2.21 us | **1.95** |
| 100 000 | 38.5 us | 64.9 us | 65.1 us | 25.2 us | **1.68** |
| 1 000 000 | 383 us | 601 us | 602 us | 219 us | **1.57** |
| 10 000 000 | 9.13 ms | 17.0 ms | 14.8 ms | 8.36 ms | **1.86** |

**`scal`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.20 ns | 212 ns | 2.22 ns | 3.33 ns | **96.5** |
| 4 | 2.26 ns | 147 ns | 2.40 ns | 3.72 ns | **64.9** |
| 16 | 5.61 ns | 149 ns | 5.53 ns | 5.68 ns | **26.6** |
| 64 | 17.4 ns | 156 ns | 17.3 ns | 11.3 ns | **8.96** |
| 256 | 71.4 ns | 182 ns | 72.6 ns | 37.2 ns | **2.55** |
| 1 000 | 242 ns | 287 ns | 286 ns | 144 ns | **1.19** |
| 10 000 | 2.63 us | 1.31 us | 1.32 us | 1.31 us | 0.50 |
| 100 000 | 26.5 us | 11.8 us | 12.2 us | 13.0 us | 0.45 |
| 1 000 000 | 264 us | 117 us | 124 us | 130 us | 0.44 |
| 10 000 000 | 2.63 ms | 1.22 ms | 1.25 ms | 1.52 ms | 0.46 |

**`scal`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 199 ns | 2.22 ns | 3.42 ns | **90.1** |
| 4 | 2.42 ns | 135 ns | 2.46 ns | 3.82 ns | **55.7** |
| 16 | 5.34 ns | 136 ns | 5.78 ns | 5.69 ns | **25.5** |
| 64 | 17.2 ns | 141 ns | 22.1 ns | 12.1 ns | **8.19** |
| 256 | 72.5 ns | 167 ns | 81.0 ns | 39.1 ns | **2.31** |
| 1 000 | 257 ns | 270 ns | 264 ns | 146 ns | **1.05** |
| 10 000 | 2.66 us | 1.37 us | 1.38 us | 1.43 us | 0.51 |
| 100 000 | 26.9 us | 14.5 us | 14.5 us | 14.9 us | 0.54 |
| 1 000 000 | 267 us | 124 us | 124 us | 149 us | 0.47 |
| 10 000 000 | 5.19 ms | 4.89 ms | 4.60 ms | 5.05 ms | 0.94 |

**`mul`, f32, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.21 ns | 292 ns | 2.22 ns | - | **132** |
| 4 | 2.33 ns | 196 ns | 2.61 ns | - | **84.0** |
| 16 | 6.51 ns | 201 ns | 6.42 ns | - | **30.9** |
| 64 | 19.1 ns | 213 ns | 19.0 ns | - | **11.1** |
| 256 | 72.8 ns | 267 ns | 74.3 ns | - | **3.67** |
| 1 000 | 243 ns | 433 ns | 433 ns | - | **1.78** |
| 10 000 | 2.65 us | 2.42 us | 2.43 us | - | 0.91 |
| 100 000 | 26.7 us | 22.6 us | 22.3 us | - | 0.85 |
| 1 000 000 | 271 us | 218 us | 217 us | - | 0.80 |
| 10 000 000 | 4.42 ms | 4.46 ms | 4.66 ms | - | **1.01** |

**`mul`, f64, `strided`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.22 ns | 280 ns | 2.22 ns | - | **126** |
| 4 | 2.28 ns | 165 ns | 2.77 ns | - | **72.6** |
| 16 | 6.30 ns | 169 ns | 7.29 ns | - | **26.8** |
| 64 | 18.8 ns | 180 ns | 24.2 ns | - | **9.58** |
| 256 | 74.1 ns | 236 ns | 94.0 ns | - | **3.18** |
| 1 000 | 265 ns | 397 ns | 398 ns | - | **1.50** |
| 10 000 | 2.68 us | 2.40 us | 2.45 us | - | 0.90 |
| 100 000 | 28.6 us | 26.4 us | 26.4 us | - | 0.92 |
| 1 000 000 | 283 us | 230 us | 231 us | - | 0.81 |
| 10 000 000 | 8.67 ms | 7.95 ms | 8.03 ms | - | 0.92 |

**`gemv`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 14.8 ns | 2.12 us | 14.4 ns | 23.0 ns | **143** |
| 16 | 87.5 ns | 2.62 us | 86.4 ns | 36.4 ns | **30.0** |
| 64 | 971 ns | 11.2 us | 964 ns | 150 ns | **11.5** |
| 288 | 24.4 us | 186 us | 189 us | 2.55 us | **7.63** |
| 1 000 | 360 us | 2.19 ms | 2.24 ms | 36.0 us | **6.08** |
| 2 000 | 1.46 ms | 8.75 ms | 8.92 ms | 135 us | **5.98** |

**`gemv`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 14.8 ns | 2.03 us | 14.3 ns | 21.1 ns | **137** |
| 16 | 88.4 ns | 2.57 us | 87.2 ns | 37.1 ns | **29.0** |
| 64 | 1.01 us | 11.3 us | 1.02 us | 253 ns | **11.2** |
| 288 | 25.6 us | 187 us | 189 us | 4.27 us | **7.33** |
| 1 000 | 361 us | 2.19 ms | 2.26 ms | 68.2 us | **6.07** |
| 2 000 | 1.47 ms | 8.74 ms | 8.99 ms | 313 us | **5.96** |

**`gemvNew`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 31.9 ns | 1.79 us | 31.5 ns | 25.8 ns | **56.1** |
| 16 | 111 ns | 2.30 us | 113 ns | 48.6 ns | **20.7** |
| 64 | 988 ns | 10.8 us | 997 ns | 126 ns | **11.0** |
| 288 | 24.4 us | 186 us | 186 us | 2.46 us | **7.59** |
| 1 000 | 353 us | 2.19 ms | 2.19 ms | 35.7 us | **6.21** |
| 2 000 | 1.43 ms | 8.75 ms | 8.67 ms | 135 us | **6.13** |

**`gemvNew`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 32.4 ns | 1.73 us | 35.4 ns | 22.9 ns | **53.5** |
| 16 | 107 ns | 2.27 us | 110 ns | 34.8 ns | **21.3** |
| 64 | 1.03 us | 10.9 us | 1.03 us | 240 ns | **10.6** |
| 288 | 25.1 us | 186 us | 185 us | 4.22 us | **7.40** |
| 1 000 | 352 us | 2.19 ms | 2.18 ms | 67.8 us | **6.21** |
| 2 000 | 1.43 ms | 8.71 ms | 8.69 ms | 311 us | **6.10** |

**`ger`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 17.0 ns | 1.13 us | 16.1 ns | 18.4 ns | **66.5** |
| 16 | 138 ns | 1.39 us | 137 ns | 150 ns | **10.1** |
| 64 | 1.61 us | 5.71 us | 1.62 us | 233 ns | **3.55** |
| 288 | 30.3 us | 93.2 us | 92.6 us | 2.79 us | **3.07** |
| 1 000 | 359 us | 1.10 ms | 1.10 ms | 38.7 us | **3.05** |
| 2 000 | 1.43 ms | 4.36 ms | 4.34 ms | 149 us | **3.05** |

**`ger`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 16.8 ns | 1.08 us | 16.1 ns | 18.5 ns | **64.4** |
| 16 | 139 ns | 1.35 us | 139 ns | 57.2 ns | **9.74** |
| 64 | 1.64 us | 5.63 us | 1.62 us | 353 ns | **3.43** |
| 288 | 31.6 us | 93.3 us | 93.2 us | 4.77 us | **2.95** |
| 1 000 | 370 us | 1.10 ms | 1.09 ms | 70.2 us | **2.96** |
| 2 000 | 1.46 ms | 4.35 ms | 4.33 ms | 403 us | **2.97** |

**`gemm`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 43.3 ns | 2.01 us | 43.2 ns | 21.3 ns | **46.4** |
| 16 | 1.31 us | 3.73 us | 1.35 us | 73.3 ns | **2.86** |
| 64 | 61.8 us | 26.8 us | 26.9 us | 1.71 us | 0.43 |
| 288 | 9.78 ms | 612 us | 612 us | 167 us | 0.063 |
| 1 000 | 400 ms | 11.8 ms | 11.8 ms | 6.60 ms | 0.030 |
| 2 000 | 3.09 s | 72.8 ms | 72.7 ms | 52.1 ms | 0.024 |

**`gemm`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 43.0 ns | 1.92 us | 43.4 ns | 14.0 ns | **44.7** |
| 16 | 1.29 us | 3.73 us | 1.31 us | 83.1 ns | **2.89** |
| 64 | 86.5 us | 29.4 us | 29.3 us | 4.79 us | 0.34 |
| 288 | 13.3 ms | 778 us | 781 us | 393 us | 0.059 |
| 1 000 | 407 ms | 18.8 ms | 18.8 ms | 15.1 ms | 0.046 |
| 2 000 | 3.35 s | 130 ms | 131 ms | 120 ms | 0.039 |

**`gemmNew`, f32, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 122 ns | 1.48 us | 124 ns | 13.2 ns | **12.2** |
| 16 | 1.42 us | 3.18 us | 1.42 us | 53.6 ns | **2.24** |
| 64 | 60.1 us | 26.0 us | 26.0 us | 1.66 us | 0.43 |
| 288 | 9.78 ms | 595 us | 595 us | 165 us | 0.061 |
| 1 000 | 406 ms | 11.8 ms | 11.8 ms | 6.57 ms | 0.029 |
| 2 000 | 3.08 s | 72.1 ms | 72.0 ms | 52.4 ms | 0.023 |

**`gemmNew`, f64, `strided`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 123 ns | 1.40 us | 123 ns | 13.4 ns | **11.4** |
| 16 | 1.39 us | 3.20 us | 1.42 us | 77.3 ns | **2.30** |
| 64 | 84.7 us | 27.9 us | 28.2 us | 4.67 us | 0.33 |
| 288 | 13.3 ms | 766 us | 766 us | 392 us | 0.058 |
| 1 000 | 407 ms | 18.7 ms | 18.6 ms | 15.2 ms | 0.046 |
| 2 000 | 3.32 s | 127 ms | 129 ms | 119 ms | 0.038 |

### Layout `colmajor`: column-major (vectors: the shape `(n/4, 4)` read column-major; matrices: the storage of the transpose)

**`sum`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.00 ns | 440 ns | 3.20 ns | - | **147** |
| 4 | 3.25 ns | 701 ns | 3.56 ns | - | **216** |
| 16 | 8.72 ns | 1.07 us | 9.38 ns | - | **123** |
| 64 | 35.0 ns | 1.17 us | 35.4 ns | - | **33.6** |
| 256 | 191 ns | 1.61 us | 191 ns | - | **8.44** |
| 1 000 | 810 ns | 3.22 us | 797 ns | - | **3.98** |
| 10 000 | 8.18 us | 22.8 us | 22.8 us | - | **2.79** |
| 100 000 | 81.7 us | 219 us | 219 us | - | **2.68** |
| 1 000 000 | 815 us | 2.19 ms | 2.22 ms | - | **2.68** |
| 10 000 000 | 8.26 ms | 21.7 ms | 21.7 ms | - | **2.63** |

**`sum`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.89 ns | 413 ns | 3.30 ns | - | **143** |
| 4 | 3.25 ns | 698 ns | 3.60 ns | - | **214** |
| 16 | 7.81 ns | 1.03 us | 8.11 ns | - | **132** |
| 64 | 35.9 ns | 1.15 us | 35.1 ns | - | **32.0** |
| 256 | 195 ns | 1.70 us | 194 ns | - | **8.69** |
| 1 000 | 799 ns | 3.17 us | 812 ns | - | **3.97** |
| 10 000 | 8.15 us | 22.8 us | 22.8 us | - | **2.79** |
| 100 000 | 81.7 us | 220 us | 220 us | - | **2.69** |
| 1 000 000 | 839 us | 2.24 ms | 2.33 ms | - | **2.67** |
| 10 000 000 | 8.18 ms | 22.0 ms | 22.1 ms | - | **2.69** |

**`dot`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 4.07 ns | 588 ns | 4.23 ns | 2.26 ns | **144** |
| 4 | 4.62 ns | 1.05 us | 4.99 ns | 2.77 ns | **227** |
| 16 | 10.1 ns | 1.64 us | 10.2 ns | 4.41 ns | **162** |
| 64 | 39.7 ns | 1.74 us | 40.2 ns | 4.09 ns | **43.9** |
| 256 | 203 ns | 2.19 us | 203 ns | 9.25 ns | **10.8** |
| 1 000 | 815 ns | 3.84 us | 811 ns | 21.0 ns | **4.71** |
| 10 000 | 8.31 us | 24.0 us | 24.0 us | 343 ns | **2.88** |
| 100 000 | 82.4 us | 226 us | 226 us | 2.83 us | **2.75** |
| 1 000 000 | 832 us | 2.26 ms | 2.28 ms | 57.1 us | **2.72** |
| 10 000 000 | 8.25 ms | 22.6 ms | 22.6 ms | 681 us | **2.74** |

**`dot`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 4.00 ns | 589 ns | 4.23 ns | 2.85 ns | **147** |
| 4 | 4.80 ns | 1.03 us | 4.81 ns | 3.34 ns | **214** |
| 16 | 9.74 ns | 1.58 us | 9.90 ns | 3.59 ns | **162** |
| 64 | 39.3 ns | 1.70 us | 39.7 ns | 5.95 ns | **43.3** |
| 256 | 204 ns | 2.15 us | 202 ns | 13.9 ns | **10.5** |
| 1 000 | 813 ns | 3.82 us | 811 ns | 42.9 ns | **4.70** |
| 10 000 | 8.21 us | 24.0 us | 24.1 us | 653 ns | **2.92** |
| 100 000 | 83.1 us | 228 us | 228 us | 10.2 us | **2.74** |
| 1 000 000 | 874 us | 2.36 ms | 2.34 ms | 111 us | **2.70** |
| 10 000 000 | 8.36 ms | 24.3 ms | 24.7 ms | 2.19 ms | **2.91** |

**`axpy`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.76 ns | 284 ns | 3.22 ns | 3.23 ns | **103** |
| 4 | 4.53 ns | 370 ns | 4.56 ns | 3.92 ns | **81.8** |
| 16 | 11.2 ns | 540 ns | 11.7 ns | 7.37 ns | **48.3** |
| 64 | 40.2 ns | 553 ns | 45.0 ns | 4.68 ns | **13.8** |
| 256 | 154 ns | 643 ns | 155 ns | 11.6 ns | **4.17** |
| 1 000 | 572 ns | 975 ns | 984 ns | 23.5 ns | **1.70** |
| 10 000 | 5.77 us | 5.18 us | 5.17 us | 371 ns | 0.90 |
| 100 000 | 64.1 us | 47.8 us | 47.9 us | 3.12 us | 0.75 |
| 1 000 000 | 607 us | 494 us | 503 us | 58.2 us | 0.81 |
| 10 000 000 | 7.16 ms | 4.79 ms | 4.54 ms | 727 us | 0.67 |

**`axpy`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.77 ns | 283 ns | 3.34 ns | 3.65 ns | **102** |
| 4 | 4.16 ns | 453 ns | 4.54 ns | 4.00 ns | **109** |
| 16 | 11.0 ns | 545 ns | 11.9 ns | 4.27 ns | **49.3** |
| 64 | 41.6 ns | 567 ns | 45.4 ns | 8.23 ns | **13.6** |
| 256 | 149 ns | 681 ns | 156 ns | 16.4 ns | **4.58** |
| 1 000 | 576 ns | 1.08 us | 1.08 us | 41.1 ns | **1.87** |
| 10 000 | 5.80 us | 6.08 us | 6.10 us | 713 ns | **1.05** |
| 100 000 | 60.7 us | 60.9 us | 61.1 us | 10.6 us | **1.00** |
| 1 000 000 | 639 us | 627 us | 624 us | 118 us | 0.98 |
| 10 000 000 | 7.05 ms | 6.25 ms | 6.31 ms | 3.04 ms | 0.89 |

**`axpySelf`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.44 ns | 455 ns | 3.81 ns | 3.21 ns | **132** |
| 4 | 4.54 ns | 665 ns | 5.00 ns | 3.77 ns | **147** |
| 16 | 12.3 ns | 994 ns | 12.7 ns | 7.38 ns | **80.9** |
| 64 | 48.1 ns | 1.13 us | 49.5 ns | 4.61 ns | **23.6** |
| 256 | 168 ns | 1.70 us | 171 ns | 8.61 ns | **10.1** |
| 1 000 | 639 ns | 3.81 us | 3.80 us | 23.2 ns | **5.96** |
| 10 000 | 6.43 us | 29.6 us | 29.5 us | 342 ns | **4.60** |
| 100 000 | 65.2 us | 290 us | 289 us | 2.90 us | **4.45** |
| 1 000 000 | 849 us | 2.91 ms | 2.90 ms | 58.6 us | **3.43** |
| 10 000 000 | 6.60 ms | 28.6 ms | 28.7 ms | 741 us | **4.33** |

**`axpySelf`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 3.45 ns | 461 ns | 3.86 ns | 3.51 ns | **134** |
| 4 | 4.62 ns | 655 ns | 4.97 ns | 3.93 ns | **142** |
| 16 | 12.5 ns | 957 ns | 12.5 ns | 4.02 ns | **76.7** |
| 64 | 47.9 ns | 1.10 us | 46.0 ns | 7.10 ns | **23.0** |
| 256 | 169 ns | 1.68 us | 171 ns | 9.94 ns | **9.93** |
| 1 000 | 645 ns | 3.81 us | 3.80 us | 30.8 ns | **5.90** |
| 10 000 | 6.54 us | 29.8 us | 30.2 us | 660 ns | **4.55** |
| 100 000 | 66.7 us | 291 us | 291 us | 10.1 us | **4.37** |
| 1 000 000 | 688 us | 3.01 ms | 2.95 ms | 111 us | **4.37** |
| 10 000 000 | 7.52 ms | 30.8 ms | 30.8 ms | 3.04 ms | **4.10** |

**`scal`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.83 ns | 199 ns | 3.27 ns | 3.34 ns | **70.2** |
| 4 | 3.55 ns | 258 ns | 4.20 ns | 4.03 ns | **72.7** |
| 16 | 8.47 ns | 425 ns | 11.4 ns | 3.89 ns | **50.2** |
| 64 | 28.3 ns | 433 ns | 30.3 ns | 4.87 ns | **15.3** |
| 256 | 96.4 ns | 511 ns | 97.3 ns | 8.46 ns | **5.30** |
| 1 000 | 366 ns | 747 ns | 753 ns | 14.6 ns | **2.04** |
| 10 000 | 3.85 us | 3.72 us | 3.70 us | 130 ns | 0.97 |
| 100 000 | 38.6 us | 33.3 us | 33.4 us | 1.67 us | 0.86 |
| 1 000 000 | 530 us | 339 us | 343 us | 31.1 us | 0.64 |
| 10 000 000 | 3.78 ms | 3.30 ms | 3.29 ms | 358 us | 0.87 |

**`scal`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.68 ns | 196 ns | 3.51 ns | 3.42 ns | **73.0** |
| 4 | 3.65 ns | 278 ns | 4.60 ns | 3.94 ns | **76.3** |
| 16 | 9.93 ns | 400 ns | 10.1 ns | 3.95 ns | **40.3** |
| 64 | 27.1 ns | 415 ns | 30.5 ns | 8.28 ns | **15.3** |
| 256 | 118 ns | 490 ns | 117 ns | 10.4 ns | **4.14** |
| 1 000 | 391 ns | 739 ns | 741 ns | 31.4 ns | **1.89** |
| 10 000 | 4.13 us | 3.81 us | 3.90 us | 359 ns | 0.92 |
| 100 000 | 41.2 us | 35.2 us | 35.6 us | 3.29 us | 0.86 |
| 1 000 000 | 446 us | 380 us | 374 us | 63.6 us | 0.85 |
| 10 000 000 | 4.21 ms | 3.63 ms | 3.61 ms | 1.08 ms | 0.86 |

**`mul`, f32, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.59 ns | 303 ns | 3.02 ns | - | **117** |
| 4 | 3.65 ns | 402 ns | 4.04 ns | - | **110** |
| 16 | 8.87 ns | 568 ns | 9.01 ns | - | **64.0** |
| 64 | 38.2 ns | 593 ns | 36.5 ns | - | **15.5** |
| 256 | 125 ns | 709 ns | 124 ns | - | **5.68** |
| 1 000 | 466 ns | 1.08 us | 1.09 us | - | **2.32** |
| 10 000 | 4.89 us | 6.02 us | 6.00 us | - | **1.23** |
| 100 000 | 48.8 us | 56.0 us | 56.1 us | - | **1.15** |
| 1 000 000 | 640 us | 579 us | 580 us | - | 0.90 |
| 10 000 000 | 5.23 ms | 5.58 ms | 5.35 ms | - | **1.07** |

**`mul`, f64, `colmajor`**

| n | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.67 ns | 288 ns | 3.00 ns | - | **108** |
| 4 | 3.87 ns | 385 ns | 4.00 ns | - | **99.4** |
| 16 | 8.83 ns | 542 ns | 9.36 ns | - | **61.4** |
| 64 | 35.4 ns | 572 ns | 43.8 ns | - | **16.2** |
| 256 | 123 ns | 709 ns | 124 ns | - | **5.75** |
| 1 000 | 462 ns | 1.14 us | 1.15 us | - | **2.47** |
| 10 000 | 4.94 us | 6.58 us | 6.59 us | - | **1.33** |
| 100 000 | 52.7 us | 62.0 us | 61.6 us | - | **1.18** |
| 1 000 000 | 553 us | 995 us | 615 us | - | **1.80** |
| 10 000 000 | 6.17 ms | 6.75 ms | 6.73 ms | - | **1.09** |

**`gemv`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.8 ns | 2.10 us | 12.2 ns | 15.3 ns | **177** |
| 16 | 84.0 ns | 2.68 us | 83.7 ns | 16.1 ns | **31.9** |
| 64 | 949 ns | 11.4 us | 945 ns | 91.3 ns | **12.0** |
| 288 | 24.7 us | 187 us | 188 us | 2.01 us | **7.57** |
| 1 000 | 410 us | 2.20 ms | 2.24 ms | 33.8 us | **5.37** |
| 2 000 | 1.69 ms | 9.11 ms | 9.13 ms | 116 us | **5.39** |

**`gemv`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 11.9 ns | 2.04 us | 12.1 ns | 14.3 ns | **172** |
| 16 | 83.8 ns | 2.65 us | 83.4 ns | 27.7 ns | **31.6** |
| 64 | 950 ns | 11.4 us | 958 ns | 171 ns | **12.0** |
| 288 | 34.6 us | 185 us | 191 us | 3.70 us | **5.36** |
| 1 000 | 440 us | 2.29 ms | 2.32 ms | 69.4 us | **5.20** |
| 2 000 | 1.66 ms | 8.82 ms | 9.05 ms | 274 us | **5.30** |

**`gemvNew`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 27.9 ns | 1.74 us | 28.6 ns | 15.4 ns | **62.3** |
| 16 | 109 ns | 2.28 us | 112 ns | 16.6 ns | **20.9** |
| 64 | 1.02 us | 10.7 us | 978 ns | 86.4 ns | **10.5** |
| 288 | 24.6 us | 184 us | 183 us | 2.02 us | **7.48** |
| 1 000 | 404 us | 2.19 ms | 2.19 ms | 33.8 us | **5.42** |
| 2 000 | 1.65 ms | 9.09 ms | 8.92 ms | 116 us | **5.51** |

**`gemvNew`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 27.5 ns | 1.69 us | 28.3 ns | 14.5 ns | **61.2** |
| 16 | 101 ns | 2.24 us | 102 ns | 26.2 ns | **22.1** |
| 64 | 961 ns | 10.8 us | 963 ns | 245 ns | **11.2** |
| 288 | 33.8 us | 183 us | 184 us | 3.70 us | **5.42** |
| 1 000 | 434 us | 2.27 ms | 2.26 ms | 69.4 us | **5.24** |
| 2 000 | 1.63 ms | 8.80 ms | 8.78 ms | 277 us | **5.41** |

**`ger`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.4 ns | 1.09 us | 13.9 ns | 15.6 ns | **81.7** |
| 16 | 130 ns | 1.37 us | 137 ns | 99.4 ns | **10.6** |
| 64 | 1.59 us | 5.57 us | 1.59 us | 231 ns | **3.50** |
| 288 | 31.0 us | 92.1 us | 91.8 us | 3.19 us | **2.97** |
| 1 000 | 436 us | 1.10 ms | 1.10 ms | 39.7 us | **2.52** |
| 2 000 | 1.74 ms | 4.52 ms | 4.47 ms | 137 us | **2.60** |

**`ger`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 13.5 ns | 1.06 us | 13.9 ns | 16.0 ns | **78.8** |
| 16 | 129 ns | 1.35 us | 130 ns | 55.8 ns | **10.4** |
| 64 | 1.61 us | 5.58 us | 1.61 us | 355 ns | **3.47** |
| 288 | 36.9 us | 92.2 us | 92.4 us | 5.68 us | **2.50** |
| 1 000 | 451 us | 1.14 ms | 1.13 ms | 69.6 us | **2.53** |
| 2 000 | 1.66 ms | 4.40 ms | 4.37 ms | 318 us | **2.66** |

**`gemm`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.8 ns | 1.98 us | 43.0 ns | 21.0 ns | **46.3** |
| 16 | 1.31 us | 3.77 us | 1.35 us | 57.9 ns | **2.89** |
| 64 | 61.4 us | 27.5 us | 27.5 us | 1.66 us | 0.45 |
| 288 | 7.05 ms | 625 us | 625 us | 162 us | 0.089 |
| 1 000 | 411 ms | 12.2 ms | 12.2 ms | 6.54 ms | 0.030 |
| 2 000 | 3.30 s | 77.8 ms | 77.5 ms | 51.7 ms | 0.024 |

**`gemm`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 42.8 ns | 1.91 us | 43.5 ns | 20.8 ns | **44.7** |
| 16 | 1.29 us | 3.77 us | 1.31 us | 74.5 ns | **2.92** |
| 64 | 62.3 us | 29.7 us | 30.2 us | 3.39 us | 0.48 |
| 288 | 10.9 ms | 809 us | 810 us | 391 us | 0.074 |
| 1 000 | 429 ms | 20.6 ms | 20.6 ms | 15.1 ms | 0.048 |
| 2 000 | 3.38 s | 134 ms | 135 ms | 120 ms | 0.040 |

**`gemmNew`, f32, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 120 ns | 1.46 us | 121 ns | 29.7 ns | **12.1** |
| 16 | 1.41 us | 3.17 us | 1.41 us | 55.0 ns | **2.24** |
| 64 | 59.8 us | 25.8 us | 25.8 us | 1.69 us | 0.43 |
| 288 | 7.02 ms | 596 us | 596 us | 169 us | 0.085 |
| 1 000 | 409 ms | 11.7 ms | 11.7 ms | 6.62 ms | 0.029 |
| 2 000 | 3.27 s | 74.7 ms | 74.6 ms | 53.1 ms | 0.023 |

**`gemmNew`, f64, `colmajor`**

| n (matrices n x n) | generic | compiled | auto | OpenBLAS | compiled / generic |
|---:|---:|---:|---:|---:|---:|
| 4 | 122 ns | 1.38 us | 122 ns | 16.0 ns | **11.4** |
| 16 | 1.40 us | 3.20 us | 1.40 us | 72.8 ns | **2.29** |
| 64 | 61.1 us | 27.9 us | 28.4 us | 3.47 us | 0.46 |
| 288 | 10.8 ms | 770 us | 768 us | 397 us | 0.071 |
| 1 000 | 432 ms | 19.8 ms | 19.7 ms | 15.3 ms | 0.046 |
| 2 000 | 3.36 s | 131 ms | 130 ms | 120 ms | 0.039 |

<!-- END GENERATED TABLES -->

## Analysis

Written by hand from the run of 2026-11-21 (commit `eac49c98`, the "before" state); the numbers are in the
generated section above. Redo it after a change of the kernels.

**1. A compiled call has a fixed cost of 0.13 to 2 us; the generic loop at the same size takes 2 to 120 ns.**
At `n = 4` (contiguous, `f64`): `scal` 135 ns, `axpy` and `mul` 170 ns, `gemmNew` 255 ns, `axpySelf` 490 ns, `sum`
650 ns, `gemm` 790 ns, `dot` 980 ns, `ger` 1.0 us, `gemvNew` 1.7 us, `gemv` 1.75 us, against 2.2 to 2.9 ns for the
generic vector operations, 12 to 26 ns for `gemv`, `gemvNew`, `ger`, 43 ns for `gemm` and 121 ns for `gemmNew`.
So below the crossover the compiled kernel is 60 to 440 times slower on vectors of 1 to 16 entries and 2 to 180
times slower on `4 x 4` matrices. The reductions (`sum`, `dot`, `gemv`, `gemvNew`) have the largest fixed cost.
`f32` and `f64` do not differ in this.

**2. Contiguous layouts: the compiled kernel wins from a moderate size on, except `axpySelf` and `ger`.**

* `axpy`, `scal`, `mul`: slower up to `n = 256` (ratio about 2 there), faster from `n = 1000` (break-even near
  500 to 900 entries); 2 to 4 times faster at `10^4` to `10^6`.
* `sum`, `dot`: slower up to `n = 1000` (ratio 1.9 and 2.9), faster from `10^4` (break-even near 2000 and 3500
  entries); 3 to 8 times faster at large sizes.
* `gemv`, `gemvNew`: slower up to `64 x 64` (ratio about 2), faster from `288 x 288` (break-even near `n = 100`
  to `115`); 5 to 6 times faster at `n = 1000`, `2000`.
* `gemm`: slower at `n = 4` (18 times), equal at `n = 16`, 7 to 9 times faster at `n = 64`, 30 times from `n =
  288`. `gemmNew`: slower only at `n = 4` (2 times), faster from `n = 16`.
* **`axpySelf` is slower at every size**: 190 times at `n = 1`, 2.4 times at `n = 1000`, still 1.2 times at
  `10^4` to `10^6` (`f64`; for `f32` it is within 10 % of the generic loop from `10^4` on, never clearly ahead).
* **`ger` is slower at every size**, 3 times from `n = 64` on (75 times at `n = 4`).

**3. Layouts that are not contiguous: the compiled reductions lose at every size.**

* `colmajor` (two axes after normalisation): `sum`, `dot` 2.7 to 2.9 times slower at every `n >= 10^4`; `gemv`,
  `gemvNew` 5 to 7.6 times slower from `n = 288`; `axpySelf` 3.4 to 4.6 times slower. `axpy`, `scal` reach
  equality at `10^4` and are at best 1.3 times faster; `mul` stays 1.1 to 1.3 times slower.
* `strided`: `dot` 1.3 to 2.4 times slower at every size; `sum` faster only in the middle (`10^4` to `10^6`, at
  most 1.3 times) and 2 times slower at `10^7` for `f64`; `gemv`, `gemvNew` 6 to 7.6 times slower from `n = 288`
  (the sub-matrix with `lda = 2n` and vectors with stride 2: OpenBLAS is 30 times faster there than the compiled
  kernel); `axpySelf` 1.6 to 2 times slower. From `10^4` on `scal` is 2 times faster, `axpy` 1.4 to 1.7
  times, `mul` 1.1 to 1.25 times; at `10^7` all three are about equal to the generic loop (`scal` `f32` stays 2
  times faster).
* `ger` is 2.5 to 3 times slower in every layout, as in the contiguous one.
* `gemm`, `gemmNew` win from `n = 64` in every layout (3 times at 64, 20 to 30 times from 288); at `n = 16` they
  are 2.2 to 2.9 times slower when the layout is not contiguous (the gathers), so their break-even moves from
  `n` near 16 (contiguous `gemm`) and 9 (`gemmNew`) to `n` near 30.

**4. `auto` follows the faster branch on contiguous layouts except where the threshold is wrong.** The current
thresholds (`Host.thresholds32/64`: 2000 for `sum`, `dot`; 1000 for the other vector operations; 16000 for `gemv`,
`gemvNew`, `ger`; 200000 for the matrix products) send to the slower branch: `axpySelf` from `n = 1000` (2.2 to
2.4 times slower there) and `ger` from `n = 288` (3 times slower), which should never take the compiled kernel;
`gemmNew` at `n = 16` (1.8 to 1.9 times slower: the threshold 200000 is `n = 58`, the break-even is `n = 9`);
and, for the layouts that are not contiguous, everything of point 3, which a threshold on the size cannot
express. The cost of the test itself is not visible (at most 0.4 ns on a call of 2 ns).

**5. Recommended thresholds** (twice the interpolated break-even work of the contiguous layout, rounded; the unit
is the unit of `Host.Thresholds`). They are the column "recommended threshold" of the crossover table.

| method | `Float32` | `Float64` | now | remark |
|---|---:|---:|---:|---|
| `sum` | 4 000 | 4 000 | 2 000 | |
| `dot` | 7 000 | 7 000 | 2 000 | |
| `axpy` | 1 000 | 1 000 | 1 000 | |
| `axpySelf` | none | none | 1 000 | never the compiled kernel: slower at every size and layout |
| `scal` | 1 200 | 1 200 | 1 000 | |
| `mul` | 1 900 | 1 800 | 1 000 | |
| `gemv` | 21 000 | 27 000 | 16 000 | `n` about 145 to 165 |
| `gemvNew` | 17 000 | 23 000 | 16 000 | `n` about 130 to 150 |
| `ger` | none | none | 16 000 | never the compiled kernel: 3 times slower at every size and layout |
| `gemm` | 8 500 | 8 700 | 200 000 | `n` about 20; about 60 000 (`n` about 40) if the layouts may be strided or column-major |
| `gemmNew` | 1 200 | 1 300 | 200 000 | `n` about 11; about 60 000 if the layouts may be strided or column-major |

"None" is a threshold above every size (the dispatch has no such value; a very large number does it). For a
dispatch that is right for every layout, the size is not enough: with the kernels as they are, `sum`, `dot`,
`gemv`, `gemvNew` should take the compiled kernel only when the layouts normalise to one contiguous axis (one
axis and contiguous rows for the matrix), and `mul`, `axpy`, `scal` on a 2-axis layout only from about `10^4`
entries, where they are equal at best.

**6. Against OpenBLAS (one thread).** At large contiguous sizes the compiled kernels are level with it or ahead:
`gemm` 107 ms against 120 ms at `n = 2000` and 13.4 against 15.2 ms at `n = 1000`, `gemv` 230 against 300 us at
`n = 2000`, `axpy`, `dot`, `scal` equal at `10^6` and 20 to 30 % ahead at `10^7`. At small and middle sizes
OpenBLAS has almost no fixed cost (3 to 20 ns per call) and is ahead of both NumLean implementations from about
16 entries on: `axpy` at `n = 1000` 42 ns (compiled 220 ns, generic 376 ns), `gemm` at `n = 16` 72 ns (generic
1.3 us, compiled 1.4 us), at `n = 64` 3.4 us (compiled 8.8 us for `gemm`, 5.7 us for `gemmNew`). `ger` is 4 times
(generic) and 12 times (compiled) behind OpenBLAS at every size from 64; strided and column-major `gemv` 5 times
(generic) and 30 times (compiled) behind.

**What does not work or is not comparable.**

* OpenBLAS has no `sum` and no `mul`; for the vector operations in `colmajor` the OpenBLAS column repeats the
  contiguous call.
* The run was made while other agents were building (load average 4 to 5 on 32 threads); ratios within 20 % of 1
  (for example `axpy` `colmajor` at `10^4` to `10^6`, the vector rows at `10^7`) change side between runs. Two
  full runs made 6 minutes apart agree on every crossover size of the contiguous layout and on the break-even
  work within 10 %.
* `colShape n` has `n` entries only when 4 divides `n` or `n < 4` (true for every size of the table); at `n = 1`
  it is the shape `(1, 1)`, which is a single entry whatever the layout.
