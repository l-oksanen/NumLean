# Findings on the Ryzen 9 9950X3D (core 3, AVX-512, one thread)

The tables in this directory: `collect.sh` at commit `247b9bed`, `CORE=3` (the default), on an idle desktop on
mains power (`info.md`: load average 0.36 at the start, 1.00 at the end; the governor `performance`). Core 3 is on
the CCD with the 3D V-cache (L3 96 MiB shared by cores 0-7 and their siblings 16-23; the other CCD has 32 MiB); its
sibling thread 19 was idle. Zen 5 with full-width AVX-512: the kernels run their `avx512f` builds (the `8 x 48` /
`8 x 24` GEMM tiles). The `power:` field of `info.md` is empty: a desktop has no `/sys/class/power_supply/A*`.

The default tables (`Host.Tuning.Tables.default`) were measured on this CPU model, before the packed product, the
row blocks, the column-major reductions and the strided `gemv` kernels existed. What this pass says is mostly how
far the kernels have moved since.

## The tables (540 rows)

| table | wrong | choice loss | total (`auto / best`) |
|---|---:|---:|---:|
| default | 70 | 1.06 | 1.11 |
| tuned | 26 | 1.01 | 1.06 |

By layout (wrong, default -> tuned): contiguous 10 -> 2, strided 29 -> 6, column-major 31 -> 18.

## What tuning changes, per operation

The tuned `auto` against the default `auto` (each in its own process, one right after the other). `tuned /
default` below `1` is what the tuning gained.

| op | layout | rows that moved | tuned / default | entry (default -> tuned) |
|---|---|---|---:|---|
| `gemv`, `gemvNew` | strided | `n = 288` | **0.18-0.30** (`f32` 24.4 -> 4.65 us) | `many` `150000` -> `9216` |
| `gemv`, `gemvNew` | column-major | `n = 288` | **0.24-0.27** (`f32` 24.5 -> 6.5 us) | the same |
| `gemvNew` | contiguous | `n = 64` | 0.63-0.76 (973 -> 610 ns) | `one` `5000` -> `2304` |
| `sum`, `dot` | contiguous | `n = 256` | **0.46-0.61** (`sum f32` 69.6 -> 32.0 ns) | `one` `320`/`384` -> `192` |
| `sum` | column-major | `n = 1000` | 0.51 (814 -> 413 ns) | `many` `4000` -> `768` |
| `sum` | strided | `n = 1000 ... 10^6` | 0.66-0.81 (`f32 10^6` 359 -> 240 us) | `strided`: none -> `384`/`512` |
| `mul` | strided | `n = 64 ... 10^6` | 0.65-0.88 (`f64 10^6` 325 -> 215 us) | `strided`: none -> `384`/`192` |
| `axpy`, `axpySelf`, `scal` | strided | `n = 256` | 0.59-0.74 (`scal` 79 -> 47 ns) | `strided` `512`/`384` -> `128`/`96` |
| `scal` | column-major | `n = 1000 ... 10^7` | 0.74-0.88 (`f64 10^7` 4.36 -> 3.24 ms) | `other`: none -> `4096`/`8192` |
| `gemm` | contiguous | `n = 16` | 0.71-0.73 (1.30 -> 0.92 us) | `one` `6000` -> `4096` |
| `gemm`, `gemmNew` | contiguous | `n = 288` | 0.94-0.98 (`f32 gemm` 169 -> 159 us) | `gemmPack`: `f32` never, `f64` from `512^3` (default `161^3`) |

Everything else (`ger`, the products on strided and column-major operands, contiguous vectors above `n = 1000`) is
within the noise between processes (`0.95-1.05`).

The tuned table loses in a few rows:

* `axpy`, `axpySelf`, `scal` contiguous at `n = 64`: 1.13-1.20 times the default. The tuner put `one` at `64` where
  the two implementations (22-25 ns) are 3 ns apart; the dispatch costs more than that.
* `gemm`/`gemmNew` contiguous at `n = 64`: 1.19-1.47 times. Both tables run the same unpacked tiles there; the
  default `auto` measured *faster* than the `compiled` instance in the same process (3.88 against 4.71 us), the
  tuned one equal to it (4.62 us). A difference between processes, not a choice.
* `sum` strided `f64` at `n = 10^7`: 6.33 ms against 4.06 (1.56x). The compiled strided `sum` is faster up to
  `10^6` and 1.7 times slower at `10^7` (`f32`: faster throughout); the tuner measures to `131072` entries and the
  table extends its last choice (README, known limitations).

## Surprises

1. **Packing `B` does not pay for `Float32` on this CPU.** The tuner measured the packed product slower at every
   size up to `512^3` (`tune-raw.txt`: `1.04-1.95` times the unpacked tiles), so `f32 gemmPack` is empty (never).
   The table benchmark agrees at `288`, `1000` and `2000` (the tuned table, unpacked: 51.0 ms at `2000`, 314
   GFLOP/s, level with OpenBLAS at 309). With 96 MiB of L3 all of `B` (16 MiB at `2000`) stays in cache, so the
   pages that packing saves on the i7-9750H cost nothing here. `Float64`: packing is slower up to `384^3` and
   then 1.9 times faster at `512^3` (3.59 -> 1.87 ms, a cliff), so `f64 gemmPack` is `512^3`.
   **`gemmRowBlock`**: every block size `8 ... 64` within 0.5% of one block at `1536^3`; the tuner keeps the
   default.
2. **The `f64` matrix product beats OpenBLAS**: `gemm` 145 GFLOP/s at `1000`/`2000` against 133-135 (OpenBLAS
   0.3.26 runs its `Cooperlake` kernels here, not a Zen 5 one); `gemv` `f64` contiguous 0.73-0.86 of OpenBLAS.
   `f32` `gemm` from `288` on: 0.96-0.99 of OpenBLAS.
3. **`scatterAdd` and `copySlice` have a fixed cost of 0.5-0.7 us** in their compiled form (`tune-raw.txt`: 440 ns
   at 4 entries, 700 ns from 8 to 256): the default floors `256` and `512` run them 4-5 times slower than the
   loop at those sizes. Tuned: `scatterAdd` from `3072` (both precisions), `copySlice` from `8192` (`f64`) and
   never (`f32`: within 1-10% of the loop up to `131072`). The table benchmark does not measure these two.
4. **The compiled strided `dot` is slower than the generic loop at every size** (1.26-1.45x `f32`, 1.34-2.18x
   `f64`); the tuner leaves `dot strided` empty (always the loop), as the default does.
5. **Column-major `axpy`, `axpySelf`: the compiled kernel is 1.1-1.3 times faster than the loop from `10^4` on,
   and neither table runs it** (9 of the 18 wrong rows of the tuned table). The tuner measures the class `other`
   on a column-major layout of three axes, the benchmark uses two; for these two methods the tuner found no win on
   its layout (`other` empty), while it found one for `scal`. The class lumps layouts that behave differently.

## Should the defaults change?

The README has no procedure for updating the default tables from a machine's data, so they are unchanged. They
should: they were measured on this CPU model and lose to this machine's tuned table in 70 rows against 26, and the
i7-9750H and i7-1280P tables agree with this one on most of the moves:

* `thresholdsOne`: `sum`, `dot` about `128-192` (now `320`, `384`); `axpy`, `axpySelf`, `scal` about `64-96`;
  `mul` about `96`; `gemvNew` about `2304-4096` (now `5000`); `gemm` `4096`; `scatterAdd` about `1536-3072` (now
  `256`); `copySlice` `8192` or more (now `512`).
* `thresholdsStrided`: `axpy`, `axpySelf` `128` (now `512`), `scal` `96-128` (now `384`); a strided entry for `sum`
  (`256-512`) and `mul` (`192-384`), which the default cannot express (`Table.ofThresholds` gives `sum`, `mul` no
  strided class: `stridedOK = false`).
* `thresholdsMany`: `gemv`, `gemvNew` `9216` on all three machines (now `150000`); `sum` `768-1024` (now `4000`);
  `dot` `1024-1536` (now `7000`); `gemm`, `gemmNew` strided `32768` (now `60000`).
* `gemmPack`: no single default fits: never (`f32`) and `512^3` (`f64`) here, much lower on the Intel laptops.

## Kernel problems left (against OpenBLAS, one thread)

1. **The matrix products on strided and column-major operands** (the gather, README item 2): `f32` 14x at
   `n = 64`, 3.4x at `288`, 1.7x at `1000`, 1.35x at `2000`; `f64` 5.5-7.9x, 1.9x, 1.2x, 1.1x.
2. **`ger` on a strided matrix**: 6.6x at `288`, 5.4-5.6x at `1000`/`2000` (`f32`); `f64` 3.6x, 3.1x, 2.1x.
3. **Updates through a column-major layout** (`axpy`, `axpySelf`, `scal`; OpenBLAS on the same entries
   contiguous): `f32` 7-26x, `f64` 2-10x.
4. **`gemv` column-major**: about 2x at `1000`/`2000` (both precisions), 2.4-2.8x at `288`.
5. **Small products**: `gemm` at `n = 16` 14-16x (0.92 us against 58 ns), `gemmNew` at `4` 9x (122 against 14
   ns): the fixed cost of a matrix launch, 0.7-0.9 us here (README item 4).
6. **The strided `dot`** (above): 1.5-1.9x OpenBLAS with the generic loop, and the compiled kernel slower still.
