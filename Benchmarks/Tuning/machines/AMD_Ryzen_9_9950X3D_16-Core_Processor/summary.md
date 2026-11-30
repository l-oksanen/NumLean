## The tables against the best of the two implementations

For every row, `best` is the faster of `generic` and `compiled`. A table's **choice** is the implementation
whose time its `auto` is closer to; the choice is **wrong** when it is more than 10% slower than the other one
(what a better table fixes). **Choice loss** is `chosen / best`, **dispatch** is `auto / chosen` (the cost
of the dispatch itself, which no table removes), **total** is `auto / best`. Geometric means.

| precision | layout | rows | default: wrong | default: choice loss | default: dispatch | default: total | tuned: wrong | tuned: choice loss | tuned: dispatch | tuned: total |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| f32 | colmajor | 90 | 16 | 1.08 | 1.07 | 1.15 | 9 | 1.03 | 1.08 | 1.11 |
| f32 | contig | 90 | 5 | 1.03 | 1.04 | 1.08 | 1 | 1.00 | 1.06 | 1.06 |
| f32 | strided | 90 | 16 | 1.10 | 1.04 | 1.15 | 2 | 1.01 | 1.03 | 1.04 |
| f64 | colmajor | 90 | 15 | 1.07 | 1.06 | 1.13 | 9 | 1.02 | 1.07 | 1.10 |
| f64 | contig | 90 | 4 | 1.03 | 1.04 | 1.07 | 1 | 1.00 | 1.05 | 1.05 |
| f64 | strided | 90 | 14 | 1.08 | 1.04 | 1.12 | 2 | 1.01 | 1.05 | 1.06 |
| all | all | 540 | 70 | 1.06 | 1.05 | 1.12 | 24 | 1.01 | 1.06 | 1.07 |

### Wrong choices (the chosen implementation more than 10% slower than the other)

`work` is the unit of the tuning tables: `n` for vectors, `n^2` for `gemv`, `gemvNew`, `ger`, `n^3` for
`gemm`, `gemmNew`.

| op | layout | prec | n | work | generic | compiled | default | tuned | default chose | tuned chose |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| sum | contig | f32 | 256 | 256 | 70.5 ns | 27.9 ns | 70.6 ns | 32.2 ns | **generic** (2.53x) | compiled |
| dot | contig | f32 | 256 | 256 | 73.4 ns | 36.8 ns | 73.6 ns | 41.9 ns | **generic** (2.00x) | compiled |
| axpySelf | contig | f32 | 64 | 64 | 25.1 ns | 22.2 ns | 25.7 ns | 28.8 ns | **generic** (1.13x) | **generic** (1.13x) |
| gemvNew | contig | f32 | 64 | 4096 | 958 ns | 564 ns | 962 ns | 602 ns | **generic** (1.70x) | compiled |
| gemm | contig | f32 | 16 | 4096 | 1.29 us | 873 ns | 1.34 us | 933 ns | **generic** (1.48x) | compiled |
| sum | strided | f32 | 1000 | 1000 | 341 ns | 263 ns | 341 ns | 268 ns | **generic** (1.30x) | compiled |
| sum | strided | f32 | 10000 | 10000 | 3.62 us | 2.45 us | 3.61 us | 2.45 us | **generic** (1.48x) | compiled |
| sum | strided | f32 | 100000 | 100000 | 36.2 us | 24.0 us | 36.3 us | 24.2 us | **generic** (1.51x) | compiled |
| sum | strided | f32 | 1000000 | 1000000 | 365 us | 241 us | 364 us | 244 us | **generic** (1.52x) | compiled |
| sum | strided | f32 | 10000000 | 10000000 | 3.65 ms | 2.61 ms | 3.66 ms | 3.19 ms | **generic** (1.40x) | **generic** (1.40x) |
| axpy | strided | f32 | 64 | 64 | 24.6 ns | 35.2 ns | 31.4 ns | 32.8 ns | **compiled** (1.43x) | **compiled** (1.43x) |
| axpy | strided | f32 | 256 | 256 | 97.4 ns | 73.8 ns | 109 ns | 79.1 ns | **generic** (1.32x) | compiled |
| axpySelf | strided | f32 | 256 | 256 | 95.5 ns | 69.1 ns | 107 ns | 74.0 ns | **generic** (1.38x) | compiled |
| scal | strided | f32 | 256 | 256 | 91.1 ns | 41.3 ns | 85.7 ns | 46.1 ns | **generic** (2.21x) | compiled |
| mul | strided | f32 | 1000 | 1000 | 280 ns | 234 ns | 294 ns | 239 ns | **generic** (1.19x) | compiled |
| mul | strided | f32 | 10000 | 10000 | 2.94 us | 2.06 us | 2.94 us | 2.06 us | **generic** (1.43x) | compiled |
| mul | strided | f32 | 100000 | 100000 | 30.0 us | 20.6 us | 30.8 us | 20.6 us | **generic** (1.46x) | compiled |
| mul | strided | f32 | 1000000 | 1000000 | 300 us | 207 us | 303 us | 208 us | **generic** (1.45x) | compiled |
| mul | strided | f32 | 10000000 | 10000000 | 4.69 ms | 3.84 ms | 4.60 ms | 2.89 ms | **generic** (1.22x) | compiled |
| gemv | strided | f32 | 288 | 82944 | 24.2 us | 4.79 us | 24.3 us | 4.92 us | **generic** (5.06x) | compiled |
| gemvNew | strided | f32 | 288 | 82944 | 24.2 us | 4.31 us | 24.3 us | 4.27 us | **generic** (5.61x) | compiled |
| sum | colmajor | f32 | 1000 | 1000 | 797 ns | 392 ns | 825 ns | 424 ns | **generic** (2.03x) | compiled |
| dot | colmajor | f32 | 1000 | 1000 | 815 ns | 622 ns | 836 ns | 834 ns | **generic** (1.31x) | **generic** (1.31x) |
| axpy | colmajor | f32 | 100000 | 100000 | 63.5 us | 53.3 us | 59.8 us | 60.1 us | **generic** (1.19x) | **generic** (1.19x) |
| axpy | colmajor | f32 | 1000000 | 1000000 | 602 us | 518 us | 624 us | 610 us | **generic** (1.16x) | **generic** (1.16x) |
| axpy | colmajor | f32 | 10000000 | 10000000 | 5.96 ms | 5.06 ms | 5.96 ms | 5.93 ms | **generic** (1.18x) | **generic** (1.18x) |
| axpySelf | colmajor | f32 | 10000 | 10000 | 6.53 us | 5.53 us | 6.52 us | 6.53 us | **generic** (1.18x) | **generic** (1.18x) |
| axpySelf | colmajor | f32 | 100000 | 100000 | 65.9 us | 52.6 us | 65.8 us | 65.3 us | **generic** (1.25x) | **generic** (1.25x) |
| axpySelf | colmajor | f32 | 1000000 | 1000000 | 664 us | 511 us | 655 us | 654 us | **generic** (1.30x) | **generic** (1.30x) |
| axpySelf | colmajor | f32 | 10000000 | 10000000 | 6.56 ms | 5.02 ms | 6.49 ms | 6.51 ms | **generic** (1.31x) | **generic** (1.31x) |
| scal | colmajor | f32 | 10000 | 10000 | 4.11 us | 3.34 us | 4.13 us | 3.48 us | **generic** (1.23x) | compiled |
| scal | colmajor | f32 | 100000 | 100000 | 39.0 us | 31.0 us | 43.2 us | 31.0 us | **generic** (1.26x) | compiled |
| scal | colmajor | f32 | 1000000 | 1000000 | 427 us | 309 us | 435 us | 320 us | **generic** (1.38x) | compiled |
| scal | colmajor | f32 | 10000000 | 10000000 | 4.09 ms | 2.99 ms | 3.97 ms | 3.09 ms | **generic** (1.37x) | compiled |
| gemv | colmajor | f32 | 288 | 82944 | 24.5 us | 5.73 us | 24.5 us | 6.33 us | **generic** (4.27x) | compiled |
| gemvNew | colmajor | f32 | 64 | 4096 | 961 ns | 580 ns | 966 ns | 977 ns | **generic** (1.66x) | **generic** (1.66x) |
| gemvNew | colmajor | f32 | 288 | 82944 | 24.6 us | 5.28 us | 24.5 us | 6.41 us | **generic** (4.65x) | compiled |
| sum | contig | f64 | 256 | 256 | 69.9 ns | 29.0 ns | 70.3 ns | 33.5 ns | **generic** (2.41x) | compiled |
| dot | contig | f64 | 256 | 256 | 76.7 ns | 39.9 ns | 73.3 ns | 44.7 ns | **generic** (1.92x) | compiled |
| scal | contig | f64 | 64 | 64 | 22.2 ns | 16.1 ns | 17.4 ns | 20.8 ns | compiled | **generic** (1.38x) |
| gemvNew | contig | f64 | 64 | 4096 | 964 ns | 627 ns | 962 ns | 685 ns | **generic** (1.54x) | compiled |
| gemm | contig | f64 | 16 | 4096 | 1.30 us | 914 ns | 1.29 us | 930 ns | **generic** (1.42x) | compiled |
| sum | strided | f64 | 1000 | 1000 | 339 ns | 267 ns | 341 ns | 276 ns | **generic** (1.27x) | compiled |
| sum | strided | f64 | 10000 | 10000 | 3.61 us | 2.67 us | 3.61 us | 2.69 us | **generic** (1.35x) | compiled |
| sum | strided | f64 | 100000 | 100000 | 36.2 us | 26.5 us | 36.5 us | 28.8 us | **generic** (1.37x) | compiled |
| sum | strided | f64 | 1000000 | 1000000 | 366 us | 266 us | 365 us | 269 us | **generic** (1.38x) | compiled |
| sum | strided | f64 | 10000000 | 10000000 | 4.07 ms | 7.07 ms | 4.09 ms | 7.37 ms | generic | **compiled** (1.74x) |
| axpy | strided | f64 | 64 | 64 | 24.8 ns | 34.5 ns | 31.4 ns | 33.0 ns | **compiled** (1.39x) | **compiled** (1.39x) |
| axpy | strided | f64 | 256 | 256 | 101 ns | 73.7 ns | 109 ns | 78.9 ns | **generic** (1.37x) | compiled |
| axpySelf | strided | f64 | 256 | 256 | 94.3 ns | 68.9 ns | 104 ns | 73.7 ns | **generic** (1.37x) | compiled |
| scal | strided | f64 | 256 | 256 | 91.3 ns | 41.1 ns | 80.4 ns | 46.1 ns | **generic** (2.22x) | compiled |
| mul | strided | f64 | 1000 | 1000 | 293 ns | 236 ns | 287 ns | 244 ns | **generic** (1.24x) | compiled |
| mul | strided | f64 | 10000 | 10000 | 3.07 us | 2.14 us | 3.07 us | 2.14 us | **generic** (1.44x) | compiled |
| mul | strided | f64 | 100000 | 100000 | 32.2 us | 23.7 us | 31.9 us | 23.9 us | **generic** (1.36x) | compiled |
| mul | strided | f64 | 1000000 | 1000000 | 326 us | 221 us | 326 us | 249 us | **generic** (1.48x) | compiled |
| gemv | strided | f64 | 288 | 82944 | 24.8 us | 7.98 us | 25.0 us | 7.91 us | **generic** (3.11x) | compiled |
| gemvNew | strided | f64 | 288 | 82944 | 24.6 us | 7.38 us | 24.8 us | 7.52 us | **generic** (3.34x) | compiled |
| sum | colmajor | f64 | 1000 | 1000 | 799 ns | 412 ns | 823 ns | 442 ns | **generic** (1.94x) | compiled |
| dot | colmajor | f64 | 1000 | 1000 | 816 ns | 610 ns | 842 ns | 835 ns | **generic** (1.34x) | **generic** (1.34x) |
| axpy | colmajor | f64 | 100000 | 100000 | 61.7 us | 53.5 us | 62.4 us | 62.0 us | **generic** (1.15x) | **generic** (1.15x) |
| axpy | colmajor | f64 | 1000000 | 1000000 | 633 us | 568 us | 635 us | 755 us | **generic** (1.11x) | **generic** (1.11x) |
| axpy | colmajor | f64 | 10000000 | 10000000 | 6.46 ms | 5.78 ms | 6.42 ms | 6.46 ms | **generic** (1.12x) | **generic** (1.12x) |
| axpySelf | colmajor | f64 | 10000 | 10000 | 6.84 us | 5.45 us | 6.72 us | 6.70 us | **generic** (1.26x) | **generic** (1.26x) |
| axpySelf | colmajor | f64 | 100000 | 100000 | 67.4 us | 51.0 us | 69.7 us | 68.3 us | **generic** (1.32x) | **generic** (1.32x) |
| axpySelf | colmajor | f64 | 1000000 | 1000000 | 675 us | 509 us | 678 us | 676 us | **generic** (1.33x) | **generic** (1.33x) |
| axpySelf | colmajor | f64 | 10000000 | 10000000 | 6.99 ms | 6.10 ms | 7.82 ms | 7.91 ms | **generic** (1.15x) | **generic** (1.15x) |
| scal | colmajor | f64 | 100000 | 100000 | 40.9 us | 35.1 us | 41.0 us | 35.7 us | **generic** (1.16x) | compiled |
| scal | colmajor | f64 | 1000000 | 1000000 | 416 us | 341 us | 444 us | 354 us | **generic** (1.22x) | compiled |
| scal | colmajor | f64 | 10000000 | 10000000 | 4.16 ms | 3.41 ms | 4.39 ms | 3.43 ms | **generic** (1.22x) | compiled |
| gemv | colmajor | f64 | 288 | 82944 | 34.2 us | 9.93 us | 34.5 us | 9.07 us | **generic** (3.44x) | compiled |
| gemvNew | colmajor | f64 | 64 | 4096 | 962 ns | 707 ns | 966 ns | 969 ns | **generic** (1.36x) | **generic** (1.36x) |
| gemvNew | colmajor | f64 | 288 | 82944 | 33.6 us | 8.40 us | 34.6 us | 8.61 us | **generic** (4.00x) | compiled |

## Against OpenBLAS (one thread)

`ours` is the tuned `auto` (the default `auto` where there is no tuned row); `ours / blas` above 1 means
OpenBLAS is faster. The largest two sizes of every operation, and `gemm` at every size.

| op | layout | prec | n | ours | openblas | ours / blas |
|---|---|---|---:|---:|---:|---:|
| dot | contig | f32 | 1000000 | 58.1 us | 56.7 us | 1.02 |
| dot | contig | f32 | 10000000 | 571 us | 664 us | 0.86 |
| axpy | contig | f32 | 1000000 | 57.2 us | 58.6 us | 0.98 |
| axpy | contig | f32 | 10000000 | 520 us | 723 us | 0.72 |
| axpySelf | contig | f32 | 1000000 | 61.0 us | 55.3 us | 1.10 |
| axpySelf | contig | f32 | 10000000 | 516 us | 718 us | 0.72 |
| scal | contig | f32 | 1000000 | 29.4 us | 30.9 us | 0.95 |
| scal | contig | f32 | 10000000 | 287 us | 361 us | 0.80 |
| gemv | contig | f32 | 1000 | 37.2 us | 32.1 us | 1.16 |
| gemv | contig | f32 | 2000 | 151 us | 120 us | 1.26 |
| gemvNew | contig | f32 | 1000 | 38.1 us | 31.9 us | 1.19 |
| gemvNew | contig | f32 | 2000 | 153 us | 133 us | 1.16 |
| ger | contig | f32 | 1000 | 41.7 us | 43.1 us | 0.97 |
| ger | contig | f32 | 2000 | 157 us | 173 us | 0.91 |
| gemm | contig | f32 | 4 | 43.5 ns | 21.1 ns | 2.06 |
| gemm | contig | f32 | 16 | 933 ns | 58.5 ns | 15.95 |
| gemm | contig | f32 | 64 | 4.59 us | 1.66 us | 2.76 |
| gemm | contig | f32 | 288 | 159 us | 164 us | 0.97 |
| gemm | contig | f32 | 1000 | 6.60 ms | 6.64 ms | 0.99 |
| gemm | contig | f32 | 2000 | 52.0 ms | 52.4 ms | 0.99 |
| gemmNew | contig | f32 | 4 | 123 ns | 13.8 ns | 8.94 |
| gemmNew | contig | f32 | 16 | 367 ns | 53.3 ns | 6.88 |
| gemmNew | contig | f32 | 64 | 3.90 us | 1.65 us | 2.37 |
| gemmNew | contig | f32 | 288 | 154 us | 162 us | 0.96 |
| gemmNew | contig | f32 | 1000 | 6.53 ms | 6.61 ms | 0.99 |
| gemmNew | contig | f32 | 2000 | 51.9 ms | 52.4 ms | 0.99 |
| dot | strided | f32 | 1000000 | 372 us | 227 us | 1.64 |
| dot | strided | f32 | 10000000 | 4.26 ms | 2.80 ms | 1.52 |
| axpy | strided | f32 | 1000000 | 211 us | 213 us | 0.99 |
| axpy | strided | f32 | 10000000 | 3.26 ms | 3.43 ms | 0.95 |
| axpySelf | strided | f32 | 1000000 | 219 us | 212 us | 1.03 |
| axpySelf | strided | f32 | 10000000 | 3.12 ms | 3.41 ms | 0.92 |
| scal | strided | f32 | 1000000 | 111 us | 132 us | 0.84 |
| scal | strided | f32 | 10000000 | 1.11 ms | 1.49 ms | 0.74 |
| gemv | strided | f32 | 1000 | 45.8 us | 35.9 us | 1.28 |
| gemv | strided | f32 | 2000 | 170 us | 136 us | 1.24 |
| gemvNew | strided | f32 | 1000 | 45.4 us | 35.4 us | 1.28 |
| gemvNew | strided | f32 | 2000 | 169 us | 136 us | 1.24 |
| ger | strided | f32 | 1000 | 211 us | 39.4 us | 5.35 |
| ger | strided | f32 | 2000 | 830 us | 151 us | 5.48 |
| gemm | strided | f32 | 4 | 44.0 ns | 21.1 ns | 2.08 |
| gemm | strided | f32 | 16 | 1.36 us | 58.5 ns | 23.16 |
| gemm | strided | f32 | 64 | 24.4 us | 1.72 us | 14.19 |
| gemm | strided | f32 | 288 | 563 us | 168 us | 3.35 |
| gemm | strided | f32 | 1000 | 11.4 ms | 6.64 ms | 1.72 |
| gemm | strided | f32 | 2000 | 72.2 ms | 52.9 ms | 1.37 |
| gemmNew | strided | f32 | 4 | 124 ns | 13.2 ns | 9.39 |
| gemmNew | strided | f32 | 16 | 1.44 us | 53.4 ns | 26.91 |
| gemmNew | strided | f32 | 64 | 23.0 us | 1.67 us | 13.82 |
| gemmNew | strided | f32 | 288 | 544 us | 166 us | 3.27 |
| gemmNew | strided | f32 | 1000 | 11.2 ms | 6.59 ms | 1.71 |
| gemmNew | strided | f32 | 2000 | 70.9 ms | 53.0 ms | 1.34 |
| dot | colmajor | f32 | 1000000 | 56.4 us | 54.9 us | 1.03 |
| dot | colmajor | f32 | 10000000 | 587 us | 779 us | 0.75 |
| axpy | colmajor | f32 | 1000000 | 610 us | 57.4 us | 10.64 |
| axpy | colmajor | f32 | 10000000 | 5.93 ms | 748 us | 7.93 |
| axpySelf | colmajor | f32 | 1000000 | 654 us | 51.2 us | 12.78 |
| axpySelf | colmajor | f32 | 10000000 | 6.51 ms | 797 us | 8.17 |
| scal | colmajor | f32 | 1000000 | 320 us | 30.8 us | 10.39 |
| scal | colmajor | f32 | 10000000 | 3.09 ms | 365 us | 8.45 |
| gemv | colmajor | f32 | 1000 | 74.4 us | 34.9 us | 2.13 |
| gemv | colmajor | f32 | 2000 | 285 us | 116 us | 2.46 |
| gemvNew | colmajor | f32 | 1000 | 71.1 us | 34.8 us | 2.05 |
| gemvNew | colmajor | f32 | 2000 | 280 us | 116 us | 2.42 |
| ger | colmajor | f32 | 1000 | 41.7 us | 40.1 us | 1.04 |
| ger | colmajor | f32 | 2000 | 159 us | 138 us | 1.15 |
| gemm | colmajor | f32 | 4 | 43.8 ns | 20.9 ns | 2.09 |
| gemm | colmajor | f32 | 16 | 1.37 us | 57.8 ns | 23.63 |
| gemm | colmajor | f32 | 64 | 24.7 us | 1.67 us | 14.79 |
| gemm | colmajor | f32 | 288 | 565 us | 163 us | 3.47 |
| gemm | colmajor | f32 | 1000 | 11.6 ms | 6.54 ms | 1.77 |
| gemm | colmajor | f32 | 2000 | 73.7 ms | 52.2 ms | 1.41 |
| gemmNew | colmajor | f32 | 4 | 124 ns | 29.8 ns | 4.16 |
| gemmNew | colmajor | f32 | 16 | 1.42 us | 55.2 ns | 25.81 |
| gemmNew | colmajor | f32 | 64 | 23.1 us | 1.70 us | 13.54 |
| gemmNew | colmajor | f32 | 288 | 543 us | 169 us | 3.20 |
| gemmNew | colmajor | f32 | 1000 | 11.2 ms | 6.61 ms | 1.69 |
| gemmNew | colmajor | f32 | 2000 | 70.5 ms | 52.8 ms | 1.33 |
| dot | contig | f64 | 1000000 | 122 us | 98.6 us | 1.24 |
| dot | contig | f64 | 10000000 | 1.68 ms | 2.23 ms | 0.75 |
| axpy | contig | f64 | 1000000 | 118 us | 102 us | 1.15 |
| axpy | contig | f64 | 10000000 | 2.46 ms | 3.10 ms | 0.79 |
| axpySelf | contig | f64 | 1000000 | 111 us | 105 us | 1.05 |
| axpySelf | contig | f64 | 10000000 | 2.57 ms | 3.08 ms | 0.84 |
| scal | contig | f64 | 1000000 | 58.0 us | 64.7 us | 0.90 |
| scal | contig | f64 | 10000000 | 575 us | 1.10 ms | 0.52 |
| gemv | contig | f64 | 1000 | 61.9 us | 69.7 us | 0.89 |
| gemv | contig | f64 | 2000 | 228 us | 309 us | 0.74 |
| gemvNew | contig | f64 | 1000 | 64.0 us | 69.4 us | 0.92 |
| gemvNew | contig | f64 | 2000 | 233 us | 306 us | 0.76 |
| ger | contig | f64 | 1000 | 79.9 us | 81.4 us | 0.98 |
| ger | contig | f64 | 2000 | 304 us | 382 us | 0.79 |
| gemm | contig | f64 | 4 | 43.2 ns | 21.0 ns | 2.06 |
| gemm | contig | f64 | 16 | 930 ns | 71.4 ns | 13.03 |
| gemm | contig | f64 | 64 | 7.40 us | 3.41 us | 2.17 |
| gemm | contig | f64 | 288 | 327 us | 397 us | 0.83 |
| gemm | contig | f64 | 1000 | 13.3 ms | 15.3 ms | 0.87 |
| gemm | contig | f64 | 2000 | 108 ms | 121 ms | 0.89 |
| gemmNew | contig | f64 | 4 | 123 ns | 14.0 ns | 8.74 |
| gemmNew | contig | f64 | 16 | 411 ns | 67.5 ns | 6.10 |
| gemmNew | contig | f64 | 64 | 6.50 us | 3.35 us | 1.94 |
| gemmNew | contig | f64 | 288 | 317 us | 397 us | 0.80 |
| gemmNew | contig | f64 | 1000 | 13.2 ms | 15.3 ms | 0.87 |
| gemmNew | contig | f64 | 2000 | 107 ms | 121 ms | 0.88 |
| dot | strided | f64 | 1000000 | 373 us | 270 us | 1.38 |
| dot | strided | f64 | 10000000 | 5.42 ms | 5.77 ms | 0.94 |
| axpy | strided | f64 | 1000000 | 257 us | 224 us | 1.15 |
| axpy | strided | f64 | 10000000 | 7.34 ms | 8.13 ms | 0.90 |
| axpySelf | strided | f64 | 1000000 | 258 us | 221 us | 1.17 |
| axpySelf | strided | f64 | 10000000 | 8.26 ms | 8.16 ms | 1.01 |
| scal | strided | f64 | 1000000 | 124 us | 152 us | 0.82 |
| scal | strided | f64 | 10000000 | 4.76 ms | 4.79 ms | 1.00 |
| gemv | strided | f64 | 1000 | 81.2 us | 68.9 us | 1.18 |
| gemv | strided | f64 | 2000 | 297 us | 317 us | 0.94 |
| gemvNew | strided | f64 | 1000 | 79.6 us | 68.8 us | 1.16 |
| gemvNew | strided | f64 | 2000 | 296 us | 316 us | 0.94 |
| ger | strided | f64 | 1000 | 217 us | 71.4 us | 3.04 |
| ger | strided | f64 | 2000 | 853 us | 408 us | 2.09 |
| gemm | strided | f64 | 4 | 43.3 ns | 14.1 ns | 3.08 |
| gemm | strided | f64 | 16 | 1.32 us | 81.3 ns | 16.26 |
| gemm | strided | f64 | 64 | 26.2 us | 4.81 us | 5.44 |
| gemm | strided | f64 | 288 | 732 us | 397 us | 1.84 |
| gemm | strided | f64 | 1000 | 18.2 ms | 15.3 ms | 1.19 |
| gemm | strided | f64 | 2000 | 129 ms | 121 ms | 1.07 |
| gemmNew | strided | f64 | 4 | 124 ns | 13.8 ns | 9.05 |
| gemmNew | strided | f64 | 16 | 1.41 us | 71.7 ns | 19.71 |
| gemmNew | strided | f64 | 64 | 25.1 us | 4.69 us | 5.35 |
| gemmNew | strided | f64 | 288 | 714 us | 393 us | 1.82 |
| gemmNew | strided | f64 | 1000 | 18.0 ms | 15.3 ms | 1.18 |
| gemmNew | strided | f64 | 2000 | 127 ms | 120 ms | 1.06 |
| dot | colmajor | f64 | 1000000 | 99.6 us | 97.1 us | 1.03 |
| dot | colmajor | f64 | 10000000 | 1.63 ms | 2.18 ms | 0.75 |
| axpy | colmajor | f64 | 1000000 | 755 us | 101 us | 7.44 |
| axpy | colmajor | f64 | 10000000 | 6.46 ms | 3.09 ms | 2.09 |
| axpySelf | colmajor | f64 | 1000000 | 676 us | 99.3 us | 6.81 |
| axpySelf | colmajor | f64 | 10000000 | 7.91 ms | 3.26 ms | 2.42 |
| scal | colmajor | f64 | 1000000 | 354 us | 64.2 us | 5.51 |
| scal | colmajor | f64 | 10000000 | 3.43 ms | 1.17 ms | 2.93 |
| gemv | colmajor | f64 | 1000 | 127 us | 69.5 us | 1.82 |
| gemv | colmajor | f64 | 2000 | 547 us | 278 us | 1.97 |
| gemvNew | colmajor | f64 | 1000 | 127 us | 69.6 us | 1.82 |
| gemvNew | colmajor | f64 | 2000 | 551 us | 278 us | 1.98 |
| ger | colmajor | f64 | 1000 | 80.7 us | 70.0 us | 1.15 |
| ger | colmajor | f64 | 2000 | 307 us | 317 us | 0.97 |
| gemm | colmajor | f64 | 4 | 43.5 ns | 20.6 ns | 2.11 |
| gemm | colmajor | f64 | 16 | 1.32 us | 70.3 ns | 18.81 |
| gemm | colmajor | f64 | 64 | 26.7 us | 3.40 us | 7.85 |
| gemm | colmajor | f64 | 288 | 751 us | 391 us | 1.92 |
| gemm | colmajor | f64 | 1000 | 18.5 ms | 15.1 ms | 1.22 |
| gemm | colmajor | f64 | 2000 | 134 ms | 120 ms | 1.12 |
| gemmNew | colmajor | f64 | 4 | 125 ns | 16.3 ns | 7.64 |
| gemmNew | colmajor | f64 | 16 | 1.41 us | 72.8 ns | 19.36 |
| gemmNew | colmajor | f64 | 64 | 24.8 us | 3.49 us | 7.11 |
| gemmNew | colmajor | f64 | 288 | 709 us | 400 us | 1.77 |
| gemmNew | colmajor | f64 | 1000 | 17.9 ms | 15.3 ms | 1.17 |
| gemmNew | colmajor | f64 | 2000 | 128 ms | 122 ms | 1.05 |

## Kernel problems (what no table fixes)

Found automatically; `Benchmarks/Tuning/README.md` says what each kind means for the kernels. `ours` is the
faster of `generic` and `compiled`.

### Far from OpenBLAS (ours more than 1.5 times its time)

For the vector operations of `colmajor` OpenBLAS runs the contiguous vector (to BLAS the shape `(n/4, 4)`
read column-major is the same entries in another order): the gap is what reading the layout costs.

| op | layout | prec | n | ours | openblas | ours / blas |
|---|---|---|---:|---:|---:|---:|
| scal | contig | f32 | 10000 | 230 ns | 132 ns | 1.74 |
| scal | contig | f32 | 100000 | 2.73 us | 1.70 us | 1.61 |
| gemv | contig | f32 | 288 | 3.67 us | 2.28 us | 1.61 |
| gemm | contig | f32 | 64 | 4.47 us | 1.66 us | 2.69 |
| gemmNew | contig | f32 | 64 | 3.65 us | 1.65 us | 2.21 |
| dot | strided | f32 | 10000 | 3.64 us | 2.12 us | 1.72 |
| dot | strided | f32 | 100000 | 36.5 us | 21.9 us | 1.67 |
| dot | strided | f32 | 1000000 | 370 us | 227 us | 1.63 |
| gemv | strided | f32 | 288 | 4.79 us | 2.57 us | 1.86 |
| gemvNew | strided | f32 | 288 | 4.31 us | 2.48 us | 1.74 |
| ger | strided | f32 | 288 | 18.0 us | 3.42 us | 5.26 |
| ger | strided | f32 | 1000 | 213 us | 39.4 us | 5.39 |
| ger | strided | f32 | 2000 | 838 us | 151 us | 5.54 |
| gemm | strided | f32 | 64 | 24.3 us | 1.72 us | 14.13 |
| gemm | strided | f32 | 288 | 559 us | 168 us | 3.33 |
| gemm | strided | f32 | 1000 | 11.4 ms | 6.64 ms | 1.71 |
| gemmNew | strided | f32 | 64 | 23.2 us | 1.67 us | 13.93 |
| gemmNew | strided | f32 | 288 | 543 us | 166 us | 3.26 |
| gemmNew | strided | f32 | 1000 | 11.2 ms | 6.59 ms | 1.69 |
| dot | colmajor (BLAS: contiguous) | f32 | 10000 | 1.08 us | 344 ns | 3.14 |
| axpy | colmajor (BLAS: contiguous) | f32 | 10000 | 5.57 us | 370 ns | 15.05 |
| axpy | colmajor (BLAS: contiguous) | f32 | 100000 | 53.3 us | 3.95 us | 13.49 |
| axpy | colmajor (BLAS: contiguous) | f32 | 1000000 | 518 us | 57.4 us | 9.02 |
| axpy | colmajor (BLAS: contiguous) | f32 | 10000000 | 5.06 ms | 748 us | 6.77 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 10000 | 5.53 us | 343 ns | 16.13 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 100000 | 52.6 us | 3.62 us | 14.51 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 1000000 | 511 us | 51.2 us | 9.98 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 10000000 | 5.02 ms | 797 us | 6.30 |
| scal | colmajor (BLAS: contiguous) | f32 | 10000 | 3.34 us | 130 ns | 25.61 |
| scal | colmajor (BLAS: contiguous) | f32 | 100000 | 31.0 us | 1.69 us | 18.27 |
| scal | colmajor (BLAS: contiguous) | f32 | 1000000 | 309 us | 30.8 us | 10.03 |
| scal | colmajor (BLAS: contiguous) | f32 | 10000000 | 2.99 ms | 365 us | 8.17 |
| gemv | colmajor | f32 | 288 | 5.73 us | 2.03 us | 2.83 |
| gemv | colmajor | f32 | 1000 | 71.6 us | 34.9 us | 2.05 |
| gemv | colmajor | f32 | 2000 | 272 us | 116 us | 2.35 |
| gemvNew | colmajor | f32 | 288 | 5.28 us | 2.03 us | 2.60 |
| gemvNew | colmajor | f32 | 1000 | 70.0 us | 34.8 us | 2.01 |
| gemvNew | colmajor | f32 | 2000 | 273 us | 116 us | 2.35 |
| gemm | colmajor | f32 | 64 | 24.3 us | 1.67 us | 14.56 |
| gemm | colmajor | f32 | 288 | 561 us | 163 us | 3.44 |
| gemm | colmajor | f32 | 1000 | 11.6 ms | 6.54 ms | 1.77 |
| gemmNew | colmajor | f32 | 64 | 23.1 us | 1.70 us | 13.55 |
| gemmNew | colmajor | f32 | 288 | 542 us | 169 us | 3.20 |
| gemmNew | colmajor | f32 | 1000 | 11.1 ms | 6.61 ms | 1.68 |
| scal | contig | f64 | 10000 | 567 ns | 364 ns | 1.56 |
| gemm | contig | f64 | 64 | 7.04 us | 3.41 us | 2.06 |
| gemmNew | contig | f64 | 64 | 6.17 us | 3.35 us | 1.84 |
| dot | strided | f64 | 10000 | 3.65 us | 1.89 us | 1.93 |
| dot | strided | f64 | 100000 | 37.8 us | 24.7 us | 1.53 |
| gemv | strided | f64 | 288 | 7.98 us | 4.42 us | 1.81 |
| gemvNew | strided | f64 | 288 | 7.38 us | 4.34 us | 1.70 |
| ger | strided | f64 | 288 | 18.8 us | 4.97 us | 3.79 |
| ger | strided | f64 | 1000 | 218 us | 71.4 us | 3.06 |
| ger | strided | f64 | 2000 | 867 us | 408 us | 2.13 |
| gemm | strided | f64 | 64 | 25.9 us | 4.81 us | 5.39 |
| gemm | strided | f64 | 288 | 723 us | 397 us | 1.82 |
| gemmNew | strided | f64 | 64 | 24.8 us | 4.69 us | 5.28 |
| gemmNew | strided | f64 | 288 | 707 us | 393 us | 1.80 |
| dot | colmajor (BLAS: contiguous) | f64 | 10000 | 1.21 us | 663 ns | 1.83 |
| axpy | colmajor (BLAS: contiguous) | f64 | 10000 | 5.72 us | 722 ns | 7.93 |
| axpy | colmajor (BLAS: contiguous) | f64 | 100000 | 53.5 us | 10.5 us | 5.09 |
| axpy | colmajor (BLAS: contiguous) | f64 | 1000000 | 568 us | 101 us | 5.60 |
| axpy | colmajor (BLAS: contiguous) | f64 | 10000000 | 5.78 ms | 3.09 ms | 1.87 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 10000 | 5.45 us | 663 ns | 8.22 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 100000 | 51.0 us | 9.99 us | 5.11 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 1000000 | 509 us | 99.3 us | 5.13 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 10000000 | 6.10 ms | 3.26 ms | 1.87 |
| scal | colmajor (BLAS: contiguous) | f64 | 10000 | 3.75 us | 359 ns | 10.46 |
| scal | colmajor (BLAS: contiguous) | f64 | 100000 | 35.1 us | 4.33 us | 8.10 |
| scal | colmajor (BLAS: contiguous) | f64 | 1000000 | 341 us | 64.2 us | 5.32 |
| scal | colmajor (BLAS: contiguous) | f64 | 10000000 | 3.41 ms | 1.17 ms | 2.92 |
| gemv | colmajor | f64 | 288 | 9.93 us | 3.96 us | 2.51 |
| gemv | colmajor | f64 | 1000 | 131 us | 69.5 us | 1.89 |
| gemv | colmajor | f64 | 2000 | 566 us | 278 us | 2.04 |
| gemvNew | colmajor | f64 | 288 | 8.40 us | 3.95 us | 2.13 |
| gemvNew | colmajor | f64 | 1000 | 127 us | 69.6 us | 1.82 |
| gemvNew | colmajor | f64 | 2000 | 550 us | 278 us | 1.98 |
| gemm | colmajor | f64 | 64 | 26.6 us | 3.40 us | 7.81 |
| gemm | colmajor | f64 | 288 | 743 us | 391 us | 1.90 |
| gemmNew | colmajor | f64 | 64 | 25.1 us | 3.49 us | 7.18 |
| gemmNew | colmajor | f64 | 288 | 706 us | 400 us | 1.77 |

### Matrix products: GFLOP/s by size (a drop at the large sizes: no blocking for the caches)

`2 n^3 / time`; `gemm` with `beta`, `gemmNew` fresh. ours = the faster of the two implementations.

| op | layout | prec | n=4 | n=16 | n=64 | n=288 | n=1000 | n=2000 |
|---|---|---|---:|---:|---:|---:|---:|---:|
| gemm | contig | f32 | 3.0 | 9.4 | 117.3 | 203.4 | 303.6 | 307.0 |
| gemm (openblas) | contig | f32 | 6.1 | 140.0 | 315.1 | 292.0 | 301.2 | 305.1 |
| gemm | contig | f64 | 3.0 | 9.0 | 74.5 | 101.4 | 150.2 | 148.7 |
| gemm (openblas) | contig | f64 | 6.1 | 114.8 | 153.6 | 120.4 | 130.8 | 132.6 |
| gemm | strided | f32 | 3.0 | 6.3 | 21.6 | 85.5 | 175.7 | 222.1 |
| gemm (openblas) | strided | f32 | 6.1 | 139.9 | 304.9 | 284.3 | 301.0 | 302.6 |
| gemm | strided | f64 | 3.0 | 6.3 | 20.2 | 66.1 | 110.3 | 125.1 |
| gemm (openblas) | strided | f64 | 9.1 | 100.8 | 109.0 | 120.4 | 131.1 | 132.7 |
| gemm | colmajor | f32 | 3.0 | 6.3 | 21.6 | 85.2 | 172.6 | 219.6 |
| gemm (openblas) | colmajor | f32 | 6.1 | 141.7 | 313.9 | 293.5 | 305.6 | 306.7 |
| gemm | colmajor | f64 | 3.0 | 6.3 | 19.7 | 64.3 | 108.7 | 121.3 |
| gemm (openblas) | colmajor | f64 | 6.2 | 116.5 | 154.1 | 122.1 | 132.0 | 133.6 |
| gemmNew | contig | f32 | 1.1 | 23.6 | 143.6 | 208.3 | 301.0 | 306.5 |
| gemmNew (openblas) | contig | f32 | 9.3 | 153.7 | 318.2 | 295.7 | 302.7 | 305.1 |
| gemmNew | contig | f64 | 1.1 | 21.3 | 85.0 | 104.2 | 151.7 | 149.8 |
| gemmNew (openblas) | contig | f64 | 9.1 | 121.4 | 156.6 | 120.3 | 130.6 | 132.1 |
| gemmNew | strided | f32 | 1.1 | 5.8 | 22.6 | 88.1 | 179.4 | 226.8 |
| gemmNew (openblas) | strided | f32 | 9.7 | 153.3 | 314.3 | 287.0 | 303.6 | 302.1 |
| gemmNew | strided | f64 | 1.1 | 5.8 | 21.2 | 67.6 | 110.3 | 126.8 |
| gemmNew (openblas) | strided | f64 | 9.3 | 114.2 | 111.8 | 121.5 | 130.8 | 133.4 |
| gemmNew | colmajor | f32 | 1.1 | 5.8 | 22.7 | 88.2 | 179.7 | 226.3 |
| gemmNew (openblas) | colmajor | f32 | 4.3 | 148.5 | 307.6 | 281.9 | 302.5 | 303.0 |
| gemmNew | colmajor | f64 | 1.1 | 5.9 | 20.9 | 67.7 | 111.3 | 124.3 |
| gemmNew (openblas) | colmajor | f64 | 7.8 | 112.6 | 150.2 | 119.5 | 130.4 | 131.6 |

### The compiled kernel slower than the generic loop at a large size

A kernel that loses to NumLean's own loops where the work is large: a problem of the kernel or of its
launch (a gather, a walk by strides), not of a threshold.

| op | layout | prec | n | generic | compiled | compiled / generic |
|---|---|---|---:|---:|---:|---:|
| dot | strided | f32 | 10000 | 3.64 us | 4.69 us | 1.29 |
| dot | strided | f32 | 100000 | 36.5 us | 46.6 us | 1.28 |
| dot | strided | f32 | 1000000 | 370 us | 471 us | 1.27 |
| dot | strided | f32 | 10000000 | 4.19 ms | 6.71 ms | 1.60 |
| mul | colmajor | f32 | 10000 | 4.84 us | 5.59 us | 1.16 |
| mul | colmajor | f32 | 1000000 | 490 us | 540 us | 1.10 |
| sum | strided | f64 | 10000000 | 4.07 ms | 7.07 ms | 1.74 |
| dot | strided | f64 | 10000 | 3.65 us | 4.99 us | 1.37 |
| dot | strided | f64 | 100000 | 37.8 us | 50.0 us | 1.32 |
| dot | strided | f64 | 1000000 | 375 us | 507 us | 1.35 |
| dot | strided | f64 | 10000000 | 5.51 ms | 9.71 ms | 1.76 |

### Dispatch overhead at a large size

`auto` more than 25% slower than the implementation it chose where the call is large: the cost of the
dispatch (the class of the layouts, the look-up) should vanish there. `auto` is measured in another pass
than `generic` and `compiled`, so differences up to the run-to-run noise of the machine (10-20% on a laptop)
are not findings. Tuned table where measured.

| op | layout | prec | n | chosen | auto | auto / chosen |
|---|---|---|---:|---|---:|---:|

## Every row

| op | layout | prec | n | generic | compiled | auto (default) | auto (tuned) | openblas |
|---|---|---|---:|---:|---:|---:|---:|---:|
| sum | contig | f32 | 1 | 2.17 ns | 206 ns | 2.26 ns | 2.25 ns | - |
| sum | contig | f32 | 4 | 2.20 ns | 25.3 ns | 2.45 ns | 2.44 ns | - |
| sum | contig | f32 | 16 | 2.54 ns | 25.5 ns | 3.28 ns | 3.35 ns | - |
| sum | contig | f32 | 64 | 10.3 ns | 26.5 ns | 10.3 ns | 10.2 ns | - |
| sum | contig | f32 | 256 | 70.5 ns | 27.9 ns | 70.6 ns | 32.2 ns | - |
| sum | contig | f32 | 1000 | 340 ns | 41.7 ns | 47.4 ns | 47.5 ns | - |
| sum | contig | f32 | 10000 | 3.61 us | 247 ns | 254 ns | 253 ns | - |
| sum | contig | f32 | 100000 | 36.6 us | 2.35 us | 2.36 us | 2.34 us | - |
| sum | contig | f32 | 1000000 | 370 us | 24.9 us | 25.1 us | 25.0 us | - |
| sum | contig | f32 | 10000000 | 3.64 ms | 251 us | 251 us | 250 us | - |
| dot | contig | f32 | 1 | 2.20 ns | 310 ns | 2.31 ns | 2.29 ns | 2.26 ns |
| dot | contig | f32 | 4 | 2.22 ns | 30.4 ns | 2.65 ns | 2.51 ns | 2.81 ns |
| dot | contig | f32 | 16 | 4.24 ns | 30.1 ns | 5.46 ns | 5.45 ns | 4.70 ns |
| dot | contig | f32 | 64 | 14.3 ns | 30.6 ns | 14.7 ns | 14.7 ns | 4.19 ns |
| dot | contig | f32 | 256 | 73.4 ns | 36.8 ns | 73.6 ns | 41.9 ns | 9.33 ns |
| dot | contig | f32 | 1000 | 346 ns | 70.3 ns | 75.1 ns | 74.7 ns | 21.2 ns |
| dot | contig | f32 | 10000 | 3.65 us | 510 ns | 516 ns | 517 ns | 347 ns |
| dot | contig | f32 | 100000 | 37.2 us | 4.64 us | 4.64 us | 4.67 us | 3.81 us |
| dot | contig | f32 | 1000000 | 367 us | 57.3 us | 57.3 us | 58.1 us | 56.7 us |
| dot | contig | f32 | 10000000 | 3.77 ms | 588 us | 588 us | 571 us | 664 us |
| axpy | contig | f32 | 1 | 2.19 ns | 296 ns | 2.48 ns | 2.55 ns | 3.56 ns |
| axpy | contig | f32 | 4 | 2.53 ns | 22.7 ns | 3.32 ns | 3.46 ns | 4.00 ns |
| axpy | contig | f32 | 16 | 7.82 ns | 25.1 ns | 8.57 ns | 8.60 ns | 7.57 ns |
| axpy | contig | f32 | 64 | 25.0 ns | 23.5 ns | 25.6 ns | 28.7 ns | 4.72 ns |
| axpy | contig | f32 | 256 | 100 ns | 28.2 ns | 32.4 ns | 32.6 ns | 11.2 ns |
| axpy | contig | f32 | 1000 | 375 ns | 47.8 ns | 50.8 ns | 50.7 ns | 23.4 ns |
| axpy | contig | f32 | 10000 | 3.72 us | 403 ns | 393 ns | 404 ns | 372 ns |
| axpy | contig | f32 | 100000 | 37.4 us | 3.56 us | 3.56 us | 3.56 us | 3.83 us |
| axpy | contig | f32 | 1000000 | 396 us | 60.8 us | 60.9 us | 57.2 us | 58.6 us |
| axpy | contig | f32 | 10000000 | 4.06 ms | 546 us | 617 us | 520 us | 723 us |
| axpySelf | contig | f32 | 1 | 2.24 ns | 252 ns | 2.78 ns | 2.78 ns | 3.26 ns |
| axpySelf | contig | f32 | 4 | 2.87 ns | 21.4 ns | 3.64 ns | 3.58 ns | 4.17 ns |
| axpySelf | contig | f32 | 16 | 7.87 ns | 24.1 ns | 8.64 ns | 8.66 ns | 7.46 ns |
| axpySelf | contig | f32 | 64 | 25.1 ns | 22.2 ns | 25.7 ns | 28.8 ns | 4.27 ns |
| axpySelf | contig | f32 | 256 | 97.7 ns | 27.0 ns | 32.6 ns | 32.4 ns | 7.70 ns |
| axpySelf | contig | f32 | 1000 | 378 ns | 46.0 ns | 51.3 ns | 50.8 ns | 23.2 ns |
| axpySelf | contig | f32 | 10000 | 3.71 us | 389 ns | 395 ns | 413 ns | 346 ns |
| axpySelf | contig | f32 | 100000 | 37.5 us | 3.66 us | 3.67 us | 3.66 us | 4.24 us |
| axpySelf | contig | f32 | 1000000 | 370 us | 55.6 us | 55.8 us | 61.0 us | 55.3 us |
| axpySelf | contig | f32 | 10000000 | 3.72 ms | 679 us | 672 us | 516 us | 718 us |
| scal | contig | f32 | 1 | 2.19 ns | 188 ns | 2.29 ns | 2.29 ns | 3.39 ns |
| scal | contig | f32 | 4 | 2.25 ns | 13.4 ns | 3.15 ns | 3.14 ns | 4.10 ns |
| scal | contig | f32 | 16 | 4.97 ns | 14.0 ns | 6.09 ns | 5.93 ns | 4.40 ns |
| scal | contig | f32 | 64 | 16.1 ns | 14.8 ns | 17.7 ns | 19.6 ns | 4.71 ns |
| scal | contig | f32 | 256 | 72.3 ns | 18.8 ns | 23.1 ns | 23.2 ns | 8.46 ns |
| scal | contig | f32 | 1000 | 255 ns | 33.7 ns | 36.6 ns | 36.2 ns | 15.5 ns |
| scal | contig | f32 | 10000 | 2.57 us | 230 ns | 239 ns | 247 ns | 132 ns |
| scal | contig | f32 | 100000 | 26.5 us | 2.73 us | 2.73 us | 2.73 us | 1.70 us |
| scal | contig | f32 | 1000000 | 263 us | 29.6 us | 29.4 us | 29.4 us | 30.9 us |
| scal | contig | f32 | 10000000 | 2.66 ms | 289 us | 290 us | 287 us | 361 us |
| mul | contig | f32 | 1 | 2.19 ns | 294 ns | 2.35 ns | 2.34 ns | - |
| mul | contig | f32 | 4 | 2.23 ns | 22.6 ns | 3.05 ns | 3.17 ns | - |
| mul | contig | f32 | 16 | 5.53 ns | 22.0 ns | 6.83 ns | 6.79 ns | - |
| mul | contig | f32 | 64 | 20.2 ns | 23.8 ns | 20.3 ns | 20.0 ns | - |
| mul | contig | f32 | 256 | 78.9 ns | 29.6 ns | 34.2 ns | 34.5 ns | - |
| mul | contig | f32 | 1000 | 281 ns | 54.9 ns | 59.2 ns | 59.1 ns | - |
| mul | contig | f32 | 10000 | 2.88 us | 479 ns | 489 ns | 488 ns | - |
| mul | contig | f32 | 100000 | 28.9 us | 4.56 us | 4.57 us | 4.56 us | - |
| mul | contig | f32 | 1000000 | 296 us | 60.2 us | 60.3 us | 54.4 us | - |
| mul | contig | f32 | 10000000 | 3.25 ms | 633 us | 624 us | 696 us | - |
| gemv | contig | f32 | 4 | 12.5 ns | 722 ns | 12.5 ns | 12.5 ns | 11.7 ns |
| gemv | contig | f32 | 16 | 81.5 ns | 782 ns | 83.9 ns | 84.4 ns | 30.0 ns |
| gemv | contig | f32 | 64 | 937 ns | 967 ns | 938 ns | 1.00 us | 118 ns |
| gemv | contig | f32 | 288 | 24.2 us | 3.67 us | 3.74 us | 3.78 us | 2.28 us |
| gemv | contig | f32 | 1000 | 343 us | 38.5 us | 38.3 us | 37.2 us | 32.1 us |
| gemv | contig | f32 | 2000 | 1.41 ms | 150 us | 150 us | 151 us | 120 us |
| gemvNew | contig | f32 | 4 | 27.0 ns | 318 ns | 29.3 ns | 28.4 ns | 16.7 ns |
| gemvNew | contig | f32 | 16 | 100 ns | 379 ns | 103 ns | 102 ns | 30.5 ns |
| gemvNew | contig | f32 | 64 | 958 ns | 564 ns | 962 ns | 602 ns | 119 ns |
| gemvNew | contig | f32 | 288 | 24.1 us | 3.27 us | 3.30 us | 3.36 us | 2.28 us |
| gemvNew | contig | f32 | 1000 | 342 us | 38.2 us | 38.2 us | 38.1 us | 31.9 us |
| gemvNew | contig | f32 | 2000 | 1.41 ms | 151 us | 151 us | 153 us | 133 us |
| ger | contig | f32 | 4 | 15.9 ns | 42.0 ns | 14.0 ns | 16.3 ns | 15.5 ns |
| ger | contig | f32 | 16 | 128 ns | 61.7 ns | 63.3 ns | 75.2 ns | 97.4 ns |
| ger | contig | f32 | 64 | 1.58 us | 244 ns | 252 ns | 272 ns | 239 ns |
| ger | contig | f32 | 288 | 31.1 us | 3.56 us | 3.56 us | 3.56 us | 3.78 us |
| ger | contig | f32 | 1000 | 368 us | 41.6 us | 41.6 us | 41.7 us | 43.1 us |
| ger | contig | f32 | 2000 | 1.47 ms | 157 us | 157 us | 157 us | 173 us |
| gemm | contig | f32 | 4 | 42.5 ns | 762 ns | 44.3 ns | 43.5 ns | 21.1 ns |
| gemm | contig | f32 | 16 | 1.29 us | 873 ns | 1.34 us | 933 ns | 58.5 ns |
| gemm | contig | f32 | 64 | 61.4 us | 4.47 us | 3.86 us | 4.59 us | 1.66 us |
| gemm | contig | f32 | 288 | 7.31 ms | 235 us | 167 us | 159 us | 164 us |
| gemm | contig | f32 | 1000 | 402 ms | 6.59 ms | 6.58 ms | 6.60 ms | 6.64 ms |
| gemm | contig | f32 | 2000 | 3.19 s | 52.1 ms | 52.0 ms | 52.0 ms | 52.4 ms |
| gemmNew | contig | f32 | 4 | 120 ns | 230 ns | 125 ns | 123 ns | 13.8 ns |
| gemmNew | contig | f32 | 16 | 1.41 us | 347 ns | 354 ns | 367 ns | 53.3 ns |
| gemmNew | contig | f32 | 64 | 60.8 us | 3.65 us | 3.25 us | 3.90 us | 1.65 us |
| gemmNew | contig | f32 | 288 | 7.88 ms | 229 us | 162 us | 154 us | 162 us |
| gemmNew | contig | f32 | 1000 | 406 ms | 6.64 ms | 6.62 ms | 6.53 ms | 6.61 ms |
| gemmNew | contig | f32 | 2000 | 3.23 s | 52.2 ms | 52.0 ms | 51.9 ms | 52.4 ms |
| sum | strided | f32 | 1 | 2.22 ns | 212 ns | 2.33 ns | 2.25 ns | - |
| sum | strided | f32 | 4 | 2.22 ns | 25.8 ns | 2.50 ns | 2.48 ns | - |
| sum | strided | f32 | 16 | 2.54 ns | 28.2 ns | 3.46 ns | 3.54 ns | - |
| sum | strided | f32 | 64 | 10.2 ns | 40.4 ns | 10.3 ns | 10.2 ns | - |
| sum | strided | f32 | 256 | 70.3 ns | 86.9 ns | 70.3 ns | 70.3 ns | - |
| sum | strided | f32 | 1000 | 341 ns | 263 ns | 341 ns | 268 ns | - |
| sum | strided | f32 | 10000 | 3.62 us | 2.45 us | 3.61 us | 2.45 us | - |
| sum | strided | f32 | 100000 | 36.2 us | 24.0 us | 36.3 us | 24.2 us | - |
| sum | strided | f32 | 1000000 | 365 us | 241 us | 364 us | 244 us | - |
| sum | strided | f32 | 10000000 | 3.65 ms | 2.61 ms | 3.66 ms | 3.19 ms | - |
| dot | strided | f32 | 1 | 2.20 ns | 303 ns | 2.26 ns | 2.25 ns | 2.49 ns |
| dot | strided | f32 | 4 | 2.21 ns | 30.3 ns | 2.98 ns | 2.97 ns | 2.46 ns |
| dot | strided | f32 | 16 | 4.22 ns | 36.8 ns | 5.42 ns | 5.40 ns | 4.97 ns |
| dot | strided | f32 | 64 | 14.2 ns | 58.9 ns | 14.8 ns | 14.8 ns | 13.6 ns |
| dot | strided | f32 | 256 | 72.9 ns | 150 ns | 72.9 ns | 79.9 ns | 49.5 ns |
| dot | strided | f32 | 1000 | 346 ns | 503 ns | 357 ns | 353 ns | 198 ns |
| dot | strided | f32 | 10000 | 3.64 us | 4.69 us | 3.66 us | 3.63 us | 2.12 us |
| dot | strided | f32 | 100000 | 36.5 us | 46.6 us | 36.7 us | 36.5 us | 21.9 us |
| dot | strided | f32 | 1000000 | 370 us | 471 us | 370 us | 372 us | 227 us |
| dot | strided | f32 | 10000000 | 4.19 ms | 6.71 ms | 4.16 ms | 4.26 ms | 2.80 ms |
| axpy | strided | f32 | 1 | 2.21 ns | 300 ns | 2.66 ns | 2.67 ns | 3.86 ns |
| axpy | strided | f32 | 4 | 2.69 ns | 22.9 ns | 3.56 ns | 3.40 ns | 4.29 ns |
| axpy | strided | f32 | 16 | 6.84 ns | 25.2 ns | 9.46 ns | 9.44 ns | 6.54 ns |
| axpy | strided | f32 | 64 | 24.6 ns | 35.2 ns | 31.4 ns | 32.8 ns | 15.9 ns |
| axpy | strided | f32 | 256 | 97.4 ns | 73.8 ns | 109 ns | 79.1 ns | 53.3 ns |
| axpy | strided | f32 | 1000 | 363 ns | 240 ns | 246 ns | 248 ns | 203 ns |
| axpy | strided | f32 | 10000 | 3.72 us | 2.08 us | 2.09 us | 2.10 us | 2.01 us |
| axpy | strided | f32 | 100000 | 37.6 us | 20.8 us | 20.7 us | 20.8 us | 20.8 us |
| axpy | strided | f32 | 1000000 | 380 us | 213 us | 213 us | 211 us | 213 us |
| axpy | strided | f32 | 10000000 | 5.03 ms | 3.81 ms | 3.79 ms | 3.26 ms | 3.43 ms |
| axpySelf | strided | f32 | 1 | 2.25 ns | 253 ns | 2.78 ns | 2.81 ns | 3.59 ns |
| axpySelf | strided | f32 | 4 | 2.85 ns | 21.3 ns | 4.55 ns | 3.59 ns | 3.93 ns |
| axpySelf | strided | f32 | 16 | 7.92 ns | 24.2 ns | 8.71 ns | 8.74 ns | 6.58 ns |
| axpySelf | strided | f32 | 64 | 25.2 ns | 33.2 ns | 25.8 ns | 27.7 ns | 15.9 ns |
| axpySelf | strided | f32 | 256 | 95.5 ns | 69.1 ns | 107 ns | 74.0 ns | 53.4 ns |
| axpySelf | strided | f32 | 1000 | 370 ns | 222 ns | 232 ns | 229 ns | 204 ns |
| axpySelf | strided | f32 | 10000 | 3.73 us | 2.06 us | 2.07 us | 2.06 us | 2.00 us |
| axpySelf | strided | f32 | 100000 | 37.2 us | 20.6 us | 20.5 us | 20.6 us | 20.8 us |
| axpySelf | strided | f32 | 1000000 | 379 us | 220 us | 220 us | 219 us | 212 us |
| axpySelf | strided | f32 | 10000000 | 4.39 ms | 3.52 ms | 3.51 ms | 3.12 ms | 3.41 ms |
| scal | strided | f32 | 1 | 2.28 ns | 187 ns | 2.27 ns | 2.39 ns | 3.54 ns |
| scal | strided | f32 | 4 | 2.24 ns | 14.0 ns | 3.03 ns | 3.19 ns | 3.86 ns |
| scal | strided | f32 | 16 | 5.23 ns | 15.9 ns | 6.50 ns | 5.82 ns | 5.93 ns |
| scal | strided | f32 | 64 | 22.3 ns | 21.5 ns | 17.7 ns | 20.8 ns | 11.3 ns |
| scal | strided | f32 | 256 | 91.1 ns | 41.3 ns | 85.7 ns | 46.1 ns | 37.2 ns |
| scal | strided | f32 | 1000 | 360 ns | 131 ns | 145 ns | 143 ns | 144 ns |
| scal | strided | f32 | 10000 | 3.35 us | 1.11 us | 1.12 us | 1.12 us | 1.30 us |
| scal | strided | f32 | 100000 | 34.5 us | 10.8 us | 10.8 us | 10.8 us | 13.1 us |
| scal | strided | f32 | 1000000 | 367 us | 110 us | 110 us | 111 us | 132 us |
| scal | strided | f32 | 10000000 | 3.50 ms | 1.15 ms | 1.14 ms | 1.11 ms | 1.49 ms |
| mul | strided | f32 | 1 | 2.18 ns | 287 ns | 2.66 ns | 2.65 ns | - |
| mul | strided | f32 | 4 | 2.24 ns | 22.1 ns | 3.28 ns | 3.27 ns | - |
| mul | strided | f32 | 16 | 5.53 ns | 24.9 ns | 6.65 ns | 6.12 ns | - |
| mul | strided | f32 | 64 | 18.8 ns | 34.6 ns | 19.2 ns | 18.8 ns | - |
| mul | strided | f32 | 256 | 77.0 ns | 73.1 ns | 91.7 ns | 77.9 ns | - |
| mul | strided | f32 | 1000 | 280 ns | 234 ns | 294 ns | 239 ns | - |
| mul | strided | f32 | 10000 | 2.94 us | 2.06 us | 2.94 us | 2.06 us | - |
| mul | strided | f32 | 100000 | 30.0 us | 20.6 us | 30.8 us | 20.6 us | - |
| mul | strided | f32 | 1000000 | 300 us | 207 us | 303 us | 208 us | - |
| mul | strided | f32 | 10000000 | 4.69 ms | 3.84 ms | 4.60 ms | 2.89 ms | - |
| gemv | strided | f32 | 4 | 14.6 ns | 1.13 us | 14.9 ns | 15.1 ns | 23.0 ns |
| gemv | strided | f32 | 16 | 87.2 ns | 1.19 us | 85.8 ns | 86.7 ns | 36.3 ns |
| gemv | strided | f32 | 64 | 945 ns | 1.43 us | 946 ns | 965 ns | 151 ns |
| gemv | strided | f32 | 288 | 24.2 us | 4.79 us | 24.3 us | 4.92 us | 2.57 us |
| gemv | strided | f32 | 1000 | 347 us | 52.7 us | 52.5 us | 45.8 us | 35.9 us |
| gemv | strided | f32 | 2000 | 1.42 ms | 175 us | 175 us | 170 us | 136 us |
| gemvNew | strided | f32 | 4 | 48.0 ns | 813 ns | 31.4 ns | 30.8 ns | 24.8 ns |
| gemvNew | strided | f32 | 16 | 122 ns | 875 ns | 105 ns | 106 ns | 34.7 ns |
| gemvNew | strided | f32 | 64 | 979 ns | 1.11 us | 969 ns | 985 ns | 128 ns |
| gemvNew | strided | f32 | 288 | 24.2 us | 4.31 us | 24.3 us | 4.27 us | 2.48 us |
| gemvNew | strided | f32 | 1000 | 348 us | 50.8 us | 50.9 us | 45.4 us | 35.4 us |
| gemvNew | strided | f32 | 2000 | 1.42 ms | 168 us | 168 us | 169 us | 136 us |
| ger | strided | f32 | 4 | 16.7 ns | 44.2 ns | 16.3 ns | 16.4 ns | 18.7 ns |
| ger | strided | f32 | 16 | 137 ns | 125 ns | 131 ns | 131 ns | 105 ns |
| ger | strided | f32 | 64 | 1.59 us | 995 ns | 996 ns | 1.00 us | 243 ns |
| ger | strided | f32 | 288 | 30.8 us | 18.0 us | 18.2 us | 18.2 us | 3.42 us |
| ger | strided | f32 | 1000 | 361 us | 213 us | 213 us | 211 us | 39.4 us |
| ger | strided | f32 | 2000 | 1.43 ms | 838 us | 841 us | 830 us | 151 us |
| gemm | strided | f32 | 4 | 42.8 ns | 1.93 us | 43.5 ns | 44.0 ns | 21.1 ns |
| gemm | strided | f32 | 16 | 1.30 us | 3.16 us | 1.33 us | 1.36 us | 58.5 ns |
| gemm | strided | f32 | 64 | 60.8 us | 24.3 us | 24.2 us | 24.4 us | 1.72 us |
| gemm | strided | f32 | 288 | 9.31 ms | 559 us | 560 us | 563 us | 168 us |
| gemm | strided | f32 | 1000 | 400 ms | 11.4 ms | 11.4 ms | 11.4 ms | 6.64 ms |
| gemm | strided | f32 | 2000 | 3.07 s | 72.0 ms | 72.1 ms | 72.2 ms | 52.9 ms |
| gemmNew | strided | f32 | 4 | 122 ns | 1.44 us | 129 ns | 124 ns | 13.2 ns |
| gemmNew | strided | f32 | 16 | 1.41 us | 2.60 us | 1.43 us | 1.44 us | 53.4 ns |
| gemmNew | strided | f32 | 64 | 60.0 us | 23.2 us | 23.1 us | 23.0 us | 1.67 us |
| gemmNew | strided | f32 | 288 | 9.81 ms | 543 us | 543 us | 544 us | 166 us |
| gemmNew | strided | f32 | 1000 | 405 ms | 11.2 ms | 11.2 ms | 11.2 ms | 6.59 ms |
| gemmNew | strided | f32 | 2000 | 3.12 s | 70.5 ms | 70.9 ms | 70.9 ms | 53.0 ms |
| sum | colmajor | f32 | 1 | 2.83 ns | 253 ns | 4.26 ns | 4.28 ns | - |
| sum | colmajor | f32 | 4 | 2.93 ns | 394 ns | 4.27 ns | 4.27 ns | - |
| sum | colmajor | f32 | 16 | 7.30 ns | 394 ns | 8.22 ns | 8.19 ns | - |
| sum | colmajor | f32 | 64 | 34.3 ns | 377 ns | 34.8 ns | 34.9 ns | - |
| sum | colmajor | f32 | 256 | 189 ns | 382 ns | 191 ns | 213 ns | - |
| sum | colmajor | f32 | 1000 | 797 ns | 392 ns | 825 ns | 424 ns | - |
| sum | colmajor | f32 | 10000 | 8.20 us | 604 ns | 657 ns | 634 ns | - |
| sum | colmajor | f32 | 100000 | 82.8 us | 2.73 us | 2.80 us | 2.73 us | - |
| sum | colmajor | f32 | 1000000 | 826 us | 28.0 us | 28.1 us | 27.8 us | - |
| sum | colmajor | f32 | 10000000 | 8.27 ms | 253 us | 253 us | 252 us | - |
| dot | colmajor | f32 | 1 | 3.67 ns | 363 ns | 4.62 ns | 4.53 ns | 2.27 ns |
| dot | colmajor | f32 | 4 | 4.34 ns | 591 ns | 5.54 ns | 5.50 ns | 2.78 ns |
| dot | colmajor | f32 | 16 | 9.58 ns | 584 ns | 11.0 ns | 10.5 ns | 4.64 ns |
| dot | colmajor | f32 | 64 | 38.7 ns | 604 ns | 40.5 ns | 40.4 ns | 4.11 ns |
| dot | colmajor | f32 | 256 | 199 ns | 606 ns | 202 ns | 222 ns | 9.20 ns |
| dot | colmajor | f32 | 1000 | 815 ns | 622 ns | 836 ns | 834 ns | 20.8 ns |
| dot | colmajor | f32 | 10000 | 8.27 us | 1.08 us | 1.10 us | 1.12 us | 344 ns |
| dot | colmajor | f32 | 100000 | 84.1 us | 5.39 us | 5.47 us | 5.48 us | 3.84 us |
| dot | colmajor | f32 | 1000000 | 848 us | 51.0 us | 51.0 us | 56.4 us | 54.9 us |
| dot | colmajor | f32 | 10000000 | 8.27 ms | 500 us | 499 us | 587 us | 779 us |
| axpy | colmajor | f32 | 1 | 2.52 ns | 292 ns | 4.04 ns | 4.06 ns | 3.70 ns |
| axpy | colmajor | f32 | 4 | 3.63 ns | 377 ns | 4.76 ns | 4.95 ns | 4.02 ns |
| axpy | colmajor | f32 | 16 | 10.9 ns | 553 ns | 11.8 ns | 12.0 ns | 7.40 ns |
| axpy | colmajor | f32 | 64 | 43.1 ns | 591 ns | 40.2 ns | 45.1 ns | 4.68 ns |
| axpy | colmajor | f32 | 256 | 154 ns | 660 ns | 169 ns | 171 ns | 11.2 ns |
| axpy | colmajor | f32 | 1000 | 589 ns | 1.03 us | 599 ns | 604 ns | 23.4 ns |
| axpy | colmajor | f32 | 10000 | 5.91 us | 5.57 us | 5.96 us | 5.97 us | 370 ns |
| axpy | colmajor | f32 | 100000 | 63.5 us | 53.3 us | 59.8 us | 60.1 us | 3.95 us |
| axpy | colmajor | f32 | 1000000 | 602 us | 518 us | 624 us | 610 us | 57.4 us |
| axpy | colmajor | f32 | 10000000 | 5.96 ms | 5.06 ms | 5.96 ms | 5.93 ms | 748 us |
| axpySelf | colmajor | f32 | 1 | 3.39 ns | 240 ns | 4.53 ns | 4.39 ns | 3.40 ns |
| axpySelf | colmajor | f32 | 4 | 4.53 ns | 343 ns | 5.32 ns | 5.28 ns | 4.04 ns |
| axpySelf | colmajor | f32 | 16 | 12.2 ns | 497 ns | 13.0 ns | 12.6 ns | 7.41 ns |
| axpySelf | colmajor | f32 | 64 | 48.2 ns | 531 ns | 48.7 ns | 54.8 ns | 4.61 ns |
| axpySelf | colmajor | f32 | 256 | 169 ns | 656 ns | 186 ns | 182 ns | 6.73 ns |
| axpySelf | colmajor | f32 | 1000 | 647 ns | 984 ns | 653 ns | 668 ns | 23.2 ns |
| axpySelf | colmajor | f32 | 10000 | 6.53 us | 5.53 us | 6.52 us | 6.53 us | 343 ns |
| axpySelf | colmajor | f32 | 100000 | 65.9 us | 52.6 us | 65.8 us | 65.3 us | 3.62 us |
| axpySelf | colmajor | f32 | 1000000 | 664 us | 511 us | 655 us | 654 us | 51.2 us |
| axpySelf | colmajor | f32 | 10000000 | 6.56 ms | 5.02 ms | 6.49 ms | 6.51 ms | 797 us |
| scal | colmajor | f32 | 1 | 2.61 ns | 187 ns | 3.95 ns | 4.07 ns | 3.58 ns |
| scal | colmajor | f32 | 4 | 3.49 ns | 250 ns | 5.00 ns | 4.99 ns | 4.08 ns |
| scal | colmajor | f32 | 16 | 9.59 ns | 341 ns | 10.3 ns | 10.4 ns | 3.91 ns |
| scal | colmajor | f32 | 64 | 35.8 ns | 356 ns | 36.2 ns | 40.7 ns | 4.59 ns |
| scal | colmajor | f32 | 256 | 120 ns | 430 ns | 124 ns | 120 ns | 8.50 ns |
| scal | colmajor | f32 | 1000 | 433 ns | 655 ns | 435 ns | 440 ns | 14.7 ns |
| scal | colmajor | f32 | 10000 | 4.11 us | 3.34 us | 4.13 us | 3.48 us | 130 ns |
| scal | colmajor | f32 | 100000 | 39.0 us | 31.0 us | 43.2 us | 31.0 us | 1.69 us |
| scal | colmajor | f32 | 1000000 | 427 us | 309 us | 435 us | 320 us | 30.8 us |
| scal | colmajor | f32 | 10000000 | 4.09 ms | 2.99 ms | 3.97 ms | 3.09 ms | 365 us |
| mul | colmajor | f32 | 1 | 2.50 ns | 279 ns | 3.68 ns | 3.64 ns | - |
| mul | colmajor | f32 | 4 | 3.34 ns | 369 ns | 4.43 ns | 4.42 ns | - |
| mul | colmajor | f32 | 16 | 8.79 ns | 550 ns | 10.6 ns | 9.80 ns | - |
| mul | colmajor | f32 | 64 | 36.1 ns | 569 ns | 31.3 ns | 38.0 ns | - |
| mul | colmajor | f32 | 256 | 125 ns | 695 ns | 135 ns | 136 ns | - |
| mul | colmajor | f32 | 1000 | 469 ns | 1.04 us | 482 ns | 480 ns | - |
| mul | colmajor | f32 | 10000 | 4.84 us | 5.59 us | 4.89 us | 4.87 us | - |
| mul | colmajor | f32 | 100000 | 49.2 us | 52.1 us | 49.1 us | 48.6 us | - |
| mul | colmajor | f32 | 1000000 | 490 us | 540 us | 508 us | 490 us | - |
| mul | colmajor | f32 | 10000000 | 4.76 ms | 5.01 ms | 4.74 ms | 4.74 ms | - |
| gemv | colmajor | f32 | 4 | 11.8 ns | 717 ns | 12.5 ns | 12.6 ns | 15.5 ns |
| gemv | colmajor | f32 | 16 | 88.3 ns | 813 ns | 84.1 ns | 84.1 ns | 16.1 ns |
| gemv | colmajor | f32 | 64 | 941 ns | 970 ns | 943 ns | 953 ns | 90.5 ns |
| gemv | colmajor | f32 | 288 | 24.5 us | 5.73 us | 24.5 us | 6.33 us | 2.03 us |
| gemv | colmajor | f32 | 1000 | 404 us | 71.6 us | 72.1 us | 74.4 us | 34.9 us |
| gemv | colmajor | f32 | 2000 | 1.60 ms | 272 us | 274 us | 285 us | 116 us |
| gemvNew | colmajor | f32 | 4 | 27.2 ns | 333 ns | 29.2 ns | 28.8 ns | 15.5 ns |
| gemvNew | colmajor | f32 | 16 | 99.8 ns | 417 ns | 103 ns | 102 ns | 16.2 ns |
| gemvNew | colmajor | f32 | 64 | 961 ns | 580 ns | 966 ns | 977 ns | 86.8 ns |
| gemvNew | colmajor | f32 | 288 | 24.6 us | 5.28 us | 24.5 us | 6.41 us | 2.03 us |
| gemvNew | colmajor | f32 | 1000 | 400 us | 70.0 us | 70.0 us | 71.1 us | 34.8 us |
| gemvNew | colmajor | f32 | 2000 | 1.58 ms | 273 us | 273 us | 280 us | 116 us |
| ger | colmajor | f32 | 4 | 13.4 ns | 42.4 ns | 17.2 ns | 14.0 ns | 15.6 ns |
| ger | colmajor | f32 | 16 | 130 ns | 60.6 ns | 65.6 ns | 64.9 ns | 97.9 ns |
| ger | colmajor | f32 | 64 | 1.59 us | 245 ns | 280 ns | 278 ns | 231 ns |
| ger | colmajor | f32 | 288 | 31.9 us | 3.61 us | 3.65 us | 3.59 us | 3.16 us |
| ger | colmajor | f32 | 1000 | 417 us | 41.9 us | 41.9 us | 41.7 us | 40.1 us |
| ger | colmajor | f32 | 2000 | 1.65 ms | 160 us | 160 us | 159 us | 138 us |
| gemm | colmajor | f32 | 4 | 43.0 ns | 1.90 us | 43.7 ns | 43.8 ns | 20.9 ns |
| gemm | colmajor | f32 | 16 | 1.30 us | 3.14 us | 1.34 us | 1.37 us | 57.8 ns |
| gemm | colmajor | f32 | 64 | 61.2 us | 24.3 us | 24.2 us | 24.7 us | 1.67 us |
| gemm | colmajor | f32 | 288 | 7.08 ms | 561 us | 561 us | 565 us | 163 us |
| gemm | colmajor | f32 | 1000 | 406 ms | 11.6 ms | 11.6 ms | 11.6 ms | 6.54 ms |
| gemm | colmajor | f32 | 2000 | 3.26 s | 72.9 ms | 73.0 ms | 73.7 ms | 52.2 ms |
| gemmNew | colmajor | f32 | 4 | 121 ns | 1.43 us | 127 ns | 124 ns | 29.8 ns |
| gemmNew | colmajor | f32 | 16 | 1.40 us | 2.58 us | 1.42 us | 1.42 us | 55.2 ns |
| gemmNew | colmajor | f32 | 64 | 60.0 us | 23.1 us | 22.9 us | 23.1 us | 1.70 us |
| gemmNew | colmajor | f32 | 288 | 7.09 ms | 542 us | 541 us | 543 us | 169 us |
| gemmNew | colmajor | f32 | 1000 | 411 ms | 11.1 ms | 11.2 ms | 11.2 ms | 6.61 ms |
| gemmNew | colmajor | f32 | 2000 | 3.23 s | 70.7 ms | 70.8 ms | 70.5 ms | 52.8 ms |
| sum | contig | f64 | 1 | 2.19 ns | 221 ns | 2.25 ns | 2.25 ns | - |
| sum | contig | f64 | 4 | 2.21 ns | 25.5 ns | 2.45 ns | 2.43 ns | - |
| sum | contig | f64 | 16 | 2.49 ns | 25.9 ns | 3.34 ns | 3.33 ns | - |
| sum | contig | f64 | 64 | 9.12 ns | 26.0 ns | 9.37 ns | 9.30 ns | - |
| sum | contig | f64 | 256 | 69.9 ns | 29.0 ns | 70.3 ns | 33.5 ns | - |
| sum | contig | f64 | 1000 | 342 ns | 46.3 ns | 51.2 ns | 50.8 ns | - |
| sum | contig | f64 | 10000 | 3.62 us | 369 ns | 377 ns | 371 ns | - |
| sum | contig | f64 | 100000 | 36.5 us | 2.64 us | 2.65 us | 2.57 us | - |
| sum | contig | f64 | 1000000 | 366 us | 49.8 us | 49.5 us | 49.3 us | - |
| sum | contig | f64 | 10000000 | 3.69 ms | 548 us | 544 us | 496 us | - |
| dot | contig | f64 | 1 | 2.20 ns | 304 ns | 2.66 ns | 2.63 ns | 2.90 ns |
| dot | contig | f64 | 4 | 2.23 ns | 29.8 ns | 2.86 ns | 2.86 ns | 3.39 ns |
| dot | contig | f64 | 16 | 4.34 ns | 30.0 ns | 5.47 ns | 5.44 ns | 3.65 ns |
| dot | contig | f64 | 64 | 14.2 ns | 31.4 ns | 14.6 ns | 14.6 ns | 5.67 ns |
| dot | contig | f64 | 256 | 76.7 ns | 39.9 ns | 73.3 ns | 44.7 ns | 14.2 ns |
| dot | contig | f64 | 1000 | 346 ns | 74.4 ns | 79.3 ns | 80.0 ns | 40.6 ns |
| dot | contig | f64 | 10000 | 3.65 us | 592 ns | 594 ns | 593 ns | 665 ns |
| dot | contig | f64 | 100000 | 36.6 us | 10.4 us | 10.6 us | 10.2 us | 10.3 us |
| dot | contig | f64 | 1000000 | 369 us | 101 us | 99.7 us | 122 us | 98.6 us |
| dot | contig | f64 | 10000000 | 4.26 ms | 1.63 ms | 1.74 ms | 1.68 ms | 2.23 ms |
| axpy | contig | f64 | 1 | 2.20 ns | 284 ns | 2.62 ns | 2.59 ns | 3.72 ns |
| axpy | contig | f64 | 4 | 2.53 ns | 22.2 ns | 3.42 ns | 3.58 ns | 4.39 ns |
| axpy | contig | f64 | 16 | 7.28 ns | 22.3 ns | 9.13 ns | 8.98 ns | 4.74 ns |
| axpy | contig | f64 | 64 | 24.7 ns | 26.1 ns | 30.7 ns | 29.9 ns | 6.21 ns |
| axpy | contig | f64 | 256 | 98.6 ns | 34.5 ns | 37.6 ns | 39.5 ns | 14.6 ns |
| axpy | contig | f64 | 1000 | 377 ns | 71.7 ns | 75.3 ns | 75.6 ns | 42.0 ns |
| axpy | contig | f64 | 10000 | 3.74 us | 747 ns | 754 ns | 757 ns | 727 ns |
| axpy | contig | f64 | 100000 | 37.6 us | 10.9 us | 10.9 us | 11.5 us | 10.7 us |
| axpy | contig | f64 | 1000000 | 379 us | 104 us | 107 us | 118 us | 102 us |
| axpy | contig | f64 | 10000000 | 5.04 ms | 2.32 ms | 2.39 ms | 2.46 ms | 3.10 ms |
| axpySelf | contig | f64 | 1 | 2.22 ns | 263 ns | 2.92 ns | 2.89 ns | 3.47 ns |
| axpySelf | contig | f64 | 4 | 3.30 ns | 21.4 ns | 3.65 ns | 4.15 ns | 4.01 ns |
| axpySelf | contig | f64 | 16 | 7.84 ns | 21.0 ns | 8.71 ns | 8.66 ns | 4.08 ns |
| axpySelf | contig | f64 | 64 | 25.0 ns | 24.0 ns | 25.6 ns | 30.1 ns | 7.19 ns |
| axpySelf | contig | f64 | 256 | 95.8 ns | 34.7 ns | 40.3 ns | 40.2 ns | 12.1 ns |
| axpySelf | contig | f64 | 1000 | 365 ns | 69.7 ns | 74.6 ns | 74.6 ns | 30.8 ns |
| axpySelf | contig | f64 | 10000 | 3.71 us | 760 ns | 765 ns | 767 ns | 724 ns |
| axpySelf | contig | f64 | 100000 | 37.4 us | 10.8 us | 10.8 us | 10.9 us | 11.0 us |
| axpySelf | contig | f64 | 1000000 | 374 us | 120 us | 119 us | 111 us | 105 us |
| axpySelf | contig | f64 | 10000000 | 4.44 ms | 2.78 ms | 2.75 ms | 2.57 ms | 3.08 ms |
| scal | contig | f64 | 1 | 2.20 ns | 206 ns | 2.26 ns | 2.29 ns | 3.47 ns |
| scal | contig | f64 | 4 | 2.23 ns | 13.6 ns | 2.87 ns | 2.89 ns | 4.00 ns |
| scal | contig | f64 | 16 | 5.35 ns | 14.2 ns | 5.49 ns | 5.37 ns | 3.99 ns |
| scal | contig | f64 | 64 | 22.2 ns | 16.1 ns | 17.4 ns | 20.8 ns | 5.39 ns |
| scal | contig | f64 | 256 | 91.3 ns | 23.4 ns | 27.7 ns | 27.5 ns | 11.0 ns |
| scal | contig | f64 | 1000 | 340 ns | 51.2 ns | 56.1 ns | 54.7 ns | 32.2 ns |
| scal | contig | f64 | 10000 | 3.41 us | 567 ns | 570 ns | 579 ns | 364 ns |
| scal | contig | f64 | 100000 | 35.1 us | 5.44 us | 5.43 us | 5.43 us | 4.25 us |
| scal | contig | f64 | 1000000 | 369 us | 58.4 us | 58.0 us | 58.0 us | 64.7 us |
| scal | contig | f64 | 10000000 | 3.52 ms | 846 us | 855 us | 575 us | 1.10 ms |
| mul | contig | f64 | 1 | 2.21 ns | 286 ns | 2.63 ns | 2.60 ns | - |
| mul | contig | f64 | 4 | 2.44 ns | 22.6 ns | 3.37 ns | 3.25 ns | - |
| mul | contig | f64 | 16 | 6.66 ns | 25.2 ns | 6.51 ns | 6.13 ns | - |
| mul | contig | f64 | 64 | 23.2 ns | 26.4 ns | 19.1 ns | 18.7 ns | - |
| mul | contig | f64 | 256 | 79.9 ns | 38.0 ns | 42.6 ns | 42.9 ns | - |
| mul | contig | f64 | 1000 | 286 ns | 88.9 ns | 94.1 ns | 93.9 ns | - |
| mul | contig | f64 | 10000 | 2.97 us | 939 ns | 948 ns | 943 ns | - |
| mul | contig | f64 | 100000 | 30.5 us | 10.8 us | 11.1 us | 10.9 us | - |
| mul | contig | f64 | 1000000 | 316 us | 120 us | 125 us | 120 us | - |
| mul | contig | f64 | 10000000 | 4.65 ms | 2.38 ms | 2.46 ms | 2.33 ms | - |
| gemv | contig | f64 | 4 | 11.8 ns | 706 ns | 12.8 ns | 12.6 ns | 17.7 ns |
| gemv | contig | f64 | 16 | 81.7 ns | 751 ns | 83.1 ns | 84.1 ns | 31.0 ns |
| gemv | contig | f64 | 64 | 947 ns | 1.04 us | 946 ns | 953 ns | 210 ns |
| gemv | contig | f64 | 288 | 24.2 us | 6.02 us | 5.77 us | 5.81 us | 4.74 us |
| gemv | contig | f64 | 1000 | 343 us | 61.8 us | 61.9 us | 61.9 us | 69.7 us |
| gemv | contig | f64 | 2000 | 1.41 ms | 230 us | 231 us | 228 us | 309 us |
| gemvNew | contig | f64 | 4 | 27.6 ns | 304 ns | 29.6 ns | 28.7 ns | 17.7 ns |
| gemvNew | contig | f64 | 16 | 112 ns | 348 ns | 108 ns | 110 ns | 30.2 ns |
| gemvNew | contig | f64 | 64 | 964 ns | 627 ns | 962 ns | 685 ns | 221 ns |
| gemvNew | contig | f64 | 288 | 24.2 us | 5.23 us | 5.25 us | 5.47 us | 4.70 us |
| gemvNew | contig | f64 | 1000 | 343 us | 61.6 us | 61.7 us | 64.0 us | 69.4 us |
| gemvNew | contig | f64 | 2000 | 1.41 ms | 229 us | 229 us | 233 us | 306 us |
| ger | contig | f64 | 4 | 13.3 ns | 40.2 ns | 14.1 ns | 14.1 ns | 16.1 ns |
| ger | contig | f64 | 16 | 130 ns | 68.5 ns | 71.8 ns | 72.4 ns | 55.8 ns |
| ger | contig | f64 | 64 | 1.58 us | 377 ns | 368 ns | 377 ns | 404 ns |
| ger | contig | f64 | 288 | 31.2 us | 6.56 us | 6.57 us | 6.59 us | 7.03 us |
| ger | contig | f64 | 1000 | 369 us | 79.8 us | 79.8 us | 79.9 us | 81.4 us |
| ger | contig | f64 | 2000 | 1.47 ms | 306 us | 306 us | 304 us | 382 us |
| gemm | contig | f64 | 4 | 42.8 ns | 754 ns | 43.3 ns | 43.2 ns | 21.0 ns |
| gemm | contig | f64 | 16 | 1.30 us | 914 ns | 1.29 us | 930 ns | 71.4 ns |
| gemm | contig | f64 | 64 | 61.2 us | 7.04 us | 5.32 us | 7.40 us | 3.41 us |
| gemm | contig | f64 | 288 | 9.95 ms | 471 us | 328 us | 327 us | 397 us |
| gemm | contig | f64 | 1000 | 431 ms | 13.3 ms | 13.3 ms | 13.3 ms | 15.3 ms |
| gemm | contig | f64 | 2000 | 3.24 s | 108 ms | 108 ms | 108 ms | 121 ms |
| gemmNew | contig | f64 | 4 | 121 ns | 257 ns | 124 ns | 123 ns | 14.0 ns |
| gemmNew | contig | f64 | 16 | 1.40 us | 384 ns | 420 ns | 411 ns | 67.5 ns |
| gemmNew | contig | f64 | 64 | 62.7 us | 6.17 us | 4.80 us | 6.50 us | 3.35 us |
| gemmNew | contig | f64 | 288 | 9.85 ms | 458 us | 321 us | 317 us | 397 us |
| gemmNew | contig | f64 | 1000 | 433 ms | 13.2 ms | 13.2 ms | 13.2 ms | 15.3 ms |
| gemmNew | contig | f64 | 2000 | 3.26 s | 107 ms | 107 ms | 107 ms | 121 ms |
| sum | strided | f64 | 1 | 2.20 ns | 225 ns | 2.26 ns | 2.24 ns | - |
| sum | strided | f64 | 4 | 2.21 ns | 25.7 ns | 2.53 ns | 2.57 ns | - |
| sum | strided | f64 | 16 | 2.48 ns | 29.0 ns | 3.18 ns | 3.35 ns | - |
| sum | strided | f64 | 64 | 9.09 ns | 40.6 ns | 9.45 ns | 9.49 ns | - |
| sum | strided | f64 | 256 | 69.8 ns | 88.0 ns | 70.3 ns | 70.0 ns | - |
| sum | strided | f64 | 1000 | 339 ns | 267 ns | 341 ns | 276 ns | - |
| sum | strided | f64 | 10000 | 3.61 us | 2.67 us | 3.61 us | 2.69 us | - |
| sum | strided | f64 | 100000 | 36.2 us | 26.5 us | 36.5 us | 28.8 us | - |
| sum | strided | f64 | 1000000 | 366 us | 266 us | 365 us | 269 us | - |
| sum | strided | f64 | 10000000 | 4.07 ms | 7.07 ms | 4.09 ms | 7.37 ms | - |
| dot | strided | f64 | 1 | 2.20 ns | 306 ns | 2.49 ns | 2.45 ns | 3.23 ns |
| dot | strided | f64 | 4 | 2.22 ns | 29.9 ns | 2.99 ns | 3.00 ns | 3.66 ns |
| dot | strided | f64 | 16 | 4.34 ns | 36.8 ns | 5.39 ns | 5.44 ns | 6.01 ns |
| dot | strided | f64 | 64 | 14.1 ns | 58.7 ns | 14.5 ns | 14.5 ns | 14.6 ns |
| dot | strided | f64 | 256 | 72.9 ns | 152 ns | 73.2 ns | 79.8 ns | 50.1 ns |
| dot | strided | f64 | 1000 | 346 ns | 499 ns | 355 ns | 353 ns | 195 ns |
| dot | strided | f64 | 10000 | 3.65 us | 4.99 us | 3.66 us | 3.64 us | 1.89 us |
| dot | strided | f64 | 100000 | 37.8 us | 50.0 us | 38.0 us | 36.6 us | 24.7 us |
| dot | strided | f64 | 1000000 | 375 us | 507 us | 374 us | 373 us | 270 us |
| dot | strided | f64 | 10000000 | 5.51 ms | 9.71 ms | 5.04 ms | 5.42 ms | 5.77 ms |
| axpy | strided | f64 | 1 | 2.22 ns | 287 ns | 2.74 ns | 2.76 ns | 3.61 ns |
| axpy | strided | f64 | 4 | 2.53 ns | 22.6 ns | 3.32 ns | 3.39 ns | 4.25 ns |
| axpy | strided | f64 | 16 | 6.95 ns | 25.0 ns | 9.40 ns | 9.42 ns | 6.58 ns |
| axpy | strided | f64 | 64 | 24.8 ns | 34.5 ns | 31.4 ns | 33.0 ns | 16.0 ns |
| axpy | strided | f64 | 256 | 101 ns | 73.7 ns | 109 ns | 78.9 ns | 53.7 ns |
| axpy | strided | f64 | 1000 | 376 ns | 239 ns | 246 ns | 250 ns | 203 ns |
| axpy | strided | f64 | 10000 | 3.78 us | 2.17 us | 2.19 us | 2.18 us | 2.21 us |
| axpy | strided | f64 | 100000 | 42.6 us | 23.3 us | 23.2 us | 25.0 us | 25.5 us |
| axpy | strided | f64 | 1000000 | 434 us | 269 us | 268 us | 257 us | 224 us |
| axpy | strided | f64 | 10000000 | 7.37 ms | 6.98 ms | 6.95 ms | 7.34 ms | 8.13 ms |
| axpySelf | strided | f64 | 1 | 2.22 ns | 265 ns | 2.92 ns | 2.91 ns | 3.97 ns |
| axpySelf | strided | f64 | 4 | 2.88 ns | 21.2 ns | 3.67 ns | 3.67 ns | 4.32 ns |
| axpySelf | strided | f64 | 16 | 8.40 ns | 23.9 ns | 8.70 ns | 8.68 ns | 6.59 ns |
| axpySelf | strided | f64 | 64 | 24.9 ns | 32.6 ns | 25.5 ns | 28.3 ns | 15.9 ns |
| axpySelf | strided | f64 | 256 | 94.3 ns | 68.9 ns | 104 ns | 73.7 ns | 53.2 ns |
| axpySelf | strided | f64 | 1000 | 366 ns | 219 ns | 228 ns | 227 ns | 203 ns |
| axpySelf | strided | f64 | 10000 | 3.71 us | 2.20 us | 2.19 us | 2.20 us | 2.22 us |
| axpySelf | strided | f64 | 100000 | 38.8 us | 23.6 us | 23.9 us | 23.7 us | 25.4 us |
| axpySelf | strided | f64 | 1000000 | 382 us | 257 us | 256 us | 258 us | 221 us |
| axpySelf | strided | f64 | 10000000 | 8.61 ms | 8.35 ms | 8.38 ms | 8.26 ms | 8.16 ms |
| scal | strided | f64 | 1 | 2.19 ns | 205 ns | 2.46 ns | 2.51 ns | 3.57 ns |
| scal | strided | f64 | 4 | 2.23 ns | 14.2 ns | 2.99 ns | 3.18 ns | 3.96 ns |
| scal | strided | f64 | 16 | 5.15 ns | 15.7 ns | 5.54 ns | 5.46 ns | 5.70 ns |
| scal | strided | f64 | 64 | 22.0 ns | 21.1 ns | 17.8 ns | 20.7 ns | 12.1 ns |
| scal | strided | f64 | 256 | 91.3 ns | 41.1 ns | 80.4 ns | 46.1 ns | 38.9 ns |
| scal | strided | f64 | 1000 | 359 ns | 130 ns | 140 ns | 139 ns | 146 ns |
| scal | strided | f64 | 10000 | 3.41 us | 1.25 us | 1.25 us | 1.24 us | 1.44 us |
| scal | strided | f64 | 100000 | 36.4 us | 13.6 us | 13.5 us | 13.4 us | 15.1 us |
| scal | strided | f64 | 1000000 | 370 us | 124 us | 124 us | 124 us | 152 us |
| scal | strided | f64 | 10000000 | 5.24 ms | 4.91 ms | 4.83 ms | 4.76 ms | 4.79 ms |
| mul | strided | f64 | 1 | 2.18 ns | 281 ns | 2.69 ns | 2.65 ns | - |
| mul | strided | f64 | 4 | 2.24 ns | 22.4 ns | 3.45 ns | 3.43 ns | - |
| mul | strided | f64 | 16 | 6.60 ns | 24.9 ns | 6.37 ns | 6.42 ns | - |
| mul | strided | f64 | 64 | 23.2 ns | 35.1 ns | 19.2 ns | 19.0 ns | - |
| mul | strided | f64 | 256 | 79.8 ns | 73.1 ns | 89.5 ns | 79.0 ns | - |
| mul | strided | f64 | 1000 | 293 ns | 236 ns | 287 ns | 244 ns | - |
| mul | strided | f64 | 10000 | 3.07 us | 2.14 us | 3.07 us | 2.14 us | - |
| mul | strided | f64 | 100000 | 32.2 us | 23.7 us | 31.9 us | 23.9 us | - |
| mul | strided | f64 | 1000000 | 326 us | 221 us | 326 us | 249 us | - |
| mul | strided | f64 | 10000000 | 7.19 ms | 7.09 ms | 7.29 ms | 7.33 ms | - |
| gemv | strided | f64 | 4 | 14.6 ns | 1.08 us | 14.9 ns | 14.9 ns | 21.4 ns |
| gemv | strided | f64 | 16 | 86.7 ns | 1.13 us | 85.4 ns | 86.7 ns | 37.0 ns |
| gemv | strided | f64 | 64 | 1.00 us | 1.52 us | 1.01 us | 1.02 us | 260 ns |
| gemv | strided | f64 | 288 | 24.8 us | 7.98 us | 25.0 us | 7.91 us | 4.42 us |
| gemv | strided | f64 | 1000 | 349 us | 81.6 us | 81.7 us | 81.2 us | 68.9 us |
| gemv | strided | f64 | 2000 | 1.43 ms | 298 us | 298 us | 297 us | 317 us |
| gemvNew | strided | f64 | 4 | 32.0 ns | 762 ns | 32.0 ns | 31.6 ns | 23.5 ns |
| gemvNew | strided | f64 | 16 | 113 ns | 815 ns | 116 ns | 121 ns | 35.0 ns |
| gemvNew | strided | f64 | 64 | 1.03 us | 1.18 us | 1.04 us | 1.04 us | 242 ns |
| gemvNew | strided | f64 | 288 | 24.6 us | 7.38 us | 24.8 us | 7.52 us | 4.34 us |
| gemvNew | strided | f64 | 1000 | 349 us | 80.3 us | 80.4 us | 79.6 us | 68.8 us |
| gemvNew | strided | f64 | 2000 | 1.43 ms | 298 us | 298 us | 296 us | 316 us |
| ger | strided | f64 | 4 | 16.5 ns | 44.1 ns | 16.3 ns | 16.3 ns | 18.7 ns |
| ger | strided | f64 | 16 | 137 ns | 125 ns | 128 ns | 126 ns | 58.1 ns |
| ger | strided | f64 | 64 | 1.61 us | 1.05 us | 1.06 us | 1.06 us | 424 ns |
| ger | strided | f64 | 288 | 31.2 us | 18.8 us | 18.9 us | 18.6 us | 4.97 us |
| ger | strided | f64 | 1000 | 364 us | 218 us | 218 us | 217 us | 71.4 us |
| ger | strided | f64 | 2000 | 1.47 ms | 867 us | 867 us | 853 us | 408 us |
| gemm | strided | f64 | 4 | 42.9 ns | 1.93 us | 43.3 ns | 43.3 ns | 14.1 ns |
| gemm | strided | f64 | 16 | 1.30 us | 3.17 us | 1.29 us | 1.32 us | 81.3 ns |
| gemm | strided | f64 | 64 | 86.5 us | 25.9 us | 25.7 us | 26.2 us | 4.81 us |
| gemm | strided | f64 | 288 | 13.3 ms | 723 us | 725 us | 732 us | 397 us |
| gemm | strided | f64 | 1000 | 403 ms | 18.1 ms | 18.1 ms | 18.2 ms | 15.3 ms |
| gemm | strided | f64 | 2000 | 3.33 s | 128 ms | 128 ms | 129 ms | 121 ms |
| gemmNew | strided | f64 | 4 | 121 ns | 1.43 us | 126 ns | 124 ns | 13.8 ns |
| gemmNew | strided | f64 | 16 | 1.40 us | 2.64 us | 1.42 us | 1.41 us | 71.7 ns |
| gemmNew | strided | f64 | 64 | 84.8 us | 24.8 us | 24.5 us | 25.1 us | 4.69 us |
| gemmNew | strided | f64 | 288 | 13.4 ms | 707 us | 707 us | 714 us | 393 us |
| gemmNew | strided | f64 | 1000 | 408 ms | 18.1 ms | 18.1 ms | 18.0 ms | 15.3 ms |
| gemmNew | strided | f64 | 2000 | 3.34 s | 126 ms | 126 ms | 127 ms | 120 ms |
| sum | colmajor | f64 | 1 | 2.73 ns | 258 ns | 4.01 ns | 3.99 ns | - |
| sum | colmajor | f64 | 4 | 2.95 ns | 384 ns | 4.33 ns | 4.30 ns | - |
| sum | colmajor | f64 | 16 | 7.10 ns | 386 ns | 8.37 ns | 8.35 ns | - |
| sum | colmajor | f64 | 64 | 35.1 ns | 385 ns | 34.9 ns | 34.8 ns | - |
| sum | colmajor | f64 | 256 | 190 ns | 390 ns | 192 ns | 214 ns | - |
| sum | colmajor | f64 | 1000 | 799 ns | 412 ns | 823 ns | 442 ns | - |
| sum | colmajor | f64 | 10000 | 8.21 us | 740 ns | 777 ns | 769 ns | - |
| sum | colmajor | f64 | 100000 | 82.3 us | 3.77 us | 3.69 us | 3.92 us | - |
| sum | colmajor | f64 | 1000000 | 819 us | 55.9 us | 56.0 us | 52.2 us | - |
| sum | colmajor | f64 | 10000000 | 8.29 ms | 547 us | 544 us | 579 us | - |
| dot | colmajor | f64 | 1 | 3.65 ns | 368 ns | 4.60 ns | 4.72 ns | 2.88 ns |
| dot | colmajor | f64 | 4 | 4.35 ns | 570 ns | 5.46 ns | 5.45 ns | 3.37 ns |
| dot | colmajor | f64 | 16 | 9.44 ns | 569 ns | 10.4 ns | 10.6 ns | 3.65 ns |
| dot | colmajor | f64 | 64 | 38.5 ns | 578 ns | 40.6 ns | 41.0 ns | 5.59 ns |
| dot | colmajor | f64 | 256 | 201 ns | 573 ns | 204 ns | 220 ns | 14.2 ns |
| dot | colmajor | f64 | 1000 | 816 ns | 610 ns | 842 ns | 835 ns | 40.5 ns |
| dot | colmajor | f64 | 10000 | 8.30 us | 1.21 us | 1.25 us | 1.23 us | 663 ns |
| dot | colmajor | f64 | 100000 | 83.7 us | 12.0 us | 12.2 us | 11.7 us | 10.1 us |
| dot | colmajor | f64 | 1000000 | 850 us | 99.1 us | 99.2 us | 99.6 us | 97.1 us |
| dot | colmajor | f64 | 10000000 | 8.40 ms | 1.69 ms | 1.64 ms | 1.63 ms | 2.18 ms |
| axpy | colmajor | f64 | 1 | 2.60 ns | 278 ns | 3.61 ns | 3.61 ns | 3.65 ns |
| axpy | colmajor | f64 | 4 | 3.64 ns | 376 ns | 4.83 ns | 4.72 ns | 4.30 ns |
| axpy | colmajor | f64 | 16 | 10.9 ns | 569 ns | 11.7 ns | 11.8 ns | 4.39 ns |
| axpy | colmajor | f64 | 64 | 43.3 ns | 583 ns | 40.4 ns | 47.6 ns | 8.19 ns |
| axpy | colmajor | f64 | 256 | 158 ns | 675 ns | 170 ns | 165 ns | 16.0 ns |
| axpy | colmajor | f64 | 1000 | 587 ns | 1.05 us | 604 ns | 598 ns | 40.9 ns |
| axpy | colmajor | f64 | 10000 | 6.06 us | 5.72 us | 6.06 us | 6.06 us | 722 ns |
| axpy | colmajor | f64 | 100000 | 61.7 us | 53.5 us | 62.4 us | 62.0 us | 10.5 us |
| axpy | colmajor | f64 | 1000000 | 633 us | 568 us | 635 us | 755 us | 101 us |
| axpy | colmajor | f64 | 10000000 | 6.46 ms | 5.78 ms | 6.42 ms | 6.46 ms | 3.09 ms |
| axpySelf | colmajor | f64 | 1 | 3.37 ns | 255 ns | 4.87 ns | 4.84 ns | 3.44 ns |
| axpySelf | colmajor | f64 | 4 | 4.51 ns | 357 ns | 5.93 ns | 5.83 ns | 3.98 ns |
| axpySelf | colmajor | f64 | 16 | 12.2 ns | 537 ns | 13.5 ns | 13.4 ns | 4.03 ns |
| axpySelf | colmajor | f64 | 64 | 47.9 ns | 571 ns | 51.4 ns | 58.1 ns | 7.11 ns |
| axpySelf | colmajor | f64 | 256 | 171 ns | 648 ns | 184 ns | 189 ns | 10.7 ns |
| axpySelf | colmajor | f64 | 1000 | 645 ns | 988 ns | 663 ns | 660 ns | 31.7 ns |
| axpySelf | colmajor | f64 | 10000 | 6.84 us | 5.45 us | 6.72 us | 6.70 us | 663 ns |
| axpySelf | colmajor | f64 | 100000 | 67.4 us | 51.0 us | 69.7 us | 68.3 us | 9.99 us |
| axpySelf | colmajor | f64 | 1000000 | 675 us | 509 us | 678 us | 676 us | 99.3 us |
| axpySelf | colmajor | f64 | 10000000 | 6.99 ms | 6.10 ms | 7.82 ms | 7.91 ms | 3.26 ms |
| scal | colmajor | f64 | 1 | 2.82 ns | 199 ns | 3.98 ns | 4.07 ns | 3.44 ns |
| scal | colmajor | f64 | 4 | 3.41 ns | 254 ns | 4.87 ns | 5.06 ns | 3.62 ns |
| scal | colmajor | f64 | 16 | 8.57 ns | 379 ns | 11.2 ns | 10.6 ns | 3.98 ns |
| scal | colmajor | f64 | 64 | 27.5 ns | 397 ns | 28.7 ns | 41.9 ns | 8.12 ns |
| scal | colmajor | f64 | 256 | 109 ns | 476 ns | 124 ns | 126 ns | 10.7 ns |
| scal | colmajor | f64 | 1000 | 408 ns | 723 ns | 415 ns | 443 ns | 31.8 ns |
| scal | colmajor | f64 | 10000 | 4.09 us | 3.75 us | 4.02 us | 3.86 us | 359 ns |
| scal | colmajor | f64 | 100000 | 40.9 us | 35.1 us | 41.0 us | 35.7 us | 4.33 us |
| scal | colmajor | f64 | 1000000 | 416 us | 341 us | 444 us | 354 us | 64.2 us |
| scal | colmajor | f64 | 10000000 | 4.16 ms | 3.41 ms | 4.39 ms | 3.43 ms | 1.17 ms |
| mul | colmajor | f64 | 1 | 2.53 ns | 276 ns | 3.69 ns | 3.71 ns | - |
| mul | colmajor | f64 | 4 | 3.51 ns | 371 ns | 4.44 ns | 4.46 ns | - |
| mul | colmajor | f64 | 16 | 9.51 ns | 528 ns | 9.81 ns | 9.61 ns | - |
| mul | colmajor | f64 | 64 | 38.1 ns | 554 ns | 37.3 ns | 34.0 ns | - |
| mul | colmajor | f64 | 256 | 128 ns | 627 ns | 131 ns | 135 ns | - |
| mul | colmajor | f64 | 1000 | 495 ns | 969 ns | 468 ns | 471 ns | - |
| mul | colmajor | f64 | 10000 | 4.97 us | 5.14 us | 4.92 us | 4.93 us | - |
| mul | colmajor | f64 | 100000 | 55.2 us | 49.2 us | 50.8 us | 50.2 us | - |
| mul | colmajor | f64 | 1000000 | 581 us | 564 us | 558 us | 526 us | - |
| mul | colmajor | f64 | 10000000 | 6.65 ms | 5.17 ms | 5.26 ms | 5.17 ms | - |
| gemv | colmajor | f64 | 4 | 11.8 ns | 731 ns | 12.5 ns | 12.6 ns | 14.5 ns |
| gemv | colmajor | f64 | 16 | 82.0 ns | 849 ns | 83.8 ns | 83.3 ns | 27.5 ns |
| gemv | colmajor | f64 | 64 | 953 ns | 1.07 us | 953 ns | 949 ns | 176 ns |
| gemv | colmajor | f64 | 288 | 34.2 us | 9.93 us | 34.5 us | 9.07 us | 3.96 us |
| gemv | colmajor | f64 | 1000 | 432 us | 131 us | 130 us | 127 us | 69.5 us |
| gemv | colmajor | f64 | 2000 | 1.62 ms | 566 us | 564 us | 547 us | 278 us |
| gemvNew | colmajor | f64 | 4 | 28.3 ns | 339 ns | 29.2 ns | 29.4 ns | 14.8 ns |
| gemvNew | colmajor | f64 | 16 | 114 ns | 442 ns | 109 ns | 114 ns | 25.2 ns |
| gemvNew | colmajor | f64 | 64 | 962 ns | 707 ns | 966 ns | 969 ns | 241 ns |
| gemvNew | colmajor | f64 | 288 | 33.6 us | 8.40 us | 34.6 us | 8.61 us | 3.95 us |
| gemvNew | colmajor | f64 | 1000 | 430 us | 127 us | 127 us | 127 us | 69.6 us |
| gemvNew | colmajor | f64 | 2000 | 1.62 ms | 550 us | 551 us | 551 us | 278 us |
| ger | colmajor | f64 | 4 | 13.4 ns | 40.4 ns | 14.1 ns | 14.1 ns | 15.9 ns |
| ger | colmajor | f64 | 16 | 130 ns | 67.5 ns | 71.5 ns | 72.8 ns | 52.7 ns |
| ger | colmajor | f64 | 64 | 1.60 us | 401 ns | 375 ns | 401 ns | 352 ns |
| ger | colmajor | f64 | 288 | 34.2 us | 6.61 us | 6.59 us | 6.64 us | 5.85 us |
| ger | colmajor | f64 | 1000 | 439 us | 81.1 us | 81.0 us | 80.7 us | 70.0 us |
| ger | colmajor | f64 | 2000 | 1.64 ms | 312 us | 311 us | 307 us | 317 us |
| gemm | colmajor | f64 | 4 | 42.7 ns | 1.92 us | 43.3 ns | 43.5 ns | 20.6 ns |
| gemm | colmajor | f64 | 16 | 1.31 us | 3.21 us | 1.29 us | 1.32 us | 70.3 ns |
| gemm | colmajor | f64 | 64 | 61.9 us | 26.6 us | 26.0 us | 26.7 us | 3.40 us |
| gemm | colmajor | f64 | 288 | 10.4 ms | 743 us | 742 us | 751 us | 391 us |
| gemm | colmajor | f64 | 1000 | 429 ms | 18.4 ms | 18.4 ms | 18.5 ms | 15.1 ms |
| gemm | colmajor | f64 | 2000 | 3.36 s | 132 ms | 131 ms | 134 ms | 120 ms |
| gemmNew | colmajor | f64 | 4 | 121 ns | 1.42 us | 122 ns | 125 ns | 16.3 ns |
| gemmNew | colmajor | f64 | 16 | 1.39 us | 2.63 us | 1.41 us | 1.41 us | 72.8 ns |
| gemmNew | colmajor | f64 | 64 | 60.7 us | 25.1 us | 24.6 us | 24.8 us | 3.49 us |
| gemmNew | colmajor | f64 | 288 | 10.6 ms | 706 us | 707 us | 709 us | 400 us |
| gemmNew | colmajor | f64 | 1000 | 427 ms | 18.0 ms | 18.0 ms | 17.9 ms | 15.3 ms |
| gemmNew | colmajor | f64 | 2000 | 3.31 s | 129 ms | 128 ms | 128 ms | 122 ms |

## The matrix product on several threads

GFLOP/s of one product `n x n x n` (`hostParBench`, unpinned): the unpacked tiles `c` on the teams 1 to 16,
the packed tiles `p` on 16, the dispatch of the instance (`auto`) with the default and the tuned tables.

| prec | n | c 1 | c 2 | c 4 | c 8 | c 16 | p 16 | auto default | auto tuned | tuned / default |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| f32 | 64 | 183 | 101 | 128 | 127 | 126 | 38 | 180 | 179 | 0.99 |
| f32 | 100 | 209 | 237 | 264 | 263 | 331 | 119 | 209 | 334 | 1.59 |
| f32 | 128 | 270 | 344 | 381 | 472 | 569 | 231 | 594 | 582 | 0.98 |
| f32 | 160 | 271 | 437 | 638 | 663 | 859 | 386 | 869 | 874 | 1.01 |
| f32 | 200 | 275 | 359 | 740 | 823 | 1218 | 559 | 1208 | 1212 | 1.00 |
| f32 | 288 | 335 | 621 | 1038 | 1644 | 2056 | 1067 | 2139 | 2105 | 0.98 |
| f32 | 512 | 305 | 602 | 1125 | 2022 | 3079 | 1984 | 3350 | 3148 | 0.94 |
| f32 | 1000 | 331 | 660 | 1174 | 2406 | 3455 | 2772 | 3639 | 3579 | 0.98 |
| f32 | 2000 | 333 | 664 | 1235 | 2430 | 3956 | 3549 | 3770 | 3553 | 0.94 |
| f32 | 3000 | - | - | - | - | - | - | 3281 | 3588 | 1.09 |
| f64 | 64 | 127 | 78 | 102 | 106 | 106 | 28 | 126 | 128 | 1.02 |
| f64 | 100 | 129 | 181 | 243 | 209 | 264 | 97 | 129 | 262 | 2.04 |
| f64 | 128 | 140 | 231 | 346 | 299 | 408 | 165 | 412 | 415 | 1.01 |
| f64 | 160 | 153 | 275 | 426 | 512 | 588 | 250 | 584 | 602 | 1.03 |
| f64 | 200 | 146 | 276 | 466 | 701 | 728 | 361 | 755 | 764 | 1.01 |
| f64 | 288 | 160 | 317 | 567 | 798 | 1395 | 643 | 1330 | 1399 | 1.05 |
| f64 | 512 | 116 | 232 | 378 | 580 | 722 | 1020 | 889 | 888 | 1.00 |
| f64 | 1000 | 162 | 316 | 589 | 1041 | 1627 | 1539 | 1639 | 1655 | 1.01 |
| f64 | 2000 | 136 | 269 | 530 | 1018 | 1544 | 1597 | 1618 | 1663 | 1.03 |
| f64 | 3000 | - | - | - | - | - | - | 1452 | 1481 | 1.02 |

## Rows cut by the time budget

None: every row was measured.
