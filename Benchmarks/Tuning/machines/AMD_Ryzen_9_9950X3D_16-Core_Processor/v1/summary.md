## The tables against the best of the two implementations

For every row, `best` is the faster of `generic` and `compiled`. A table's **choice** is the implementation
whose time its `auto` is closer to; the choice is **wrong** when it is more than 10% slower than the other one
(what a better table fixes). **Choice loss** is `chosen / best`, **dispatch** is `auto / chosen` (the cost
of the dispatch itself, which no table removes), **total** is `auto / best`. Geometric means.

| precision | layout | rows | default: wrong | default: choice loss | default: dispatch | default: total | tuned: wrong | tuned: choice loss | tuned: dispatch | tuned: total |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| f32 | colmajor | 90 | 15 | 1.08 | 1.05 | 1.14 | 9 | 1.03 | 1.06 | 1.09 |
| f32 | contig | 90 | 6 | 1.03 | 1.04 | 1.07 | 2 | 1.00 | 1.04 | 1.05 |
| f32 | strided | 90 | 16 | 1.10 | 1.04 | 1.14 | 3 | 1.01 | 1.04 | 1.05 |
| f64 | colmajor | 90 | 16 | 1.07 | 1.06 | 1.14 | 9 | 1.02 | 1.07 | 1.09 |
| f64 | contig | 90 | 4 | 1.03 | 1.03 | 1.06 | 0 | 1.00 | 1.04 | 1.05 |
| f64 | strided | 90 | 13 | 1.07 | 1.04 | 1.11 | 3 | 1.01 | 1.04 | 1.05 |
| all | all | 540 | 70 | 1.06 | 1.04 | 1.11 | 26 | 1.01 | 1.05 | 1.06 |

### Wrong choices (the chosen implementation more than 10% slower than the other)

`work` is the unit of the tuning tables: `n` for vectors, `n^2` for `gemv`, `gemvNew`, `ger`, `n^3` for
`gemm`, `gemmNew`.

| op | layout | prec | n | work | generic | compiled | default | tuned | default chose | tuned chose |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| sum | contig | f32 | 256 | 256 | 69.5 ns | 27.3 ns | 69.6 ns | 32.0 ns | **generic** (2.55x) | compiled |
| dot | contig | f32 | 256 | 256 | 72.1 ns | 36.1 ns | 72.3 ns | 41.3 ns | **generic** (2.00x) | compiled |
| axpySelf | contig | f32 | 64 | 64 | 24.9 ns | 21.7 ns | 25.1 ns | 28.4 ns | **generic** (1.15x) | **generic** (1.15x) |
| scal | contig | f32 | 64 | 64 | 16.3 ns | 14.7 ns | 17.1 ns | 19.5 ns | **generic** (1.11x) | **generic** (1.11x) |
| gemvNew | contig | f32 | 64 | 4096 | 970 ns | 555 ns | 973 ns | 610 ns | **generic** (1.75x) | compiled |
| gemm | contig | f32 | 16 | 4096 | 1.29 us | 880 ns | 1.30 us | 920 ns | **generic** (1.47x) | compiled |
| sum | strided | f32 | 1000 | 1000 | 337 ns | 260 ns | 337 ns | 265 ns | **generic** (1.30x) | compiled |
| sum | strided | f32 | 10000 | 10000 | 3.57 us | 2.42 us | 3.57 us | 2.43 us | **generic** (1.48x) | compiled |
| sum | strided | f32 | 100000 | 100000 | 35.9 us | 23.7 us | 35.9 us | 23.8 us | **generic** (1.51x) | compiled |
| sum | strided | f32 | 1000000 | 1000000 | 359 us | 237 us | 359 us | 240 us | **generic** (1.52x) | compiled |
| sum | strided | f32 | 10000000 | 10000000 | 3.60 ms | 2.47 ms | 3.60 ms | 2.37 ms | **generic** (1.45x) | compiled |
| axpy | strided | f32 | 64 | 64 | 24.4 ns | 34.7 ns | 30.9 ns | 33.1 ns | **compiled** (1.42x) | **compiled** (1.42x) |
| axpy | strided | f32 | 256 | 256 | 97.7 ns | 73.1 ns | 106 ns | 78.1 ns | **generic** (1.34x) | compiled |
| axpySelf | strided | f32 | 256 | 256 | 99.5 ns | 68.0 ns | 108 ns | 72.9 ns | **generic** (1.46x) | compiled |
| scal | strided | f32 | 64 | 64 | 16.3 ns | 21.0 ns | 17.0 ns | 20.2 ns | generic | **compiled** (1.28x) |
| scal | strided | f32 | 256 | 256 | 71.6 ns | 40.6 ns | 79.4 ns | 46.5 ns | **generic** (1.76x) | compiled |
| mul | strided | f32 | 1000 | 1000 | 277 ns | 229 ns | 295 ns | 244 ns | **generic** (1.21x) | compiled |
| mul | strided | f32 | 10000 | 10000 | 2.92 us | 2.04 us | 2.98 us | 2.06 us | **generic** (1.43x) | compiled |
| mul | strided | f32 | 100000 | 100000 | 29.4 us | 20.4 us | 31.5 us | 20.6 us | **generic** (1.44x) | compiled |
| mul | strided | f32 | 1000000 | 1000000 | 298 us | 211 us | 312 us | 206 us | **generic** (1.41x) | compiled |
| mul | strided | f32 | 10000000 | 10000000 | 3.68 ms | 3.01 ms | 3.79 ms | 3.74 ms | **generic** (1.22x) | **generic** (1.22x) |
| gemv | strided | f32 | 288 | 82944 | 24.3 us | 4.84 us | 24.4 us | 4.65 us | **generic** (5.01x) | compiled |
| gemvNew | strided | f32 | 288 | 82944 | 24.2 us | 4.24 us | 24.3 us | 4.27 us | **generic** (5.71x) | compiled |
| sum | colmajor | f32 | 1000 | 1000 | 789 ns | 365 ns | 814 ns | 413 ns | **generic** (2.16x) | compiled |
| dot | colmajor | f32 | 1000 | 1000 | 804 ns | 578 ns | 822 ns | 828 ns | **generic** (1.39x) | **generic** (1.39x) |
| axpy | colmajor | f32 | 100000 | 100000 | 68.1 us | 51.8 us | 60.2 us | 59.9 us | **generic** (1.32x) | **generic** (1.32x) |
| axpy | colmajor | f32 | 1000000 | 1000000 | 605 us | 541 us | 619 us | 620 us | **generic** (1.12x) | **generic** (1.12x) |
| axpy | colmajor | f32 | 10000000 | 10000000 | 6.95 ms | 4.99 ms | 5.88 ms | 5.99 ms | compiled | **generic** (1.39x) |
| axpySelf | colmajor | f32 | 10000 | 10000 | 6.42 us | 5.45 us | 6.44 us | 6.44 us | **generic** (1.18x) | **generic** (1.18x) |
| axpySelf | colmajor | f32 | 100000 | 100000 | 64.7 us | 51.3 us | 64.7 us | 65.1 us | **generic** (1.26x) | **generic** (1.26x) |
| axpySelf | colmajor | f32 | 1000000 | 1000000 | 648 us | 514 us | 647 us | 645 us | **generic** (1.26x) | **generic** (1.26x) |
| axpySelf | colmajor | f32 | 10000000 | 10000000 | 6.52 ms | 4.96 ms | 6.41 ms | 6.43 ms | **generic** (1.31x) | **generic** (1.31x) |
| scal | colmajor | f32 | 10000 | 10000 | 4.03 us | 3.35 us | 4.05 us | 3.51 us | **generic** (1.20x) | compiled |
| scal | colmajor | f32 | 100000 | 100000 | 41.5 us | 31.0 us | 38.3 us | 31.5 us | **generic** (1.34x) | compiled |
| scal | colmajor | f32 | 1000000 | 1000000 | 382 us | 306 us | 382 us | 319 us | **generic** (1.25x) | compiled |
| scal | colmajor | f32 | 10000000 | 10000000 | 3.80 ms | 3.06 ms | 3.81 ms | 3.20 ms | **generic** (1.24x) | compiled |
| gemv | colmajor | f32 | 288 | 82944 | 24.4 us | 5.63 us | 24.5 us | 6.53 us | **generic** (4.33x) | compiled |
| gemvNew | colmajor | f32 | 64 | 4096 | 970 ns | 580 ns | 973 ns | 984 ns | **generic** (1.67x) | **generic** (1.67x) |
| gemvNew | colmajor | f32 | 288 | 82944 | 24.4 us | 5.31 us | 24.5 us | 6.27 us | **generic** (4.59x) | compiled |
| sum | contig | f64 | 256 | 256 | 69.3 ns | 28.8 ns | 69.2 ns | 41.2 ns | **generic** (2.41x) | compiled |
| dot | contig | f64 | 256 | 256 | 71.9 ns | 39.4 ns | 71.9 ns | 43.9 ns | **generic** (1.83x) | compiled |
| gemvNew | contig | f64 | 64 | 4096 | 962 ns | 624 ns | 959 ns | 729 ns | **generic** (1.54x) | compiled |
| gemm | contig | f64 | 16 | 4096 | 1.28 us | 922 ns | 1.32 us | 967 ns | **generic** (1.39x) | compiled |
| sum | strided | f64 | 1000 | 1000 | 336 ns | 265 ns | 336 ns | 273 ns | **generic** (1.27x) | compiled |
| sum | strided | f64 | 10000 | 10000 | 3.57 us | 2.64 us | 3.57 us | 2.66 us | **generic** (1.35x) | compiled |
| sum | strided | f64 | 100000 | 100000 | 35.9 us | 26.2 us | 35.9 us | 26.3 us | **generic** (1.37x) | compiled |
| sum | strided | f64 | 1000000 | 1000000 | 359 us | 262 us | 359 us | 265 us | **generic** (1.37x) | compiled |
| sum | strided | f64 | 10000000 | 10000000 | 3.98 ms | 6.77 ms | 4.06 ms | 6.33 ms | generic | **compiled** (1.70x) |
| axpy | strided | f64 | 256 | 256 | 98.9 ns | 72.7 ns | 107 ns | 78.1 ns | **generic** (1.36x) | compiled |
| axpySelf | strided | f64 | 256 | 256 | 95.6 ns | 68.2 ns | 105 ns | 72.8 ns | **generic** (1.40x) | compiled |
| scal | strided | f64 | 64 | 64 | 15.8 ns | 20.8 ns | 17.9 ns | 19.8 ns | generic | **compiled** (1.32x) |
| scal | strided | f64 | 256 | 256 | 72.6 ns | 40.6 ns | 78.4 ns | 46.5 ns | **generic** (1.79x) | compiled |
| mul | strided | f64 | 1000 | 1000 | 277 ns | 231 ns | 294 ns | 241 ns | **generic** (1.20x) | compiled |
| mul | strided | f64 | 10000 | 10000 | 3.08 us | 2.13 us | 3.09 us | 2.13 us | **generic** (1.45x) | compiled |
| mul | strided | f64 | 100000 | 100000 | 32.0 us | 24.8 us | 32.7 us | 23.5 us | **generic** (1.29x) | compiled |
| mul | strided | f64 | 1000000 | 1000000 | 324 us | 249 us | 325 us | 215 us | **generic** (1.30x) | compiled |
| gemv | strided | f64 | 288 | 82944 | 24.6 us | 7.60 us | 24.7 us | 7.37 us | **generic** (3.23x) | compiled |
| gemvNew | strided | f64 | 288 | 82944 | 24.9 us | 7.04 us | 25.8 us | 7.01 us | **generic** (3.54x) | compiled |
| ger | strided | f64 | 16 | 256 | 139 ns | 122 ns | 125 ns | 130 ns | compiled | **generic** (1.14x) |
| sum | colmajor | f64 | 1000 | 1000 | 791 ns | 409 ns | 814 ns | 426 ns | **generic** (1.93x) | compiled |
| dot | colmajor | f64 | 1000 | 1000 | 805 ns | 635 ns | 824 ns | 827 ns | **generic** (1.27x) | **generic** (1.27x) |
| axpy | colmajor | f64 | 100000 | 100000 | 60.9 us | 53.1 us | 61.5 us | 61.8 us | **generic** (1.15x) | **generic** (1.15x) |
| axpy | colmajor | f64 | 1000000 | 1000000 | 636 us | 573 us | 639 us | 642 us | **generic** (1.11x) | **generic** (1.11x) |
| axpy | colmajor | f64 | 10000000 | 10000000 | 6.32 ms | 5.68 ms | 6.41 ms | 6.37 ms | **generic** (1.11x) | **generic** (1.11x) |
| axpySelf | colmajor | f64 | 10000 | 10000 | 6.51 us | 5.34 us | 6.54 us | 6.55 us | **generic** (1.22x) | **generic** (1.22x) |
| axpySelf | colmajor | f64 | 100000 | 100000 | 65.9 us | 50.1 us | 66.2 us | 66.1 us | **generic** (1.31x) | **generic** (1.31x) |
| axpySelf | colmajor | f64 | 1000000 | 1000000 | 660 us | 497 us | 662 us | 662 us | **generic** (1.33x) | **generic** (1.33x) |
| axpySelf | colmajor | f64 | 10000000 | 10000000 | 6.71 ms | 5.79 ms | 6.71 ms | 6.63 ms | **generic** (1.16x) | **generic** (1.16x) |
| scal | colmajor | f64 | 10000 | 10000 | 4.26 us | 3.71 us | 4.26 us | 3.57 us | **generic** (1.15x) | compiled |
| scal | colmajor | f64 | 100000 | 100000 | 43.2 us | 34.3 us | 43.3 us | 32.9 us | **generic** (1.26x) | compiled |
| scal | colmajor | f64 | 1000000 | 1000000 | 430 us | 337 us | 431 us | 322 us | **generic** (1.28x) | compiled |
| scal | colmajor | f64 | 10000000 | 10000000 | 4.36 ms | 3.32 ms | 4.36 ms | 3.24 ms | **generic** (1.31x) | compiled |
| gemv | colmajor | f64 | 288 | 82944 | 33.3 us | 8.95 us | 34.0 us | 8.71 us | **generic** (3.72x) | compiled |
| gemvNew | colmajor | f64 | 64 | 4096 | 951 ns | 697 ns | 961 ns | 977 ns | **generic** (1.36x) | **generic** (1.36x) |
| gemvNew | colmajor | f64 | 288 | 82944 | 34.2 us | 8.88 us | 34.5 us | 8.31 us | **generic** (3.85x) | compiled |

## Against OpenBLAS (one thread)

`ours` is the tuned `auto` (the default `auto` where there is no tuned row); `ours / blas` above 1 means
OpenBLAS is faster. The largest two sizes of every operation, and `gemm` at every size.

| op | layout | prec | n | ours | openblas | ours / blas |
|---|---|---|---:|---:|---:|---:|
| dot | contig | f32 | 1000000 | 50.6 us | 52.5 us | 0.96 |
| dot | contig | f32 | 10000000 | 515 us | 657 us | 0.78 |
| axpy | contig | f32 | 1000000 | 56.3 us | 50.5 us | 1.11 |
| axpy | contig | f32 | 10000000 | 526 us | 726 us | 0.73 |
| axpySelf | contig | f32 | 1000000 | 57.5 us | 52.5 us | 1.10 |
| axpySelf | contig | f32 | 10000000 | 509 us | 712 us | 0.71 |
| scal | contig | f32 | 1000000 | 29.2 us | 30.6 us | 0.96 |
| scal | contig | f32 | 10000000 | 286 us | 348 us | 0.82 |
| gemv | contig | f32 | 1000 | 37.8 us | 31.3 us | 1.21 |
| gemv | contig | f32 | 2000 | 150 us | 125 us | 1.21 |
| gemvNew | contig | f32 | 1000 | 37.8 us | 31.2 us | 1.21 |
| gemvNew | contig | f32 | 2000 | 151 us | 129 us | 1.17 |
| ger | contig | f32 | 1000 | 41.0 us | 42.2 us | 0.97 |
| ger | contig | f32 | 2000 | 157 us | 162 us | 0.97 |
| gemm | contig | f32 | 4 | 43.6 ns | 21.5 ns | 2.02 |
| gemm | contig | f32 | 16 | 920 ns | 57.6 ns | 15.97 |
| gemm | contig | f32 | 64 | 4.62 us | 1.65 us | 2.80 |
| gemm | contig | f32 | 288 | 159 us | 162 us | 0.98 |
| gemm | contig | f32 | 1000 | 6.42 ms | 6.52 ms | 0.98 |
| gemm | contig | f32 | 2000 | 51.0 ms | 51.7 ms | 0.99 |
| gemmNew | contig | f32 | 4 | 122 ns | 13.8 ns | 8.82 |
| gemmNew | contig | f32 | 16 | 393 ns | 52.7 ns | 7.47 |
| gemmNew | contig | f32 | 64 | 3.96 us | 1.63 us | 2.43 |
| gemmNew | contig | f32 | 288 | 154 us | 160 us | 0.96 |
| gemmNew | contig | f32 | 1000 | 6.37 ms | 6.51 ms | 0.98 |
| gemmNew | contig | f32 | 2000 | 50.8 ms | 51.8 ms | 0.98 |
| dot | strided | f32 | 1000000 | 374 us | 224 us | 1.67 |
| dot | strided | f32 | 10000000 | 4.17 ms | 2.75 ms | 1.52 |
| axpy | strided | f32 | 1000000 | 210 us | 208 us | 1.01 |
| axpy | strided | f32 | 10000000 | 2.93 ms | 3.35 ms | 0.88 |
| axpySelf | strided | f32 | 1000000 | 211 us | 208 us | 1.02 |
| axpySelf | strided | f32 | 10000000 | 3.20 ms | 3.35 ms | 0.95 |
| scal | strided | f32 | 1000000 | 109 us | 129 us | 0.84 |
| scal | strided | f32 | 10000000 | 1.13 ms | 1.47 ms | 0.77 |
| gemv | strided | f32 | 1000 | 49.1 us | 35.7 us | 1.37 |
| gemv | strided | f32 | 2000 | 168 us | 135 us | 1.25 |
| gemvNew | strided | f32 | 1000 | 49.2 us | 35.5 us | 1.39 |
| gemvNew | strided | f32 | 2000 | 166 us | 135 us | 1.23 |
| ger | strided | f32 | 1000 | 210 us | 39.1 us | 5.38 |
| ger | strided | f32 | 2000 | 830 us | 149 us | 5.58 |
| gemm | strided | f32 | 4 | 44.0 ns | 21.2 ns | 2.07 |
| gemm | strided | f32 | 16 | 1.32 us | 58.1 ns | 22.66 |
| gemm | strided | f32 | 64 | 24.4 us | 1.70 us | 14.33 |
| gemm | strided | f32 | 288 | 561 us | 165 us | 3.41 |
| gemm | strided | f32 | 1000 | 11.3 ms | 6.54 ms | 1.72 |
| gemm | strided | f32 | 2000 | 71.1 ms | 52.0 ms | 1.37 |
| gemmNew | strided | f32 | 4 | 124 ns | 13.6 ns | 9.19 |
| gemmNew | strided | f32 | 16 | 1.40 us | 52.8 ns | 26.55 |
| gemmNew | strided | f32 | 64 | 23.1 us | 1.66 us | 13.87 |
| gemmNew | strided | f32 | 288 | 542 us | 163 us | 3.32 |
| gemmNew | strided | f32 | 1000 | 11.1 ms | 6.51 ms | 1.70 |
| gemmNew | strided | f32 | 2000 | 69.5 ms | 52.2 ms | 1.33 |
| dot | colmajor | f32 | 1000000 | 55.5 us | 56.5 us | 0.98 |
| dot | colmajor | f32 | 10000000 | 529 us | 643 us | 0.82 |
| axpy | colmajor | f32 | 1000000 | 620 us | 54.0 us | 11.48 |
| axpy | colmajor | f32 | 10000000 | 5.99 ms | 700 us | 8.56 |
| axpySelf | colmajor | f32 | 1000000 | 645 us | 49.7 us | 12.99 |
| axpySelf | colmajor | f32 | 10000000 | 6.43 ms | 694 us | 9.26 |
| scal | colmajor | f32 | 1000000 | 319 us | 30.6 us | 10.44 |
| scal | colmajor | f32 | 10000000 | 3.20 ms | 358 us | 8.95 |
| gemv | colmajor | f32 | 1000 | 72.9 us | 33.4 us | 2.18 |
| gemv | colmajor | f32 | 2000 | 277 us | 131 us | 2.11 |
| gemvNew | colmajor | f32 | 1000 | 70.5 us | 33.7 us | 2.09 |
| gemvNew | colmajor | f32 | 2000 | 268 us | 139 us | 1.93 |
| ger | colmajor | f32 | 1000 | 41.5 us | 38.4 us | 1.08 |
| ger | colmajor | f32 | 2000 | 159 us | 138 us | 1.15 |
| gemm | colmajor | f32 | 4 | 43.9 ns | 21.5 ns | 2.04 |
| gemm | colmajor | f32 | 16 | 1.32 us | 57.3 ns | 23.02 |
| gemm | colmajor | f32 | 64 | 24.4 us | 1.65 us | 14.75 |
| gemm | colmajor | f32 | 288 | 562 us | 162 us | 3.47 |
| gemm | colmajor | f32 | 1000 | 11.5 ms | 6.49 ms | 1.77 |
| gemm | colmajor | f32 | 2000 | 71.7 ms | 52.0 ms | 1.38 |
| gemmNew | colmajor | f32 | 4 | 124 ns | 29.6 ns | 4.17 |
| gemmNew | colmajor | f32 | 16 | 1.40 us | 54.9 ns | 25.41 |
| gemmNew | colmajor | f32 | 64 | 23.0 us | 1.70 us | 13.57 |
| gemmNew | colmajor | f32 | 288 | 542 us | 168 us | 3.23 |
| gemmNew | colmajor | f32 | 1000 | 11.0 ms | 6.57 ms | 1.68 |
| gemmNew | colmajor | f32 | 2000 | 69.9 ms | 52.6 ms | 1.33 |
| dot | contig | f64 | 1000000 | 112 us | 95.8 us | 1.17 |
| dot | contig | f64 | 10000000 | 1.61 ms | 2.18 ms | 0.74 |
| axpy | contig | f64 | 1000000 | 118 us | 101 us | 1.18 |
| axpy | contig | f64 | 10000000 | 2.31 ms | 3.02 ms | 0.76 |
| axpySelf | contig | f64 | 1000000 | 121 us | 104 us | 1.17 |
| axpySelf | contig | f64 | 10000000 | 2.53 ms | 3.05 ms | 0.83 |
| scal | contig | f64 | 1000000 | 57.7 us | 63.1 us | 0.91 |
| scal | contig | f64 | 10000000 | 570 us | 1.08 ms | 0.53 |
| gemv | contig | f64 | 1000 | 58.1 us | 67.7 us | 0.86 |
| gemv | contig | f64 | 2000 | 222 us | 305 us | 0.73 |
| gemvNew | contig | f64 | 1000 | 58.9 us | 67.7 us | 0.87 |
| gemvNew | contig | f64 | 2000 | 224 us | 303 us | 0.74 |
| ger | contig | f64 | 1000 | 79.5 us | 80.9 us | 0.98 |
| ger | contig | f64 | 2000 | 305 us | 376 us | 0.81 |
| gemm | contig | f64 | 4 | 43.3 ns | 21.1 ns | 2.05 |
| gemm | contig | f64 | 16 | 967 ns | 69.2 ns | 13.98 |
| gemm | contig | f64 | 64 | 7.51 us | 3.37 us | 2.23 |
| gemm | contig | f64 | 288 | 329 us | 390 us | 0.84 |
| gemm | contig | f64 | 1000 | 13.8 ms | 15.1 ms | 0.92 |
| gemm | contig | f64 | 2000 | 109 ms | 119 ms | 0.92 |
| gemmNew | contig | f64 | 4 | 124 ns | 14.1 ns | 8.80 |
| gemmNew | contig | f64 | 16 | 447 ns | 65.3 ns | 6.85 |
| gemmNew | contig | f64 | 64 | 6.74 us | 3.32 us | 2.03 |
| gemmNew | contig | f64 | 288 | 320 us | 389 us | 0.82 |
| gemmNew | contig | f64 | 1000 | 13.7 ms | 15.2 ms | 0.91 |
| gemmNew | contig | f64 | 2000 | 108 ms | 119 ms | 0.91 |
| dot | strided | f64 | 1000000 | 384 us | 267 us | 1.44 |
| dot | strided | f64 | 10000000 | 5.13 ms | 5.52 ms | 0.93 |
| axpy | strided | f64 | 1000000 | 251 us | 274 us | 0.92 |
| axpy | strided | f64 | 10000000 | 7.16 ms | 7.83 ms | 0.91 |
| axpySelf | strided | f64 | 1000000 | 252 us | 218 us | 1.16 |
| axpySelf | strided | f64 | 10000000 | 7.82 ms | 7.88 ms | 0.99 |
| scal | strided | f64 | 1000000 | 123 us | 150 us | 0.82 |
| scal | strided | f64 | 10000000 | 4.60 ms | 4.75 ms | 0.97 |
| gemv | strided | f64 | 1000 | 80.7 us | 68.1 us | 1.18 |
| gemv | strided | f64 | 2000 | 297 us | 313 us | 0.95 |
| gemvNew | strided | f64 | 1000 | 80.0 us | 67.8 us | 1.18 |
| gemvNew | strided | f64 | 2000 | 295 us | 314 us | 0.94 |
| ger | strided | f64 | 1000 | 217 us | 70.2 us | 3.08 |
| ger | strided | f64 | 2000 | 861 us | 406 us | 2.12 |
| gemm | strided | f64 | 4 | 43.4 ns | 14.0 ns | 3.11 |
| gemm | strided | f64 | 16 | 1.36 us | 80.1 ns | 16.95 |
| gemm | strided | f64 | 64 | 26.4 us | 4.77 us | 5.53 |
| gemm | strided | f64 | 288 | 733 us | 391 us | 1.87 |
| gemm | strided | f64 | 1000 | 18.7 ms | 15.1 ms | 1.24 |
| gemm | strided | f64 | 2000 | 130 ms | 120 ms | 1.08 |
| gemmNew | strided | f64 | 4 | 129 ns | 13.6 ns | 9.48 |
| gemmNew | strided | f64 | 16 | 1.41 us | 70.5 ns | 20.01 |
| gemmNew | strided | f64 | 64 | 24.9 us | 4.68 us | 5.33 |
| gemmNew | strided | f64 | 288 | 711 us | 390 us | 1.82 |
| gemmNew | strided | f64 | 1000 | 18.4 ms | 15.2 ms | 1.22 |
| gemmNew | strided | f64 | 2000 | 127 ms | 119 ms | 1.07 |
| dot | colmajor | f64 | 1000000 | 121 us | 95.6 us | 1.27 |
| dot | colmajor | f64 | 10000000 | 1.63 ms | 2.18 ms | 0.75 |
| axpy | colmajor | f64 | 1000000 | 642 us | 100 us | 6.40 |
| axpy | colmajor | f64 | 10000000 | 6.37 ms | 3.02 ms | 2.11 |
| axpySelf | colmajor | f64 | 1000000 | 662 us | 98.2 us | 6.74 |
| axpySelf | colmajor | f64 | 10000000 | 6.63 ms | 3.04 ms | 2.18 |
| scal | colmajor | f64 | 1000000 | 322 us | 63.1 us | 5.10 |
| scal | colmajor | f64 | 10000000 | 3.24 ms | 1.08 ms | 3.02 |
| gemv | colmajor | f64 | 1000 | 128 us | 68.3 us | 1.87 |
| gemv | colmajor | f64 | 2000 | 552 us | 278 us | 1.98 |
| gemvNew | colmajor | f64 | 1000 | 123 us | 68.3 us | 1.80 |
| gemvNew | colmajor | f64 | 2000 | 552 us | 278 us | 1.99 |
| ger | colmajor | f64 | 1000 | 80.6 us | 69.8 us | 1.15 |
| ger | colmajor | f64 | 2000 | 307 us | 308 us | 1.00 |
| gemm | colmajor | f64 | 4 | 43.4 ns | 20.6 ns | 2.11 |
| gemm | colmajor | f64 | 16 | 1.36 us | 69.5 ns | 19.59 |
| gemm | colmajor | f64 | 64 | 26.4 us | 3.38 us | 7.81 |
| gemm | colmajor | f64 | 288 | 752 us | 389 us | 1.94 |
| gemm | colmajor | f64 | 1000 | 18.9 ms | 15.1 ms | 1.25 |
| gemm | colmajor | f64 | 2000 | 133 ms | 119 ms | 1.12 |
| gemmNew | colmajor | f64 | 4 | 132 ns | 16.7 ns | 7.88 |
| gemmNew | colmajor | f64 | 16 | 1.40 us | 72.4 ns | 19.31 |
| gemmNew | colmajor | f64 | 64 | 24.9 us | 3.45 us | 7.22 |
| gemmNew | colmajor | f64 | 288 | 710 us | 397 us | 1.79 |
| gemmNew | colmajor | f64 | 1000 | 18.4 ms | 15.3 ms | 1.20 |
| gemmNew | colmajor | f64 | 2000 | 129 ms | 121 ms | 1.07 |

## Kernel problems (what no table fixes)

Found automatically; `Benchmarks/Tuning/README.md` says what each kind means for the kernels. `ours` is the
faster of `generic` and `compiled`.

### Far from OpenBLAS (ours more than 1.5 times its time)

For the vector operations of `colmajor` OpenBLAS runs the contiguous vector (to BLAS the shape `(n/4, 4)`
read column-major is the same entries in another order): the gap is what reading the layout costs.

| op | layout | prec | n | ours | openblas | ours / blas |
|---|---|---|---:|---:|---:|---:|
| scal | contig | f32 | 10000 | 222 ns | 131 ns | 1.69 |
| scal | contig | f32 | 100000 | 2.70 us | 1.67 us | 1.62 |
| gemv | contig | f32 | 288 | 3.62 us | 2.26 us | 1.60 |
| gemm | contig | f32 | 64 | 4.71 us | 1.65 us | 2.86 |
| gemmNew | contig | f32 | 64 | 3.88 us | 1.63 us | 2.38 |
| dot | strided | f32 | 10000 | 3.60 us | 2.07 us | 1.74 |
| dot | strided | f32 | 100000 | 36.5 us | 21.5 us | 1.70 |
| dot | strided | f32 | 1000000 | 362 us | 224 us | 1.62 |
| gemv | strided | f32 | 288 | 4.84 us | 2.54 us | 1.90 |
| gemvNew | strided | f32 | 288 | 4.24 us | 2.45 us | 1.73 |
| gemvNew | strided | f32 | 1000 | 53.9 us | 35.5 us | 1.52 |
| ger | strided | f32 | 288 | 18.2 us | 2.77 us | 6.58 |
| ger | strided | f32 | 1000 | 210 us | 39.1 us | 5.38 |
| ger | strided | f32 | 2000 | 828 us | 149 us | 5.57 |
| gemm | strided | f32 | 64 | 24.4 us | 1.70 us | 14.31 |
| gemm | strided | f32 | 288 | 560 us | 165 us | 3.40 |
| gemm | strided | f32 | 1000 | 11.4 ms | 6.54 ms | 1.75 |
| gemmNew | strided | f32 | 64 | 23.1 us | 1.66 us | 13.86 |
| gemmNew | strided | f32 | 288 | 540 us | 163 us | 3.31 |
| gemmNew | strided | f32 | 1000 | 11.2 ms | 6.51 ms | 1.71 |
| dot | colmajor (BLAS: contiguous) | f32 | 10000 | 1.02 us | 342 ns | 2.99 |
| dot | colmajor (BLAS: contiguous) | f32 | 100000 | 5.37 us | 2.88 us | 1.86 |
| axpy | colmajor (BLAS: contiguous) | f32 | 10000 | 5.57 us | 366 ns | 15.22 |
| axpy | colmajor (BLAS: contiguous) | f32 | 100000 | 51.8 us | 3.08 us | 16.78 |
| axpy | colmajor (BLAS: contiguous) | f32 | 1000000 | 541 us | 54.0 us | 10.02 |
| axpy | colmajor (BLAS: contiguous) | f32 | 10000000 | 4.99 ms | 700 us | 7.14 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 10000 | 5.45 us | 340 ns | 16.01 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 100000 | 51.3 us | 2.92 us | 17.58 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 1000000 | 514 us | 49.7 us | 10.34 |
| axpySelf | colmajor (BLAS: contiguous) | f32 | 10000000 | 4.96 ms | 694 us | 7.15 |
| scal | colmajor (BLAS: contiguous) | f32 | 10000 | 3.35 us | 131 ns | 25.64 |
| scal | colmajor (BLAS: contiguous) | f32 | 100000 | 31.0 us | 1.67 us | 18.62 |
| scal | colmajor (BLAS: contiguous) | f32 | 1000000 | 306 us | 30.6 us | 10.00 |
| scal | colmajor (BLAS: contiguous) | f32 | 10000000 | 3.06 ms | 358 us | 8.56 |
| gemv | colmajor | f32 | 288 | 5.63 us | 2.01 us | 2.79 |
| gemv | colmajor | f32 | 1000 | 72.0 us | 33.4 us | 2.16 |
| gemv | colmajor | f32 | 2000 | 279 us | 131 us | 2.13 |
| gemvNew | colmajor | f32 | 288 | 5.31 us | 2.01 us | 2.64 |
| gemvNew | colmajor | f32 | 1000 | 71.2 us | 33.7 us | 2.11 |
| gemvNew | colmajor | f32 | 2000 | 279 us | 139 us | 2.01 |
| gemm | colmajor | f32 | 64 | 24.3 us | 1.65 us | 14.71 |
| gemm | colmajor | f32 | 288 | 560 us | 162 us | 3.46 |
| gemm | colmajor | f32 | 1000 | 11.6 ms | 6.49 ms | 1.78 |
| gemmNew | colmajor | f32 | 64 | 23.1 us | 1.70 us | 13.60 |
| gemmNew | colmajor | f32 | 288 | 541 us | 168 us | 3.22 |
| gemmNew | colmajor | f32 | 1000 | 11.1 ms | 6.57 ms | 1.70 |
| scal | contig | f64 | 10000 | 558 ns | 359 ns | 1.55 |
| gemm | contig | f64 | 64 | 7.64 us | 3.37 us | 2.27 |
| gemmNew | contig | f64 | 64 | 6.59 us | 3.32 us | 1.99 |
| dot | strided | f64 | 10000 | 3.60 us | 1.87 us | 1.92 |
| dot | strided | f64 | 100000 | 36.7 us | 24.4 us | 1.50 |
| gemv | strided | f64 | 288 | 7.60 us | 4.50 us | 1.69 |
| gemvNew | strided | f64 | 288 | 7.04 us | 4.44 us | 1.59 |
| ger | strided | f64 | 288 | 18.7 us | 5.13 us | 3.64 |
| ger | strided | f64 | 1000 | 217 us | 70.2 us | 3.09 |
| ger | strided | f64 | 2000 | 862 us | 406 us | 2.12 |
| gemm | strided | f64 | 64 | 26.2 us | 4.77 us | 5.50 |
| gemm | strided | f64 | 288 | 731 us | 391 us | 1.87 |
| gemmNew | strided | f64 | 64 | 24.7 us | 4.68 us | 5.27 |
| gemmNew | strided | f64 | 288 | 708 us | 390 us | 1.82 |
| dot | colmajor (BLAS: contiguous) | f64 | 10000 | 1.17 us | 652 ns | 1.79 |
| axpy | colmajor (BLAS: contiguous) | f64 | 10000 | 5.67 us | 712 ns | 7.96 |
| axpy | colmajor (BLAS: contiguous) | f64 | 100000 | 53.1 us | 10.6 us | 5.02 |
| axpy | colmajor (BLAS: contiguous) | f64 | 1000000 | 573 us | 100 us | 5.71 |
| axpy | colmajor (BLAS: contiguous) | f64 | 10000000 | 5.68 ms | 3.02 ms | 1.88 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 10000 | 5.34 us | 658 ns | 8.11 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 100000 | 50.1 us | 10.1 us | 4.97 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 1000000 | 497 us | 98.2 us | 5.06 |
| axpySelf | colmajor (BLAS: contiguous) | f64 | 10000000 | 5.79 ms | 3.04 ms | 1.91 |
| scal | colmajor (BLAS: contiguous) | f64 | 10000 | 3.71 us | 356 ns | 10.43 |
| scal | colmajor (BLAS: contiguous) | f64 | 100000 | 34.3 us | 3.31 us | 10.36 |
| scal | colmajor (BLAS: contiguous) | f64 | 1000000 | 337 us | 63.1 us | 5.33 |
| scal | colmajor (BLAS: contiguous) | f64 | 10000000 | 3.32 ms | 1.08 ms | 3.09 |
| gemv | colmajor | f64 | 288 | 8.95 us | 3.74 us | 2.39 |
| gemv | colmajor | f64 | 1000 | 127 us | 68.3 us | 1.86 |
| gemv | colmajor | f64 | 2000 | 534 us | 278 us | 1.92 |
| gemvNew | colmajor | f64 | 288 | 8.88 us | 3.75 us | 2.37 |
| gemvNew | colmajor | f64 | 1000 | 127 us | 68.3 us | 1.85 |
| gemvNew | colmajor | f64 | 2000 | 541 us | 278 us | 1.95 |
| gemm | colmajor | f64 | 64 | 26.6 us | 3.38 us | 7.87 |
| gemm | colmajor | f64 | 288 | 750 us | 389 us | 1.93 |
| gemmNew | colmajor | f64 | 64 | 25.0 us | 3.45 us | 7.26 |
| gemmNew | colmajor | f64 | 288 | 710 us | 397 us | 1.79 |

### Matrix products: GFLOP/s by size (a drop at the large sizes: no blocking for the caches)

`2 n^3 / time`; `gemm` with `beta`, `gemmNew` fresh. ours = the faster of the two implementations.

| op | layout | prec | n=4 | n=16 | n=64 | n=288 | n=1000 | n=2000 |
|---|---|---|---:|---:|---:|---:|---:|---:|
| gemm | contig | f32 | 3.0 | 9.3 | 111.3 | 200.0 | 302.4 | 304.4 |
| gemm (openblas) | contig | f32 | 5.9 | 142.2 | 318.2 | 295.0 | 306.6 | 309.4 |
| gemm | contig | f64 | 3.1 | 8.9 | 68.6 | 100.2 | 144.6 | 145.4 |
| gemm (openblas) | contig | f64 | 6.1 | 118.4 | 155.6 | 122.5 | 132.7 | 134.5 |
| gemm | strided | f32 | 3.0 | 6.3 | 21.5 | 85.3 | 175.1 | 221.7 |
| gemm (openblas) | strided | f32 | 6.0 | 141.0 | 307.5 | 290.4 | 305.8 | 307.5 |
| gemm | strided | f64 | 3.1 | 6.4 | 20.0 | 65.3 | 107.0 | 123.6 |
| gemm (openblas) | strided | f64 | 9.2 | 102.2 | 109.9 | 122.2 | 132.3 | 133.7 |
| gemm | colmajor | f32 | 3.0 | 6.3 | 21.6 | 85.3 | 173.1 | 218.4 |
| gemm (openblas) | colmajor | f32 | 5.9 | 142.9 | 317.2 | 295.0 | 308.0 | 307.9 |
| gemm | colmajor | f64 | 3.1 | 6.4 | 19.7 | 63.7 | 105.6 | 120.4 |
| gemm (openblas) | colmajor | f64 | 6.2 | 117.9 | 155.0 | 122.9 | 132.5 | 134.4 |
| gemmNew | contig | f32 | 1.1 | 22.3 | 135.1 | 208.4 | 303.7 | 305.9 |
| gemmNew (openblas) | contig | f32 | 9.3 | 155.5 | 321.7 | 297.7 | 307.2 | 309.1 |
| gemmNew | contig | f64 | 1.1 | 19.0 | 79.6 | 103.0 | 145.2 | 147.7 |
| gemmNew (openblas) | contig | f64 | 9.1 | 125.5 | 158.1 | 122.7 | 132.0 | 134.0 |
| gemmNew | strided | f32 | 1.1 | 5.9 | 22.7 | 88.4 | 179.4 | 226.0 |
| gemmNew (openblas) | strided | f32 | 9.4 | 155.1 | 315.2 | 292.7 | 307.3 | 306.6 |
| gemmNew | strided | f64 | 1.1 | 5.9 | 21.2 | 67.4 | 108.3 | 125.6 |
| gemmNew (openblas) | strided | f64 | 9.4 | 116.2 | 112.0 | 122.4 | 132.0 | 134.2 |
| gemmNew | colmajor | f32 | 1.1 | 6.0 | 22.7 | 88.3 | 179.5 | 224.1 |
| gemmNew (openblas) | colmajor | f32 | 4.3 | 149.2 | 309.2 | 284.7 | 304.4 | 304.0 |
| gemmNew | colmajor | f64 | 1.1 | 5.9 | 20.9 | 67.3 | 108.3 | 123.7 |
| gemmNew (openblas) | colmajor | f64 | 7.7 | 113.2 | 151.9 | 120.4 | 131.0 | 132.8 |

### The compiled kernel slower than the generic loop at a large size

A kernel that loses to NumLean's own loops where the work is large: a problem of the kernel or of its
launch (a gather, a walk by strides), not of a threshold.

| op | layout | prec | n | generic | compiled | compiled / generic |
|---|---|---|---:|---:|---:|---:|
| dot | strided | f32 | 10000 | 3.60 us | 4.62 us | 1.29 |
| dot | strided | f32 | 100000 | 36.5 us | 45.9 us | 1.26 |
| dot | strided | f32 | 1000000 | 362 us | 460 us | 1.27 |
| dot | strided | f32 | 10000000 | 3.96 ms | 5.72 ms | 1.45 |
| sum | strided | f64 | 10000000 | 3.98 ms | 6.77 ms | 1.70 |
| dot | strided | f64 | 10000 | 3.60 us | 4.92 us | 1.37 |
| dot | strided | f64 | 100000 | 36.7 us | 49.3 us | 1.34 |
| dot | strided | f64 | 1000000 | 373 us | 536 us | 1.44 |
| dot | strided | f64 | 10000000 | 5.05 ms | 11.0 ms | 2.18 |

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
| sum | contig | f32 | 1 | 2.17 ns | 199 ns | 2.23 ns | 2.23 ns | - |
| sum | contig | f32 | 4 | 2.18 ns | 25.0 ns | 2.25 ns | 2.28 ns | - |
| sum | contig | f32 | 16 | 2.51 ns | 24.9 ns | 3.24 ns | 3.22 ns | - |
| sum | contig | f32 | 64 | 10.1 ns | 25.3 ns | 10.1 ns | 10.1 ns | - |
| sum | contig | f32 | 256 | 69.5 ns | 27.3 ns | 69.6 ns | 32.0 ns | - |
| sum | contig | f32 | 1000 | 337 ns | 41.2 ns | 46.9 ns | 47.3 ns | - |
| sum | contig | f32 | 10000 | 3.57 us | 244 ns | 250 ns | 251 ns | - |
| sum | contig | f32 | 100000 | 36.1 us | 2.31 us | 2.32 us | 2.33 us | - |
| sum | contig | f32 | 1000000 | 364 us | 24.6 us | 24.7 us | 24.7 us | - |
| sum | contig | f32 | 10000000 | 3.59 ms | 248 us | 248 us | 248 us | - |
| dot | contig | f32 | 1 | 2.18 ns | 287 ns | 2.23 ns | 2.23 ns | 2.21 ns |
| dot | contig | f32 | 4 | 2.20 ns | 29.5 ns | 2.43 ns | 2.35 ns | 2.77 ns |
| dot | contig | f32 | 16 | 4.32 ns | 29.3 ns | 5.37 ns | 5.37 ns | 4.44 ns |
| dot | contig | f32 | 64 | 14.3 ns | 30.0 ns | 14.7 ns | 15.0 ns | 4.22 ns |
| dot | contig | f32 | 256 | 72.1 ns | 36.1 ns | 72.3 ns | 41.3 ns | 8.94 ns |
| dot | contig | f32 | 1000 | 341 ns | 68.9 ns | 73.9 ns | 73.4 ns | 20.9 ns |
| dot | contig | f32 | 10000 | 3.59 us | 502 ns | 513 ns | 503 ns | 340 ns |
| dot | contig | f32 | 100000 | 36.7 us | 4.60 us | 4.60 us | 4.64 us | 3.45 us |
| dot | contig | f32 | 1000000 | 362 us | 57.4 us | 54.2 us | 50.6 us | 52.5 us |
| dot | contig | f32 | 10000000 | 3.63 ms | 535 us | 535 us | 515 us | 657 us |
| axpy | contig | f32 | 1 | 2.18 ns | 284 ns | 2.44 ns | 2.49 ns | 3.52 ns |
| axpy | contig | f32 | 4 | 2.49 ns | 22.5 ns | 3.35 ns | 3.46 ns | 3.86 ns |
| axpy | contig | f32 | 16 | 7.71 ns | 24.9 ns | 8.48 ns | 8.60 ns | 7.36 ns |
| axpy | contig | f32 | 64 | 25.0 ns | 23.1 ns | 26.1 ns | 28.3 ns | 5.24 ns |
| axpy | contig | f32 | 256 | 98.6 ns | 28.1 ns | 32.0 ns | 31.9 ns | 10.9 ns |
| axpy | contig | f32 | 1000 | 370 ns | 46.7 ns | 50.1 ns | 50.1 ns | 23.5 ns |
| axpy | contig | f32 | 10000 | 3.67 us | 401 ns | 390 ns | 418 ns | 368 ns |
| axpy | contig | f32 | 100000 | 37.0 us | 3.53 us | 3.53 us | 3.54 us | 3.88 us |
| axpy | contig | f32 | 1000000 | 370 us | 60.2 us | 60.2 us | 56.3 us | 50.5 us |
| axpy | contig | f32 | 10000000 | 3.89 ms | 679 us | 537 us | 526 us | 726 us |
| axpySelf | contig | f32 | 1 | 2.21 ns | 251 ns | 2.64 ns | 2.65 ns | 3.21 ns |
| axpySelf | contig | f32 | 4 | 2.90 ns | 21.1 ns | 3.57 ns | 3.55 ns | 3.82 ns |
| axpySelf | contig | f32 | 16 | 7.85 ns | 23.8 ns | 8.58 ns | 8.56 ns | 7.68 ns |
| axpySelf | contig | f32 | 64 | 24.9 ns | 21.7 ns | 25.1 ns | 28.4 ns | 4.23 ns |
| axpySelf | contig | f32 | 256 | 99.5 ns | 26.0 ns | 32.3 ns | 32.6 ns | 7.87 ns |
| axpySelf | contig | f32 | 1000 | 372 ns | 46.5 ns | 51.0 ns | 50.4 ns | 23.6 ns |
| axpySelf | contig | f32 | 10000 | 3.66 us | 390 ns | 398 ns | 390 ns | 342 ns |
| axpySelf | contig | f32 | 100000 | 37.0 us | 3.61 us | 3.62 us | 3.62 us | 4.09 us |
| axpySelf | contig | f32 | 1000000 | 368 us | 55.0 us | 55.1 us | 57.5 us | 52.5 us |
| axpySelf | contig | f32 | 10000000 | 3.69 ms | 739 us | 736 us | 509 us | 712 us |
| scal | contig | f32 | 1 | 2.18 ns | 213 ns | 2.41 ns | 2.44 ns | 3.34 ns |
| scal | contig | f32 | 4 | 2.22 ns | 13.4 ns | 3.10 ns | 3.36 ns | 3.87 ns |
| scal | contig | f32 | 16 | 6.26 ns | 13.9 ns | 5.91 ns | 6.17 ns | 3.90 ns |
| scal | contig | f32 | 64 | 16.3 ns | 14.7 ns | 17.1 ns | 19.5 ns | 5.03 ns |
| scal | contig | f32 | 256 | 71.5 ns | 18.7 ns | 22.9 ns | 23.0 ns | 8.56 ns |
| scal | contig | f32 | 1000 | 220 ns | 31.9 ns | 36.0 ns | 36.0 ns | 14.6 ns |
| scal | contig | f32 | 10000 | 2.53 us | 222 ns | 227 ns | 248 ns | 131 ns |
| scal | contig | f32 | 100000 | 26.0 us | 2.70 us | 2.71 us | 2.71 us | 1.67 us |
| scal | contig | f32 | 1000000 | 260 us | 29.0 us | 29.0 us | 29.2 us | 30.6 us |
| scal | contig | f32 | 10000000 | 2.61 ms | 284 us | 285 us | 286 us | 348 us |
| mul | contig | f32 | 1 | 2.18 ns | 288 ns | 2.22 ns | 2.22 ns | - |
| mul | contig | f32 | 4 | 2.22 ns | 22.3 ns | 2.90 ns | 2.88 ns | - |
| mul | contig | f32 | 16 | 5.60 ns | 21.8 ns | 6.95 ns | 6.88 ns | - |
| mul | contig | f32 | 64 | 19.0 ns | 23.5 ns | 20.0 ns | 20.3 ns | - |
| mul | contig | f32 | 256 | 78.6 ns | 29.5 ns | 34.4 ns | 34.5 ns | - |
| mul | contig | f32 | 1000 | 280 ns | 54.2 ns | 59.0 ns | 58.9 ns | - |
| mul | contig | f32 | 10000 | 2.86 us | 481 ns | 489 ns | 490 ns | - |
| mul | contig | f32 | 100000 | 28.5 us | 4.55 us | 4.55 us | 4.56 us | - |
| mul | contig | f32 | 1000000 | 295 us | 58.9 us | 59.0 us | 59.7 us | - |
| mul | contig | f32 | 10000000 | 3.00 ms | 679 us | 673 us | 567 us | - |
| gemv | contig | f32 | 4 | 11.7 ns | 707 ns | 12.7 ns | 12.5 ns | 11.9 ns |
| gemv | contig | f32 | 16 | 82.6 ns | 759 ns | 83.1 ns | 83.4 ns | 29.6 ns |
| gemv | contig | f32 | 64 | 959 ns | 954 ns | 941 ns | 941 ns | 117 ns |
| gemv | contig | f32 | 288 | 24.2 us | 3.62 us | 3.72 us | 3.67 us | 2.26 us |
| gemv | contig | f32 | 1000 | 342 us | 38.3 us | 38.3 us | 37.8 us | 31.3 us |
| gemv | contig | f32 | 2000 | 1.41 ms | 149 us | 153 us | 150 us | 125 us |
| gemvNew | contig | f32 | 4 | 27.0 ns | 316 ns | 28.9 ns | 29.6 ns | 16.3 ns |
| gemvNew | contig | f32 | 16 | 109 ns | 371 ns | 110 ns | 112 ns | 29.9 ns |
| gemvNew | contig | f32 | 64 | 970 ns | 555 ns | 973 ns | 610 ns | 117 ns |
| gemvNew | contig | f32 | 288 | 24.1 us | 3.23 us | 3.32 us | 3.35 us | 2.25 us |
| gemvNew | contig | f32 | 1000 | 342 us | 37.9 us | 38.2 us | 37.8 us | 31.2 us |
| gemvNew | contig | f32 | 2000 | 1.41 ms | 149 us | 149 us | 151 us | 129 us |
| ger | contig | f32 | 4 | 13.9 ns | 41.9 ns | 14.1 ns | 14.0 ns | 15.5 ns |
| ger | contig | f32 | 16 | 128 ns | 61.4 ns | 63.7 ns | 64.8 ns | 97.2 ns |
| ger | contig | f32 | 64 | 1.58 us | 244 ns | 252 ns | 253 ns | 236 ns |
| ger | contig | f32 | 288 | 31.2 us | 3.53 us | 3.54 us | 3.55 us | 3.65 us |
| ger | contig | f32 | 1000 | 368 us | 41.5 us | 41.5 us | 41.0 us | 42.2 us |
| ger | contig | f32 | 2000 | 1.47 ms | 157 us | 157 us | 157 us | 162 us |
| gemm | contig | f32 | 4 | 42.4 ns | 750 ns | 43.6 ns | 43.6 ns | 21.5 ns |
| gemm | contig | f32 | 16 | 1.29 us | 880 ns | 1.30 us | 920 ns | 57.6 ns |
| gemm | contig | f32 | 64 | 61.1 us | 4.71 us | 3.88 us | 4.62 us | 1.65 us |
| gemm | contig | f32 | 288 | 7.24 ms | 239 us | 169 us | 159 us | 162 us |
| gemm | contig | f32 | 1000 | 401 ms | 6.61 ms | 6.62 ms | 6.42 ms | 6.52 ms |
| gemm | contig | f32 | 2000 | 3.18 s | 52.6 ms | 52.6 ms | 51.0 ms | 51.7 ms |
| gemmNew | contig | f32 | 4 | 119 ns | 262 ns | 121 ns | 122 ns | 13.8 ns |
| gemmNew | contig | f32 | 16 | 1.38 us | 367 ns | 386 ns | 393 ns | 52.7 ns |
| gemmNew | contig | f32 | 64 | 59.6 us | 3.88 us | 3.19 us | 3.96 us | 1.63 us |
| gemmNew | contig | f32 | 288 | 7.23 ms | 229 us | 163 us | 154 us | 160 us |
| gemmNew | contig | f32 | 1000 | 402 ms | 6.59 ms | 6.58 ms | 6.37 ms | 6.51 ms |
| gemmNew | contig | f32 | 2000 | 3.20 s | 52.3 ms | 52.2 ms | 50.8 ms | 51.8 ms |
| sum | strided | f32 | 1 | 2.19 ns | 206 ns | 2.22 ns | 2.22 ns | - |
| sum | strided | f32 | 4 | 2.18 ns | 25.3 ns | 2.24 ns | 2.24 ns | - |
| sum | strided | f32 | 16 | 2.51 ns | 27.7 ns | 3.14 ns | 3.14 ns | - |
| sum | strided | f32 | 64 | 10.1 ns | 39.9 ns | 10.1 ns | 10.2 ns | - |
| sum | strided | f32 | 256 | 69.5 ns | 85.6 ns | 69.5 ns | 69.6 ns | - |
| sum | strided | f32 | 1000 | 337 ns | 260 ns | 337 ns | 265 ns | - |
| sum | strided | f32 | 10000 | 3.57 us | 2.42 us | 3.57 us | 2.43 us | - |
| sum | strided | f32 | 100000 | 35.9 us | 23.7 us | 35.9 us | 23.8 us | - |
| sum | strided | f32 | 1000000 | 359 us | 237 us | 359 us | 240 us | - |
| sum | strided | f32 | 10000000 | 3.60 ms | 2.47 ms | 3.60 ms | 2.37 ms | - |
| dot | strided | f32 | 1 | 2.18 ns | 290 ns | 2.23 ns | 2.23 ns | 2.27 ns |
| dot | strided | f32 | 4 | 2.19 ns | 29.8 ns | 2.47 ns | 2.58 ns | 2.63 ns |
| dot | strided | f32 | 16 | 4.30 ns | 36.0 ns | 5.39 ns | 5.40 ns | 4.86 ns |
| dot | strided | f32 | 64 | 14.3 ns | 57.9 ns | 14.9 ns | 14.9 ns | 13.4 ns |
| dot | strided | f32 | 256 | 72.2 ns | 148 ns | 72.2 ns | 79.3 ns | 48.7 ns |
| dot | strided | f32 | 1000 | 341 ns | 498 ns | 349 ns | 351 ns | 195 ns |
| dot | strided | f32 | 10000 | 3.60 us | 4.62 us | 3.60 us | 3.61 us | 2.07 us |
| dot | strided | f32 | 100000 | 36.5 us | 45.9 us | 36.6 us | 36.2 us | 21.5 us |
| dot | strided | f32 | 1000000 | 362 us | 460 us | 362 us | 374 us | 224 us |
| dot | strided | f32 | 10000000 | 3.96 ms | 5.72 ms | 3.96 ms | 4.17 ms | 2.75 ms |
| axpy | strided | f32 | 1 | 2.18 ns | 284 ns | 2.56 ns | 2.53 ns | 3.79 ns |
| axpy | strided | f32 | 4 | 2.51 ns | 22.5 ns | 3.36 ns | 3.30 ns | 3.89 ns |
| axpy | strided | f32 | 16 | 6.79 ns | 25.1 ns | 9.32 ns | 9.34 ns | 6.43 ns |
| axpy | strided | f32 | 64 | 24.4 ns | 34.7 ns | 30.9 ns | 33.1 ns | 15.6 ns |
| axpy | strided | f32 | 256 | 97.7 ns | 73.1 ns | 106 ns | 78.1 ns | 52.6 ns |
| axpy | strided | f32 | 1000 | 373 ns | 234 ns | 243 ns | 243 ns | 198 ns |
| axpy | strided | f32 | 10000 | 3.68 us | 2.06 us | 2.06 us | 2.06 us | 1.97 us |
| axpy | strided | f32 | 100000 | 37.6 us | 20.4 us | 20.5 us | 20.5 us | 20.2 us |
| axpy | strided | f32 | 1000000 | 382 us | 206 us | 206 us | 210 us | 208 us |
| axpy | strided | f32 | 10000000 | 4.53 ms | 3.26 ms | 3.26 ms | 2.93 ms | 3.35 ms |
| axpySelf | strided | f32 | 1 | 2.21 ns | 241 ns | 2.65 ns | 2.65 ns | 3.41 ns |
| axpySelf | strided | f32 | 4 | 3.10 ns | 20.9 ns | 3.60 ns | 3.56 ns | 4.14 ns |
| axpySelf | strided | f32 | 16 | 7.98 ns | 23.6 ns | 8.59 ns | 8.59 ns | 6.44 ns |
| axpySelf | strided | f32 | 64 | 24.9 ns | 32.5 ns | 25.5 ns | 27.6 ns | 15.7 ns |
| axpySelf | strided | f32 | 256 | 99.5 ns | 68.0 ns | 108 ns | 72.9 ns | 52.6 ns |
| axpySelf | strided | f32 | 1000 | 372 ns | 216 ns | 225 ns | 227 ns | 200 ns |
| axpySelf | strided | f32 | 10000 | 3.68 us | 2.02 us | 2.02 us | 2.03 us | 1.98 us |
| axpySelf | strided | f32 | 100000 | 36.8 us | 20.2 us | 20.2 us | 20.2 us | 20.2 us |
| axpySelf | strided | f32 | 1000000 | 378 us | 209 us | 209 us | 211 us | 208 us |
| axpySelf | strided | f32 | 10000000 | 4.40 ms | 3.20 ms | 3.17 ms | 3.20 ms | 3.35 ms |
| scal | strided | f32 | 1 | 2.25 ns | 215 ns | 2.41 ns | 2.48 ns | 3.30 ns |
| scal | strided | f32 | 4 | 2.21 ns | 13.6 ns | 2.99 ns | 3.07 ns | 3.71 ns |
| scal | strided | f32 | 16 | 5.48 ns | 15.2 ns | 5.96 ns | 5.32 ns | 5.62 ns |
| scal | strided | f32 | 64 | 16.3 ns | 21.0 ns | 17.0 ns | 20.2 ns | 11.2 ns |
| scal | strided | f32 | 256 | 71.6 ns | 40.6 ns | 79.4 ns | 46.5 ns | 36.7 ns |
| scal | strided | f32 | 1000 | 238 ns | 130 ns | 138 ns | 147 ns | 141 ns |
| scal | strided | f32 | 10000 | 2.60 us | 1.10 us | 1.10 us | 1.11 us | 1.32 us |
| scal | strided | f32 | 100000 | 26.0 us | 10.7 us | 10.7 us | 10.7 us | 12.9 us |
| scal | strided | f32 | 1000000 | 262 us | 109 us | 109 us | 109 us | 129 us |
| scal | strided | f32 | 10000000 | 2.78 ms | 1.41 ms | 1.41 ms | 1.13 ms | 1.47 ms |
| mul | strided | f32 | 1 | 2.17 ns | 288 ns | 2.34 ns | 2.37 ns | - |
| mul | strided | f32 | 4 | 2.21 ns | 22.0 ns | 3.07 ns | 3.02 ns | - |
| mul | strided | f32 | 16 | 5.80 ns | 24.8 ns | 6.40 ns | 6.24 ns | - |
| mul | strided | f32 | 64 | 19.0 ns | 34.5 ns | 21.5 ns | 19.0 ns | - |
| mul | strided | f32 | 256 | 78.7 ns | 72.8 ns | 89.0 ns | 89.1 ns | - |
| mul | strided | f32 | 1000 | 277 ns | 229 ns | 295 ns | 244 ns | - |
| mul | strided | f32 | 10000 | 2.92 us | 2.04 us | 2.98 us | 2.06 us | - |
| mul | strided | f32 | 100000 | 29.4 us | 20.4 us | 31.5 us | 20.6 us | - |
| mul | strided | f32 | 1000000 | 298 us | 211 us | 312 us | 206 us | - |
| mul | strided | f32 | 10000000 | 3.68 ms | 3.01 ms | 3.79 ms | 3.74 ms | - |
| gemv | strided | f32 | 4 | 14.7 ns | 1.08 us | 15.1 ns | 15.4 ns | 22.0 ns |
| gemv | strided | f32 | 16 | 87.9 ns | 1.13 us | 86.1 ns | 86.5 ns | 35.6 ns |
| gemv | strided | f32 | 64 | 953 ns | 1.38 us | 946 ns | 946 ns | 150 ns |
| gemv | strided | f32 | 288 | 24.3 us | 4.84 us | 24.4 us | 4.65 us | 2.54 us |
| gemv | strided | f32 | 1000 | 347 us | 51.6 us | 51.3 us | 49.1 us | 35.7 us |
| gemv | strided | f32 | 2000 | 1.42 ms | 175 us | 175 us | 168 us | 135 us |
| gemvNew | strided | f32 | 4 | 32.0 ns | 756 ns | 31.6 ns | 31.2 ns | 25.3 ns |
| gemvNew | strided | f32 | 16 | 111 ns | 820 ns | 110 ns | 113 ns | 33.9 ns |
| gemvNew | strided | f32 | 64 | 978 ns | 1.04 us | 978 ns | 990 ns | 128 ns |
| gemvNew | strided | f32 | 288 | 24.2 us | 4.24 us | 24.3 us | 4.27 us | 2.45 us |
| gemvNew | strided | f32 | 1000 | 347 us | 53.9 us | 53.9 us | 49.2 us | 35.5 us |
| gemvNew | strided | f32 | 2000 | 1.42 ms | 172 us | 171 us | 166 us | 135 us |
| ger | strided | f32 | 4 | 16.6 ns | 44.2 ns | 16.4 ns | 16.5 ns | 18.3 ns |
| ger | strided | f32 | 16 | 137 ns | 128 ns | 134 ns | 134 ns | 99.0 ns |
| ger | strided | f32 | 64 | 1.59 us | 995 ns | 996 ns | 998 ns | 229 ns |
| ger | strided | f32 | 288 | 30.0 us | 18.2 us | 18.2 us | 17.6 us | 2.77 us |
| ger | strided | f32 | 1000 | 358 us | 210 us | 211 us | 210 us | 39.1 us |
| ger | strided | f32 | 2000 | 1.42 ms | 828 us | 829 us | 830 us | 149 us |
| gemm | strided | f32 | 4 | 42.8 ns | 1.94 us | 43.6 ns | 44.0 ns | 21.2 ns |
| gemm | strided | f32 | 16 | 1.29 us | 3.20 us | 1.29 us | 1.32 us | 58.1 ns |
| gemm | strided | f32 | 64 | 61.1 us | 24.4 us | 24.2 us | 24.4 us | 1.70 us |
| gemm | strided | f32 | 288 | 9.73 ms | 560 us | 562 us | 561 us | 165 us |
| gemm | strided | f32 | 1000 | 400 ms | 11.4 ms | 11.4 ms | 11.3 ms | 6.54 ms |
| gemm | strided | f32 | 2000 | 3.07 s | 72.2 ms | 72.1 ms | 71.1 ms | 52.0 ms |
| gemmNew | strided | f32 | 4 | 119 ns | 1.44 us | 121 ns | 124 ns | 13.6 ns |
| gemmNew | strided | f32 | 16 | 1.38 us | 2.63 us | 1.40 us | 1.40 us | 52.8 ns |
| gemmNew | strided | f32 | 64 | 59.4 us | 23.1 us | 22.7 us | 23.1 us | 1.66 us |
| gemmNew | strided | f32 | 288 | 9.59 ms | 540 us | 541 us | 542 us | 163 us |
| gemmNew | strided | f32 | 1000 | 401 ms | 11.2 ms | 11.2 ms | 11.1 ms | 6.51 ms |
| gemmNew | strided | f32 | 2000 | 3.08 s | 70.8 ms | 70.8 ms | 69.5 ms | 52.2 ms |
| sum | colmajor | f32 | 1 | 2.74 ns | 224 ns | 3.73 ns | 3.80 ns | - |
| sum | colmajor | f32 | 4 | 3.05 ns | 349 ns | 4.08 ns | 4.09 ns | - |
| sum | colmajor | f32 | 16 | 7.42 ns | 347 ns | 8.37 ns | 8.43 ns | - |
| sum | colmajor | f32 | 64 | 34.7 ns | 349 ns | 35.4 ns | 35.4 ns | - |
| sum | colmajor | f32 | 256 | 187 ns | 354 ns | 188 ns | 211 ns | - |
| sum | colmajor | f32 | 1000 | 789 ns | 365 ns | 814 ns | 413 ns | - |
| sum | colmajor | f32 | 10000 | 8.09 us | 576 ns | 630 ns | 622 ns | - |
| sum | colmajor | f32 | 100000 | 81.4 us | 2.64 us | 2.70 us | 2.70 us | - |
| sum | colmajor | f32 | 1000000 | 818 us | 27.4 us | 27.5 us | 30.5 us | - |
| sum | colmajor | f32 | 10000000 | 8.18 ms | 249 us | 249 us | 249 us | - |
| dot | colmajor | f32 | 1 | 3.74 ns | 339 ns | 4.47 ns | 4.51 ns | 2.63 ns |
| dot | colmajor | f32 | 4 | 4.30 ns | 536 ns | 5.47 ns | 5.54 ns | 2.77 ns |
| dot | colmajor | f32 | 16 | 9.43 ns | 539 ns | 10.4 ns | 10.5 ns | 4.37 ns |
| dot | colmajor | f32 | 64 | 38.3 ns | 537 ns | 40.1 ns | 39.9 ns | 4.22 ns |
| dot | colmajor | f32 | 256 | 197 ns | 543 ns | 201 ns | 221 ns | 8.96 ns |
| dot | colmajor | f32 | 1000 | 804 ns | 578 ns | 822 ns | 828 ns | 20.4 ns |
| dot | colmajor | f32 | 10000 | 8.15 us | 1.02 us | 1.08 us | 1.09 us | 342 ns |
| dot | colmajor | f32 | 100000 | 82.3 us | 5.37 us | 5.42 us | 5.51 us | 2.88 us |
| dot | colmajor | f32 | 1000000 | 825 us | 56.5 us | 56.8 us | 55.5 us | 56.5 us |
| dot | colmajor | f32 | 10000000 | 8.18 ms | 493 us | 492 us | 529 us | 643 us |
| axpy | colmajor | f32 | 1 | 2.51 ns | 265 ns | 3.98 ns | 4.07 ns | 3.54 ns |
| axpy | colmajor | f32 | 4 | 3.85 ns | 372 ns | 4.97 ns | 5.07 ns | 3.99 ns |
| axpy | colmajor | f32 | 16 | 11.3 ns | 554 ns | 11.6 ns | 11.7 ns | 7.03 ns |
| axpy | colmajor | f32 | 64 | 39.8 ns | 577 ns | 46.4 ns | 51.1 ns | 5.23 ns |
| axpy | colmajor | f32 | 256 | 154 ns | 682 ns | 165 ns | 164 ns | 10.9 ns |
| axpy | colmajor | f32 | 1000 | 583 ns | 1.05 us | 592 ns | 594 ns | 23.4 ns |
| axpy | colmajor | f32 | 10000 | 5.89 us | 5.57 us | 6.00 us | 5.90 us | 366 ns |
| axpy | colmajor | f32 | 100000 | 68.1 us | 51.8 us | 60.2 us | 59.9 us | 3.08 us |
| axpy | colmajor | f32 | 1000000 | 605 us | 541 us | 619 us | 620 us | 54.0 us |
| axpy | colmajor | f32 | 10000000 | 6.95 ms | 4.99 ms | 5.88 ms | 5.99 ms | 700 us |
| axpySelf | colmajor | f32 | 1 | 3.37 ns | 234 ns | 4.19 ns | 4.20 ns | 3.22 ns |
| axpySelf | colmajor | f32 | 4 | 4.42 ns | 351 ns | 5.26 ns | 5.26 ns | 3.84 ns |
| axpySelf | colmajor | f32 | 16 | 12.1 ns | 485 ns | 12.6 ns | 12.9 ns | 7.67 ns |
| axpySelf | colmajor | f32 | 64 | 47.3 ns | 509 ns | 48.7 ns | 53.5 ns | 4.58 ns |
| axpySelf | colmajor | f32 | 256 | 168 ns | 621 ns | 178 ns | 183 ns | 6.69 ns |
| axpySelf | colmajor | f32 | 1000 | 635 ns | 984 ns | 644 ns | 646 ns | 23.4 ns |
| axpySelf | colmajor | f32 | 10000 | 6.42 us | 5.45 us | 6.44 us | 6.44 us | 340 ns |
| axpySelf | colmajor | f32 | 100000 | 64.7 us | 51.3 us | 64.7 us | 65.1 us | 2.92 us |
| axpySelf | colmajor | f32 | 1000000 | 648 us | 514 us | 647 us | 645 us | 49.7 us |
| axpySelf | colmajor | f32 | 10000000 | 6.52 ms | 4.96 ms | 6.41 ms | 6.43 ms | 694 us |
| scal | colmajor | f32 | 1 | 2.49 ns | 201 ns | 3.94 ns | 3.98 ns | 3.34 ns |
| scal | colmajor | f32 | 4 | 3.30 ns | 266 ns | 4.54 ns | 4.59 ns | 4.03 ns |
| scal | colmajor | f32 | 16 | 8.72 ns | 367 ns | 10.2 ns | 9.30 ns | 4.48 ns |
| scal | colmajor | f32 | 64 | 28.4 ns | 383 ns | 31.9 ns | 39.1 ns | 5.08 ns |
| scal | colmajor | f32 | 256 | 111 ns | 470 ns | 126 ns | 118 ns | 8.51 ns |
| scal | colmajor | f32 | 1000 | 415 ns | 682 ns | 432 ns | 380 ns | 15.2 ns |
| scal | colmajor | f32 | 10000 | 4.03 us | 3.35 us | 4.05 us | 3.51 us | 131 ns |
| scal | colmajor | f32 | 100000 | 41.5 us | 31.0 us | 38.3 us | 31.5 us | 1.67 us |
| scal | colmajor | f32 | 1000000 | 382 us | 306 us | 382 us | 319 us | 30.6 us |
| scal | colmajor | f32 | 10000000 | 3.80 ms | 3.06 ms | 3.81 ms | 3.20 ms | 358 us |
| mul | colmajor | f32 | 1 | 2.44 ns | 267 ns | 3.34 ns | 3.36 ns | - |
| mul | colmajor | f32 | 4 | 3.51 ns | 360 ns | 4.24 ns | 4.27 ns | - |
| mul | colmajor | f32 | 16 | 12.0 ns | 538 ns | 9.42 ns | 9.57 ns | - |
| mul | colmajor | f32 | 64 | 40.6 ns | 563 ns | 36.8 ns | 37.2 ns | - |
| mul | colmajor | f32 | 256 | 142 ns | 676 ns | 132 ns | 136 ns | - |
| mul | colmajor | f32 | 1000 | 542 ns | 1.04 us | 468 ns | 483 ns | - |
| mul | colmajor | f32 | 10000 | 5.42 us | 5.53 us | 4.79 us | 4.86 us | - |
| mul | colmajor | f32 | 100000 | 61.0 us | 51.4 us | 48.5 us | 49.6 us | - |
| mul | colmajor | f32 | 1000000 | 535 us | 522 us | 497 us | 494 us | - |
| mul | colmajor | f32 | 10000000 | 6.19 ms | 4.96 ms | 4.66 ms | 4.70 ms | - |
| gemv | colmajor | f32 | 4 | 11.7 ns | 710 ns | 12.5 ns | 12.7 ns | 15.6 ns |
| gemv | colmajor | f32 | 16 | 82.7 ns | 795 ns | 83.1 ns | 83.3 ns | 16.2 ns |
| gemv | colmajor | f32 | 64 | 944 ns | 900 ns | 941 ns | 943 ns | 89.8 ns |
| gemv | colmajor | f32 | 288 | 24.4 us | 5.63 us | 24.5 us | 6.53 us | 2.01 us |
| gemv | colmajor | f32 | 1000 | 408 us | 72.0 us | 71.9 us | 72.9 us | 33.4 us |
| gemv | colmajor | f32 | 2000 | 1.60 ms | 279 us | 278 us | 277 us | 131 us |
| gemvNew | colmajor | f32 | 4 | 27.2 ns | 354 ns | 29.1 ns | 29.4 ns | 15.6 ns |
| gemvNew | colmajor | f32 | 16 | 108 ns | 438 ns | 113 ns | 113 ns | 16.6 ns |
| gemvNew | colmajor | f32 | 64 | 970 ns | 580 ns | 973 ns | 984 ns | 86.2 ns |
| gemvNew | colmajor | f32 | 288 | 24.4 us | 5.31 us | 24.5 us | 6.27 us | 2.01 us |
| gemvNew | colmajor | f32 | 1000 | 404 us | 71.2 us | 72.1 us | 70.5 us | 33.7 us |
| gemvNew | colmajor | f32 | 2000 | 1.60 ms | 279 us | 279 us | 268 us | 139 us |
| ger | colmajor | f32 | 4 | 13.3 ns | 42.1 ns | 14.2 ns | 14.2 ns | 15.6 ns |
| ger | colmajor | f32 | 16 | 128 ns | 59.4 ns | 65.2 ns | 63.7 ns | 97.7 ns |
| ger | colmajor | f32 | 64 | 1.59 us | 237 ns | 269 ns | 251 ns | 229 ns |
| ger | colmajor | f32 | 288 | 31.9 us | 3.58 us | 3.62 us | 3.58 us | 3.08 us |
| ger | colmajor | f32 | 1000 | 414 us | 41.5 us | 41.5 us | 41.5 us | 38.4 us |
| ger | colmajor | f32 | 2000 | 1.65 ms | 160 us | 160 us | 159 us | 138 us |
| gemm | colmajor | f32 | 4 | 42.8 ns | 1.94 us | 43.6 ns | 43.9 ns | 21.5 ns |
| gemm | colmajor | f32 | 16 | 1.31 us | 3.18 us | 1.32 us | 1.32 us | 57.3 ns |
| gemm | colmajor | f32 | 64 | 61.1 us | 24.3 us | 24.2 us | 24.4 us | 1.65 us |
| gemm | colmajor | f32 | 288 | 7.06 ms | 560 us | 562 us | 562 us | 162 us |
| gemm | colmajor | f32 | 1000 | 406 ms | 11.6 ms | 11.6 ms | 11.5 ms | 6.49 ms |
| gemm | colmajor | f32 | 2000 | 3.25 s | 73.3 ms | 73.3 ms | 71.7 ms | 52.0 ms |
| gemmNew | colmajor | f32 | 4 | 119 ns | 1.44 us | 121 ns | 124 ns | 29.6 ns |
| gemmNew | colmajor | f32 | 16 | 1.38 us | 2.59 us | 1.39 us | 1.40 us | 54.9 ns |
| gemmNew | colmajor | f32 | 64 | 59.6 us | 23.1 us | 22.8 us | 23.0 us | 1.70 us |
| gemmNew | colmajor | f32 | 288 | 7.06 ms | 541 us | 542 us | 542 us | 168 us |
| gemmNew | colmajor | f32 | 1000 | 407 ms | 11.1 ms | 11.2 ms | 11.0 ms | 6.57 ms |
| gemmNew | colmajor | f32 | 2000 | 3.32 s | 71.4 ms | 71.3 ms | 69.9 ms | 52.6 ms |
| sum | contig | f64 | 1 | 2.17 ns | 229 ns | 2.22 ns | 2.23 ns | - |
| sum | contig | f64 | 4 | 2.19 ns | 25.3 ns | 2.34 ns | 2.26 ns | - |
| sum | contig | f64 | 16 | 2.45 ns | 25.5 ns | 3.20 ns | 3.19 ns | - |
| sum | contig | f64 | 64 | 8.98 ns | 25.7 ns | 9.30 ns | 9.29 ns | - |
| sum | contig | f64 | 256 | 69.3 ns | 28.8 ns | 69.2 ns | 41.2 ns | - |
| sum | contig | f64 | 1000 | 336 ns | 45.5 ns | 50.4 ns | 55.7 ns | - |
| sum | contig | f64 | 10000 | 3.57 us | 365 ns | 371 ns | 374 ns | - |
| sum | contig | f64 | 100000 | 35.9 us | 3.37 us | 3.38 us | 2.58 us | - |
| sum | contig | f64 | 1000000 | 359 us | 48.9 us | 49.0 us | 49.1 us | - |
| sum | contig | f64 | 10000000 | 3.59 ms | 488 us | 487 us | 494 us | - |
| dot | contig | f64 | 1 | 2.18 ns | 305 ns | 2.27 ns | 2.25 ns | 2.84 ns |
| dot | contig | f64 | 4 | 2.20 ns | 29.2 ns | 2.59 ns | 2.55 ns | 3.33 ns |
| dot | contig | f64 | 16 | 4.32 ns | 29.5 ns | 5.41 ns | 5.41 ns | 3.61 ns |
| dot | contig | f64 | 64 | 14.6 ns | 30.7 ns | 14.6 ns | 14.5 ns | 5.59 ns |
| dot | contig | f64 | 256 | 71.9 ns | 39.4 ns | 71.9 ns | 43.9 ns | 13.8 ns |
| dot | contig | f64 | 1000 | 341 ns | 73.5 ns | 78.9 ns | 79.4 ns | 40.5 ns |
| dot | contig | f64 | 10000 | 3.61 us | 585 ns | 587 ns | 590 ns | 655 ns |
| dot | contig | f64 | 100000 | 36.2 us | 10.3 us | 10.3 us | 10.4 us | 10.00 us |
| dot | contig | f64 | 1000000 | 373 us | 108 us | 109 us | 112 us | 95.8 us |
| dot | contig | f64 | 10000000 | 3.96 ms | 1.58 ms | 1.59 ms | 1.61 ms | 2.18 ms |
| axpy | contig | f64 | 1 | 2.19 ns | 287 ns | 2.50 ns | 2.48 ns | 3.64 ns |
| axpy | contig | f64 | 4 | 2.57 ns | 22.3 ns | 3.26 ns | 3.29 ns | 3.98 ns |
| axpy | contig | f64 | 16 | 6.82 ns | 22.4 ns | 8.53 ns | 8.49 ns | 5.26 ns |
| axpy | contig | f64 | 64 | 24.8 ns | 25.9 ns | 25.7 ns | 29.4 ns | 6.15 ns |
| axpy | contig | f64 | 256 | 99.5 ns | 35.2 ns | 37.5 ns | 38.3 ns | 14.2 ns |
| axpy | contig | f64 | 1000 | 372 ns | 70.9 ns | 74.5 ns | 74.7 ns | 41.9 ns |
| axpy | contig | f64 | 10000 | 3.78 us | 746 ns | 745 ns | 756 ns | 712 ns |
| axpy | contig | f64 | 100000 | 40.0 us | 11.0 us | 10.9 us | 10.8 us | 10.6 us |
| axpy | contig | f64 | 1000000 | 381 us | 117 us | 117 us | 118 us | 101 us |
| axpy | contig | f64 | 10000000 | 4.17 ms | 2.27 ms | 2.25 ms | 2.31 ms | 3.02 ms |
| axpySelf | contig | f64 | 1 | 2.22 ns | 257 ns | 2.78 ns | 2.86 ns | 3.42 ns |
| axpySelf | contig | f64 | 4 | 2.85 ns | 21.0 ns | 3.60 ns | 3.62 ns | 3.97 ns |
| axpySelf | contig | f64 | 16 | 7.78 ns | 21.4 ns | 8.63 ns | 8.58 ns | 4.02 ns |
| axpySelf | contig | f64 | 64 | 24.6 ns | 23.9 ns | 25.2 ns | 29.8 ns | 7.05 ns |
| axpySelf | contig | f64 | 256 | 93.5 ns | 34.0 ns | 39.9 ns | 39.8 ns | 10.4 ns |
| axpySelf | contig | f64 | 1000 | 349 ns | 69.3 ns | 74.2 ns | 74.1 ns | 30.4 ns |
| axpySelf | contig | f64 | 10000 | 3.72 us | 745 ns | 755 ns | 752 ns | 712 ns |
| axpySelf | contig | f64 | 100000 | 36.8 us | 10.7 us | 10.7 us | 10.7 us | 11.1 us |
| axpySelf | contig | f64 | 1000000 | 367 us | 119 us | 119 us | 121 us | 104 us |
| axpySelf | contig | f64 | 10000000 | 4.31 ms | 2.54 ms | 2.55 ms | 2.53 ms | 3.05 ms |
| scal | contig | f64 | 1 | 2.17 ns | 193 ns | 2.52 ns | 2.42 ns | 3.43 ns |
| scal | contig | f64 | 4 | 2.24 ns | 13.0 ns | 3.10 ns | 3.27 ns | 3.92 ns |
| scal | contig | f64 | 16 | 4.76 ns | 13.7 ns | 6.02 ns | 6.21 ns | 5.98 ns |
| scal | contig | f64 | 64 | 16.0 ns | 15.7 ns | 17.2 ns | 20.5 ns | 5.42 ns |
| scal | contig | f64 | 256 | 70.8 ns | 23.5 ns | 27.5 ns | 27.0 ns | 10.9 ns |
| scal | contig | f64 | 1000 | 254 ns | 51.2 ns | 55.3 ns | 54.3 ns | 32.0 ns |
| scal | contig | f64 | 10000 | 2.61 us | 558 ns | 565 ns | 567 ns | 359 ns |
| scal | contig | f64 | 100000 | 26.2 us | 5.37 us | 5.37 us | 5.37 us | 3.70 us |
| scal | contig | f64 | 1000000 | 263 us | 57.6 us | 57.6 us | 57.7 us | 63.1 us |
| scal | contig | f64 | 10000000 | 2.79 ms | 955 us | 959 us | 570 us | 1.08 ms |
| mul | contig | f64 | 1 | 2.18 ns | 291 ns | 2.22 ns | 2.23 ns | - |
| mul | contig | f64 | 4 | 2.26 ns | 22.0 ns | 2.80 ns | 2.88 ns | - |
| mul | contig | f64 | 16 | 6.57 ns | 24.6 ns | 6.90 ns | 6.93 ns | - |
| mul | contig | f64 | 64 | 23.0 ns | 26.3 ns | 20.3 ns | 20.0 ns | - |
| mul | contig | f64 | 256 | 74.9 ns | 39.7 ns | 42.3 ns | 42.6 ns | - |
| mul | contig | f64 | 1000 | 289 ns | 89.0 ns | 93.5 ns | 93.6 ns | - |
| mul | contig | f64 | 10000 | 2.99 us | 935 ns | 945 ns | 947 ns | - |
| mul | contig | f64 | 100000 | 30.7 us | 10.8 us | 10.9 us | 10.8 us | - |
| mul | contig | f64 | 1000000 | 307 us | 115 us | 115 us | 117 us | - |
| mul | contig | f64 | 10000000 | 3.75 ms | 2.30 ms | 2.31 ms | 2.28 ms | - |
| gemv | contig | f64 | 4 | 11.7 ns | 722 ns | 12.5 ns | 12.5 ns | 17.4 ns |
| gemv | contig | f64 | 16 | 82.4 ns | 779 ns | 82.6 ns | 82.5 ns | 30.3 ns |
| gemv | contig | f64 | 64 | 943 ns | 1.05 us | 948 ns | 945 ns | 205 ns |
| gemv | contig | f64 | 288 | 24.3 us | 5.53 us | 5.59 us | 5.37 us | 4.71 us |
| gemv | contig | f64 | 1000 | 342 us | 61.5 us | 61.6 us | 58.1 us | 67.7 us |
| gemv | contig | f64 | 2000 | 1.41 ms | 230 us | 231 us | 222 us | 305 us |
| gemvNew | contig | f64 | 4 | 27.0 ns | 322 ns | 28.9 ns | 29.2 ns | 17.4 ns |
| gemvNew | contig | f64 | 16 | 107 ns | 380 ns | 105 ns | 107 ns | 30.2 ns |
| gemvNew | contig | f64 | 64 | 962 ns | 624 ns | 959 ns | 729 ns | 216 ns |
| gemvNew | contig | f64 | 288 | 24.2 us | 5.11 us | 5.15 us | 4.95 us | 4.71 us |
| gemvNew | contig | f64 | 1000 | 343 us | 61.3 us | 60.9 us | 58.9 us | 67.7 us |
| gemvNew | contig | f64 | 2000 | 1.41 ms | 226 us | 227 us | 224 us | 303 us |
| ger | contig | f64 | 4 | 13.2 ns | 39.6 ns | 14.1 ns | 14.1 ns | 15.9 ns |
| ger | contig | f64 | 16 | 129 ns | 68.5 ns | 71.8 ns | 72.9 ns | 55.0 ns |
| ger | contig | f64 | 64 | 1.58 us | 370 ns | 372 ns | 369 ns | 405 ns |
| ger | contig | f64 | 288 | 31.1 us | 6.56 us | 6.57 us | 6.58 us | 7.00 us |
| ger | contig | f64 | 1000 | 372 us | 79.7 us | 79.8 us | 79.5 us | 80.9 us |
| ger | contig | f64 | 2000 | 1.47 ms | 305 us | 305 us | 305 us | 376 us |
| gemm | contig | f64 | 4 | 41.9 ns | 749 ns | 43.4 ns | 43.3 ns | 21.1 ns |
| gemm | contig | f64 | 16 | 1.28 us | 922 ns | 1.32 us | 967 ns | 69.2 ns |
| gemm | contig | f64 | 64 | 61.3 us | 7.64 us | 5.46 us | 7.51 us | 3.37 us |
| gemm | contig | f64 | 288 | 9.94 ms | 477 us | 336 us | 329 us | 390 us |
| gemm | contig | f64 | 1000 | 429 ms | 13.8 ms | 13.8 ms | 13.8 ms | 15.1 ms |
| gemm | contig | f64 | 2000 | 3.24 s | 110 ms | 110 ms | 109 ms | 119 ms |
| gemmNew | contig | f64 | 4 | 122 ns | 249 ns | 122 ns | 124 ns | 14.1 ns |
| gemmNew | contig | f64 | 16 | 1.39 us | 431 ns | 453 ns | 447 ns | 65.3 ns |
| gemmNew | contig | f64 | 64 | 60.9 us | 6.59 us | 4.58 us | 6.74 us | 3.32 us |
| gemmNew | contig | f64 | 288 | 9.98 ms | 464 us | 327 us | 320 us | 389 us |
| gemmNew | contig | f64 | 1000 | 429 ms | 13.8 ms | 13.8 ms | 13.7 ms | 15.2 ms |
| gemmNew | contig | f64 | 2000 | 3.23 s | 108 ms | 108 ms | 108 ms | 119 ms |
| sum | strided | f64 | 1 | 2.18 ns | 225 ns | 2.22 ns | 2.22 ns | - |
| sum | strided | f64 | 4 | 2.19 ns | 25.4 ns | 2.25 ns | 2.24 ns | - |
| sum | strided | f64 | 16 | 2.45 ns | 28.2 ns | 3.16 ns | 3.16 ns | - |
| sum | strided | f64 | 64 | 8.97 ns | 39.8 ns | 9.66 ns | 9.55 ns | - |
| sum | strided | f64 | 256 | 69.2 ns | 86.8 ns | 69.3 ns | 69.3 ns | - |
| sum | strided | f64 | 1000 | 336 ns | 265 ns | 336 ns | 273 ns | - |
| sum | strided | f64 | 10000 | 3.57 us | 2.64 us | 3.57 us | 2.66 us | - |
| sum | strided | f64 | 100000 | 35.9 us | 26.2 us | 35.9 us | 26.3 us | - |
| sum | strided | f64 | 1000000 | 359 us | 262 us | 359 us | 265 us | - |
| sum | strided | f64 | 10000000 | 3.98 ms | 6.77 ms | 4.06 ms | 6.33 ms | - |
| dot | strided | f64 | 1 | 2.18 ns | 307 ns | 2.22 ns | 2.24 ns | 3.06 ns |
| dot | strided | f64 | 4 | 2.20 ns | 29.5 ns | 2.45 ns | 2.73 ns | 3.55 ns |
| dot | strided | f64 | 16 | 4.20 ns | 36.3 ns | 5.32 ns | 5.33 ns | 5.94 ns |
| dot | strided | f64 | 64 | 14.6 ns | 58.2 ns | 14.9 ns | 14.4 ns | 14.4 ns |
| dot | strided | f64 | 256 | 71.9 ns | 148 ns | 72.0 ns | 79.2 ns | 49.4 ns |
| dot | strided | f64 | 1000 | 341 ns | 497 ns | 348 ns | 357 ns | 190 ns |
| dot | strided | f64 | 10000 | 3.60 us | 4.92 us | 3.61 us | 3.62 us | 1.87 us |
| dot | strided | f64 | 100000 | 36.7 us | 49.3 us | 36.7 us | 36.3 us | 24.4 us |
| dot | strided | f64 | 1000000 | 373 us | 536 us | 369 us | 384 us | 267 us |
| dot | strided | f64 | 10000000 | 5.05 ms | 11.0 ms | 5.01 ms | 5.13 ms | 5.52 ms |
| axpy | strided | f64 | 1 | 2.19 ns | 289 ns | 2.45 ns | 2.45 ns | 3.57 ns |
| axpy | strided | f64 | 4 | 2.48 ns | 22.6 ns | 3.24 ns | 3.23 ns | 4.40 ns |
| axpy | strided | f64 | 16 | 7.60 ns | 24.8 ns | 7.65 ns | 8.76 ns | 6.47 ns |
| axpy | strided | f64 | 64 | 24.9 ns | 34.3 ns | 25.1 ns | 27.1 ns | 15.8 ns |
| axpy | strided | f64 | 256 | 98.9 ns | 72.7 ns | 107 ns | 78.1 ns | 52.9 ns |
| axpy | strided | f64 | 1000 | 371 ns | 236 ns | 246 ns | 249 ns | 201 ns |
| axpy | strided | f64 | 10000 | 3.73 us | 2.13 us | 2.15 us | 2.16 us | 2.19 us |
| axpy | strided | f64 | 100000 | 39.4 us | 24.5 us | 24.5 us | 23.7 us | 25.2 us |
| axpy | strided | f64 | 1000000 | 397 us | 255 us | 255 us | 251 us | 274 us |
| axpy | strided | f64 | 10000000 | 7.23 ms | 6.92 ms | 6.92 ms | 7.16 ms | 7.83 ms |
| axpySelf | strided | f64 | 1 | 2.22 ns | 248 ns | 2.78 ns | 2.94 ns | 3.40 ns |
| axpySelf | strided | f64 | 4 | 2.85 ns | 20.9 ns | 3.61 ns | 3.63 ns | 4.25 ns |
| axpySelf | strided | f64 | 16 | 7.78 ns | 24.0 ns | 9.42 ns | 8.58 ns | 6.51 ns |
| axpySelf | strided | f64 | 64 | 24.6 ns | 32.5 ns | 25.2 ns | 27.4 ns | 15.7 ns |
| axpySelf | strided | f64 | 256 | 95.6 ns | 68.2 ns | 105 ns | 72.8 ns | 52.4 ns |
| axpySelf | strided | f64 | 1000 | 352 ns | 216 ns | 223 ns | 231 ns | 200 ns |
| axpySelf | strided | f64 | 10000 | 3.59 us | 2.15 us | 2.16 us | 2.19 us | 2.19 us |
| axpySelf | strided | f64 | 100000 | 37.8 us | 23.3 us | 23.6 us | 23.3 us | 25.1 us |
| axpySelf | strided | f64 | 1000000 | 377 us | 220 us | 221 us | 252 us | 218 us |
| axpySelf | strided | f64 | 10000000 | 8.06 ms | 7.79 ms | 7.82 ms | 7.82 ms | 7.88 ms |
| scal | strided | f64 | 1 | 2.17 ns | 193 ns | 2.22 ns | 2.24 ns | 3.37 ns |
| scal | strided | f64 | 4 | 2.21 ns | 13.7 ns | 2.71 ns | 2.65 ns | 3.93 ns |
| scal | strided | f64 | 16 | 6.01 ns | 15.3 ns | 5.52 ns | 5.40 ns | 5.64 ns |
| scal | strided | f64 | 64 | 15.8 ns | 20.8 ns | 17.9 ns | 19.8 ns | 12.0 ns |
| scal | strided | f64 | 256 | 72.6 ns | 40.6 ns | 78.4 ns | 46.5 ns | 38.4 ns |
| scal | strided | f64 | 1000 | 254 ns | 128 ns | 136 ns | 142 ns | 144 ns |
| scal | strided | f64 | 10000 | 2.64 us | 1.21 us | 1.22 us | 1.23 us | 1.42 us |
| scal | strided | f64 | 100000 | 26.4 us | 13.3 us | 13.3 us | 13.4 us | 14.9 us |
| scal | strided | f64 | 1000000 | 265 us | 122 us | 123 us | 123 us | 150 us |
| scal | strided | f64 | 10000000 | 4.83 ms | 4.55 ms | 4.54 ms | 4.60 ms | 4.75 ms |
| mul | strided | f64 | 1 | 2.18 ns | 290 ns | 2.22 ns | 2.23 ns | - |
| mul | strided | f64 | 4 | 2.23 ns | 22.0 ns | 2.98 ns | 2.98 ns | - |
| mul | strided | f64 | 16 | 5.88 ns | 24.5 ns | 6.09 ns | 6.05 ns | - |
| mul | strided | f64 | 64 | 19.0 ns | 34.0 ns | 19.6 ns | 19.7 ns | - |
| mul | strided | f64 | 256 | 78.7 ns | 73.0 ns | 89.1 ns | 77.7 ns | - |
| mul | strided | f64 | 1000 | 277 ns | 231 ns | 294 ns | 241 ns | - |
| mul | strided | f64 | 10000 | 3.08 us | 2.13 us | 3.09 us | 2.13 us | - |
| mul | strided | f64 | 100000 | 32.0 us | 24.8 us | 32.7 us | 23.5 us | - |
| mul | strided | f64 | 1000000 | 324 us | 249 us | 325 us | 215 us | - |
| mul | strided | f64 | 10000000 | 7.23 ms | 6.91 ms | 7.33 ms | 7.01 ms | - |
| gemv | strided | f64 | 4 | 14.7 ns | 1.09 us | 14.8 ns | 14.9 ns | 20.9 ns |
| gemv | strided | f64 | 16 | 87.6 ns | 1.15 us | 85.7 ns | 85.5 ns | 36.1 ns |
| gemv | strided | f64 | 64 | 995 ns | 1.52 us | 1.02 us | 1.01 us | 254 ns |
| gemv | strided | f64 | 288 | 24.6 us | 7.60 us | 24.7 us | 7.37 us | 4.50 us |
| gemv | strided | f64 | 1000 | 349 us | 83.1 us | 83.5 us | 80.7 us | 68.1 us |
| gemv | strided | f64 | 2000 | 1.42 ms | 302 us | 302 us | 297 us | 313 us |
| gemvNew | strided | f64 | 4 | 31.8 ns | 758 ns | 31.2 ns | 31.6 ns | 22.4 ns |
| gemvNew | strided | f64 | 16 | 110 ns | 816 ns | 108 ns | 114 ns | 34.5 ns |
| gemvNew | strided | f64 | 64 | 1.02 us | 1.16 us | 1.03 us | 1.03 us | 236 ns |
| gemvNew | strided | f64 | 288 | 24.9 us | 7.04 us | 25.8 us | 7.01 us | 4.44 us |
| gemvNew | strided | f64 | 1000 | 347 us | 80.7 us | 80.4 us | 80.0 us | 67.8 us |
| gemvNew | strided | f64 | 2000 | 1.43 ms | 298 us | 298 us | 295 us | 314 us |
| ger | strided | f64 | 4 | 16.4 ns | 44.2 ns | 16.2 ns | 16.2 ns | 18.4 ns |
| ger | strided | f64 | 16 | 139 ns | 122 ns | 125 ns | 130 ns | 57.0 ns |
| ger | strided | f64 | 64 | 1.61 us | 1.06 us | 1.06 us | 1.06 us | 353 ns |
| ger | strided | f64 | 288 | 30.7 us | 18.7 us | 18.7 us | 18.6 us | 5.13 us |
| ger | strided | f64 | 1000 | 360 us | 217 us | 217 us | 217 us | 70.2 us |
| ger | strided | f64 | 2000 | 1.45 ms | 862 us | 861 us | 861 us | 406 us |
| gemm | strided | f64 | 4 | 41.9 ns | 1.94 us | 43.3 ns | 43.4 ns | 14.0 ns |
| gemm | strided | f64 | 16 | 1.28 us | 3.25 us | 1.32 us | 1.36 us | 80.1 ns |
| gemm | strided | f64 | 64 | 86.4 us | 26.2 us | 26.0 us | 26.4 us | 4.77 us |
| gemm | strided | f64 | 288 | 13.2 ms | 731 us | 734 us | 733 us | 391 us |
| gemm | strided | f64 | 1000 | 403 ms | 18.7 ms | 18.7 ms | 18.7 ms | 15.1 ms |
| gemm | strided | f64 | 2000 | 3.32 s | 129 ms | 130 ms | 130 ms | 120 ms |
| gemmNew | strided | f64 | 4 | 121 ns | 1.43 us | 123 ns | 129 ns | 13.6 ns |
| gemmNew | strided | f64 | 16 | 1.40 us | 2.69 us | 1.41 us | 1.41 us | 70.5 ns |
| gemmNew | strided | f64 | 64 | 85.0 us | 24.7 us | 24.5 us | 24.9 us | 4.68 us |
| gemmNew | strided | f64 | 288 | 13.4 ms | 708 us | 712 us | 711 us | 390 us |
| gemmNew | strided | f64 | 1000 | 403 ms | 18.5 ms | 18.4 ms | 18.4 ms | 15.2 ms |
| gemmNew | strided | f64 | 2000 | 3.31 s | 127 ms | 127 ms | 127 ms | 119 ms |
| sum | colmajor | f64 | 1 | 2.87 ns | 257 ns | 4.27 ns | 3.97 ns | - |
| sum | colmajor | f64 | 4 | 3.13 ns | 388 ns | 4.27 ns | 4.09 ns | - |
| sum | colmajor | f64 | 16 | 7.24 ns | 386 ns | 8.89 ns | 8.44 ns | - |
| sum | colmajor | f64 | 64 | 34.2 ns | 388 ns | 35.4 ns | 34.5 ns | - |
| sum | colmajor | f64 | 256 | 189 ns | 392 ns | 192 ns | 211 ns | - |
| sum | colmajor | f64 | 1000 | 791 ns | 409 ns | 814 ns | 426 ns | - |
| sum | colmajor | f64 | 10000 | 8.10 us | 724 ns | 755 ns | 751 ns | - |
| sum | colmajor | f64 | 100000 | 81.1 us | 3.86 us | 3.92 us | 3.67 us | - |
| sum | colmajor | f64 | 1000000 | 822 us | 53.3 us | 53.3 us | 58.3 us | - |
| sum | colmajor | f64 | 10000000 | 8.29 ms | 494 us | 491 us | 488 us | - |
| dot | colmajor | f64 | 1 | 3.65 ns | 356 ns | 4.56 ns | 4.61 ns | 2.86 ns |
| dot | colmajor | f64 | 4 | 4.20 ns | 585 ns | 5.46 ns | 5.49 ns | 3.32 ns |
| dot | colmajor | f64 | 16 | 9.54 ns | 584 ns | 10.4 ns | 10.4 ns | 3.61 ns |
| dot | colmajor | f64 | 64 | 38.6 ns | 585 ns | 41.1 ns | 40.2 ns | 5.58 ns |
| dot | colmajor | f64 | 256 | 200 ns | 594 ns | 201 ns | 221 ns | 14.1 ns |
| dot | colmajor | f64 | 1000 | 805 ns | 635 ns | 824 ns | 827 ns | 39.8 ns |
| dot | colmajor | f64 | 10000 | 8.16 us | 1.17 us | 1.23 us | 1.18 us | 652 ns |
| dot | colmajor | f64 | 100000 | 82.0 us | 11.8 us | 11.9 us | 11.5 us | 10.3 us |
| dot | colmajor | f64 | 1000000 | 840 us | 122 us | 123 us | 121 us | 95.6 us |
| dot | colmajor | f64 | 10000000 | 8.29 ms | 1.60 ms | 1.61 ms | 1.63 ms | 2.18 ms |
| axpy | colmajor | f64 | 1 | 2.53 ns | 275 ns | 3.97 ns | 4.07 ns | 3.64 ns |
| axpy | colmajor | f64 | 4 | 3.63 ns | 394 ns | 4.80 ns | 5.08 ns | 3.99 ns |
| axpy | colmajor | f64 | 16 | 10.7 ns | 558 ns | 11.6 ns | 11.7 ns | 5.69 ns |
| axpy | colmajor | f64 | 64 | 43.0 ns | 580 ns | 45.7 ns | 51.8 ns | 8.15 ns |
| axpy | colmajor | f64 | 256 | 154 ns | 687 ns | 165 ns | 164 ns | 16.1 ns |
| axpy | colmajor | f64 | 1000 | 579 ns | 1.06 us | 595 ns | 594 ns | 40.9 ns |
| axpy | colmajor | f64 | 10000 | 5.96 us | 5.67 us | 6.00 us | 5.99 us | 712 ns |
| axpy | colmajor | f64 | 100000 | 60.9 us | 53.1 us | 61.5 us | 61.8 us | 10.6 us |
| axpy | colmajor | f64 | 1000000 | 636 us | 573 us | 639 us | 642 us | 100 us |
| axpy | colmajor | f64 | 10000000 | 6.32 ms | 5.68 ms | 6.41 ms | 6.37 ms | 3.02 ms |
| axpySelf | colmajor | f64 | 1 | 3.34 ns | 236 ns | 4.45 ns | 4.41 ns | 3.42 ns |
| axpySelf | colmajor | f64 | 4 | 4.45 ns | 327 ns | 5.16 ns | 5.17 ns | 4.28 ns |
| axpySelf | colmajor | f64 | 16 | 12.0 ns | 483 ns | 12.5 ns | 12.5 ns | 3.99 ns |
| axpySelf | colmajor | f64 | 64 | 46.9 ns | 506 ns | 49.1 ns | 53.9 ns | 7.08 ns |
| axpySelf | colmajor | f64 | 256 | 169 ns | 606 ns | 179 ns | 177 ns | 10.8 ns |
| axpySelf | colmajor | f64 | 1000 | 632 ns | 958 ns | 643 ns | 642 ns | 31.7 ns |
| axpySelf | colmajor | f64 | 10000 | 6.51 us | 5.34 us | 6.54 us | 6.55 us | 658 ns |
| axpySelf | colmajor | f64 | 100000 | 65.9 us | 50.1 us | 66.2 us | 66.1 us | 10.1 us |
| axpySelf | colmajor | f64 | 1000000 | 660 us | 497 us | 662 us | 662 us | 98.2 us |
| axpySelf | colmajor | f64 | 10000000 | 6.71 ms | 5.79 ms | 6.71 ms | 6.63 ms | 3.04 ms |
| scal | colmajor | f64 | 1 | 2.79 ns | 185 ns | 3.78 ns | 3.83 ns | 3.43 ns |
| scal | colmajor | f64 | 4 | 3.72 ns | 224 ns | 4.83 ns | 6.68 ns | 3.93 ns |
| scal | colmajor | f64 | 16 | 8.84 ns | 350 ns | 10.9 ns | 10.4 ns | 4.73 ns |
| scal | colmajor | f64 | 64 | 29.1 ns | 369 ns | 30.2 ns | 32.6 ns | 7.96 ns |
| scal | colmajor | f64 | 256 | 115 ns | 447 ns | 126 ns | 117 ns | 10.4 ns |
| scal | colmajor | f64 | 1000 | 513 ns | 692 ns | 440 ns | 428 ns | 31.5 ns |
| scal | colmajor | f64 | 10000 | 4.26 us | 3.71 us | 4.26 us | 3.57 us | 356 ns |
| scal | colmajor | f64 | 100000 | 43.2 us | 34.3 us | 43.3 us | 32.9 us | 3.31 us |
| scal | colmajor | f64 | 1000000 | 430 us | 337 us | 431 us | 322 us | 63.1 us |
| scal | colmajor | f64 | 10000000 | 4.36 ms | 3.32 ms | 4.36 ms | 3.24 ms | 1.08 ms |
| mul | colmajor | f64 | 1 | 2.38 ns | 270 ns | 3.87 ns | 4.02 ns | - |
| mul | colmajor | f64 | 4 | 3.29 ns | 367 ns | 4.55 ns | 4.56 ns | - |
| mul | colmajor | f64 | 16 | 8.38 ns | 547 ns | 9.85 ns | 9.96 ns | - |
| mul | colmajor | f64 | 64 | 35.6 ns | 567 ns | 38.0 ns | 38.4 ns | - |
| mul | colmajor | f64 | 256 | 125 ns | 664 ns | 137 ns | 139 ns | - |
| mul | colmajor | f64 | 1000 | 459 ns | 1000 ns | 484 ns | 482 ns | - |
| mul | colmajor | f64 | 10000 | 4.94 us | 5.17 us | 4.98 us | 4.98 us | - |
| mul | colmajor | f64 | 100000 | 52.0 us | 52.3 us | 51.6 us | 52.0 us | - |
| mul | colmajor | f64 | 1000000 | 519 us | 504 us | 520 us | 524 us | - |
| mul | colmajor | f64 | 10000000 | 5.16 ms | 5.25 ms | 5.27 ms | 5.69 ms | - |
| gemv | colmajor | f64 | 4 | 11.8 ns | 733 ns | 12.5 ns | 12.4 ns | 14.4 ns |
| gemv | colmajor | f64 | 16 | 82.0 ns | 829 ns | 82.4 ns | 82.7 ns | 28.2 ns |
| gemv | colmajor | f64 | 64 | 943 ns | 1.05 us | 947 ns | 948 ns | 172 ns |
| gemv | colmajor | f64 | 288 | 33.3 us | 8.95 us | 34.0 us | 8.71 us | 3.74 us |
| gemv | colmajor | f64 | 1000 | 431 us | 127 us | 128 us | 128 us | 68.3 us |
| gemv | colmajor | f64 | 2000 | 1.61 ms | 534 us | 535 us | 552 us | 278 us |
| gemvNew | colmajor | f64 | 4 | 27.2 ns | 341 ns | 29.2 ns | 29.0 ns | 16.7 ns |
| gemvNew | colmajor | f64 | 16 | 101 ns | 464 ns | 103 ns | 103 ns | 26.2 ns |
| gemvNew | colmajor | f64 | 64 | 951 ns | 697 ns | 961 ns | 977 ns | 243 ns |
| gemvNew | colmajor | f64 | 288 | 34.2 us | 8.88 us | 34.5 us | 8.31 us | 3.75 us |
| gemvNew | colmajor | f64 | 1000 | 430 us | 127 us | 125 us | 123 us | 68.3 us |
| gemvNew | colmajor | f64 | 2000 | 1.61 ms | 541 us | 536 us | 552 us | 278 us |
| ger | colmajor | f64 | 4 | 13.3 ns | 40.1 ns | 14.1 ns | 14.0 ns | 15.8 ns |
| ger | colmajor | f64 | 16 | 129 ns | 67.3 ns | 70.8 ns | 72.6 ns | 52.2 ns |
| ger | colmajor | f64 | 64 | 1.58 us | 395 ns | 375 ns | 394 ns | 370 ns |
| ger | colmajor | f64 | 288 | 33.9 us | 6.66 us | 6.60 us | 6.62 us | 5.71 us |
| ger | colmajor | f64 | 1000 | 436 us | 80.3 us | 80.2 us | 80.6 us | 69.8 us |
| ger | colmajor | f64 | 2000 | 1.64 ms | 310 us | 310 us | 307 us | 308 us |
| gemm | colmajor | f64 | 4 | 42.0 ns | 1.95 us | 43.3 ns | 43.4 ns | 20.6 ns |
| gemm | colmajor | f64 | 16 | 1.28 us | 3.24 us | 1.32 us | 1.36 us | 69.5 ns |
| gemm | colmajor | f64 | 64 | 61.2 us | 26.6 us | 26.1 us | 26.4 us | 3.38 us |
| gemm | colmajor | f64 | 288 | 10.4 ms | 750 us | 751 us | 752 us | 389 us |
| gemm | colmajor | f64 | 1000 | 426 ms | 18.9 ms | 18.9 ms | 18.9 ms | 15.1 ms |
| gemm | colmajor | f64 | 2000 | 3.35 s | 133 ms | 133 ms | 133 ms | 119 ms |
| gemmNew | colmajor | f64 | 4 | 121 ns | 1.43 us | 123 ns | 132 ns | 16.7 ns |
| gemmNew | colmajor | f64 | 16 | 1.38 us | 2.66 us | 1.40 us | 1.40 us | 72.4 ns |
| gemmNew | colmajor | f64 | 64 | 60.4 us | 25.0 us | 24.5 us | 24.9 us | 3.45 us |
| gemmNew | colmajor | f64 | 288 | 10.5 ms | 710 us | 712 us | 710 us | 397 us |
| gemmNew | colmajor | f64 | 1000 | 431 ms | 18.5 ms | 18.4 ms | 18.4 ms | 15.3 ms |
| gemmNew | colmajor | f64 | 2000 | 3.35 s | 129 ms | 130 ms | 129 ms | 121 ms |

## Rows cut by the time budget

None: every row was measured.
