# AMD Ryzen 9 9950X3D 16-Core Processor

* Collected 2026-11-23 10:21 UTC by `Benchmarks/Tuning/collect.sh `, NumLean commit `247b9bed`.
* CPU: AMD Ryzen 9 9950X3D 16-Core Processor; 32 hardware threads; vector flags: avx avx2 avx512bw avx512dq avx512f avx512vl fma sse4_2 
* Caches: L1d 768 KiB (16 instances), L2 16 MiB (16 instances), L3 128 MiB (2 instances).
* OS: Linux 7.0.0-43-generic; governor of core 3: performance; power: .
* Pinned to core 3 (`taskset -c 3`), one thread; best of 5 measurements per row; the default and the tuned tables measured one operation after the other.
* The pinned core: not a hybrid CPU; max clock 5.76 GHz; sibling threads 3,19.
* Kernel builds: the CPU has `avx512f`: the kernels with a second build for it (`@[kernel_extern (wide := "avx512f")]`, the AVX-512 GEMM tiles) run that build.
* Lean: 4.36.0; leanc: clang version 23.1.1; `moreLeancArgs`: `"-mfma", "-ffp-contract=off"`.
* OpenBLAS: OpenBLAS 0.3.26 NO_LAPACKE DYNAMIC_ARCH NO_AFFINITY Cooperlake MAX_THREADS=64, 1 thread(s).
* The tuner took 52 s.
* Load average (1, 5, 15 min) at the start: 0.36 1.66 3.09; at the end: 1.00 1.22 2.28.
