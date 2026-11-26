# AMD Ryzen 9 9950X3D 16-Core Processor

* Collected 2026-11-26 09:52 UTC by `Benchmarks/Tuning/collect.sh --no-tune`, NumLean commit `3a6ecde8`.
* CPU: AMD Ryzen 9 9950X3D 16-Core Processor; 32 hardware threads; vector flags: avx avx2 avx512bw avx512dq avx512f avx512vl fma sse4_2 
* The machine (`numleanTune --describe`, the line `machine` of the table): `model=AMD_Ryzen_9_9950X3D_16-Core_Processor features=sse4_2,avx,avx2,fma,avx512f,avx512vl,avx512bw,avx512dq cpus=32 cores=16 perf_cores=16 hybrid=0 smt=2 l3_domains=2 l3_cores=8 numa=1 quota=0 l2=1048576 l3=100663296 l3_min=33554432 team=16 sysfs=1`; the pool of threads of a process pinned to core 3: `cpus=1 cores=1 perf_cores=1 hybrid=0 smt=1 l3_domains=1 l3_cores=1 numa=1 quota=0 l2=1048576 l3=100663296 l3_min=100663296 team=1 sysfs=1`.
* Caches: L1d 768 KiB (16 instances), L2 16 MiB (16 instances), L3 128 MiB (2 instances).
* OS: Linux 7.0.0-43-generic; governor of core 3: performance; power: .
* The tables of one thread: pinned to core 3 (`taskset -c 3`; the serial phase of the tuner pins itself there), best of 5 measurements per row; the default and the tuned tables measured one operation after the other.
* The matrix product on several threads (`par-default.txt`: the variants and teams of `hostParBench` with the default tables; `par-tuned.txt`: the dispatch with the tuned tables): unpinned, best of 3, load average before 2.49 2.30 2.13.
* The pinned core: not a hybrid CPU; max clock 5.76 GHz; sibling threads 3,19.
* Kernel builds: the CPU has `avx512f`: the kernels with a second build for it (`@[kernel_extern (wide := "avx512f")]`, the AVX-512 GEMM tiles) run that build.
* Lean: 4.36.0; leanc: clang version 23.1.1; `moreLeancArgs`: `"-mfma", "-ffp-contract=off"`.
* OpenBLAS: OpenBLAS 0.3.26 NO_LAPACKE DYNAMIC_ARCH NO_AFFINITY Cooperlake MAX_THREADS=64, 1 thread(s).
* Time budget: 900 s (`--budget`, `NUMLEAN_COLLECT_BUDGET`), the cap on one call 6000 ms (the tuner 1500 ms); the collection took 494 s, the tables 388 s; 0 rows cut (`summary.md`, the last section).
* Load average (1, 5, 15 min) at the start: 1.47 1.80 1.98; at the end: 2.95 2.64 2.27.
