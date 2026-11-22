import Lake
open Lake DSL

package «NumLean» where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`backward.do.legacy, false⟩
  ]
  -- `-mfma` lets clang compile `fma`/`fmaf` (`Float.fma`, `Float32.fma`) to an inline `vfmadd`; without it
  -- the x86-64 baseline has no FMA3 and the code calls libm, which is correct but slower.
  -- `-ffp-contract=off` is required together with it, so that clang never fuses an `a * b + c` of
  -- Lean code into an FMA: that would change the rounding the proofs assume.
  -- Binaries need an x86-64 CPU with FMA3 (Haswell or newer). Downstream packages must set the
  -- same flags (section 'Using NumLean from another Lake project' of `README.md`).
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

-- `precompileLibrary`: the library is compiled into one shared library (`libNumLean_NumLean.so`), which Lake
-- loads for every module that imports it from outside of it (the tests, the benchmarks, a user's project). The
-- interpreter of Lean (`#eval`, `#guard`) then calls the compiled code of the library: the kernels compiled by
-- `@[kernel_extern]`, whose C exists only inside the C of their modules, run under `#eval` as in a program
-- (`Tests/Kernel/Host/EvalCompiled.lean`). It needs the shared libraries of the dependencies (Mathlib, Batteries,
-- ...), which Lake builds from their C on the first build. The modules of the library itself are elaborated without
-- it.
lean_lib NumLean where
  precompileLibrary := true

@[default_target]
lean_lib NumLeanAll where

lean_lib NumLean.Storage.Internal.Native where
  precompileModules := true

lean_lib NumLean.Scalar.Internal.FastLiterals where
  precompileModules := true

lean_exe floatArrayTensorBenchmark where
  root := `Benchmarks.FloatArrayTensorBenchmark
  supportInterpreter := true

lean_exe kernelMapBenchmark where
  root := `Benchmarks.KernelMapBenchmark
  supportInterpreter := true

lean_exe gemmBatchConjBenchmark where
  root := `Benchmarks.GemmBatchConjBenchmark
  supportInterpreter := true

lean_exe bufferBenchmark where
  root := `Benchmarks.BufferBenchmark
  supportInterpreter := true

lean_exe complex64GemvBenchmark where
  root := `Benchmarks.Complex64GemvBenchmark
  supportInterpreter := true

lean_exe prodIndexBenchmark where
  root := `Benchmarks.ProdIndexBenchmark
  supportInterpreter := true

lean_exe finIndexBench where
  root := `Benchmarks.FinIndexBench
  supportInterpreter := true

lean_exe scalarCompareBenchmark where
  root := `Benchmarks.ScalarCompareBenchmark
  supportInterpreter := true

lean_exe floorBenchmark where
  root := `Benchmarks.FloorBenchmark
  supportInterpreter := true

lean_exe fmaBenchmark where
  root := `Benchmarks.FmaBenchmark
  supportInterpreter := true

lean_exe doubleDoubleBenchmark where
  root := `Benchmarks.DoubleDoubleBenchmark
  supportInterpreter := true

lean_exe tensorOpsBenchmark where
  root := `Benchmarks.TensorOpsBenchmark
  supportInterpreter := true

lean_exe blas1FixedCostBenchmark where
  root := `Benchmarks.Blas1FixedCostBenchmark
  supportInterpreter := true

lean_exe sliceRangeOpsBenchmark where
  root := `Benchmarks.SliceRangeOpsBenchmark
  supportInterpreter := true

lean_exe copySliceBenchmark where
  root := `Benchmarks.CopySliceBenchmark
  supportInterpreter := true

lean_exe forAllBenchmark where
  root := `Benchmarks.ForAllBenchmark
  supportInterpreter := true

lean_exe shortRowBenchmark where
  root := `Benchmarks.ShortRowBenchmark
  supportInterpreter := true

lean_exe ndArrayPushBenchmark where
  root := `Benchmarks.NDArrayPushBenchmark
  supportInterpreter := true

lean_exe bucketBenchmark where
  root := `Benchmarks.BucketBenchmark
  supportInterpreter := true

lean_exe reserveBenchmark where
  root := `Benchmarks.ReserveBenchmark
  supportInterpreter := true

lean_lib Tools where

lean_exe numleanTune where
  root := `Tools.NumLeanTune

-- The benchmarks of the host backend of the kernel language (`Benchmarks/Kernel/Host/`): `lake exe hostTableBench`,
-- …; `Benchmarks/Kernel/Host/table.sh` writes the performance table. `Common` and `TableLayouts` are libraries
-- (the tuner of `Tools` imports them).
lean_lib Benchmarks.Kernel.Host.Common where

lean_lib Benchmarks.Kernel.Host.TableLayouts where

lean_exe hostTableBench where
  root := `Benchmarks.Kernel.Host.TableBench

lean_exe hostLaunchBench where
  root := `Benchmarks.Kernel.Host.LaunchBench

lean_exe hostUserBench where
  root := `Benchmarks.Kernel.Host.UserBench

lean_exe hostComplexBench where
  root := `Benchmarks.Kernel.Host.ComplexBench

lean_exe hostScatterAddBench where
  root := `Benchmarks.Kernel.Host.ScatterAddBench

lean_exe hostCopyBench where
  root := `Benchmarks.Kernel.Host.CopyBench

lean_exe hostMapBench where
  root := `Benchmarks.Kernel.Host.MapBench

lean_exe hostComplexMapBench where
  root := `Benchmarks.Kernel.Host.ComplexMapBench

lean_exe hostFillBench where
  root := `Benchmarks.Kernel.Host.FillBench

lean_exe hostRealActionBench where
  root := `Tests.Interface.Complex64RealActionBench

@[test_driver]
lean_exe tests where
  root := `Tests

lean_lib Tests.Loop.HTupleRangeIterators where

lean_lib Tests.Loop.HTupleRangeRank3 where

lean_lib Tests.Index.TupleOrderNotation where

lean_lib Tests.Loop.ForAllNotation where

lean_lib Tests where

lean_lib Benchmarks.SmallTensor.Common where

lean_exe smallTensorFemBenchmark where
  root := `Benchmarks.SmallTensor.FemQuad
  supportInterpreter := true

lean_exe smallTensorP2PBenchmark where
  root := `Benchmarks.SmallTensor.P2P
  supportInterpreter := true

lean_exe idxStencilBenchmark where
  root := `Benchmarks.IdxStencilBenchmark
  supportInterpreter := true

lean_exe adaptiveFloatDetBenchmark where
  root := `Benchmarks.AdaptiveFloatDetBenchmark
  supportInterpreter := true

lean_exe sparseBenchmark where
  root := `Benchmarks.SparseBenchmark
  supportInterpreter := true

lean_exe indirectBenchmark where
  root := `Benchmarks.IndirectBenchmark
  supportInterpreter := true

lean_exe sparseIndexBench where
  root := `Benchmarks.SparseIndexBench
  supportInterpreter := true

lean_exe ofFnKBench where
  root := `Benchmarks.OfFnKBench
  supportInterpreter := true
