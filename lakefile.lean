import Lake
open System Lake DSL

partial def collectCFiles (dir : FilePath) : IO (Array FilePath) := do
  let entries ← dir.readDir
  let mut files := #[]
  for entry in entries do
    if (← entry.path.isDir) then
      files := files ++ (← collectCFiles entry.path)
    else if entry.path.extension == some "c" then
      files := files.push entry.path
  return files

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

target libNumLeanNative pkg : Dynlib := do
  let cFiles ← collectCFiles (pkg.dir / "c")
  let objJobs ← cFiles.mapM fun cFile => do
    let srcJob ← inputFile cFile true
    let oFile := (pkg.buildDir / "c" / cFile.fileName.get!).withExtension "o"
    -- Keep `-ffp-contract=off`: the rounding theorems (`LawfulRoundingTensorRingOps`,
    -- `LawfulRoundingComplexTensorRingOps`) that the native kernels inherit through their Lean
    -- logical bodies assume single IEEE operations (no FMA).
    buildO oFile srcJob #["-I", (← getLeanIncludeDir).toString] #["-fPIC", "-O2", "-ffp-contract=off"] "cc" getLeanTrace
  buildSharedLib "NumLeanNative" (pkg.sharedLibDir / nameToSharedLib "NumLeanNative")
    objJobs #[] #[] #[] "cc" getLeanTrace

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

lean_lib NumLean.Interface.Host.Internal.Complex64.NativeKernels where
  moreLinkLibs := #[libNumLeanNative]
  precompileModules := true

lean_lib NumLean.Storage.Internal.Native where
  precompileModules := true

lean_lib NumLean.Scalar.Internal.FastLiterals where
  precompileModules := true

lean_exe floatArrayTensorBenchmark where
  root := `Benchmarks.FloatArrayTensorBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe kernelMapBenchmark where
  root := `Benchmarks.KernelMapBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe gemmBatchConjBenchmark where
  root := `Benchmarks.GemmBatchConjBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe bufferBenchmark where
  root := `Benchmarks.BufferBenchmark
  supportInterpreter := true

lean_exe complex64GemvBenchmark where
  root := `Benchmarks.Complex64GemvBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe prodIndexBenchmark where
  root := `Benchmarks.ProdIndexBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe finIndexBench where
  root := `Benchmarks.FinIndexBench
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe scalarCompareBenchmark where
  root := `Benchmarks.ScalarCompareBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe floorBenchmark where
  root := `Benchmarks.FloorBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe fmaBenchmark where
  root := `Benchmarks.FmaBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe doubleDoubleBenchmark where
  root := `Benchmarks.DoubleDoubleBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe tensorOpsBenchmark where
  root := `Benchmarks.TensorOpsBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe blas1FixedCostBenchmark where
  root := `Benchmarks.Blas1FixedCostBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe sliceRangeOpsBenchmark where
  root := `Benchmarks.SliceRangeOpsBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe copySliceBenchmark where
  root := `Benchmarks.CopySliceBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe forAllBenchmark where
  root := `Benchmarks.ForAllBenchmark
  supportInterpreter := true

lean_exe shortRowBenchmark where
  root := `Benchmarks.ShortRowBenchmark
  supportInterpreter := true

lean_exe ndArrayPushBenchmark where
  root := `Benchmarks.NDArrayPushBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe bucketBenchmark where
  root := `Benchmarks.BucketBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe reserveBenchmark where
  root := `Benchmarks.ReserveBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_lib Tools where

lean_exe numleanTune where
  root := `Tools.NumLeanTune
  moreLinkLibs := #[libNumLeanNative]

@[test_driver]
lean_exe tests where
  root := `Tests
  moreLinkLibs := #[libNumLeanNative]

lean_lib Tests.Loop.HTupleRangeIterators where

lean_lib Tests.Loop.HTupleRangeRank3 where

lean_lib Tests.Index.TupleOrderNotation where

lean_lib Tests.Loop.ForAllNotation where

lean_lib Tests where

lean_lib Benchmarks.SmallTensor.Common where

lean_exe smallTensorFemBenchmark where
  root := `Benchmarks.SmallTensor.FemQuad
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe smallTensorP2PBenchmark where
  root := `Benchmarks.SmallTensor.P2P
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe idxStencilBenchmark where
  root := `Benchmarks.IdxStencilBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe adaptiveFloatDetBenchmark where
  root := `Benchmarks.AdaptiveFloatDetBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe sparseBenchmark where
  root := `Benchmarks.SparseBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe indirectBenchmark where
  root := `Benchmarks.IndirectBenchmark
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe sparseIndexBench where
  root := `Benchmarks.SparseIndexBench
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]

lean_exe ofFnKBench where
  root := `Benchmarks.OfFnKBench
  supportInterpreter := true
  moreLinkLibs := #[libNumLeanNative]
