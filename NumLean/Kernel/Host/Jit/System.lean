module

public import NumLean.Kernel.Host.Jit.Text

/-!
# The system side of the host JIT: the compiler, the cache, the locks, the loading

**Everything of the JIT that depends on the operating system is here and in `c/numlean_jit.c`** (Linux x86-64: a
port to macOS or Windows changes these two files). The rest of the JIT (`Jit/Text.lean`, `Jit/Launch.lean`, the
call sites) calls `resolve` and the `extern`s below.

**Resolving a key** (`resolve key t name text`, at the first launch of a cell): the body of the text of a kernel
(`numlean_jit_body`, `Host.Jit.text`) at the CPU target `t`, as an address:

1. the table of the process (`find`): keys (with the target) to loaded bodies; a call site with precompiled code
   adds its body there when it is resolved (`Host.Jit.Prepared.pre`);
2. under the lock of the key in the process (`keyLock`: two threads that miss on the same key wait for each other,
   two keys do not), the table again; then, under a lock of the file `D.lock` (`flock`: two processes do not both
   compile one key), the cache on disk, `$XDG_CACHE_HOME/numlean/jit/` (else `~/.cache/numlean/jit/`): the shared
   library `D.so` and its text `D.c`, `D` the hash of the key, the target, the compiler and the flags (`diskKey`),
   loaded when the text there is the text of the kernel (compared byte for byte, `loadChecked`);
3. else the text is compiled into a file of its own and renamed to `D.so` (so a reader never sees half a library),
   its text written to `D.c` likewise, then loaded.

The compiler (`findCompiler`): `NUMLEAN_CC`, else the `clang` of the Lean toolchain (`lean --print-prefix`), else
`cc`; asked once per process. The setting `NUMLEAN_JIT` (`mode`): `on` (the default), `off` (nothing is compiled or
loaded at run time: a launch without a body runs as it does without the JIT), `warn` (a line on standard error per
kernel compiled or loaded at run time). The target of the CPU (`cpuTarget`): `avx512f` when the CPU has it, else
`avx2,fma` when it has both, else the default; asked once per process. `NUMLEAN_JIT_TARGET=default` forces the
default target.

**What is trusted here** is part of the assumption of `Host.Jit.Prepared.trustedRun` (`Jit/Launch.lean`): clause (1)
(the body found for a key is the body of the key's text) and clause (3) (the compiler). The `extern`s are
`c/numlean_jit.c`; `Tests/Kernel/Host/JitCore.lean` calls each of them once (the C signature of an `extern` is not
checked by Lean).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

/-! ### The C side (`c/numlean_jit.c`) -/

/-- The body of the key in the table of the process; `0` when it has none. -/
@[extern "numlean_jit_find"] opaque find (key : @& String) : BaseIO USize

/-- The body of the key is `body` from now on (the first body of a key stays: a second `add` of the key does
nothing). -/
@[extern "numlean_jit_add"] opaque add (key : @& String) (body : USize) : BaseIO Unit

/-- The C test of the library whose body is `body` (`Host.Jit.testText`); `0` for a body of no library. -/
@[extern "numlean_jit_test_of"] opaque testOf (body : USize) : BaseIO USize

/-- The CPU that runs has every feature of the comma-separated list `t` (`avx512f`, `avx2`, `fma`, …; a feature
that `c/numlean_jit.c` does not know: no). -/
@[extern "numlean_jit_cpu_supports"] opaque cpuSupports (t : @& String) : Bool

/-- **Take the lock of the key** in the process: a handle, released by `keyUnlock`. Two threads that take the lock
of one key wait for each other; locks of two keys are independent. -/
@[extern "numlean_jit_key_lock"] opaque keyLock (key : @& String) : BaseIO USize

/-- Release the lock of a key (the handle of `keyLock`). -/
@[extern "numlean_jit_key_unlock"] opaque keyUnlock (h : USize) : BaseIO Unit

/-- **Take the lock of a file** between processes (`flock`, exclusive; the file is created): a descriptor, released
by `fileUnlock`; an error when the file cannot be opened. -/
@[extern "numlean_jit_file_lock"] opaque fileLock (path : @& String) : IO USize

/-- Release the lock of a file (the descriptor of `fileLock`). -/
@[extern "numlean_jit_file_unlock"] opaque fileUnlock (fd : USize) : BaseIO Unit

/-- **Load a shared library of a JIT kernel** whose text is `text`: the library is opened (`dlopen`), given the
functions of the process, and its body returned, **only if** the file `cpath` holds exactly `text` when it is read,
which is after the library is open (a library changed after the comparison is not the one loaded: it was opened
first; a text changed after the open is caught by the comparison). An error otherwise. -/
@[extern "numlean_jit_load_checked"] opaque loadChecked (so cpath : @& String) (text : @& String) : IO USize

/-- The number of kernels this process compiled (`0`), loaded from the cache on disk (`1`), refused at the load
because the text on disk was another (`2`). -/
@[extern "numlean_jit_count"] opaque count (i : USize) : BaseIO USize

/-- Count a compilation (`0`), a load from the disk (`1`) or a refusal (`2`). -/
@[extern "numlean_jit_count_add"] opaque countAdd (i : USize) : BaseIO Unit

/-- The compiler of the process, once found (`""` before). -/
@[extern "numlean_jit_cc_get"] opaque ccGet : BaseIO String

/-- Keep the compiler of the process (the first one kept stays). -/
@[extern "numlean_jit_cc_set"] opaque ccSet (cc : @& String) : BaseIO Unit

/-! ### Settings -/

/-- The setting `NUMLEAN_JIT`. -/
inductive Mode where
  /-- Compile and load at run time (the default). -/
  | on
  /-- Nothing at run time: a launch without a body runs as without the JIT. -/
  | off
  /-- As `on`, and a line on standard error per kernel compiled or loaded. -/
  | warn
  deriving DecidableEq, Repr

/-- `NUMLEAN_JIT`: `off`, `warn`, else `on`. Read at every resolution (a resolution is slow anyway). -/
def mode : BaseIO Mode := do
  match ← IO.getEnv "NUMLEAN_JIT" with
  | some "off" => return .off
  | some "warn" => return .warn
  | _ => return .on

/-- **The flags of the compilation**: those Lake compiles the C of NumLean with (`-O3 -DNDEBUG -mfma
-ffp-contract=off`, `lakefile.lean`), a shared library without the C library (`-nostdlib`: the text needs nothing
of it), and no stack protector (whose check would be a symbol of the C library). -/
def flags : Array String :=
  #["-O3", "-DNDEBUG", "-mfma", "-ffp-contract=off", "-fPIC", "-shared", "-nostdlib", "-fvisibility=hidden",
    "-fno-stack-protector", "-fstack-clash-protection", "-ffunction-sections", "-fdata-sections", "-w"]

/-- **The target of the CPU** for the texts of the JIT: `avx512f` when the CPU has it, else `avx2,fma`, else the
default (`""`); `NUMLEAN_JIT_TARGET=default` forces the default. The choice of `@[kernel_extern (wide := …)]` made at
run time: every target has the bits of the default one (`Host.Jit.text`). -/
def cpuTarget : BaseIO String := do
  if (← IO.getEnv "NUMLEAN_JIT_TARGET") == some "default" then return ""
  if cpuSupports "avx512f" then return "avx512f"
  if cpuSupports "avx2,fma" then return "avx2,fma"
  return ""

/-- The compiler: `NUMLEAN_CC`, else the `clang` of the Lean toolchain, else `cc`; and what identifies it in the key
of the disk (its path, size and time of modification), separated by a line break. -/
def findCompiler : IO String := do
  let found ← ccGet
  if found != "" then return found
  let cc ← do
    match ← IO.getEnv "NUMLEAN_CC" with
    | some cc => if cc != "" then pure cc else fromLean
    | none => fromLean
  let id ← try
      let md ← System.FilePath.metadata cc
      pure s!"{cc} {md.byteSize} {md.modified.sec}"
    catch _ => pure cc
  ccSet (cc ++ "\n" ++ id)
  ccGet
where
  fromLean : IO String := do
    try
      let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
      if out.exitCode == 0 then
        let p : System.FilePath := (out.stdout.trimAscii.toString : System.FilePath) / "bin" / "clang"
        if ← p.pathExists then return p.toString
      return "cc"
    catch _ => return "cc"

/-- The directory of the cache: `$XDG_CACHE_HOME/numlean/jit`, else `~/.cache/numlean/jit`. -/
def cacheDir : IO System.FilePath := do
  let base ← do
    match ← IO.getEnv "XDG_CACHE_HOME" with
    | some d => if d != "" then pure (d : System.FilePath) else home
    | none => home
  return base / "numlean" / "jit"
where
  home : IO System.FilePath := do
    return ((← IO.getEnv "HOME").getD "/tmp" : System.FilePath) / ".cache"

/-- The key of the cache on disk: the hash of the key of the text, the target, the compiler and the flags. -/
def diskKey (key t cc : String) : String :=
  hashText (key ++ "\n" ++ t ++ "\n" ++ cc ++ "\n" ++ " ".intercalate flags.toList)

/-- The key of the table of the process for a key and a target. -/
def tableKey (key t : String) : String := if t.isEmpty then key else key ++ "@" ++ t

/-- The name of a precision in the messages. -/
def precName : Prec → String
  | .f32 => "f32"
  | .f64 => "f64"

/-! ### Resolution -/

/-- **The run-time helpers of the compiler** (`cc -print-libgcc-file-name`: `libgcc.a`, or `libclang_rt.builtins.a`
of a clang): a library without the C library (`-nostdlib`) still needs them where the compiler calls a helper
(`__udivti3`, the division of 128-bit integers of the tests of the bounds), and the process that loads the
library does not export them. Linked statically into the library; none when the compiler names no such file. -/
def runtimeLib (cc : String) : IO (Array String) := do
  try
    let out ← IO.Process.output { cmd := cc, args := #["-print-libgcc-file-name"] }
    let path := out.stdout.trimAscii.toString
    if out.exitCode == 0 && !path.isEmpty && (← (path : System.FilePath).pathExists) then return #[path]
    return #[]
  catch _ => return #[]

/-- Compile `txt` into `D.so` with its text in `D.c` in the directory `dir` (a temporary file of each, renamed);
`false` with the reason on standard error when the compiler fails. Under the lock of the file `D.lock`. -/
def compileInto (name : String) (cc : String) (dir : System.FilePath) (dk txt : String) : IO Bool := do
  let tag := s!"{dk}.{← IO.Process.getPID}.{← IO.rand 0 1000000000}"
  let tc := dir / (tag ++ ".c")
  let ts := dir / (tag ++ ".so")
  IO.FS.writeFile tc txt
  let out ← IO.Process.output { cmd := cc, args := flags ++ #["-o", ts.toString, tc.toString] ++ (← runtimeLib cc) }
  if out.exitCode != 0 then
    IO.eprintln s!"NumLean JIT: the compilation of `{name}` failed ({cc}):\n{out.stderr}"
    try IO.FS.removeFile tc catch _ => pure ()
    try IO.FS.removeFile ts catch _ => pure ()
    return false
  -- the library first, then its text: a reader that finds the text finds the library of that text
  IO.FS.rename ts (dir / (dk ++ ".so"))
  IO.FS.rename tc (dir / (dk ++ ".c"))
  return true

/-- **The body of the key `key` at the target `t`**: from the table of the process, else from the cache on disk,
else compiled from `text ()` (see the module documentation). `0` with `NUMLEAN_JIT=off`, and when the compilation
or the load fails (the reason on standard error). -/
def resolve (name : String) (p : Prec) (key t : String) (text : Unit → String) : IO USize := do
  let tk := tableKey key t
  let b ← find tk
  if b != 0 then return b
  -- a body of the default target (a precompiled body of a call site): the same bits
  if !t.isEmpty then
    let b ← find key
    if b != 0 then return b
  let md ← mode
  if md == .off then return 0
  let h ← keyLock tk
  try
    let b ← find tk
    if b != 0 then return b
    let ccId ← findCompiler
    let cc := (ccId.splitOn "\n").headD "cc"
    let txt := text ()
    let dir ← cacheDir
    IO.FS.createDirAll dir
    let dk := diskKey key t ccId
    let so := dir / (dk ++ ".so")
    let cf := dir / (dk ++ ".c")
    let fd ← fileLock (dir / (dk ++ ".lock")).toString
    try
      let t0 ← IO.monoNanosNow
      -- the cache on disk, when its text is the text of the kernel
      let fromDisk ← do
        if (← so.pathExists) && (← cf.pathExists) then
          try
            let b ← loadChecked so.toString cf.toString txt
            countAdd 1
            pure (some b)
          catch e =>
            countAdd 2
            IO.eprintln s!"NumLean JIT: the cache of `{name}` ({so}) is not the text of the kernel: compiled again ({e})"
            pure none
        else pure none
      let b ← match fromDisk with
        | some b => pure b
        | none => do
          if ← compileInto name cc dir dk txt then
            countAdd 0
            loadChecked so.toString cf.toString txt
          else pure 0
      if b == 0 then return 0
      if md == .warn then
        let t1 ← IO.monoNanosNow
        IO.eprintln s!"NumLean JIT: {if fromDisk.isSome then "loaded" else "compiled"} `{name}` at {precName p}\
          {if t.isEmpty then "" else s!" [{t}]"} in {(t1 - t0) / 1000000} ms"
      add tk b
      find tk
    finally
      fileUnlock fd
  catch e =>
    IO.eprintln s!"NumLean JIT: `{name}`: {e}"
    return 0
  finally
    keyUnlock h

end NumLean.KernelLang.Host.Jit
