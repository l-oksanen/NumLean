/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.System.IO
public meta import Lean.CoreM

/-!
# Tuning files: how the tuning table of a backend is chosen when NumLean is built

The plumbing of tuning files, the same for every backend: what a backend declares about its table
(`Tuning.Spec`), the cache directory of a user (`Tuning.cacheDir`), the built file that Lake writes and the
library reads (`Tuning.builtFile`, `Tuning.readBuilt`), the tuner of a backend and its command line
(`Tuning.Tuner`, `Tuning.main`). No table is defined here: the table of the host is in `Kernel/Host/Tuning.lean`,
and the thresholds of a device backend are `DeviceTune` (`Kernel/Ops/DeviceTune.lean`).

A backend that can run an operation in several ways (NumLean's loops or a compiled kernel on the host; work-group
sizes, tiles or lanes on a device) chooses by **a tuning table**. A table is like a compiler flag: **it is chosen
when the library is built**, it is a literal constant of the library (one value for every module and every run),
and changing it means rebuilding. So the same build computes the same bits in every run, and two builds may compute
different bits. The choice between ways must therefore be lawful for every table (every variant satisfies the laws
of its class); nothing is proved about the value of a table, and a table cannot make a result wrong.

**Why at build time.** A table read when a program starts (an `initialize`, an opaque constant for the logic) has
one value per process: two modules elaborated under two settings could prove two values of one term by
`native_decide`, and so `False` (NumLeanNativeFalse, `tuning/two-settings/f64`). A table that is a literal of the
library, with Lake rebuilding the library and every importer when it changes, is one value everywhere.

**Every backend tunes itself, per device.** The table of a backend is a type of its own (its keys and its variants
are its own business). What it gives this file is a `Tuning.Spec`: its name, the version of its format, its
default table, and how a table is read from text. A table is kept per **device**: a string that names the hardware
the table was measured on (the model of the CPU for the host; for a device backend, the platform and the device,
so that two drivers on one machine have tables of their own).

* **The setting of a backend `b`**, read by Lake when it builds (the `lakefile.lean` of the package of the backend):
  the environment variable `NUMLEAN_TUNING_<B>` (`B`: the name in capitals, `Tuning.envName`) when it is set, else
  `NUMLEAN_TUNING`:
  - unset, empty or `default`: the default table of the backend;
  - `native`: the files of this user's cache (`Tuning.cacheDir`, `<cache>/<backend>/<device>/tuning-v<n>.txt`);
  - any other value: a path. A directory holds the files as the cache does (`<dir>/<backend>/<device>/…`); any
    other path is the file itself, for every device.
* **The built file** of the backend (`Tuning.builtFile`, `<package>/.lake/numlean-tuning/<backend>.txt`): Lake
  writes there the tables the setting selects, as sections `@device <device>` followed by the text of a tuning
  file (`Tuning.builtSections`; the device `*`: every device), and gives the file's content as the trace of the
  library that holds the constant of the backend (`extraDepTargets`). So a new setting, or a new content of a
  selected file, rebuilds that library and everything that imports it, and nothing else does.
* `Tuning.readBuilt`: **the elaboration-time read of the built file**, by the module that defines the constant of the
  backend (`Host.Tuning.current`, `Kernel/Host/Tuning/Built.lean`): it parses the sections and makes the tables a
  literal term. A file that does not parse is an error of the build, not a silent default.
* `Tuning.Tuner`: **how to tune a backend**: its `Spec`, its devices on this machine and a measurement that writes the
  text of a table for one of them. `Tuning.main` is the command line that runs the tuners of a list of backends and
  writes their files (`Tools/NumLeanTune.lean`, the program `numleanTune`); a build with the setting `native` then
  bakes them in.
-/

@[expose] public section

namespace NumLean.KernelLang.Tuning

/-- **What a backend tells the tuning files about its table** `T`. -/
structure Spec (T : Type) where
  /-- The name of the backend: lower case letters and digits (`host`, `opencl`). The environment variable of
  its own setting is `NUMLEAN_TUNING_` and the name in capitals. -/
  backend : String
  /-- The version of the format of the files; the files are named `tuning-v<version>.txt`, so that a new format
  does not read the files of an old one. -/
  version : Nat
  /-- The default table. -/
  default : T
  /-- The table of a file, read over a table (the lines of the file replace their entries). -/
  parse : T → String → Except String T

/-- The name of a backend in capitals, for its environment variable. -/
def envName (backend : String) : String := "NUMLEAN_TUNING_" ++ backend.toUpper

/-- A name that is safe as a directory: letters, digits, `.`, `-` and `_` kept, every other character `_`. -/
def sanitize (s : String) : String :=
  let t := s.trimAscii.toString.map fun c => if c.isAlphanum || c == '.' || c == '-' || c == '_' then c else '_'
  if t.isEmpty then "unknown" else t

/-- **The cache of this user**: `$XDG_CACHE_HOME/numlean`, else `$HOME/.cache/numlean`; `none` when neither
variable is set. -/
def cacheDir : IO (Option System.FilePath) := do
  if let some d ← IO.getEnv "XDG_CACHE_HOME" then
    if d ≠ "" then return some (System.FilePath.mk d / "numlean")
  if let some h ← IO.getEnv "HOME" then
    if h ≠ "" then return some (System.FilePath.mk h / ".cache" / "numlean")
  return none

/-- The file of a backend and a device below a directory: `<dir>/<backend>/<device>/tuning-v<version>.txt`. -/
def fileIn {T : Type} (spec : Spec T) (dir : System.FilePath) (device : String) : System.FilePath :=
  dir / spec.backend / sanitize device / s!"tuning-v{spec.version}.txt"

/-- **The file of a backend and a device in the cache of this user** (`Tuning.cacheDir`). -/
def nativePath {T : Type} (spec : Spec T) (device : String) : IO (Option System.FilePath) := do
  return (← cacheDir).map (fileIn spec · device)

/-- The table of a file over the default table; the default table, with a message on standard error, when the
file cannot be read or parsed. A tool (the tests read files with it); no constant of a library is read by it. -/
def loadFile {T : Type} (spec : Spec T) (p : System.FilePath) : IO T := do
  try
    let text ← IO.FS.readFile p
    match spec.parse spec.default text with
    | .ok t => return t
    | .error e =>
      IO.eprintln s!"NumLean: the tuning file {p} of the backend `{spec.backend}` is not valid ({e}); using its default tuning"
      return spec.default
  catch e =>
    IO.eprintln s!"NumLean: cannot read the tuning file {p} of the backend `{spec.backend}` ({e}); using its default tuning"
    return spec.default

/-! ### The built file -/

/-- **The built file of a backend**, relative to the directory of its package: `.lake/numlean-tuning/<backend>.txt`.
The `lakefile.lean` of the package writes it before it builds the module of the backend's constant. -/
def builtFile (backend : String) : System.FilePath := ".lake" / "numlean-tuning" / s!"{backend}.txt"

/-- **The sections of a built file**: a line `@device <device>` starts the section of a device (`*`: every
device), and the lines after it, up to the next such line, are the text of its tuning file. Lines before the first
section are comments. -/
def builtSections (text : String) : List (String × String) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut cur : Option (String × String) := none
  for line in text.splitOn "\n" do
    if line.startsWith "@device " then
      if let some c := cur then out := out.push c
      cur := some ((line.drop 8).trimAscii.toString, "")
    else if let some (d, t) := cur then
      cur := some (d, t ++ line ++ "\n")
  if let some c := cur then out := out.push c
  return out.toList

/-- **The tables of the sections of a built file**: every section read over the default table. An error names the
device of the section. -/
def parseBuilt {T : Type} (spec : Spec T) (text : String) : Except String (List (String × T)) :=
  (builtSections text).mapM fun (d, t) =>
    match spec.parse spec.default t with
    | .ok v => .ok (d, v)
    | .error e => .error s!"the table of the device `{d}`: {e}"

/-- **The elaboration-time read of the built file of a backend**, by the module that defines the backend's constant
(it calls this in its elaborator): the directory of the package is found from the file and the name of that
module (`Foo.Bar.Baz` in `<package>/Foo/Bar/Baz.lean`), and the file is `Tuning.builtFile backend` there. The
file is written by Lake before the module is elaborated (the target of the package's `lakefile.lean` that the
module's library lists in `extraDepTargets`); a module elaborated without it is an error that says so. -/
meta def readBuilt (backend : String) : Lean.CoreM String := do
  let file ← IO.FS.realPath (← Lean.getFileName)
  let mut dir := file
  for _ in [0:(← Lean.getMainModule).components.length] do
    dir := dir.parent.getD dir
  -- the path of `Tuning.builtFile`, written out: a `meta` definition calls `meta` ones only
  let f := dir / ".lake" / "numlean-tuning" / s!"{backend}.txt"
  unless ← f.pathExists do
    throw <| .error .missing m!"NumLean: the tuning of the backend `{backend}` for this build ({f}) is missing. \
      Lake writes it when it builds this module (`lake build`); see `NumLean/Kernel/TuningFiles.lean`."
  IO.FS.readFile f

/-! ### Tuners -/

/-- **How to tune a backend**: the devices it has on this machine, and a measurement of one of them that gives the
text of its table. -/
structure Tuner where
  /-- The type of the backend's table. -/
  T : Type
  /-- The backend: its name, the version of its format, its files (`Tuning.fileIn`). -/
  spec : Spec T
  /-- The devices of the backend on this machine. -/
  devices : IO (List String)
  /-- **The measurement**: the text of the table of a device. It runs once per device, and may take minutes. -/
  tune : (device : String) → IO String

/-- **The command line of the tuners**: `[--out DIR] [--print] [BACKEND ...]`. Runs the tuners of the named
backends (all of `tuners` when none is named) on each of their devices, and writes every table into the cache of
this user (`Tuning.cacheDir`), or below `DIR`, or prints it (`--print`). After it, a build with the setting
`native` (`NUMLEAN_TUNING=native lake build`) bakes the tables into the library. -/
def main (tuners : List Tuner) (args : List String) : IO UInt32 := do
  let mut out : Option System.FilePath := none
  let mut print := false
  let mut names : List String := []
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--out" :: d :: r => out := some d; rest := r
    | "--print" :: r => print := true; rest := r
    | n :: r => names := names ++ [n]; rest := r
    | [] => rest := []
  let dir ← match out with
    | some d => pure d
    | none => match ← cacheDir with
      | some d => pure d
      | none => throw <| IO.userError "numleanTune: neither XDG_CACHE_HOME nor HOME is set; give --out DIR"
  let chosen := if names.isEmpty then tuners else tuners.filter fun t => names.contains t.spec.backend
  for n in names do
    unless tuners.any (·.spec.backend == n) do
      IO.eprintln s!"numleanTune: no tuner for the backend `{n}` (known: {tuners.map (·.spec.backend)})"
      return 1
  for t in chosen do
    for d in ← t.devices do
      IO.eprintln s!"numleanTune: tuning `{t.spec.backend}` on `{d}`"
      let text ← t.tune d
      if print then
        IO.println text
      else
        let f := fileIn t.spec dir d
        if let some p := f.parent then IO.FS.createDirAll p
        IO.FS.writeFile f text
        IO.eprintln s!"numleanTune: wrote {f}"
  return 0

end NumLean.KernelLang.Tuning
