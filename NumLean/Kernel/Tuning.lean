module

public import Init.System.IO

/-!
# Tuning: tables that a backend reads when the program starts

A backend that can run an operation in several ways (NumLean's loops or a compiled kernel on the host; work-group
sizes, tiles or lanes on a device) chooses by **a tuning table**. A table is like a compiler flag: it is chosen
when the program starts and fixed for the whole run, so **the same machine with the same setting computes the same
bits in every run**, and two machines or two settings may compute different bits. The choice between ways must
therefore be lawful for every table (every variant satisfies the laws of its class); nothing is proved about the
value of a table, and a table cannot make a result wrong.

**Every backend tunes itself, per device.** The table of a backend is a type of its own (its keys and its variants
are its own business). What it gives this file is a `Tuning.Spec`: its name, the version of its format, its
default table, and how a table is read from and written to text. A table is kept per **device**: a string that
the backend finds at run time and that names the hardware the table was measured on (the model of the CPU for the
host; the platform and the device of OpenCL, so that a GPU and an OpenCL driver that runs on the CPU have tables of
their own).

* `Tuning.Setting` and `Tuning.setting b`: **the setting of the backend `b`**, from the environment variable
  `NUMLEAN_TUNING_<B>` (`B`: the name in capitals) when it is set, else from `NUMLEAN_TUNING`:
  - unset, empty or `default`: the default table of the backend;
  - `native`: the file of this device in the cache of this user (`Tuning.nativePath`), the default table when
    there is none;
  - any other value: a path. A directory holds the files as the cache does (`<dir>/<backend>/<device>/…`); any
    other path is the file itself (meant for `NUMLEAN_TUNING_<B>`).
* `Tuning.load spec device`: **the table of a run**. A file is read over the default table (the lines it does not
  have keep their default value); a file that cannot be read or parsed gives the default table and a message on
  standard error. A backend calls it once, in an `initialize`, and keeps the result in an opaque constant
  (`Host.Tuning.current` is the one of the host).
* `Tuning.Tuner`: **how to tune a backend**: its devices on this machine and a measurement that writes the text of
  a table for one of them. `Tuning.main` is the command line that runs the tuners of a list of backends and
  writes their files (`Tools/NumLeanTune.lean`, the program `numleanTune`).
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
  /-- The table as the text of a file. -/
  toText : T → String

/-- **The setting of a backend**: its default table, the file of the device in the cache of this user, or a
path. -/
inductive Setting where
  | default
  | native
  | path (p : System.FilePath)
  deriving Repr, Inhabited

/-- The name of a backend in capitals, for its environment variable. -/
def envName (backend : String) : String := "NUMLEAN_TUNING_" ++ backend.toUpper

/-- **The setting of the backend `backend`** (see the module documentation). -/
def setting (backend : String) : IO Setting := do
  let v ← match ← IO.getEnv (envName backend) with
    | some v => pure (some v)
    | none => IO.getEnv "NUMLEAN_TUNING"
  return match v with
    | none | some "" | some "default" => .default
    | some "native" => .native
    | some p => .path p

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
file cannot be read or parsed. -/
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

/-- **The table of the backend `spec` on the device `device` for this run**, from its setting
(`Tuning.setting`). -/
def load {T : Type} (spec : Spec T) (device : String) : IO T := do
  match ← setting spec.backend with
  | .default => return spec.default
  | .native =>
    match ← nativePath spec device with
    | some p => if ← p.pathExists then loadFile spec p else return spec.default
    | none => return spec.default
  | .path p =>
    if ← p.isDir then
      let f := fileIn spec p device
      if ← f.pathExists then loadFile spec f else return spec.default
    else loadFile spec p

/-! ### Tuners -/

/-- **How to tune a backend**: the devices it has on this machine, and a measurement of one of them that gives the
text of its table. -/
structure Tuner where
  /-- The name of the backend (as in its `Spec`). -/
  backend : String
  /-- The version of its format (as in its `Spec`). -/
  version : Nat
  /-- The devices of the backend on this machine. -/
  devices : IO (List String)
  /-- **The measurement**: the text of the table of a device. It runs once per device, and may take minutes. -/
  tune : (device : String) → IO String

/-- The file of a tuner's device below a directory (as `Tuning.fileIn`). -/
def Tuner.fileIn (t : Tuner) (dir : System.FilePath) (device : String) : System.FilePath :=
  dir / t.backend / sanitize device / s!"tuning-v{t.version}.txt"

/-- **The command line of the tuners**: `[--out DIR] [--print] [BACKEND ...]`. Runs the tuners of the named
backends (all of `tuners` when none is named) on each of their devices, and writes every table into the cache of
this user (`Tuning.cacheDir`), or below `DIR`, or prints it (`--print`). After it, `NUMLEAN_TUNING=native` makes the
programs of this user read the tables. -/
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
  let chosen := if names.isEmpty then tuners else tuners.filter fun t => names.contains t.backend
  for n in names do
    unless tuners.any (·.backend == n) do
      IO.eprintln s!"numleanTune: no tuner for the backend `{n}` (known: {tuners.map (·.backend)})"
      return 1
  for t in chosen do
    for d in ← t.devices do
      IO.eprintln s!"numleanTune: tuning `{t.backend}` on `{d}`"
      let text ← t.tune d
      if print then
        IO.println text
      else
        let f := t.fileIn dir d
        if let some p := f.parent then IO.FS.createDirAll p
        IO.FS.writeFile f text
        IO.eprintln s!"numleanTune: wrote {f}"
  return 0

end NumLean.KernelLang.Tuning
