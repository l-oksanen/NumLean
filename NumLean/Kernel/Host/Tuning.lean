module

public import NumLean.Kernel.Tuning

/-!
# Tuning: the table that chooses between the generic loops and the compiled kernels

The tensor algebra of `Float32` and `Float64` (`Host.tensorRingOpsAuto32`, `Host.tensorRingOpsAuto64`,
`Host/Auto.lean`) runs every call either through NumLean's generic loops or through a compiled kernel. **Which
one is a tuning table**, like a compiler flag: chosen when the program starts and fixed for the whole run. The
same table holds the threshold of the ordered scatter-add (`Host.tensorScatterAddOpsAuto32`, `…64`, and of the
complex scalars, which run the real dispatch on their parts) and of `copySlice` (`Host.tensorTypeAuto32`, `…64`).

* `Host.Tuning.Op`: the methods of `TensorRingOps`, and `scatterAdd`, `copySlice` (the exact dispatches of
  `TensorScatterAddOps` and of `TensorType.copySlice`, `Host/ScatterAdd.lean`, `Host/Copy.lean`);
  `Host.Tuning.Cls`: **the class of the layouts of a call** (`fast`, `strided`, `many`, `other`; what each means
  for each method is in `Cls`);
* `Host.Tuning.Breaks`: for one method and one class, **the variant as a function of the work** of the call
  (piecewise constant: a sorted list of `work:variant` breakpoints). The variants are `0`, the generic loop,
  and `1`, the compiled kernel; the unit of work is that of `Host.Thresholds`;
* `Host.Tuning.Table`: the breakpoints of every method and class, and for every method a **floor**, the work
  below which every class runs the generic loop, so that a small call is decided by one comparison without a
  look at its layouts;
* `Host.Tuning.Tables`: a table for `Float32` and one for `Float64`; `Host.Tuning.Tables.default`: **the
  default tables**, from the measured thresholds (`Host.thresholds32`, …; the crossover table is in
  `ai/notes/kernel_host_benchmarks.md`);
* a text format (`Host.Tuning.Tables.toText`, `Host.Tuning.Tables.parse`): a header line, then one line per
  scalar, method and class, such as `f64 axpy strided 512:1`. Lines that a file does not have keep their value
  in the tables the file is read over (the default tables);
* `Host.Tuning.spec`: the tables as the tuning of the backend `host` (`Kernel/Tuning.lean`), and
  `Host.Tuning.device`: the device of the host, the model of its CPU;
* **`Host.Tuning.current`: the tables of this run**, read once when the program starts (an `initialize`) by
  `Tuning.load`: the setting is `NUMLEAN_TUNING_HOST`, else `NUMLEAN_TUNING` (`default`, `native` or a path; see
  `Kernel/Tuning.lean`). The tuner of the host (`Tools/Tune/Host.lean`, run by `numleanTune host`) measures the
  generic loops and the compiled kernels of this machine and writes its file.

**Determinism.** `Host.Tuning.current` has one value in a run, and the value is a function of the environment
variable and of the file: the same machine with the same setting computes the same bits in every run. Two
machines, or two settings, may compute different bits: the generic loops and the compiled kernels round
differently. Both satisfy the rounding laws, and the dispatch is lawful for **every** decision
(`Host.Lemmas.lawfulRoundingTensorRingOpsDispatch`), so nothing is proved about the value of the tables and a
file cannot make a result wrong, only change its last bits within the bounds. For the logic,
`Host.Tuning.current` is an opaque constant. No machine is promised the bits of another, also not with the
default tables (the elementary functions of the C library, `exp`, `sin`, …, differ between machines).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The work below which the generic loop runs**, one number per method of `TensorRingOps`. The unit of work:
the entries of the shape for the operations on vectors, `rows * cols` for `tensorGemv`, `tensorGemvNew` and
`tensorGer`, `i * j * k`, the number of multiply-adds, for `tensorGemm` and `tensorGemmNew`. `0` sends every call
to the compiled kernels. The form in which the default tuning tables were measured
(`Host.Tuning.Table.ofThresholds`). -/
structure Thresholds where
  /-- `tensorSum`: entries. -/
  sum : Nat
  /-- `tensorAxpy`: entries. -/
  axpy : Nat
  /-- `tensorAxpySelf`: entries. -/
  axpySelf : Nat
  /-- `tensorScal`: entries. -/
  scal : Nat
  /-- `tensorDot`: entries. -/
  dot : Nat
  /-- `tensorMul`: entries. -/
  mul : Nat
  /-- `tensorGemv`: `rows * cols`. -/
  gemv : Nat
  /-- `tensorGer`: `rows * cols`. -/
  ger : Nat
  /-- `tensorGemm`: `batch * i * j * k`. -/
  gemm : Nat
  /-- `tensorGemvNew`: `rows * cols`. -/
  gemvNew : Nat
  /-- `tensorGemmNew`: `batch * i * j * k`. -/
  gemmNew : Nat
  deriving Repr, DecidableEq

/-- **The thresholds of `Float32` for the calls that the launches on the operands serve** (a shape of one axis,
a matrix of consecutive memory): the measured work below which the generic loop is faster than the compiled
kernel, with a margin (`ai/notes/kernel_host_benchmarks.md` has the crossover table and how it was read). -/
def thresholds32 : Thresholds where
  sum := 320
  axpy := 128
  axpySelf := 128
  scal := 160
  dot := 384
  mul := 256
  gemv := 10000
  ger := 256
  gemm := 6000
  gemvNew := 5000
  gemmNew := 1000

/-- **The thresholds of `Float32` for the other calls that a compiled kernel serves** (consecutive memory through
a shape of several axes; a matrix through strides): these launches normalise the axes of their layouts, gather an
operand or walk it by strides. -/
def thresholdsMany32 : Thresholds where
  sum := 4000
  axpy := 2000
  axpySelf := 2000
  scal := 2000
  dot := 7000
  mul := 2000
  gemv := 150000
  ger := 0
  gemm := 60000
  gemvNew := 150000
  gemmNew := 60000

/-- **The thresholds of `Float64`** for the calls that the launches on the operands serve (see
`Host.thresholds32`). -/
def thresholds64 : Thresholds where
  sum := 320
  axpy := 128
  axpySelf := 128
  scal := 160
  dot := 384
  mul := 256
  gemv := 10000
  ger := 256
  gemm := 6000
  gemvNew := 5000
  gemmNew := 1000

/-- **The thresholds of `Float64`** for the other calls that a compiled kernel serves (see
`Host.thresholdsMany32`). -/
def thresholdsMany64 : Thresholds where
  sum := 4000
  axpy := 2000
  axpySelf := 2000
  scal := 2000
  dot := 7000
  mul := 2000
  gemv := 150000
  ger := 0
  gemm := 60000
  gemvNew := 150000
  gemmNew := 60000

/-- **The thresholds of `Float32` for the updates through a strided layout of one axis** (`tensorAxpy`,
`tensorAxpySelf`, `tensorScal`; the other fields are not read). -/
def thresholdsStrided32 : Thresholds where
  sum := 0
  axpy := 512
  axpySelf := 512
  scal := 384
  dot := 0
  mul := 0
  gemv := 0
  ger := 0
  gemm := 0
  gemvNew := 0
  gemmNew := 0

/-- **The thresholds of `Float64` for the updates through a strided layout of one axis** (`tensorAxpy`,
`tensorAxpySelf`, `tensorScal`; the other fields are not read). -/
def thresholdsStrided64 : Thresholds where
  sum := 0
  axpy := 512
  axpySelf := 512
  scal := 384
  dot := 0
  mul := 0
  gemv := 0
  ger := 0
  gemm := 0
  gemvNew := 0
  gemmNew := 0

/-- The number of indices below which the ordered scatter-add of `Float32` runs NumLean's loop (the default of the
key `scatterAdd`; `Host.scatterAddAuto`, `Host/ScatterAdd.lean`). -/
def scatterAddThreshold32 : Nat := 256

/-- The number of indices below which the ordered scatter-add of `Float64` runs NumLean's loop (the default of the
key `scatterAdd`). -/
def scatterAddThreshold64 : Nat := 256

/-- The number of entries below which the `copySlice` of `Float32` runs NumLean's loop (the default of the key
`copySlice`; `Host.copySliceAuto`, `Host/Copy.lean`). -/
def copyThreshold32 : Nat := 512

/-- The number of entries below which the `copySlice` of `Float64` runs NumLean's loop (the default of the key
`copySlice`). -/
def copyThreshold64 : Nat := 512

namespace Tuning

/-! ### Keys -/

/-- **The methods of `TensorRingOps`, and the exact data movement of the host** (`scatterAdd`: the method of
`TensorScatterAddOps`, `Host.scatterAddAuto`; `copySlice`: the method of `TensorType`, `Host.copySliceAuto`), the
first part of the key of a tuning entry. The dispatches of `scatterAdd` and `copySlice` are **equal** to NumLean's
loops (`Host.Lemmas.scatterAddAuto_eq`, `Host.Lemmas.copySliceAuto_eq`), so their entries change the speed only,
never a bit; they read only the floor of their method (`Table.threshold`): from it on, the plan of the launch
decides. -/
inductive Op where
  | sum | axpy | axpySelf | scal | dot | mul | gemv | ger | gemm | gemvNew | gemmNew | scatterAdd | copySlice
  deriving Repr, DecidableEq, Inhabited

/-- The position of a method in a table. -/
@[inline] def Op.idx : Op → Nat
  | .sum => 0 | .axpy => 1 | .axpySelf => 2 | .scal => 3 | .dot => 4 | .mul => 5 | .gemv => 6 | .ger => 7
  | .gemm => 8 | .gemvNew => 9 | .gemmNew => 10 | .scatterAdd => 11 | .copySlice => 12

/-- The number of methods. -/
def Op.count : Nat := 13

/-- Every method, in the order of `Op.idx`. -/
def Op.all : List Op :=
  [.sum, .axpy, .axpySelf, .scal, .dot, .mul, .gemv, .ger, .gemm, .gemvNew, .gemmNew, .scatterAdd, .copySlice]

/-- The name of a method in a tuning file: the name of the method of `TensorRingOps` (or `TensorScatterAddOps`)
without `tensor`; `copySlice` for the method of `TensorType`. -/
def Op.name : Op → String
  | .sum => "sum" | .axpy => "axpy" | .axpySelf => "axpySelf" | .scal => "scal" | .dot => "dot" | .mul => "mul"
  | .gemv => "gemv" | .ger => "ger" | .gemm => "gemm" | .gemvNew => "gemvNew" | .gemmNew => "gemmNew"
  | .scatterAdd => "scatterAdd" | .copySlice => "copySlice"

/-- The method of a name. -/
def Op.ofName? (s : String) : Option Op := Op.all.find? (·.name == s)

/-- **The class of the layouts of a call**, the second part of the key of a tuning entry. What a class is depends
on the method (`Host.Choice.ofTable`, `Host/Auto.lean`):

| method | `fast` | `strided` | `many` | `other` |
|---|---|---|---|---|
| `sum`, `dot`, `axpy`, `axpySelf`, `scal`, `mul` | one axis, every operand consecutive memory | one axis, an operand through strides | several axes, every operand consecutive memory | several axes, an operand not consecutive |
| `gemv`, `gemvNew` | a matrix (one axis of rows, one of columns), the matrix and the vector consecutive | a matrix, otherwise | rows or columns of several axes, the matrix consecutive | rows or columns of several axes, otherwise |
| `ger` | a matrix | – | – | rows or columns of several axes |
| `gemm`, `gemmNew` | no batch, every operand row-major from position `0` | no batch, otherwise | – | a batch |
| `scatterAdd`, `copySlice` | every call (only the floor is read) | – | – | – |

"Consecutive memory" is `Host.rowMajor`: row-major strides from any offset. -/
inductive Cls where
  | fast | strided | many | other
  deriving Repr, DecidableEq, Inhabited

/-- The position of a class in the entries of a method. -/
@[inline] def Cls.idx : Cls → Nat
  | .fast => 0 | .strided => 1 | .many => 2 | .other => 3

/-- Every class, in the order of `Cls.idx`. -/
def Cls.all : List Cls := [.fast, .strided, .many, .other]

/-- The name of a class in a tuning file. -/
def Cls.name : Cls → String
  | .fast => "fast" | .strided => "strided" | .many => "many" | .other => "other"

/-- The class of a name. -/
def Cls.ofName? (s : String) : Option Cls := Cls.all.find? (·.name == s)

/-! ### Entries and tables -/

/-- The number of variants: `0` is NumLean's generic loop, `1` the compiled kernel. -/
def variants : Nat := 2

/-- **The variant as a function of the work of a call**: breakpoints `(w, v)`, sorted by `w` and without a
repeated `w`; a call of work `work` runs the variant of the last breakpoint with `w ≤ work`, and the variant `0`
(the generic loop) below the first. No breakpoint: always the generic loop. -/
abbrev Breaks := Array (Nat × Nat)

/-- The variant of the breakpoints from the position `i` on, `v` the variant before them. A loop of its own,
not a `for`: the dispatch must not allocate a closure. -/
def Breaks.variantFrom (b : Breaks) (work i v : Nat) : Nat :=
  if h : i < b.size then
    let (w, x) := b[i]
    if w ≤ work then b.variantFrom work (i + 1) x else v
  else v
termination_by b.size - i

/-- The variant of a call of work `work` (see `Breaks`). -/
@[inline] def Breaks.variant (b : Breaks) (work : Nat) : Nat := b.variantFrom work 0 0

/-- The smallest work at which the variant is not `0`, or `none`. -/
def Breaks.floor? (b : Breaks) : Option Nat :=
  (b.find? fun (_, v) => v != 0).map (·.1)

/-- A floor larger than every work: the method always runs the generic loop. -/
def never : Nat := 2 ^ 62

/-- **A tuning table**: the breakpoints of every method and class (`entries`, at the position
`op.idx * 4 + cls.idx`), and for every method the work below which every class runs the generic loop
(`floors`). Made by `Table.ofEntries`, which computes the floors. -/
structure Table where
  /-- The breakpoints, `Op.count * 4` of them. -/
  entries : Array Breaks
  /-- The floors, one per method: the smallest work at which some class does not run the generic loop. -/
  floors : Array Nat
  deriving Inhabited, Repr

/-- The table of the given entries (`Op.count * 4` of them, at `op.idx * 4 + cls.idx`), with its floors. -/
def Table.ofEntries (entries : Array Breaks) : Table where
  entries
  floors := Op.all.toArray.map fun op =>
    Cls.all.foldl (init := never) fun acc cls =>
      match (entries.getD (op.idx * 4 + cls.idx) #[]).floor? with
      | some w => min acc w
      | none => acc

/-- The breakpoints of a method and a class. -/
@[inline] def Table.get (t : Table) (op : Op) (cls : Cls) : Breaks :=
  t.entries.getD (op.idx * 4 + cls.idx) #[]

/-- The table with the breakpoints of one method and class replaced. -/
def Table.set (t : Table) (op : Op) (cls : Cls) (b : Breaks) : Table :=
  Table.ofEntries (t.entries.set! (op.idx * 4 + cls.idx) b)

/-- **The floor of a method**: below this work every class runs the generic loop. -/
@[inline] def Table.floor (t : Table) (op : Op) : Nat := t.floors.getD op.idx never

/-- **The variant of a call** of the method `op`, of the class `cls` and of the work `work`. -/
@[inline] def Table.variant (t : Table) (op : Op) (cls : Cls) (work : Nat) : Nat :=
  (t.get op cls).variant work

/-- **Whether a call of the method `op` and of the work `work` is below the floor** of the method: the first
question of a dispatch. Not inlined, and the table is borrowed (`@&`), so that a dispatch does not count the
references of the table (its value is shared by every thread, and its counts are atomic). -/
@[noinline] def Table.below (t : @& Table) (op : Op) (work : @& Nat) : Bool := work < t.floor op

/-- **The floor of a method as a threshold**, for the dispatches that compare the work with one number
(`scatterAdd`, `copySlice`). Not inlined, the table borrowed (see `Table.below`). -/
@[noinline] def Table.threshold (t : @& Table) (op : Op) : Nat := t.floor op

/-- **Whether a call runs the generic loop**: its variant is `0`. Not inlined, the table borrowed (see
`Table.below`). -/
@[noinline] def Table.generic (t : @& Table) (op : Op) (cls : Cls) (work : @& Nat) : Bool :=
  t.variant op cls work == 0

/-- One breakpoint from `w` on to the compiled kernel. -/
def Breaks.from (w : Nat) : Breaks := #[(w, 1)]

/-- **The table of three sets of thresholds**, the form in which the defaults were measured: `one` for the class
`fast`, `strided` for the class `strided` of the updates on vectors (`tensorAxpy`, `tensorAxpySelf`,
`tensorScal`), `many` for the class `many` and for the class `strided` of the matrix-vector and matrix
products. A class with no threshold always runs the generic loop. Every threshold other than `one` is applied from
`max one t` on: no call below `one` looks at its layouts. -/
def Table.ofThresholds (one strided many : Thresholds) : Table :=
  let vec (o s m : Nat) (stridedOK : Bool) : List Breaks :=
    [.from o, if stridedOK then .from (max o s) else #[], .from (max o m), #[]]
  let mat (o m : Nat) : List Breaks := [.from o, .from (max o m), .from (max o m), #[]]
  let mul (o m : Nat) : List Breaks := [.from o, .from (max o m), #[], #[]]
  let per : Op → List Breaks
    | .sum => vec one.sum strided.sum many.sum false
    | .axpy => vec one.axpy strided.axpy many.axpy true
    | .axpySelf => vec one.axpySelf strided.axpySelf many.axpySelf true
    | .scal => vec one.scal strided.scal many.scal true
    | .dot => vec one.dot strided.dot many.dot false
    | .mul => vec one.mul strided.mul many.mul false
    | .gemv => mat one.gemv many.gemv
    | .ger => [.from one.ger, #[], #[], #[]]
    | .gemm => mul one.gemm many.gemm
    | .gemvNew => mat one.gemvNew many.gemvNew
    | .gemmNew => mul one.gemmNew many.gemmNew
    | .scatterAdd | .copySlice => [#[], #[], #[], #[]]
  Table.ofEntries (Op.all.toArray.flatMap fun op => (per op).toArray)

/-- **The tables of the two float scalars.** -/
structure Tables where
  /-- `Float32` on `Buffer Float32`. -/
  f32 : Table
  /-- `Float64` on `Buffer Float64`. -/
  f64 : Table
  deriving Inhabited, Repr

/-- The table `t` with the thresholds of the data movement: `scatterAdd` and `copySlice`, class `fast`, from
`scatter` and `copy` on. -/
def Table.withMovement (t : Table) (scatter copy : Nat) : Table :=
  (t.set .scatterAdd .fast (.from scatter)).set .copySlice .fast (.from copy)

/-- **The default tables**: the measured thresholds (`Host.thresholds32`, `Host.thresholdsStrided32`,
`Host.thresholdsMany32` and those of `Float64`; `Host.scatterAddThreshold32`, `Host.copyThreshold32` and those of
`Float64`). -/
def Tables.default : Tables where
  f32 := (Table.ofThresholds thresholds32 thresholdsStrided32 thresholdsMany32).withMovement
    scatterAddThreshold32 copyThreshold32
  f64 := (Table.ofThresholds thresholds64 thresholdsStrided64 thresholdsMany64).withMovement
    scatterAddThreshold64 copyThreshold64

/-- The table of a scalar by its name in a tuning file (`f32`, `f64`). -/
def Tables.get? (ts : Tables) : String → Option Table
  | "f32" => some ts.f32
  | "f64" => some ts.f64
  | _ => none

/-- The tables with the table of a scalar replaced. -/
def Tables.set? (ts : Tables) (prec : String) (t : Table) : Option Tables :=
  match prec with
  | "f32" => some { ts with f32 := t }
  | "f64" => some { ts with f64 := t }
  | _ => none

/-! ### The text format -/

/-- The first line of a tuning file: the name and the version of the format. -/
def header : String := "numlean-tuning 1"

/-- The breakpoints as text: `w:v w:v …`. -/
def Breaks.toText (b : Breaks) : String :=
  " ".intercalate (b.toList.map fun (w, v) => s!"{w}:{v}")

/-- **The tables as a tuning file**: the header, then one line per scalar, method and class. -/
def Tables.toText (ts : Tables) : String := Id.run do
  let mut out := header ++ "\n"
  for (prec, t) in [("f32", ts.f32), ("f64", ts.f64)] do
    for op in Op.all do
      for cls in Cls.all do
        let b := t.get op cls
        out := out ++ s!"{prec} {op.name} {cls.name}" ++ (if b.isEmpty then "" else " " ++ b.toText) ++ "\n"
  return out

/-- One breakpoint `w:v`. -/
def parseBreak (s : String) : Except String (Nat × Nat) :=
  match s.splitOn ":" with
  | [w, v] =>
    match w.toNat?, v.toNat? with
    | some w, some v =>
      if v < variants then .ok (w, v) else .error s!"the variant {v} does not exist (there are {variants})"
    | _, _ => .error s!"not a breakpoint `work:variant`: {s}"
  | _ => .error s!"not a breakpoint `work:variant`: {s}"

/-- The words of a line, without empty ones. -/
def words (line : String) : List String :=
  (line.split (fun c => c == ' ' || c == '\t' || c == '\r')).toList.map (·.toString) |>.filter (· ≠ "")

/-- **A tuning file read over the tables `base`**: the lines of the file replace their entries, the others keep
their value. Empty lines and lines that start with `#` are skipped. An error names the line. -/
def Tables.parse (base : Tables) (text : String) : Except String Tables := do
  let lines := (text.splitOn "\n").map words |>.filter fun ws => !ws.isEmpty && !(ws.head!.startsWith "#")
  match lines with
  | [] => throw "an empty file (no header)"
  | hd :: rest =>
    unless " ".intercalate hd == header do
      throw s!"the first line is not `{header}`"
    let mut ts := base
    for ws in rest do
      let line := " ".intercalate ws
      match ws with
      | prec :: op :: cls :: bs =>
        let some t := ts.get? prec | throw s!"unknown scalar `{prec}` in `{line}`"
        let some op' := Op.ofName? op | throw s!"unknown method `{op}` in `{line}`"
        let some cls' := Cls.ofName? cls | throw s!"unknown class `{cls}` in `{line}`"
        let mut b : Breaks := #[]
        for s in bs do
          match parseBreak s with
          | .ok p =>
            if b.any (·.1 ≥ p.1) then throw s!"the breakpoints are not increasing in `{line}`"
            b := b.push p
          | .error e => throw s!"{e} in `{line}`"
        let some ts' := ts.set? prec (t.set op' cls' b) | throw s!"unknown scalar `{prec}`"
        ts := ts'
      | _ => throw s!"a line needs a scalar, a method and a class: `{line}`"
    return ts

/-! ### The tables of this run -/

/-- **The tables of the host as the tuning of a backend**: the backend `host`, the format `1`
(`Host.Tuning.header`), the default tables. -/
def spec : Tuning.Spec Tables where
  backend := "host"
  version := 1
  default := Tables.default
  parse := Tables.parse
  toText := Tables.toText

/-- **The device of the host**: the model of the CPU (`model name` of `/proc/cpuinfo`), else `cpu`. -/
def device : IO String := do
  try
    let text ← IO.FS.readFile "/proc/cpuinfo"
    for line in text.splitOn "\n" do
      if line.startsWith "model name" then
        match line.splitOn ":" with
        | _ :: rest => return (":".intercalate rest).trimAscii.toString
        | [] => pure ()
    return "cpu"
  catch _ => return "cpu"

/-- **The tuning tables of this run**: `Tuning.load Host.Tuning.spec` on this device, run once when the program
starts (the module documentation has the settings). For the logic an opaque constant: nothing is proved about its
value, and every definition that reads it is lawful for every value. -/
initialize current : Tables ← do Tuning.load spec (← device)

end Tuning

end NumLean.KernelLang.Host
