#!/usr/bin/env python3
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Check the C that Lean generated for a kernel: calls that must not be there, and a fast path that
does not allocate.

usage: python3 -I scripts/codegen_check.py --spec SPEC.json [--c FILE.c] [--object FILE.o]

Run it from the root of the package (relative paths are relative to the working directory) on the
`.c` file Lake wrote (`.lake/build/ir/<Module path>.c`) and the object Lake built from it, after
building the module. Python standard library only; the machine-code checks need `objdump`. It does not
compile anything and never runs the C.

Spec (a JSON object; unknown keys are an error):

  c        path of the generated C file (overridden by `--c`)
  object   (optional) the object compiled from it, for the machine-code checks (overridden by
           `--object`); default `<c>.o.export`, else `<c>.o.noexport`
  mfma     (optional, default true) the object was compiled with `-mfma`: check (a) and (b) below
  machine  (optional, default true) run the machine-code checks; false skips the disassembly (and the
           object need not exist), as for the hand-written C-only fixtures
  groups   a list of groups, each an object with
    name          label of the group, used in the report
    functions     list of regexes (`re.search`) on C function names; a function is selected if any
                  matches. The C functions are the definitions the generated file contains: a line
                  starting with `LEAN_EXPORT ` or `static ` that has `{` on the same line starts one,
                  and the next such line (or the end of the file) ends it.
    exclude       (optional) regexes; a selected function matching one of them is dropped
    scope         `function` (the whole function, the default) or `loop-body` (the text from the
                  first line-start `else` block to the end of the function: the loop of a tail-
                  recursive function Lean compiled to `_start: ... goto _start`, as opposed to its
                  exit branch). A selected function with no such `else` block is reported as a
                  wrapper and is not a failure.
    forbidden     (optional) call names, matched as a C call `name(`; a trailing `*` is a prefix
                  wildcard (`lean_apply*` matches `lean_apply_1(`).
    alloc_free    (optional, default true) false drops the always-forbidden allocation calls below
                  from the group (for kernels that legitimately allocate, only checked on the
                  machine code)
    allowed_cold  (optional) objects `{"call": name, "max": n, "reason": text}` (same name syntax):
                  per function, the first `max` occurrences of the call in the scope are exempt.

Allocation-free fast path: `lean_alloc*`, `lean_mk_*` and `lean_box_float*` are forbidden in the scope
of every group on top of `forbidden`, unless an `allowed_cold` entry covers them or the group has
`"alloc_free": false`.

A group that selects no function is a failure, so that a stale regex cannot pass silently. One summary
line per selected function is printed on stdout. Every failure is printed on stderr as

  <file>:<line>: <function> [<group>]: <what>: <source line>

Exit code: 0 all checks pass, 1 a check failed, 2 bad usage, invalid spec, missing file or `objdump`.

Machine-code checks (`machine`): the object is disassembled with `objdump -d -r --no-show-raw-insn`,
and a call counts also when it is only visible as the relocation after a `call`/`jmp` (a tail call to
libm in a relocatable object). The checks are

  (a) with `mfma`: no symbol of the object calls or tail-jumps to `fma` or `fmaf` (otherwise libm is
      called, which is slow and means `-mfma` did not reach the compiler);
  (b) with `mfma`: a selected function whose C calls `fma(` or `fmaf(` and which has a symbol contains a
      fused instruction (`vfmadd`, `vfmsub`, `vfnmadd`, `vfnmsub`);
  (c) a selected function whose C reaches no `fma` call, directly or through functions of the same C
      file (clang may inline those), and which has a symbol, contains no fused instruction: otherwise
      clang fused an `a * b + c` of Lean code (`-ffp-contract=off` is missing), which changes the
      rounding that the proofs assume.

A selected function without a symbol in the object is printed as `(inlined)`, not a failure. The report
of (a) names the symbol and the assembly line, of (b) the C line of the `fma` call, of (c) the function
and the fused assembly line. A missing object or a missing `objdump` is exit code 2.
"""
import os
import subprocess
import argparse
import json
import re
import sys

ALWAYS_FORBIDDEN = ["lean_alloc*", "lean_mk_*", "lean_box_float*"]
GROUP_KEYS = {"name", "functions", "exclude", "scope", "forbidden", "allowed_cold", "alloc_free"}
COLD_KEYS = {"call", "max", "reason"}
FIRST_LINE = re.compile(r"(?:LEAN_EXPORT|static) [^\n]*?(\w+)\(")
CALL = re.compile(r"\b(\w+)\(")
SPEC_KEYS = {"c", "object", "mfma", "machine", "groups"}
FMA_NAMES = ("fma", "fmaf")
FUSED = re.compile(r"\bvf(?:n?madd|n?msub)\w*")
SYMBOL = re.compile(r"^[0-9a-f]+ <(.+)>:$")
BRANCH = re.compile(r"\b(call|jmp)\w*\b")


class Usage(Exception):
    """Bad usage, invalid spec or missing file (exit code 2)."""


def functions_of(src):
    """The functions of the generated C: list of `(name, first line number, lines)`.

    The text is split before every line-start `LEAN_EXPORT ` or `static `; a part is a function if
    its first line has the name followed by `(` and a `{`."""
    out = []
    pos = 0
    for part in re.split(r"\n(?=LEAN_EXPORT |static )", src):
        first = part.split("\n")[0]
        m = FIRST_LINE.match(first)
        if m and "{" in first:
            out.append((m.group(1), src.count("\n", 0, pos) + 1, part.split("\n")))
        pos += len(part) + 1
    return out


def name_matcher(pattern):
    """Predicate on a called name for a spec name, a trailing `*` being a prefix wildcard."""
    if pattern.endswith("*"):
        prefix = pattern[:-1]
        return lambda n: n.startswith(prefix)
    return lambda n: n == pattern


def load_spec(path, c_override):
    try:
        with open(path) as f:
            spec = json.load(f)
    except OSError as e:
        raise Usage(f"cannot read spec {path}: {e.strerror}")
    except ValueError as e:
        raise Usage(f"{path}: invalid JSON: {e}")
    if not isinstance(spec, dict):
        raise Usage(f"{path}: the spec must be a JSON object")
    for k in spec:
        if k not in SPEC_KEYS:
            raise Usage(f"{path}: unknown key `{k}`")
    c = c_override if c_override is not None else spec.get("c")
    if not isinstance(c, str):
        raise Usage(f"{path}: no C file: give `c` in the spec or `--c`")
    if not isinstance(spec.get("object", ""), str):
        raise Usage(f"{path}: `object` must be a string")
    for k in ("mfma", "machine"):
        if not isinstance(spec.get(k, True), bool):
            raise Usage(f"{path}: `{k}` must be a boolean")
    groups = spec.get("groups")
    if not isinstance(groups, list) or not groups:
        raise Usage(f"{path}: `groups` must be a non-empty list")
    parsed = []
    for i, g in enumerate(groups):
        where = f"{path}: groups[{i}]"
        if not isinstance(g, dict):
            raise Usage(f"{where}: must be an object")
        for k in g:
            if k not in GROUP_KEYS:
                raise Usage(f"{where}: unknown key `{k}`")
        if not isinstance(g.get("name"), str):
            raise Usage(f"{where}: `name` must be a string")
        where = f"{path}: group `{g['name']}`"

        def strings(key, required=False):
            v = g.get(key, None)
            if v is None:
                if required:
                    raise Usage(f"{where}: `{key}` is required")
                return []
            if not isinstance(v, list) or not all(isinstance(s, str) for s in v):
                raise Usage(f"{where}: `{key}` must be a list of strings")
            return v

        def regexes(key, required=False):
            out = []
            for s in strings(key, required):
                try:
                    out.append(re.compile(s))
                except re.error as e:
                    raise Usage(f"{where}: invalid regex in `{key}`: {s}: {e}")
            return out

        functions = regexes("functions", required=True)
        if not functions:
            raise Usage(f"{where}: `functions` must not be empty")
        scope = g.get("scope", "function")
        if scope not in ("function", "loop-body"):
            raise Usage(f"{where}: `scope` must be `function` or `loop-body`")
        alloc_free = g.get("alloc_free", True)
        if not isinstance(alloc_free, bool):
            raise Usage(f"{where}: `alloc_free` must be a boolean")
        cold = []
        for j, entry in enumerate(g.get("allowed_cold", []) or []):
            if (not isinstance(entry, dict) or set(entry) - COLD_KEYS or
                    not isinstance(entry.get("call"), str) or
                    not isinstance(entry.get("max"), int) or isinstance(entry.get("max"), bool) or
                    entry["max"] < 0 or not isinstance(entry.get("reason"), str)):
                raise Usage(f"{where}: allowed_cold[{j}] must be "
                            '{"call": str, "max": int >= 0, "reason": str}')
            cold.append((entry["call"], entry["max"], entry["reason"]))
        parsed.append({"name": g["name"], "functions": functions, "exclude": regexes("exclude"),
                       "scope": scope, "forbidden": strings("forbidden"), "cold": cold,
                       "alloc_free": alloc_free})
    return {"c": c, "object": spec.get("object"), "mfma": spec.get("mfma", True),
            "machine": spec.get("machine", True), "groups": parsed}


def check_function(group, fname, start, lines):
    """Failures `(line number, what, source line)` of one function in the group's scope; the scope
    description; the cold budget used `{call: n}`. Scope description `None` means wrapper."""
    first = 0
    if group["scope"] == "loop-body":
        first = next((k for k, l in enumerate(lines) if l == "else" and k + 1 < len(lines)
                      and lines[k + 1] == "{"), None)
        if first is None:
            return [], None, {}
    forbidden = [(p, name_matcher(p)) for p in
                 group["forbidden"] + (ALWAYS_FORBIDDEN if group["alloc_free"] else [])]
    budget = [[call, name_matcher(call), mx, 0] for call, mx, _ in group["cold"]]
    failures, used = [], {}
    for k in range(first, len(lines)):
        for m in CALL.finditer(lines[k]):
            called = m.group(1)
            hit = next((p for p, match in forbidden if match(called)), None)
            if hit is None:
                continue
            cold = next((b for b in budget if b[1](called) and b[3] < b[2]), None)
            if cold is not None:
                cold[3] += 1
                used[cold[0]] = cold[3]
                continue
            over = next((b for b in budget if b[1](called)), None)
            what = f"forbidden call `{called}`"
            if over is not None:
                what += f" (allowed_cold `{over[0]}`: more than {over[2]} in this function)"
            failures.append((start + k, what, lines[k].strip()))
    return failures, f"{group['scope']}, {len(lines) - first} lines", used


def object_path(spec, object_override):
    """The object to disassemble: `--object`, the spec's `object`, `<c>.o.export`, `<c>.o.noexport`."""
    if object_override is not None:
        candidates = [object_override]
    elif spec["object"] is not None:
        candidates = [spec["object"]]
    else:
        candidates = [spec["c"] + ".o.export", spec["c"] + ".o.noexport"]
    for c in candidates:
        if os.path.exists(c):
            return c
    raise Usage("missing object " + " or ".join(candidates) +
                "; build the module first, or give `--object`, or set `machine` to false")


def disassemble(obj):
    """Symbol -> instruction lines (relocation lines included) of the object."""
    try:
        text = subprocess.run(["objdump", "-d", "-r", "--no-show-raw-insn", obj], check=True,
                              capture_output=True, text=True).stdout
    except FileNotFoundError:
        raise Usage("objdump not found; install binutils, or set `machine` to false")
    except subprocess.CalledProcessError as e:
        raise Usage(f"objdump failed on {obj}: {e.stderr.strip()}")
    out, cur = {}, None
    for line in text.splitlines():
        m = SYMBOL.match(line)
        if m:
            cur = out.setdefault(m.group(1), [])
        elif cur is not None and line.strip():
            cur.append(line)
    return out


def fma_calls(lines):
    """The lines that call or tail-jump to `fma`/`fmaf`: a `call`/`jmp` line whose target names the
    symbol, or the relocation line after a branch (`objdump -r` of a relocatable object)."""
    out = []
    for i, line in enumerate(lines):
        if BRANCH.search(line) and re.search(r"<fmaf?(@plt)?([-+]0x[0-9a-f]+)?>", line):
            out.append(line.strip())
        elif re.search(r"R_X86_64_(PLT32|PC32|GOTPCREL\w*|PLTOFF64)\s+fmaf?([-+]0x[0-9a-f]+)?$", line):
            if i > 0 and BRANCH.search(lines[i - 1]):
                out.append(lines[i - 1].strip() + "  " + line.strip())
    return out


def fma_reach(funcs):
    """The names of the functions of the C file that call `fma`/`fmaf` directly or through other
    functions of the file."""
    names = {f[0] for f in funcs}
    calls = {f[0]: {m.group(1) for l in f[2] for m in CALL.finditer(l)} for f in funcs}
    reach = {n for n, cs in calls.items() if any(c in FMA_NAMES for c in cs)}
    changed = True
    while changed:
        changed = False
        for n, cs in calls.items():
            if n not in reach and any(c in reach for c in cs if c in names):
                reach.add(n)
                changed = True
    return reach


def check_machine(spec_has_mfma, fname, start, lines, asm, reach):
    """Failures `(line number, what, text)` of (b) and (c) for one selected function and the summary
    text; `None` for the failures if the function has no symbol (inlined)."""
    c_fma = [(k, l) for k, l in enumerate(lines) for m in CALL.finditer(l) if m.group(1) in FMA_NAMES]
    if fname not in asm:
        return None, f"C fma {len(c_fma)} | (inlined)"
    fused = [l.strip() for l in asm[fname] if FUSED.search(l)]
    failures = []
    if spec_has_mfma and c_fma and not fused:
        k, l = c_fma[0]
        failures.append((start + k, "(b) the C calls `fma` but the machine code has no fused "
                         "instruction (is `-mfma` set?)", l.strip()))
    if fname not in reach and fused:
        failures.append((start, "(c) fused instruction in a function whose C reaches no `fma` call "
                         "(is `-ffp-contract=off` set?)", fused[0]))
    return failures, f"C fma {len(c_fma)} | fused {len(fused)}"


def run(spec_path, c_override, object_override):
    spec = load_spec(spec_path, c_override)
    cfile, groups = spec["c"], spec["groups"]
    try:
        with open(cfile) as f:
            src = f.read()
    except OSError as e:
        raise Usage(f"cannot read C file {cfile}: {e.strerror}")
    funcs = functions_of(src)
    failed = False
    asm = reach = None
    if spec["machine"]:
        obj = object_path(spec, object_override)
        asm = disassemble(obj)
        reach = fma_reach(funcs)
        starts = {f[0]: f[1] for f in funcs}
        if spec["mfma"]:
            for sym, lines in asm.items():
                for text in fma_calls(lines):
                    print(f"{cfile}:{starts.get(sym, 0)}: {sym} [{os.path.basename(obj)}]: (a) calls "
                          f"`fma`/`fmaf` (is `-mfma` missing?): {text}", file=sys.stderr)
                    failed = True
    for g in groups:
        selected = [f for f in funcs if any(r.search(f[0]) for r in g["functions"])
                    and not any(r.search(f[0]) for r in g["exclude"])]
        if not selected:
            patterns = ", ".join(r.pattern for r in g["functions"])
            print(f"{cfile}:0: (none) [{g['name']}]: no function matches `{patterns}`"
                  f" ({len(funcs)} functions in the file): ", file=sys.stderr)
            failed = True
            continue
        for fname, start, lines in selected:
            failures, scope, used = check_function(g, fname, start, lines)
            cold = "".join(f", cold {c} x{n}" for c, n in used.items())
            if scope is None:
                head = "wrapper, no loop"
            else:
                head = f"{scope}, {'FAIL ' + str(len(failures)) if failures else 'ok'}{cold}"
            if asm is not None:
                mfail, text = check_machine(spec["mfma"], fname, start, lines, asm, reach)
                head += f" | {text}"
                if mfail:
                    failures = failures + mfail
                    head += f" | FAIL {len(mfail)}"
            print(f"{fname} [{g['name']}]: {head}")
            for line, what, text in failures:
                print(f"{cfile}:{line}: {fname} [{g['name']}]: {what}: {text}", file=sys.stderr)
            failed |= bool(failures)
    return 1 if failed else 0


def main():
    ap = argparse.ArgumentParser(description="Check the generated C of a kernel (see the module "
                                 "docstring of scripts/codegen_check.py).")
    ap.add_argument("--spec", required=True, help="JSON spec")
    ap.add_argument("--c", help="generated C file (overrides `c` of the spec)")
    ap.add_argument("--object", help="object file for the machine-code checks (overrides `object`)")
    args = ap.parse_args()  # exits with 2 on bad usage
    try:
        return run(args.spec, args.c, args.object)
    except Usage as e:
        print(f"codegen_check: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
