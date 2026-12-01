#!/usr/bin/env python3
"""List the trusted run-time code of NumLean and compare it with an allow-list.

Usage: python3 -I scripts/check_trusted.py [--root DIR] [--all]

Scans NumLean.lean and NumLean/**/*.lean after removing comments and string literals (with --all also
Tests/ and Benchmarks/, for information only). Sites: `unsafe`, `unsafeCast`, `implemented_by`,
`extern`, `lcProof`; each is printed with the declaration it belongs to.

The allow-list is scripts/trusted_allowlist.txt: one line `<path> <kind> <count>` per file and kind, `#`
starts a comment. A site that is added to the library needs its line there (and, for an `unsafe`
declaration, the docstring that `NumLean/README.md` asks for).

A second check (finding `forged/compiled-with-own-certificate` of NumLeanNativeFalse): **no trusted site may mention
`Host.Cert`** (the certificate that calls are the compiled code of a kernel, `Kernel/Host/Compiled.lean`) outside
the two files that make one by design, `Kernel/Host/Compiled.lean` (the type) and `Kernel/Host/Extern/Attr.lean` (the
`extern` that `@[kernel_extern]` declares per kernel): a declaration with an `extern`, `implemented_by` or `unsafe`
whose text names `Cert` or `CertPointed` elsewhere in the library is an error.

A third list: **the hand-written C of the library** (`c/*.c`, the kind `c-file`, one site per file): C that no
Lean definition describes, linked into the library by `lakefile.lean`; it needs its line in the allow-list too
(`c/numlean_par.c c-file 1`: the pool of threads of the compiled kernels, whose assumption is clause (7) of
`Host.Compiled.trustedCall`). The externs that call it from Lean are counted as `extern` sites as any other.

Exit status 1 when a site is not allowed, exceeds its entry, or an entry allows more than is found
(stale entry: shrink the allow-list). Run by `scripts/lint-layout.sh` (part 6); not called from
`lake build` or `lake test`.
"""
import os
import re
import sys

ALLOWLIST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trusted_allowlist.txt")

KINDS = [
    ("unsafeCast", re.compile(r"\bunsafeCast\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("lcProof", re.compile(r"\blcProof\b")),
]

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public)\s+)*"
    r"(def|theorem|lemma|instance|abbrev|opaque|structure|class|inductive)\b\s*(?:\([^)]*\)\s*)?([^\s:({\[]*)")


def strip(text):
    """Remove comments and string literals, keeping newlines (so line numbers stay)."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif c == "r" and re.match(r'r#*"', text[i:i + 12]) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")):
            m = re.match(r'r(#*)"', text[i:])
            end = '"' + m.group(1)
            j = text.find(end, i + len(m.group(0)))
            j = n if j < 0 else j + len(end)
            out.append("\n" * text.count("\n", i, j))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append("\n" * text.count("\n", i, j))
            i = j
        elif c == "'" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")):
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'])'", text[i:])
            if m:
                i += len(m.group(0))
                out.append(" ")
            else:
                out.append(c)
                i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


CERT = re.compile(r"\b(?:Host\.)?Cert(?:Pointed)?\b")
CERT_HOMES = {"NumLean/Kernel/Host/Compiled.lean", "NumLean/Kernel/Host/Extern/Attr.lean"}


def cert_sites(path, rel):
    """Declarations with a trusted site that mention `Cert`, outside `CERT_HOMES`."""
    if rel in CERT_HOMES:
        return []
    with open(path, encoding="utf-8") as f:
        lines = strip(f.read()).split("\n")
    starts = [i for i, line in enumerate(lines) if DECL.match(line)] + [len(lines)]
    out = []
    for a, b in zip(starts, starts[1:]):
        # the attributes of a declaration are on the lines just before it
        lo = a
        while lo > 0 and re.match(r"^\s*@\[", lines[lo - 1]):
            lo -= 1
        block = "\n".join(lines[lo:b])
        if CERT.search(block) and any(rx.search(block) for kind, rx in KINDS if kind != "lcProof"):
            out.append((rel, a + 1, DECL.match(lines[a]).group(2)))
    return out


def scan(path, rel):
    with open(path, encoding="utf-8") as f:
        lines = strip(f.read()).split("\n")
    sites = []
    current = "<top>"
    pending = []  # sites in attribute lines, belong to the next declaration
    for no, line in enumerate(lines, 1):
        m = DECL.match(line)
        if m:
            current = m.group(2) or m.group(1)
            for s in pending:
                s[2] = current
            pending = []
        for kind, rx in KINDS:
            for _ in rx.finditer(line):
                # `unsafeCast` is not matched by \bunsafe\b, so no double count.
                s = [no, kind, current]
                sites.append(s)
                if not m and re.match(r"^\s*@\[", line):
                    pending.append(s)
    return [(rel, a, b, c) for a, b, c in sites]


def load_allowlist(path):
    """(path, kind) -> allowed count, from the lines `<path> <kind> <count>` of the allow-list file."""
    allow = {}
    with open(path, encoding="utf-8") as f:
        for no, line in enumerate(f, 1):
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            parts = line.split()
            if len(parts) != 3 or not parts[2].isdigit():
                sys.exit(f"{path}:{no}: expected `<path> <kind> <count>`")
            allow[(parts[0], parts[1])] = int(parts[2])
    return allow


def files(root, show_all):
    """The library files (NumLean.lean and NumLean/**), and with `show_all` the tests and benchmarks."""
    res = []
    if os.path.exists(os.path.join(root, "NumLean.lean")):
        res.append("NumLean.lean")
    dirs = ["NumLean"] + (["Tests", "Benchmarks"] if show_all else [])
    for d in dirs:
        for dp, _, fs in os.walk(os.path.join(root, d)):
            for f in fs:
                if f.endswith(".lean"):
                    res.append(os.path.relpath(os.path.join(dp, f), root))
    return sorted(set(res))


def is_library(rel):
    return rel == "NumLean.lean" or rel.startswith("NumLean/") or rel.startswith("c/")


def main(argv):
    root, show_all = ".", False
    args = argv[1:]
    while args:
        a = args.pop(0)
        if a == "--root":
            root = args.pop(0)
        elif a == "--all":
            show_all = True
        else:
            print(__doc__)
            return 2
    allow = load_allowlist(ALLOWLIST)
    sites = []
    for rel in files(root, show_all):
        sites += scan(os.path.join(root, rel), rel)
    cdir = os.path.join(root, "c")
    if os.path.isdir(cdir):
        for f in sorted(os.listdir(cdir)):
            if f.endswith(".c"):
                sites.append((f"c/{f}", 1, "c-file", "<C>"))
    counts = {}
    for rel, no, kind, decl in sites:
        print(f"{rel}:{no} {kind} {decl}")
        counts[(rel, kind)] = counts.get((rel, kind), 0) + 1
    print()
    per_file = {}
    for (rel, kind), c in sorted(counts.items()):
        per_file.setdefault(rel, []).append(f"{kind}={c}")
    for rel, items in per_file.items():
        print(f"{rel}: {', '.join(items)}")
    bad = False
    for rel in files(root, False):
        for r, no, decl in cert_sites(os.path.join(root, rel), rel):
            print(f"error: {r}:{no}: the trusted declaration {decl} mentions `Host.Cert` outside {sorted(CERT_HOMES)}")
            bad = True
    for (rel, kind), c in sorted(counts.items()):
        if not is_library(rel):
            continue  # tests and benchmarks are information only
        allowed = allow.get((rel, kind))
        if allowed is None:
            print(f"error: {rel}: {kind} not in the allow-list ({c} found)")
            bad = True
        elif c > allowed:
            print(f"error: {rel}: {kind} found {c}, allowed {allowed}")
            bad = True
    for (rel, kind), allowed in sorted(allow.items()):
        c = counts.get((rel, kind), 0)
        if c < allowed:
            print(f"error: stale entry: shrink the allow-list: {rel} {kind} allows {allowed}, found {c}")
            bad = True
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
