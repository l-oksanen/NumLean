#!/usr/bin/env python3
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""List the trusted run-time code of NumLean, by declaration, and check it against the checked-in list.

Usage: python3 -I scripts/check_trusted.py [--root DIR] [--all] [--write]

Scans NumLean.lean and NumLean/**/*.lean after removing comments and string literals (with --all also
Tests/ and Benchmarks/, printed for information only). Sites: `unsafe`, `unsafeCast`, `implemented_by`,
`extern`, `lcProof`, each with the declaration it belongs to; and the hand-written C of the library (`c/*.c`,
the kind `c-file`).

Three checks; exit status 1 when one fails:

1. **The list is current.** `scripts/trusted_sites.txt` is generated (`--write`): one line per declaration with a
   trusted site. A site that is added, moved or removed changes that file, so the change shows in review; nothing
   is kept by hand.
2. **Every trusted declaration says what it trusts.** A declaration that is `unsafe` or carries `implemented_by`
   or `extern` has a docstring: the logical definition it implements and the assumption that makes it sound. The
   assumption lives there, once (the compiled kernels: `Host.Compiled.trustedCall`).
3. **No trusted site mentions `Host.Cert`** (the certificate that calls are the compiled code of a kernel) outside
   the two files that make one by design, `Kernel/Host/Compiled.lean` (the type) and `Kernel/Host/Extern/Attr.lean`
   (the `extern` that `@[kernel_extern]` declares per kernel); finding `forged/compiled-with-own-certificate` of
   NumLeanNativeFalse.

Run by `scripts/lint-layout.sh` (part 6); not called from `lake build` or `lake test`.
"""
import os
import re
import sys

SITES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trusted_sites.txt")
HEADER = """# The trusted run-time code of NumLean, by declaration. GENERATED: `python3 -I scripts/check_trusted.py --write`.
# One line `<path> <declaration> <kind>=<count> ...`; a kind is `unsafe`, `unsafeCast`, `implemented_by`, `extern`,
# `lcProof`, or `c-file` (a hand-written C file). A change of this file is a change of what NumLean trusts: review it.
"""

KINDS = [
    ("unsafeCast", re.compile(r"\bunsafeCast\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("lcProof", re.compile(r"\blcProof\b")),
]

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public|meta)\s+)*"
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


def undocumented(path, rel):
    """Declarations that are `unsafe`, or carry `implemented_by` or `extern`, without a docstring."""
    with open(path, encoding="utf-8") as f:
        raw = f.read().split("\n")
    lines = strip("\n".join(raw)).split("\n")
    out = []
    for a, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        lo = a
        while lo > 0 and re.match(r"^\s*@\[", lines[lo - 1]):
            lo -= 1
        head = "\n".join(lines[lo:a + 1])
        trusted = re.search(r"\b(implemented_by|extern)\b", "\n".join(lines[lo:a]) + "\n" + line.split(m.group(1))[0]) \
            or re.search(r"\bunsafe\s+(?:\w+\s+)*" + m.group(1) + r"\b", line)
        if not trusted or (m.group(2) or "").startswith("$"):
            continue  # `$…`: a declaration inside a syntax quotation, its docstring is spliced in
        k = lo - 1
        while k >= 0 and raw[k].strip() == "":
            k -= 1
        if k < 0 or not raw[k].rstrip().endswith("-/"):
            out.append((rel, a + 1, m.group(2) or m.group(1)))
            continue
        # the comment that ends on line k must be a docstring (`/--`)
        t = k
        while t >= 0 and "/-" not in raw[t]:
            t -= 1
        if t < 0 or "/--" not in raw[t]:
            out.append((rel, a + 1, m.group(2) or m.group(1)))
    return out


def listing(sites):
    """The checked-in list: one line `<path> <declaration> <kind>=<count> ...` per declaration with a trusted site."""
    per = {}
    for rel, _no, kind, decl in sites:
        if is_library(rel):
            d = per.setdefault((rel, decl), {})
            d[kind] = d.get(kind, 0) + 1
    return [f"{rel} {decl} " + " ".join(f"{k}={c}" for k, c in sorted(kinds.items()))
            for (rel, decl), kinds in sorted(per.items())]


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
    root, show_all, write = ".", False, False
    args = argv[1:]
    while args:
        a = args.pop(0)
        if a == "--root":
            root = args.pop(0)
        elif a == "--all":
            show_all = True
        elif a == "--write":
            write = True
        else:
            print(__doc__)
            return 2
    sites = []
    for rel in files(root, show_all):
        sites += scan(os.path.join(root, rel), rel)
    cdir = os.path.join(root, "c")
    if os.path.isdir(cdir):
        for f in sorted(os.listdir(cdir)):
            if f.endswith(".c"):
                sites.append((f"c/{f}", 1, "c-file", "<C>"))
    new = listing(sites)
    if write:
        with open(SITES, "w", encoding="utf-8") as f:
            f.write(HEADER + "\n".join(new) + "\n")
        print(f"wrote {len(new)} declarations to {os.path.relpath(SITES, root)}")
    if show_all:
        for rel, no, kind, decl in sites:
            print(f"{rel}:{no} {kind} {decl}")
    bad = False
    old = []
    if os.path.exists(SITES):
        with open(SITES, encoding="utf-8") as f:
            old = [l.rstrip("\n") for l in f if l.strip() and not l.startswith("#")]
    for l in sorted(set(new) - set(old)):
        print(f"error: not in the list (run with --write and review the diff): {l}")
        bad = True
    for l in sorted(set(old) - set(new)):
        print(f"error: stale line of the list (run with --write): {l}")
        bad = True
    for rel in files(root, False):
        path = os.path.join(root, rel)
        for r, no, decl in cert_sites(path, rel):
            print(f"error: {r}:{no}: the trusted declaration {decl} mentions `Host.Cert` outside {sorted(CERT_HOMES)}")
            bad = True
        for r, no, decl in undocumented(path, rel):
            print(f"error: {r}:{no}: the trusted declaration {decl} has no docstring (what it implements, what it assumes)")
            bad = True
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
