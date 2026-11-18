#!/usr/bin/env python3
"""List the trusted code of NumLean/Sparse and of the index arrays and compare it with an allow-list.

Usage: python3 -I scripts/check_trusted_sparse.py [--root DIR] [--all]

Scans NumLean/Sparse.lean and NumLean/Sparse/**/*.lean, and the index arrays that Phase 2 moved out of
`NumLean/Sparse/` (NumLean/Storage/IndexArray.lean, IndexArrayLemmas.lean, IndexInteger.lean,
IndexIntegerLemmas.lean and NumLean/Storage/Internal/IndexArray/**/*.lean; the `unsafeStorage` site is in
NumLean/Storage/Internal/IndexArray/Raw.lean) and the other files that Phase 2 created from sparse code
(PHASE2_FILES and PHASE2_DIRS below: `Tensor/Compressed*.lean`, `Tensor/Internal/Compressed/`,
`Tensor/Internal/GatherAt/`, the count, gather, lookup and radix-sort kernels of `Tensor/Internal/`,
`Tensor/RadixSort.lean`, `Interface/ArrayTypeScatter*.lean`, `SmallTensor/Internal/HasFlatReprLemmas.lean`, the new
`Mathlib/` files), with --all also Tests/Sparse/ and
Benchmarks/SparseBenchmark.lean, for information only, after removing comments and string literals.
Sites: `unsafe`, `unsafeCast`, `implemented_by`, `extern`, `lcProof`.
Exit status 1 when a site is not allowed, exceeds its entry, or an entry allows
more than is found (stale entry: shrink the allow-list).
Not called from `lake build` or the tests.
"""
import os
import re
import sys

# (path, kind) -> allowed count. Every entry is permanent; a site that is added needs a reason here.
ALLOW = {
    # Permanent: the reinterpreting view `IndexArray.unsafeStorage` for foreign code and tests; it defines
    # no logical value (rule 1 of ai/notes/sparse_kernel_definitions_plan.md)
    ("NumLean/Storage/Internal/IndexArray/Raw.lean", "unsafeCast"): 1,
    # the same view, `unsafe def unsafeStorage`
    ("NumLean/Storage/Internal/IndexArray/Raw.lean", "unsafe"): 1,
}

# The index arrays, moved out of `NumLean/Sparse/` in Phase 2: scanned and checked like the sparse files.
MOVED_FILES = [
    "NumLean/Storage/IndexArray.lean",
    "NumLean/Storage/IndexArrayLemmas.lean",
    "NumLean/Storage/IndexInteger.lean",
    "NumLean/Storage/IndexIntegerLemmas.lean",
]
MOVED_DIR = "NumLean/Storage/Internal/IndexArray"
# The other files that Phase 2 created from sparse code (moved from `NumLean/Sparse/` or new): scanned and
# checked like the sparse files. Additions to existing NumLean files are checked with
# `git diff 13b3695 -- <file>`, which must add none of the sites below.
PHASE2_FILES = [
    "NumLean/Interface/ArrayTypeScatter.lean",
    "NumLean/Interface/ArrayTypeScatterLemmas.lean",
    "NumLean/Mathlib/Data/Fintype/BigOperators.lean",
    "NumLean/Mathlib/Data/Fintype/Fin.lean",
    "NumLean/Mathlib/Data/List/Filter.lean",
    "NumLean/SmallTensor/Internal/HasFlatReprLemmas.lean",
    "NumLean/Tensor/Compressed.lean",
    "NumLean/Tensor/CompressedLemmas.lean",
    "NumLean/Tensor/RadixSort.lean",
    "NumLean/Tensor/Internal/CountOffsets.lean",
    "NumLean/Tensor/Internal/CountOffsetsDispatch.lean",
    "NumLean/Tensor/Internal/CountOffsetsSpec.lean",
    "NumLean/Tensor/Internal/IndexArrayGather.lean",
    "NumLean/Tensor/Internal/LookupMapRead.lean",
    "NumLean/Tensor/Internal/RadixSort.lean",
    "NumLean/Tensor/Internal/RadixSortSpec.lean",
]
PHASE2_DIRS = ["NumLean/Tensor/Internal/Compressed", "NumLean/Tensor/Internal/GatherAt"]


def checked(rel):
    """Whether `rel` is under the allow-list (a sparse file or a moved index-array file)."""
    return (rel.startswith("NumLean/Sparse/") or rel == "NumLean/Sparse.lean" or rel in MOVED_FILES
            or rel.startswith(MOVED_DIR + "/") or rel in PHASE2_FILES
            or any(rel.startswith(d + "/") for d in PHASE2_DIRS))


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


def files(root, sub_all):
    res = []
    top = os.path.join(root, "NumLean/Sparse.lean")
    if os.path.exists(top):
        res.append("NumLean/Sparse.lean")
    for f in MOVED_FILES + PHASE2_FILES:
        if os.path.exists(os.path.join(root, f)):
            res.append(f)
    dirs = (["NumLean/Sparse", MOVED_DIR] + PHASE2_DIRS) + (["Tests/Sparse"] if sub_all else [])
    for d in dirs:
        for dp, _, fs in os.walk(os.path.join(root, d)):
            for f in fs:
                if f.endswith(".lean"):
                    res.append(os.path.relpath(os.path.join(dp, f), root))
    if sub_all:
        for f in ("Benchmarks/SparseBenchmark.lean",):
            if os.path.exists(os.path.join(root, f)):
                res.append(f)
    return sorted(set(res))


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
    sites = []
    for rel in files(root, show_all):
        sites += scan(os.path.join(root, rel), rel)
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
    for (rel, kind), c in sorted(counts.items()):
        if not checked(rel):
            continue  # tests and benchmarks are information only
        allowed = ALLOW.get((rel, kind))
        if allowed is None:
            print(f"error: {rel}: {kind} not in the allow-list ({c} found)")
            bad = True
        elif c > allowed:
            print(f"error: {rel}: {kind} found {c}, allowed {allowed}")
            bad = True
    for (rel, kind), allowed in sorted(ALLOW.items()):
        c = counts.get((rel, kind), 0)
        if c < allowed:
            print(f"error: stale entry: shrink the allow-list: {rel} {kind} allows {allowed}, found {c}")
            bad = True
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
