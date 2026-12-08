#!/usr/bin/env python3
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""The markdown tables of the performance table of the host tensor algebra.

Reads the lines `op layout prec n impl ns` of `Benchmarks/Kernel/Host/TableBench.lean` and `TableOpenBLAS.c` (the last
line of a measurement wins, so a partial re-run can be appended to the file) and writes the summary tables (the
crossover, where the compiled kernels are slower, where `auto` is not the faster of the two) and one table per
layout, operation and precision.

  python3 -I Benchmarks/Kernel/Host/table.py RAW [INFO [NOTE]]

RAW: the file of lines. INFO: a markdown file put in front of the tables (the machine, the date). NOTE: a markdown
file with the two marker lines below; the text between them is replaced. Without NOTE the tables go to stdout.
Standard library only.
"""
import math
import sys

BEGIN = "<!-- BEGIN GENERATED TABLES (Benchmarks/Kernel/Host/table.sh) -->"
END = "<!-- END GENERATED TABLES -->"

VEC = ["sum", "dot", "axpy", "axpySelf", "scal", "mul"]
MAT2 = ["gemv", "gemvNew", "ger"]
MAT3 = ["gemm", "gemmNew"]
OPS = VEC + MAT2 + MAT3
LAYOUTS = ["contig", "strided", "colmajor", "batch", "batchcol", "batchj1", "batchj4", "batchi4"]
PRECS = ["f32", "f64"]
IMPLS = ["generic", "compiled", "auto", "openblas"]
LAYOUT_TITLE = {
    "contig": "contiguous row-major",
    "strided": "strided (every second entry of the vectors; an `n x n` sub-matrix of an `n x 2n` matrix)",
    "colmajor": "column-major (vectors: the shape `(n/4, 4)` read column-major; matrices: the storage of the transpose)",
    "batch": "a batch of 8 row-major matrices (the matrix products; a row is one call for the whole batch)",
    "batchcol": "a batch of 8 matrices, each stored column-major (the matrix products; a row is one call for the whole batch)",
    "batchj1": "a batch of 8 products `(n x n) (n x 1)`, row-major (narrower than a tile; a row is one call for the whole batch)",
    "batchj4": "a batch of 8 products `(n x n) (n x 4)`, row-major (narrower than a tile; a row is one call for the whole batch)",
    "batchi4": "a batch of 8 products `(4 x n) (n x n)`, row-major (fewer rows than a tile; a row is one call for the whole batch)",
}


def read(path):
    """The measurements: (op, layout, prec, n, impl) -> nanoseconds or None for `-`."""
    data = {}
    with open(path) as f:
        for line in f:
            p = line.split()
            if len(p) != 6 or p[0] not in OPS or p[4] not in IMPLS:
                continue
            try:
                n = int(p[3])
                t = None if p[5] == "-" else float(p[5])
            except ValueError:
                continue
            data[(p[0], p[1], p[2], n, p[4])] = t
    return data


def fmt(t):
    """A time with three significant digits in a readable unit."""
    if t is None:
        return "-"
    for unit, scale in (("ns", 1.0), ("us", 1e3), ("ms", 1e6), ("s", 1e9)):
        if t < 1000 * scale or unit == "s":
            x = t / scale
            return f"{x:.2f} {unit}" if x < 10 else f"{x:.1f} {unit}" if x < 100 else f"{x:.0f} {unit}"


def fmt_ratio(r):
    return f"{r:.3f}" if r < 0.1 else f"{r:.2f}" if r < 10 else f"{r:.1f}" if r < 100 else f"{r:.0f}"


def fmt_n(n):
    return f"{n:,}".replace(",", " ")


def sig2(x):
    """`x` rounded to two significant digits, as an integer."""
    if x <= 0:
        return 0
    e = max(0, int(math.floor(math.log10(x))) - 1)
    return int(round(x / 10 ** e) * 10 ** e)


def work(op, n):
    """The work of a call, in the unit of `Host.Thresholds`: entries, `rows * cols`, multiply-adds."""
    return n if op in VEC else n * n if op in MAT2 else n ** 3


def sizes(data, op, lay, prec):
    return sorted({k[3] for k in data if k[:3] == (op, lay, prec)})


def ratios(data, op, lay, prec):
    """[(n, compiled / generic)] where both are measured; a skipped generic counts as slower (ratio 0)."""
    out = []
    for n in sizes(data, op, lay, prec):
        g = data.get((op, lay, prec, n, "generic"))
        c = data.get((op, lay, prec, n, "compiled"))
        if c is None:
            continue
        if g is None:
            if (op, lay, prec, n, "generic") in data:
                out.append((n, 0.0))
            continue
        out.append((n, c / g))
    return out


def crossover(data, op, lay, prec):
    """(the smallest measured n from which compiled is faster at every measured size or None,
    the interpolated work at which the two are equal or None, is the crossover at the smallest size)."""
    rs = ratios(data, op, lay, prec)
    if not rs:
        return None, None, False
    first = None
    for i in range(len(rs) - 1, -1, -1):
        if rs[i][1] < 1:
            first = i
        else:
            break
    if first is None:
        return None, None, False
    n1 = rs[first][0]
    if first == 0:
        return n1, float(work(op, n1)), True
    n0, r0 = rs[first - 1]
    r1 = max(rs[first][1], 1e-9)
    w0, w1 = math.log(work(op, n0)), math.log(work(op, n1))
    if r0 <= 1:
        return n1, math.exp(w0), False
    a = math.log(r0) / (math.log(r0) - math.log(r1))
    return n1, math.exp(w0 + (w1 - w0) * a), False


def summary(data):
    out = []
    out.append("### Crossover: from which size the compiled kernel is faster than the generic loop\n")
    out.append("Per operation and precision: the smallest measured `n` from which `compiled` is faster than `generic` at "
               "every measured size, for each layout (`never`: slower at the largest size). For the contiguous layout: "
               "the work at which the two are equal, interpolated (linearly in the logarithms) between the last size "
               "where `compiled` is slower and the first where it is faster, and **the recommended threshold: twice "
               "that work**, to two digits. The unit of work is that of `Host.Thresholds`: entries for the operations "
               "on vectors, `n^2` for `gemv`, `gemvNew`, `ger`, `n^3` for `gemm`, `gemmNew`.\n")
    out.append("| operation | precision | crossover `n`, contig | strided | colmajor | break-even work, contig | recommended threshold |")
    out.append("|---|---|---:|---:|---:|---:|---:|")
    for op in OPS:
        for prec in PRECS:
            cells = []
            for lay in LAYOUTS:
                n1, _, _ = crossover(data, op, lay, prec)
                has = bool(ratios(data, op, lay, prec))
                cells.append("" if not has else "never" if n1 is None else fmt_n(n1))
            n1, w, at_min = crossover(data, op, "contig", prec)
            if not ratios(data, op, "contig", prec):
                be, thr = "", ""
            elif n1 is None:
                be, thr = "never", "none: keep the generic loop"
            elif at_min:
                be, thr = f"≤ {fmt_n(int(w))}", "0"
            else:
                be, thr = fmt_n(sig2(w)), fmt_n(sig2(2 * w))
            out.append(f"| `{op}` | {prec} | {cells[0]} | {cells[1]} | {cells[2]} | {be} | {thr} |")
    out.append("")
    out.append("### Where the compiled kernel is slower than the generic loop\n")
    out.append("Every measured `n` with `compiled` slower than `generic`, with the ratio `compiled / generic` in "
               "parentheses. A row is absent when `compiled` is faster at every size.\n")
    out.append("| operation | precision | layout | `n` (compiled / generic) |")
    out.append("|---|---|---|---|")
    for op in OPS:
        for prec in PRECS:
            for lay in LAYOUTS:
                slow = [(n, r) for n, r in ratios(data, op, lay, prec) if r > 1]
                if slow:
                    cell = ", ".join(f"{fmt_n(n)} ({fmt_ratio(r)})" for n, r in slow)
                    out.append(f"| `{op}` | {prec} | {lay} | {cell} |")
    out.append("")
    out.append("### Where `auto` is not the faster of the two\n")
    out.append("Every measurement with `auto` more than 1.5 times the faster of `generic` and `compiled`: the "
               "threshold sends the call to the slower branch (or the measurement is noisy).\n")
    out.append("| operation | precision | layout | `n` (auto / best: the faster one) |")
    out.append("|---|---|---|---|")
    for op in OPS:
        for prec in PRECS:
            for lay in LAYOUTS:
                bad = []
                for n in sizes(data, op, lay, prec):
                    g = data.get((op, lay, prec, n, "generic"))
                    c = data.get((op, lay, prec, n, "compiled"))
                    a = data.get((op, lay, prec, n, "auto"))
                    if g is None or c is None or a is None:
                        continue
                    if a > 1.5 * min(g, c):
                        bad.append(f"{fmt_n(n)} ({fmt_ratio(a / min(g, c))}: {'generic' if g < c else 'compiled'})")
                if bad:
                    out.append(f"| `{op}` | {prec} | {lay} | {', '.join(bad)} |")
    out.append("")
    return out


def tables(data):
    out = []
    for lay in LAYOUTS:
        if not any(k[1] == lay for k in data):
            continue
        out.append(f"### Layout `{lay}`: {LAYOUT_TITLE[lay]}\n")
        for op in OPS:
            for prec in PRECS:
                ns = sizes(data, op, lay, prec)
                if not ns:
                    continue
                dims = "n" if op in VEC else "n (matrices n x n)"
                out.append(f"**`{op}`, {prec}, `{lay}`**\n")
                out.append(f"| {dims} | generic | compiled | auto | OpenBLAS | compiled / generic |")
                out.append("|---:|---:|---:|---:|---:|---:|")
                for n in ns:
                    t = {i: data.get((op, lay, prec, n, i)) for i in IMPLS}
                    g, c = t["generic"], t["compiled"]
                    if g is None or c is None:
                        ratio = "-"
                    else:
                        ratio = fmt_ratio(c / g)
                        if c > g:
                            ratio = f"**{ratio}**"
                    out.append(f"| {fmt_n(n)} | {fmt(g)} | {fmt(c)} | {fmt(t['auto'])} | {fmt(t['openblas'])} | {ratio} |")
                out.append("")
    return out


def main(argv):
    if len(argv) < 2:
        sys.stderr.write(__doc__)
        return 2
    data = read(argv[1])
    lines = []
    if len(argv) > 2:
        with open(argv[2]) as f:
            lines.append(f.read().rstrip("\n"))
            lines.append("")
    lines += summary(data)
    lines += tables(data)
    text = "\n".join(lines).rstrip("\n") + "\n"
    if len(argv) > 3:
        with open(argv[3]) as f:
            note = f.read()
        if BEGIN not in note or END not in note:
            sys.stderr.write(f"table.py: the markers are not in {argv[3]}\n")
            return 1
        head, rest = note.split(BEGIN, 1)
        tail = rest.split(END, 1)[1]
        with open(argv[3], "w") as f:
            f.write(head + BEGIN + "\n\n" + text + "\n" + END + tail)
    else:
        sys.stdout.write(text)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
