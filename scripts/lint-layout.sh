#!/usr/bin/env bash
# Report on the layout of NumLean (tiers, file sizes, long proofs), and generator of `AGENTS.md`.
# It always exits 0 (except on a usage error, exit 2); it is not part of the build.
#
# Usage:
#   scripts/lint-layout.sh           print the report (parts 1 to 6 below); one more line when
#                                    `AGENTS.md` differs from the generated text, and one when the
#                                    ```lean block of `README.md` differs from `import NumLean` and the
#                                    body (after `@[expose] public section`) of `Tests/ReadmeExample.lean`
#   scripts/lint-layout.sh --agents  print the content of `AGENTS.md`: `scripts/lint-layout.sh --agents > AGENTS.md`
#                                    (the tree is generated from module docstrings; the hand-written
#                                    `## Conventions` section is a heredoc in `agents_text()` below)
#
# Tiers of the files of `NumLean/`.
#
#   * The tiered topics are Algebra, Scalar, Rounding, Index, Loop, Storage, Interface, Kernel,
#     Tensor, SmallTensor and Sparse (the folders `NumLean/<Topic>/`).
#   * `Mathlib/`, `Meta/`, `Tactic/` and the topic umbrellas `NumLean/<Topic>.lean` are not tiered.
#   * Tier 3: a path with an `Internal/` component.
#   * Tier 2:
#       - a file named `*Lemmas.lean`, and a file under a folder `*Lemmas/`, `Bridge/` or
#         `Instances/`;
#       - the files that are tier 2 without that naming (EXPLICIT_TIER2 below): `Algebra/Equiv`,
#         `Loop/Range/Iso`, `Interface/Spec/TensorAlgebraFoldl`, `SmallTensor/RealSpec`,
#         `Storage/HasFlatRepr/Lawful`, `Scalar/AdaptiveFloat/Spec`, `Scalar/DoubleDouble/Spec`.
#   * Tier 1: every other file of a tiered topic, so also `Interface/Spec/*` (except the lemma
#     files), declaration-free listing files such as `Interface/Host.lean`, and the files of a
#     folder `Foo/` next to a `Foo.lean` with content: `Foo.lean` is the core of a type or subject
#     and `Foo/Bar.lean` builds on it (`Index/HTuple/`, `Storage/HasFlatRepr/`, `Sparse/SparseVector/`), as in Mathlib.
#
# The report has six parts. Lines are counted as `wc -l` does (the number of newlines).
#   1. Tier-1 files over 1000 lines: candidates for a split (there is no hard limit).
#   2. Tier-2 files over 1000 lines: candidates for a split into a folder `XLemmas/`.
#   3. Proofs longer than 25 lines in the files of `NumLean/` outside `Internal/` and `Mathlib/`
#      (tier 3 and the pure-real toolkit are meant to hold the long proofs). Heuristic: a declaration
#      is a `theorem` or `lemma` at column 0, after optional attributes (`@[...]`) and modifiers
#      (`private`, `protected`, `nonrec`, `noncomputable`, `unsafe`, `partial`, `public`, `meta`).
#      Its statement ends at the first `:=` outside comments that is at bracket depth 0 and is not
#      the `:=` of a `let` or `have` of the statement. Its proof is the lines after the line on which
#      the statement ends, up to the next non-blank line at column 0, without the trailing blank
#      lines (so a tactic on the line of the `:=` is not counted, and a comment at column 0 ends the
#      proof). A theorem with no such `:=` (equation-compiler arms `| pat => ...`) is skipped. The
#      output is `file:line name length`.
#   4. The table `topic | tier-1 files | tier-1 lines | tier-2 lines | internal lines` with the totals
#      and the tier-1 total of the library.
#   5. Modules without a module docstring `/-! ... -/`: every `.lean` file of `NumLean/` and
#      `NumLean.lean`, `(none)` when each has one.
#   6. The trusted run-time code: the error lines of `python3 -I scripts/check_trusted.py`, which compares
#      the sites of `unsafe`, `unsafeCast`, `implemented_by`, `extern` and `lcProof` in `NumLean/` with
#      `scripts/trusted_allowlist.txt`; `(none)` when they agree.
#
# `--agents` prints the file map `AGENTS.md`, in `LC_ALL=C` order, with the tier rules above:
#   * a fixed header, then the hand-written `## Conventions` section (a heredoc in `agents_text()`);
#   * the tree of `NumLean/`: one line for every folder, subfolders and `Internal/` included, then
#     (indented below it) the files of the folder that are listed. The text of a folder line is the
#     description (below) of the module docstring of its umbrella or namesake `Foo.lean` (next to the
#     folder); a folder without one gets its tiers and file count, e.g. `tier 3, 10 files`;
#   * the listed files are the tier-1 files and all the files of the untiered `Meta/` and `Tactic/`.
#     `Mathlib/` has folder lines only. A file line is the path and the description of the module
#     docstring of the file;
#   * the description of a docstring is its `#` heading, and, if the heading is a single word (a
#     name), the heading, a colon and the first sentence of the body; it is cut to one line of at
#     most DESC_MAX characters.
set -euo pipefail

usage() { echo "Usage: $0 [--agents]" >&2; }

mode=report
if [[ $# -gt 0 ]]; then
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --agents) mode=agents ;;
        *) usage; exit 2 ;;
    esac
    if [[ $# -gt 1 ]]; then usage; exit 2; fi
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."

if [[ ! -d NumLean ]]; then
    echo "error: no NumLean/ directory" >&2
    exit 2
fi

PERL_PROGRAM='
use strict; use warnings;
use File::Find;
binmode(STDOUT, ":utf8");

my @TOPICS = qw(Algebra Scalar Rounding Index Loop Storage Interface Kernel Tensor SmallTensor Sparse);
my %TIERED = map { $_ => 1 } @TOPICS;
my %EXPLICIT_TIER2 = map { $_ => 1 } qw(
    Algebra/Equiv.lean Loop/Range/Iso.lean Interface/Spec/TensorAlgebraFoldl.lean
    SmallTensor/RealSpec.lean Storage/HasFlatRepr/Lawful.lean Scalar/AdaptiveFloat/Spec.lean
    Scalar/DoubleDouble/Spec.lean);
my $TIER1_LIMIT = 1000;
my $TIER2_LIMIT = 1000;
my $PROOF_LIMIT = 25;

# Reads FILE; returns the raw text, its lines, the lines without comments (`--`, nested `/- -/`),
# and for each line whether it starts inside a block comment.
sub read_file {
    my ($file) = @_;
    open(my $fh, "<:utf8", $file) or die "$file: $!";
    local $/; my $text = <$fh> // ""; close $fh;
    my @lines = split(/(?<=\n)/, $text);
    my $depth = 0; my (@code, @inside);
    for my $l (@lines) {
        push @inside, $depth > 0 ? 1 : 0;
        my $out = ""; my $i = 0; my $n = length($l);
        while ($i < $n) {
            my $two = substr($l, $i, 2);
            if ($depth > 0) {
                if ($two eq "/-") { $depth++; $i += 2; }
                elsif ($two eq "-/") { $depth--; $i += 2; }
                else { $i++; }
            } elsif ($two eq "--") { last; }
            elsif ($two eq "/-") { $depth++; $i += 2; }
            else { $out .= substr($l, $i, 1); $i++; }
        }
        push @code, $out;
    }
    return ($text, \@lines, \@code, \@inside);
}

# A file has content of its own if it has code besides `module`, imports and `@[expose] public section`.
my %own_cache;
sub has_content {
    my ($file) = @_;
    return $own_cache{$file} if exists $own_cache{$file};
    return $own_cache{$file} = 0 unless -f $file;
    my (undef, undef, $code) = read_file($file);
    my $own = 0;
    for my $c (@$code) {
        $c =~ s/^\s+|\s+$//g;
        next if $c eq "" || $c eq "module" || $c eq q(@[expose] public section);
        next if $c =~ /^(?:(?:public|meta)\s+)*import\s+\S+$/;
        $own = 1; last;
    }
    return $own_cache{$file} = $own;
}

# Tier of REL (a path below NumLean/): 1, 2, 3, or 0 for a file that is not tiered.
sub tier_of {
    my ($rel) = @_;
    my @parts = split(m{/}, $rel);
    my $base = pop @parts;
    return 0 if !@parts || !$TIERED{$parts[0]};
    return 3 if grep { $_ eq "Internal" } @parts;
    (my $stem = $base) =~ s/\.lean$//;
    return 2 if $stem =~ /Lemmas$/;
    return 2 if grep { /Lemmas$/ || $_ eq "Bridge" || $_ eq "Instances" } @parts;
    return 2 if $EXPLICIT_TIER2{$rel};
    return 1;
}

my @files;
find({ no_chdir => 1, wanted => sub {
    push @files, $File::Find::name if -f $_ && /\.lean$/;
} }, "NumLean");
@files = sort @files;

sub report {
my (@over1, @over2, @proofs);
my %count = map { $_ => { files1 => 0, lines1 => 0, lines2 => 0, lines3 => 0 } } @TOPICS;
my %untiered;   # lines of the files that are not tiered, by topic

for my $file (@files) {
    (my $rel = $file) =~ s{^NumLean/}{};
    my ($text, $lines, $code, $inside) = read_file($file);
    my $nlines = () = $text =~ /\n/g;
    my $tier = tier_of($rel);
    my @parts = split(m{/}, $rel);
    my $topic = @parts > 1 ? $parts[0] : "(umbrellas)";
    if ($tier == 0) {
        $untiered{$topic} += $nlines;
    } else {
        my $c = $count{$topic};
        if    ($tier == 1) { $c->{files1}++; $c->{lines1} += $nlines; push @over1, [$file, $nlines] if $nlines > $TIER1_LIMIT; }
        elsif ($tier == 2) { $c->{lines2} += $nlines; push @over2, [$file, $nlines] if $nlines > $TIER2_LIMIT; }
        else               { $c->{lines3} += $nlines; }
    }

    # Long proofs, outside Internal/ and Mathlib/.
    next if grep { $_ eq "Internal" } @parts;
    next if $parts[0] eq "Mathlib";
    my $decl_re = qr/^(?:\@\[.*?\]\s*)*(?:(?:private|protected|nonrec|noncomputable|unsafe|partial|public|meta)\s+)*(?:theorem|lemma)\s+(\S+)/;
    my $n = scalar @$lines;
    for my $i (0 .. $n - 1) {
        next if $inside->[$i];
        next unless $lines->[$i] =~ $decl_re;
        my $name = $1;
        # the line `$end` on which the statement ends
        my ($depth, $pending, $end) = (0, 0, undef);
        LINE: for my $j ($i .. $n - 1) {
            last if $j > $i && !$inside->[$j] && $lines->[$j] =~ /^\S/;
            while ($code->[$j] =~ /(:=|\blet\b|\bhave\b|[(\[{\x{27E8}]|[)\]}\x{27E9}])/g) {
                my $t = $1;
                if    ($t =~ /^[(\[{\x{27E8}]$/) { $depth++; }
                elsif ($t =~ /^[)\]}\x{27E9}]$/) { $depth-- if $depth > 0; }
                elsif ($depth > 0) { next; }
                elsif ($t eq "let" || $t eq "have") { $pending++; }
                elsif ($pending > 0) { $pending--; }
                else { $end = $j; last LINE; }
            }
        }
        next unless defined $end;
        my $k = $end + 1;
        $k++ while $k < $n && !($lines->[$k] =~ /\S/ && !$inside->[$k] && $lines->[$k] =~ /^\S/);
        my $last = $k - 1;
        $last-- while $last > $end && $lines->[$last] !~ /\S/;
        my $len = $last - $end;
        push @proofs, [$file, $i + 1, $name, $len] if $len > $PROOF_LIMIT;
    }
}

print "== 1. Tier-1 files over $TIER1_LIMIT lines (candidates for a split, not violations) ==\n";
print @over1 ? "" : "(none)\n";
printf "%6d  %s\n", $_->[1], $_->[0] for sort { $b->[1] <=> $a->[1] || $a->[0] cmp $b->[0] } @over1;

print "\n== 2. Tier-2 files over $TIER2_LIMIT lines (candidates for a split, not violations) ==\n";
print @over2 ? "" : "(none)\n";
printf "%6d  %s\n", $_->[1], $_->[0] for sort { $b->[1] <=> $a->[1] || $a->[0] cmp $b->[0] } @over2;

print "\n== 3. Proofs over $PROOF_LIMIT lines outside Internal/ and Mathlib/ (file:line name length) ==\n";
print @proofs ? "" : "(none)\n";
printf "%s:%d %s %d\n", @$_ for sort { $a->[0] cmp $b->[0] || $a->[1] <=> $b->[1] } @proofs;

print "\n== 4. Lines per topic ==\n";
printf "%-12s %12s %12s %12s %14s\n", "topic", "tier-1 files", "tier-1 lines", "tier-2 lines", "internal lines";
my %tot = (files1 => 0, lines1 => 0, lines2 => 0, lines3 => 0);
for my $t (sort @TOPICS) {
    my $c = $count{$t};
    printf "%-12s %12d %12d %12d %14d\n", $t, @$c{qw(files1 lines1 lines2 lines3)};
    $tot{$_} += $c->{$_} for keys %tot;
}
printf "%-12s %12d %12d %12d %14d\n", "total", @tot{qw(files1 lines1 lines2 lines3)};
printf "\nTier 1 of the library: %d files, %d lines.\n", $tot{files1}, $tot{lines1};
print "Not tiered: ", join(", ", map { "$_ $untiered{$_}" } sort keys %untiered), " lines.\n";

my @undocumented = grep { !defined module_docstring($_) } ("NumLean.lean", @files);
print "\n== 5. Modules without a module docstring ==\n";
print @undocumented ? "" : "(none)\n";
print "$_\n" for @undocumented;

print "\n== 6. Trusted run-time code against the allow-list ==\n";
my $trusted = `python3 -I scripts/check_trusted.py 2>&1`;
my $trusted_status = $? >> 8;
my @trusted_errors = grep { /^error:/ } split(/\n/, $trusted);
if (@trusted_errors) { print "$_\n" for @trusted_errors; }
elsif ($trusted_status > 1) { print "scripts/check_trusted.py failed (exit $trusted_status)\n"; }
else { print "(none)\n"; }

    my $agents = agents_text();
    my $current = -f "AGENTS.md" ? slurp("AGENTS.md") : undef;
    if (!defined $current || $current ne $agents) {
        print "\nAGENTS.md is out of date: run scripts/lint-layout.sh --agents > AGENTS.md\n";
    }

    # The example of README.md is the body of Tests/ReadmeExample.lean, after its header.
    if (-f "README.md" && -f "Tests/ReadmeExample.lean") {
        my $readme = slurp("README.md");
        my ($block) = $readme =~ m{^```lean\n(.*?)^```}ms;
        my $test = slurp("Tests/ReadmeExample.lean");
        my ($body) = $test =~ m{^\@\[expose\] public section\n\n(.*)\z}ms;
        my $expected = defined $body ? "import NumLean\n\n" . $body : undef;
        for my $t ($block, $expected) { $t =~ s/\s+\z// if defined $t; }
        if (!defined $block || !defined $expected || $block ne $expected) {
            print "\nThe lean block of README.md differs from the body of Tests/ReadmeExample.lean\n";
        }
    }
}

my $DESC_MAX = 150;

sub slurp {
    my ($file) = @_;
    open(my $fh, "<:utf8", $file) or die "$file: $!";
    local $/; my $text = <$fh> // "";
    close $fh;
    return $text;
}

# The inner text of the first module docstring `/-! ... -/` of FILE (nested comments counted), or undef.
sub module_docstring {
    my ($file) = @_;
    my $text = slurp($file);
    my $start = index($text, "/-!");
    return undef if $start < 0;
    my $pos = $start + 3; my $depth = 1;
    while ($depth > 0) {
        my $open = index($text, "/-", $pos);
        my $close = index($text, "-/", $pos);
        return undef if $close < 0;
        if ($open >= 0 && $open < $close) { $depth++; $pos = $open + 2; }
        else { $depth--; $pos = $close + 2; }
    }
    return substr($text, $start + 3, $pos - 2 - ($start + 3));
}

# The first sentence of the text T (the text up to the first full stop followed by a space).
sub first_sentence {
    my ($t) = @_;
    while ($t =~ /([.!?])(?=\s|$)/g) {
        my $end = pos($t);
        my $before = substr($t, 0, $end);
        next if $before =~ /(?:\be\.g|\bi\.e|\bcf|\bvs|\betc)\.$/;
        next if $before =~ /^Tiers? [123]\.$/;
        return $before;
    }
    return $t;
}

# The description of the module docstring of FILE, or undef if there is none.
sub description {
    my ($file) = @_;
    my $doc = module_docstring($file);
    return undef unless defined $doc;
    my @lines = split(/\n/, $doc);
    my ($heading, @body);
    for my $l (@lines) {
        if (!defined $heading && $l =~ /^\s*#\s+(\S.*?)\s*$/) { $heading = $1; @body = (); next; }
        push @body, $l;
    }
    # the first paragraph of the body that is not a heading
    my @para;
    for my $l (@body) {
        if ($l =~ /^\s*$/) { last if @para; next; }
        next if !@para && $l =~ /^#/;
        last if @para && $l =~ /^#/;
        push @para, $l;
    }
    my $sentence = join(" ", map { s/^\s+|\s+$//gr } @para);
    $sentence =~ s/\s+/ /g;
    $sentence = first_sentence($sentence);
    my $desc;
    if (!defined $heading) { $desc = $sentence; }
    elsif ($heading =~ /\s/) { $desc = $heading; }
    else { $desc = $sentence ne "" ? "$heading: $sentence" : $heading; }
    $desc =~ s/\s+/ /g;
    if (length($desc) > $DESC_MAX) {
        $desc = substr($desc, 0, $DESC_MAX - 1);
        $desc =~ s/\s+\S*$//;
        $desc .= "\x{2026}";
    }
    return $desc eq "" ? undef : $desc;
}

# The text of AGENTS.md.
sub agents_text {
    my %tier;      # path below NumLean/ => tier (0: not tiered)
    my %listed;
    for my $file (@files) {
        (my $rel = $file) =~ s{^NumLean/}{};
        $tier{$rel} = tier_of($rel);
        my $topic = (split m{/}, $rel)[0];
        $listed{$rel} = 1 if $tier{$rel} == 1 || ($tier{$rel} == 0 && ($topic eq "Meta" || $topic eq "Tactic") && $rel =~ m{/});
    }
    my %children;  # folder ("" for NumLean/) => { dirs => {name => 1}, files => [names] }
    for my $rel (keys %tier) {
        my @parts = split(m{/}, $rel);
        my $name = pop @parts;
        my $dir = "";
        for my $part (@parts) {
            my $sub = $dir eq "" ? $part : "$dir/$part";
            $children{$dir}{dirs}{$sub} = 1;
            $dir = $sub;
        }
        push @{ $children{$dir}{files} }, $rel;
    }

    my $out = "";
    $out .= "# NumLean: file map\n\n";
    $out .= "A map of `NumLean/`: one line for every folder and for every tier-1 file, with the files of `Meta/` and `Tactic/`\n";
    $out .= "(which are not tiered) listed like tier-1 files, and with folder lines only for `Mathlib/`, whose paths mirror\n";
    $out .= "Mathlib. The text of a line is the heading of a module docstring, so the docstrings are the place to change it.\n\n";
    $out .= "The tree is generated from module docstrings; the hand-written sections (`## Conventions`) are kept in\n";
    $out .= "`scripts/lint-layout.sh`. This file is generated: `scripts/lint-layout.sh --agents > AGENTS.md`. Do not edit it by hand.\n";
    $out .= "The naming convention and the layout (the three tiers: tier 1 `X.lean`, tier 2 `XLemmas.lean` and its relatives,\n";
    $out .= "tier 3 `Internal/`) are in `NumLean/README.md`. Paths are relative to `NumLean/`.\n\n";
    $out .= <<EOT;
## Conventions

- Where code goes (API files hold functions, theorems in `XLemmas.lean` under the namespace `T.Lemmas`, grouping by level, proof obligations), with a rubric to check a folder against; the reference layout is `Tensor/`: `ai/skills/code-structure/SKILL.md`.
- Checking that a kernel compiles as intended (IR assertions, the C checker, the C-baseline harness): `ai/skills/lean-performance/codegen-checks.md`.
- Two routes to the same class are checked at the transparency of instance unification, `with_reducible_and_instances rfl`, not plain `rfl`; the diamond matrix is `Tests/Algebra/VectorSpaceDiamonds.lean`.
- The tensor algebra of `Float32` and `Float64` (`TensorRingOps (Buffer Float64) Float64`) is the dispatch `KernelLang.Host.tensorRingOpsAuto64` between the generic loops and the compiled kernels, declared an instance in `NumLean/Kernel/Host/Auto.lean`; on floats it promises the rounding laws only. The generic loops `instTensorRingOpsOfArrayType` are a definition, not an instance (instances: `ℝ`, `ℂ` on `Array`, the complex floats on `Buffer`), so a storage and a scalar have one instance of `TensorRingOps`: modules below that file have none at the real floats (instance search fails there), and a test or a benchmark of the generic loops names `instTensorRingOpsOfArrayType`. Checked by `Tests/Scalar/FloatTensorRingOpsDiamonds.lean`. The models of the float scalars are in `NumLean/Kernel/Host/Model.lean`; the code of the other float instances (the generic instances under names, replaced by `@[csimp]`) is in `NumLean/Kernel/Host/CsimpSwaps.lean`. Under `#eval` the compiled code of the library runs, as in a program. The thresholds of the dispatch are the tuning table of the run (`NUMLEAN_TUNING_HOST`, `NUMLEAN_TUNING`, `lake exe numleanTune`; `NumLean/README.md`, \"Kernels and backends\").
- The tree of an element-wise map (`MapExpr`, `ComplexMapExpr`, `compile_map`) is in `NumLean/Interface/MapExpr/`, below `Tensor/`; `NumLean/Kernel/` is the kernel language only, above `Tensor/` and `Interface/`.
- Style: write full types, do not make class bundles `abbrev`s, put `\@[hierarchy_graph ...]` on new classes, and use `module`, `public import` and `\@[expose]` like the neighbouring files.

## Trusted run-time code

- The exhaustive list of the trusted sites (`unsafe`, `unsafeCast`, `implemented_by`, `extern`, `lcProof`) is `scripts/trusted_allowlist.txt`, checked by `python3 -I scripts/check_trusted.py` (also part 6 of `scripts/lint-layout.sh`). Every `unsafe` declaration has a docstring with the logical definition it implements and the assumption that makes it sound. The assumptions, by group:
- **The compiled kernels of the host** (`NumLean/Kernel/Host/Compiled.lean`): the one trusted declaration is `Host.Compiled.trustedCall`, the reference semantics `Kernel.evalTensorAt` of one output of a launch in the logic and one call of the C that `\@[kernel_extern]` generated from the kernel (`Kernel.toHostC`, compiled inside the C of the module) at run time. It trusts that this C text, compiled without contraction of floating-point expressions and run on the buffers of the launch, leaves in the output what the semantics computes (the text refuses the flags that would change it and that its pragmas of clang do not undo: `-ffast-math` and `-ffinite-math-only` when it is compiled, `-ffp-contract=fast` (the default of GCC), `-funsafe-math-optimizations` and flushed subnormals at its first call, `Dialect.hostGuards`; NumLeanNativeFalse `config/*`), for a launch that the test `Host.Plan.test` accepts (the integers fit the machine integers; the bounds tests are dropped only when every load and store is inside, `Host.Lemmas.test_sound`). A kernel that calls a primitive with a precondition (`Prim.pre?`, the only one in the library is `Lib.floorIn lo hi`, the floor as one truncating conversion `(int)x`, `LibOp.truncI32`/`floorI32`, whose texts are trusted under `LibOp.Pre`: finite, the floor in the 32-bit range) runs the C only with a proof of its launch obligation `Kernel.CallsPre` (every call of the launch satisfies its precondition): `store` takes it in its type (item (6) of its assumption), the launches without a proof run the semantics for such a kernel (`Plan.pre`), and `runAtPre`, `runPre`, `runInPlacePre`, `runAtIn` take it from the caller; `runAtIn` takes the in-bounds proofs of its caller too (`Prog.GuardedLoadsInBounds`, `Prog.StoresInBounds`, item (3); the stores to the outputs follow, `Kernel.Lemmas.outStores_of_storesInBounds`). `store` is public (reached from the generated launches through `runOnOperands`): a call of it outside `Compiled.lean` is a trusted call site (pinned by `Tests/Kernel/Host/Floor.lean`). The code generator (`NumLean/Kernel/Codegen/`), the C compiler and the binding of the arguments are tested, not proved. Its inputs are tied to what it trusts by construction (NumLeanNativeFalse `forged/*`, `printed/user-primitive`; `Tests/Kernel/Host/Forged.lean`): a `Host.Compiled` needs a `Host.Cert` of its kernel and calls, an opaque type that only an `\@[extern]`/`\@[implemented_by]`/`unsafe` declaration inhabits and that `\@[kernel_extern]` makes for its calls (the belief: every `Host.Cert` is made by the attribute; `#check_host_certificates` names every trusted constant of a program that makes one and that the attribute did not issue, `Host.Attr.foreignCertificates`: what it cannot see is trusted code of the program itself that returns a value of any type, or a metaprogram); the attribute computes the kernel with the interpreter and refuses one whose definition reaches run-time code whose value is not its logical value (`Host.Attr.runtimeHazards`: `implemented_by`, `extern`, `opaque`, an initializer, `unsafe`, a definition whose module hides its body; the library of Lean, the `ctorIdx` that Lean generates and the four fast literals by exact name excepted; NumLeanNativeFalse `hazards/bypass/*`); a buffer of integers is its storage (`IntStore`: the elements and the length are those of the storage), and a device buffer of a backend has the type `DevInts c` of the integers `c` it holds (the belief, of the backend: the handle it makes holds `c`); a backend prints only the closed set of library primitives `LibOp`, each with the proof that its meaning is that of the operation (the belief: the text `LibOp.tag` computes `LibOp.spec`), and a primitive made by a user runs the semantics. The helper `evalAs` of the attribute (`NumLean/Kernel/Host/Extern/Attr.lean`, `unsafe` `evalAsImpl`) runs in the elaborator only. Pinned by `Tests/Kernel/Host/Launch.lean`, `OpsRun.lean` (compiled launches against the interpreter, bit for bit), `IR.lean`, `Errors.lean`, `Axioms.lean`, `Forged.lean`, and by `Tests/Kernel/Codegen/host-check.sh` (the same texts compiled outside Lean, with sanitizers).
- **Fall-backs to the semantics stop the program** (`NumLean/Kernel/Run/Semantics.lean`): `runSemantics what why f` is `f ()` (the reference semantics) in the logic; its compiled code `runSemanticsImpl` (`implemented_by`) returns `f ()` when `NUMLEAN_ALLOW_SEMANTICS=1` and otherwise prints the launch and the reason and ends the process (`IO.Process.exit 1`). Sound because it returns `f ()` or nothing; the variable decides only whether `f ()` is computed, no value of the logic depends on it. Every launch without compiled code goes through it (`Host.semantics`; the default `KernelOps` above `semanticsSmall` work items); tests: `Tests/Kernel/Host/SemanticsStop.lean`.
- **The tuning table of the host is a build-time literal** (`NumLean/Kernel/Host/Tuning/Built.lean`): `NUMLEAN_TUNING_HOST`/`NUMLEAN_TUNING` are read by `lake build` (target `numleanTuningHost` of `lakefile.lean`), never by a program; a new setting rebuilds the table and its importers (`Tests/Kernel/Host/tuning-build.sh`).
- **Concurrency** (tasks calling compiled code at once): the compiled kernels keep no state but the flag of the probe of `Dialect.hostGuards` (`hk_ieee`, one per function, read and written with relaxed atomics; pinned by `Tests/Kernel/Host/Concurrent.lean`, N tasks against a sequential run bit for bit, and ThreadSanitizer on the C of a kernel). They assume the FPU of every calling thread is in its IEEE default state (round to nearest, no flush to zero, no denormals-are-zero); the helper threads of the pool are always in it (they start with `fesetenv(FE_DFL_ENV)`); the probe runs once per function and process, so it catches a process-wide misconfiguration (a library linked with `-ffast-math`, which sets FTZ/DAZ at startup) and not a thread whose state native code of the program changes later (an `\@[extern]` or FFI call of the user calling `fesetround` or writing MXCSR): that is the responsibility of that code, not of NumLean; there is no per-call check. A tensor shared with another task is marked multi-threaded and so never exclusive: its first update in place copies it (the rule of Lean), the other holders keep their values.
- **`#eval` and `#guard` run the same compiled code as a program**: the library `NumLean` is compiled into a shared library that Lake loads for every module that imports it from outside of it (`precompileLibrary` in `lakefile.lean`), and the interpreter calls the compiled code of a declaration where it has it. No flag tells the two apart. In a module of the library itself a call of a `\@[kernel_extern]` kernel under `#eval` fails (\"could not find native implementation\"). Pinned by `Tests/Kernel/Host/EvalCompiled.lean`.
- **The pool of threads of the compiled kernels** (`c/numlean_par.c`, `c/numlean_par.h`, the one hand-written C file, linked into the shared library of `NumLean` and into every program that imports it by `moreLinkObjs` of `lakefile.lean`; its Lean side `NumLean/Kernel/Host/Extern/Par.lean`): a kernel tagged `\@[kernel_extern (parallel := true)]` (the tiles and panels of the matrix product `gemmTileC…`, `gemmTileCP…`, `gemmPackB…`; and, stage 2, the rows of the matrix-vector product `gemvMat…`, `gemvCol32`, the element-wise families `updN.*`, `scalN`, `scalS`, `gerN`, `gatherN`, `axpySelfN`, `scatterRedN`, the rank-one update `gerRowsK`, `gerColsK`, and the maps of `compile_map`; their teams grow with the work, `Host.teamPer`) prints a driver (`Host.driverText`) that hands ranges of its groups to `numlean_par_for` and a body per text (`Host.bodyText`, a Lean function exported under a C name of its own). Trusted, as clause (7) of `Host.Compiled.trustedCall`: for a team word above `1`, **every group runs exactly once, by one thread, its steps in order on that thread, on a thread in the default floating-point environment** (the workers start with `fesetenv(FE_DFL_ENV)` and never touch a Lean object), **and every group happens-before the return** (an atomic counter of the chunks, release/acquire); then the result is the sequential one because the launch is independent (`Kernel.Independent`, which `run`/`runInPlace` take; `Stores.Lemmas.run_perm`), and the logical body of `store` ignores the team. What runs a group and when never changes a bit: the chunks, the team and the schedule decide only which thread runs a group. **`NUMLEAN_THREADS` is inert**: read once per process (unset: the performance cores the process may use, within its affinity and cgroup quota; `1`: no thread is ever created; `N`: at most `N` threads, at most the allowed CPUs; anything else stops the program with a message); it changes the speed only. `Host.Par.cap` and `Host.Par.l3Bytes` are opaque constants of the logic whose run-time value is the thread count of the process and the L3 cache of a domain of the machine (like `B.cpu` of a wide kernel); the matrix product reads them to choose its regime (`Host.Ops.tiledAuto`: packed or not, the blocks of rows of tiles), a choice proved not to change the tensor for any value (`Host.Ops.Lemmas.getElem_tiledAuto`). The team of a launch is a function of its shape and the tuning table (`Host.Tuning.Sched`, machine-relative, capped at run time by `NUMLEAN_THREADS`, the allowed CPUs and the threads that are free: concurrent launches share them, a launch from inside a launch runs serially, more than 256 concurrent launches run serially, `fork()` resets the pool of the child). Pinned by `Tests/Kernel/Host/Par.lean` (every team, `NUMLEAN_THREADS` 1/2/7/32 and `taskset` in child processes, no thread with `NUMLEAN_THREADS=1`, invalid values, first calls racing under load, nesting), `Tests/Kernel/Host/par-check.sh` (the topology against fake sysfs trees, the pool under ThreadSanitizer and its control, fork) and `Tests/Kernel/Codegen/host-check.sh` (the parallel variants of printed kernels at six team words, also under ThreadSanitizer). Every other run-time body is Lean or C that `\@[kernel_extern]` generates from a kernel.
- **The loops of the generic instances** (`NumLean/Interface/Host/Internal/`: `TensorAlgebra.lean`, `TensorKernel.lean`, `TensorType.lean`, `TensorScatter.lean`, `BufferTensorKernel.lean` with the `unsafe` bodies of `StridedTensorAlgebra.lean`, `StridedTensorKernel.lean`, `StridedTensorType.lean`, `LayoutWalk.lean`): `USize` loops attached by `\@[implemented_by]`. They trust that an array in memory has fewer than `USize.size` elements (offsets do not wrap; the bounds are `lcProof`, from layouts that are in bounds by their type) and that the loops evaluate in the order of the `Vector` specifications (`Vector.tensorSum`, `Fin.foldl`), which the kernel instances `instLawfulTensorKernelOpsOfArrayType`, `instLawfulTensorKernelOpsBuffer`, `instLawfulComplexTensorKernelOpsOfArrayType` and the exact `LawfulTensorScatterAddOps` instances state; nothing in the logic checks it. Pinned bit for bit by `Tests/Interface/TensorKernelLayouts.lean`, `ComplexTensorKernelLayouts.lean`, `TensorKernelBuffer.lean`, `LayoutWalkKernels.lean`, `Tests/Tensor/TensorMapEval.lean`, `ComplexTensorMap.lean`; their code generation by `Tests/IR/TensorKernelIR.lean`, `ComplexTensorKernelIR.lean`; the generic gemm and fresh outputs by `Tests/Interface/GemmBatchConj.lean`, `Tests/Tensor/MatMulNoFill.lean` (its IR checks name `instTensorRingOpsOfArrayType`).
- **`fitsWord ks`** (`NumLean/Storage/HasFlatRepr.lean`) is `decide (ArrayType.size ks < USize.size / 2)` in the logic and the constant `true` at run time: it trusts that every storage `ks` that compiled code reads has fewer than `USize.size / 2` scalars. True for an `Array` or a `Buffer` in memory; false for a lawful `ArrayType` whose storage holds no memory (a number `n` standing for `n` units: NumLeanNativeFalse `storage/lazy-storage/fits-word`, pinned in `Tests/Storage/CompiledAgreement.lean`) and for a storage the compiler erases (its docstring says why it is not exact). The run-time bodies of `HasFlatRepr.readFlat`/`writeFlat` and `SmallTensor.readFlat`/`writeFlat` branch on it too. `Tensor.getImpl`/`setImpl` branch on it for the tensor storage and compute offsets in `USize`; their equality with `Tensor.get`/`set` is proved (`\@[csimp]`). The spare bit is the hypothesis of `IndexType.toUSize_eq` (`n < USize.size / 2`), so the `USize` offset of an index type may compute values up to `2 * n`. Pinned by `Tests/IR/IdxIR.lean` (b). Through it `Buffer.withUninit` (`NumLean/Storage/Uninit.lean`, which runs a function constant in the contents for the logic on memory that is not initialised) reads stale memory for a function constant only because of `fitsWord` of such a storage (NumLeanNativeFalse `uninit/through-fits-word`, documented there and in `Tests/Storage/CompiledAgreement.lean`); `withUninit` adds no belief of its own. Not closed: an exact test that the C compiler folds for a `Buffer` costs nothing in simple reads but 30 to 60 % in a five-point stencil (measured, the docstring of `fitsWord`).
- **`Buffer` and its bytes** (`NumLean/Storage/Buffer.lean`, `Buffer/Build.lean`, `Buffer/Ops.lean`, `NumLean/Storage/Internal/Buffer*.lean`, `ByteReprElem.lean`, `ByteReprProd.lean`, `OfFlatFn.lean`): element access with `USize` offsets (an array in memory has fewer than `USize.size` bytes), the in-place builders, and uninitialised memory (`Buffer.uninit`: zero bytes in the logic, never read before it is written). The bytes of a float (`Bytes.writeFloat`, `writeFloat32` and the `USize` variants, `NumLean/Storage/Internal/Native.lean`, inline C memcpys in little-endian order) are a memcpy of the value at run time and the bytes of `toBits` in the logic: they differ on a `NaN` with the sign bit set or a payload (NumLeanNativeFalse `storage/nan-bytes`, pinned in `Tests/Storage/CompiledAgreement.lean`). Visible only where the bytes of a `ByteArray` are read as integers (`Buffer.unsafeToByteArray` is `unsafe` for this reason); a `Buffer` decodes its bytes as floats and agrees. Not closed: storing the canonical `NaN` costs 10 to 60 percent in loops bound by their writes (the section \"The bytes of a `NaN`\" of that module). `ByteRepr.nUSize`, the element size of the compiled reads and bounds tests of `Buffer`, has the law `nUSize_eq : nUSize = Bytes.wordOf n` (`n` below `USize.size`, else `0`), so the compiled `Buffer.getD`/`get!`/`set!` test `i < bytes / n` exactly (NumLeanNativeFalse `storage/element-size-field`).
- **Index arrays and tensor views**: `IndexArray.unsafeStorage` (`NumLean/Storage/Internal/IndexArray/Raw.lean`), the stored representative of an `IndexArray`, for foreign code and the tests that observe the width (`Tests/Storage/UnsafeStorage.lean`); no operation runs behind it. The run-time bodies of `View.extract` (`NumLean/Tensor/View.lean`), `Tensor.Internal.readBlock` (`NumLean/Tensor/Internal/ReadBlock.lean`), `Tensor.Internal.realInner` (`NumLean/Tensor/Internal/RealAction.lean`) and `SmallTensor.readFlat`/`writeFlat` (`NumLean/SmallTensor/Internal/HasFlatRepr.lean`) are `USize` loops under the same assumption on the sizes.
- **Scalars**: the `implemented_by` C `floor`, `ceil`, `round` of `exactFloor`, `exactCeil`, `exactRound` (`NumLean/Scalar/Float64.lean`, `Float32.lean`) and core extern `fma`/`fmaf`, pinned against the model by `Tests/Scalar/ExactFloor.lean`, `Tests/Scalar/Fma.lean`; the fast float literals and `Nat` conversions (`NumLean/Scalar/Internal/FastLiterals.lean`, `\@[extern c inline]`, bit-identical to core, `Tests/Scalar/FastLiterals.lean`); the `USize` loops of `AdaptiveFloat` (`grow`, `foldComps`, `NumLean/Scalar/AdaptiveFloat.lean`, `Tests/Scalar/AdaptiveFloat.lean`).
- **Elaborator only** (no run-time code of a program): `Tactic/ApplyRuleSets/`, `Meta/Visualize/Command.lean`, `SmallTensor/Internal/Generate.lean` and `evalAs` of `\@[kernel_extern]`.

EOT
    $out .= "## Tree\n\n";

    my $walk;
    $walk = sub {
        my ($dir, $depth) = @_;
        my $pad = "  " x $depth;
        my $c = $children{$dir} or return;
        my $in_mathlib = $dir eq "Mathlib" || index($dir, "Mathlib/") == 0;
        for my $rel (sort grep { $listed{$_} } @{ $c->{files} // [] }) {
            last if $in_mathlib;
            my $d = description("NumLean/$rel");
            $out .= $pad . "- `$rel`: " . (defined $d ? $d : "(no module docstring)") . "\n";
        }
        for my $sub (sort keys %{ $c->{dirs} // {} }) {
            my ($up, $name) = $sub =~ m{^(?:(.*)/)?([^/]+)$};
            my $namesake = "NumLean/" . (defined $up ? "$up/" : "") . "$name.lean";
            my $d = -f $namesake ? description($namesake) : undef;
            if (!defined $d) {
                my (%tiers, $n);
                for my $rel (keys %tier) {
                    next unless index($rel, "$sub/") == 0;
                    $tiers{ $tier{$rel} }++; $n++;
                }
                my @ts = sort { $a <=> $b } grep { $_ > 0 } keys %tiers;
                my $label = !@ts ? "not tiered"
                          : @ts == 1 ? "tier $ts[0]"
                          : "tiers " . join(", ", @ts[0 .. $#ts - 1]) . " and $ts[-1]";
                $d = "$label, $n file" . ($n == 1 ? "" : "s");
            }
            $out .= $pad . "- `$sub/`: $d\n";
            $walk->($sub, $depth + 1);
        }
    };
    $walk->("", 0);
    return $out;
}

if (($ARGV[0] // "report") eq "agents") { print agents_text(); }
else { report(); }
'

perl -e "$PERL_PROGRAM" "$mode"
exit 0
