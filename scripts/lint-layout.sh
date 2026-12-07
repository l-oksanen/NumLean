#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Report on the layout of NumLean (tiers, file sizes, long proofs), and generator of `docs/STRUCTURE.md`.
# It always exits 0 (except on a usage error, exit 2); it is not part of the build.
#
# Usage:
#   scripts/lint-layout.sh              print the report (parts 1 to 6 below); one more line when
#                                       `docs/STRUCTURE.md` differs from the generated text, and one when
#                                       the first ```lean block of `docs/README.md` differs from
#                                       `import NumLean` and the body (after `@[expose] public section`) of
#                                       `Tests/ReadmeExample.lean`
#   scripts/lint-layout.sh --structure  print the content of `docs/STRUCTURE.md`, the file map generated from
#                                       module docstrings: `scripts/lint-layout.sh --structure > docs/STRUCTURE.md`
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
#   6. The trusted run-time code: the error lines of `python3 -I scripts/check_trusted.py`, which checks that
#      the generated list `scripts/trusted_sites.txt` of the sites of `unsafe`, `unsafeCast`, `implemented_by`,
#      `extern` and `lcProof` in `NumLean/` is current and that every trusted declaration has a docstring;
#      `(none)` when it passes.
#
# `--structure` prints the file map `docs/STRUCTURE.md`, in `LC_ALL=C` order, with the tier rules above:
#   * a fixed header;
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

usage() { echo "Usage: $0 [--structure]" >&2; }

mode=report
if [[ $# -gt 0 ]]; then
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --structure) mode=structure ;;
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

print "\n== 6. Trusted run-time code (scripts/check_trusted.py) ==\n";
my $trusted = `python3 -I scripts/check_trusted.py 2>&1`;
my $trusted_status = $? >> 8;
my @trusted_errors = grep { /^error:/ } split(/\n/, $trusted);
if (@trusted_errors) { print "$_\n" for @trusted_errors; }
elsif ($trusted_status > 1) { print "scripts/check_trusted.py failed (exit $trusted_status)\n"; }
else { print "(none)\n"; }

    my $structure = structure_text();
    my $current = -f "docs/STRUCTURE.md" ? slurp("docs/STRUCTURE.md") : undef;
    if (!defined $current || $current ne $structure) {
        print "\ndocs/STRUCTURE.md is out of date: run scripts/lint-layout.sh --structure > docs/STRUCTURE.md\n";
    }

    # The example of docs/README.md is the body of Tests/ReadmeExample.lean, after its header.
    if (-f "docs/README.md" && -f "Tests/ReadmeExample.lean") {
        my $readme = slurp("docs/README.md");
        my ($block) = $readme =~ m{^```lean\n(.*?)^```}ms;
        my $test = slurp("Tests/ReadmeExample.lean");
        my ($body) = $test =~ m{^\@\[expose\] public section\n\n(.*)\z}ms;
        my $expected = defined $body ? "import NumLean\n\n" . $body : undef;
        for my $t ($block, $expected) { $t =~ s/\s+\z// if defined $t; }
        if (!defined $block || !defined $expected || $block ne $expected) {
            print "\nThe lean block of docs/README.md differs from the body of Tests/ReadmeExample.lean\n";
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

# The text of docs/STRUCTURE.md.
sub structure_text {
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
    $out .= "Mathlib. The text of a line is the heading of a module docstring, so the docstrings are the place to change it.\n";
    $out .= "The tiers (tier 1 `X.lean`, tier 2 `XLemmas.lean` and its relatives, tier 3 `Internal/`) are in\n";
    $out .= "`docs/design/overview.md`, \"Layout\". Paths are relative to `NumLean/`.\n\n";
    $out .= "This file is generated: `scripts/lint-layout.sh --structure > docs/STRUCTURE.md`. Do not edit it by hand.\n\n";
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

if (($ARGV[0] // "report") eq "structure") { print structure_text(); }
else { report(); }
'

perl -e "$PERL_PROGRAM" "$mode"
exit 0
