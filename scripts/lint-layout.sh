#!/usr/bin/env bash
# Report on the layout of NumLean (tiers, file sizes, long proofs). It prints a report and always
# exits 0; it is not part of the build. Usage: `scripts/lint-layout.sh` (no arguments); an argument
# other than `-h`/`--help` is a usage error (exit 2).
#
# Tiers of the files of `NumLean/`.
#
#   * The tiered topics are Algebra, Scalar, Rounding, Index, Loop, Storage, Interface, Kernel,
#     Tensor, SmallTensor and Algorithms (the folders `NumLean/<Topic>/`).
#   * `Mathlib/`, `Meta/`, `Tactic/` and the topic umbrellas `NumLean/<Topic>.lean` are not tiered.
#   * Tier 3: a path with an `Internal/` component.
#   * Tier 2:
#       - a file named `*Lemmas.lean`, and a file under a folder `*Lemmas/`, `Bridge/` or
#         `Instances/`;
#       - a file under a folder `Foo/` whose namesake `Foo.lean` (next to the folder) has content of
#         its own, i.e. anything besides comments, `module`, imports and `@[expose] public section`
#         (`Index/HTuple/`, `Storage/HasFlatRepr/`, `Scalar/AdaptiveFloat/`);
#       - the files that are tier 2 without that naming (EXPLICIT_TIER2 below): `Algebra/Equiv`,
#         `Loop/RangeIso`, `Interface/Spec/TensorAlgebraFoldl`, `Kernel/CExpr`, `Kernel/ComplexCExpr`,
#         `Tensor/Algebra/Module`, `SmallTensor/Module`, `SmallTensor/RealSpec`.
#   * Tier 1: every other file of a tiered topic, so also `Interface/Spec/*` (except the lemma
#     files) and declaration-free listing files such as `Interface/Host.lean`.
#
# The report has four parts. Lines are counted as `wc -l` does (the number of newlines).
#   1. Tier-1 files over 300 lines.
#   2. Tier-2 files over 500 lines.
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
set -euo pipefail

usage() { echo "Usage: $0" >&2; }

if [[ $# -gt 0 ]]; then
    case "$1" in
        -h|--help) usage; exit 0 ;;
        *) usage; exit 2 ;;
    esac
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

my @TOPICS = qw(Algebra Scalar Rounding Index Loop Storage Interface Kernel Tensor SmallTensor Algorithms);
my %TIERED = map { $_ => 1 } @TOPICS;
my %EXPLICIT_TIER2 = map { $_ => 1 } qw(
    Algebra/Equiv.lean Loop/RangeIso.lean Interface/Spec/TensorAlgebraFoldl.lean
    Kernel/CExpr.lean Kernel/ComplexCExpr.lean Tensor/Algebra/Module.lean
    SmallTensor/Module.lean SmallTensor/RealSpec.lean);
my $TIER1_LIMIT = 300;
my $TIER2_LIMIT = 500;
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
    for my $k (1 .. $#parts) {
        # the folder NumLean/<parts[0..k]>/ has the namesake NumLean/<parts[0..k-1]>/<parts[k]>.lean
        my $namesake = "NumLean/" . join("/", @parts[0 .. $k - 1], $parts[$k] . ".lean");
        return 2 if has_content($namesake);
    }
    return 1;
}

my @files;
find({ no_chdir => 1, wanted => sub {
    push @files, $File::Find::name if -f $_ && /\.lean$/;
} }, "NumLean");
@files = sort @files;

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

print "== 1. Tier-1 files over $TIER1_LIMIT lines ==\n";
print @over1 ? "" : "(none)\n";
printf "%6d  %s\n", $_->[1], $_->[0] for sort { $b->[1] <=> $a->[1] || $a->[0] cmp $b->[0] } @over1;

print "\n== 2. Tier-2 files over $TIER2_LIMIT lines ==\n";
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
'

perl -e "$PERL_PROGRAM"
exit 0
