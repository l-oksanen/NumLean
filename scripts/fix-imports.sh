#!/usr/bin/env bash
# Regenerate the import lists of the umbrella modules of NumLean.
#
# Umbrellas are
#   * the root `NumLean.lean`: imports every module under `NumLean/`, recursively;
#   * every `NumLean/**/Foo.lean` with a sibling directory `Foo/`: imports the direct `Foo/*.lean`
#     modules, plus, recursively, the modules of every subdirectory `Foo/Bar/` that has no
#     `Foo/Bar.lean` (the nearest umbrella imports them).
#
# A file is a module if its first line outside a leading comment is `module`; only modules are
# imported.
#
# The script never touches a file with content of its own (anything besides comments, `module`,
# import lines and `@[expose] public section`): it reports such files on stderr and skips them.
# It does not write `NumLeanAll.lean` (hand-kept, `public import NumLean` only) nor `Tests.lean`
# (it has a `def main`). An umbrella whose imported modules already equal the generated set stays
# byte-for-byte unchanged. Otherwise only its import lines are replaced by the generated list,
# sorted with `LC_ALL=C`; every other line is kept, and a module that had a `public meta import`
# keeps it. On a clean checkout the script changes nothing.
set -euo pipefail

# Umbrellas whose import list deliberately differs from their directory, with the reason. The
# script skips and reports them. Layout plan Phase 7 replaces them; the list is then empty.
declare -A HAND_KEPT=(
    [NumLean/Meta.lean]="lists modules below the HierarchyGraph and Visualize umbrellas; omits Meta.Deriving.Algebra and Meta.ExposedProxyType"
    [NumLean/Tactic/ApplyRuleSets.lean]="imports only ApplyRuleSets.Elab, which pulls in Attr, Core, RuleProc and Types"
    [NumLean/Data/HTuple.lean]="omits HTuple.GetElemTacticInit"
    [NumLean/Data/ArrayType.lean]="omits the Kernel modules (StridedTensorKernel, TensorKernel); the rounding host proofs are Rounding/Internal/Host and Rounding/Internal/ComplexHost"
    [NumLean/Data/Tensor.lean]="lists Tensor.Algebra.* explicitly, omits Tensor.Append and Tensor.ComplexMap"
    [NumLean/Data/Tensor/Algebra.lean]="omits ViewMatMul"
    [NumLean/Data/Vector.lean]="lists Vector.TensorAlgebra.* and Vector.TensorType.CopyGather, which sit below their own umbrellas"
    [NumLean/Data/Prod.lean]="imports Mathlib.Analysis.InnerProductSpace.ProdPi"
    [NumLean/Data/Buffer.lean]="omits Buffer.TensorKernel: import cycle, documented in Buffer/TensorKernel.lean"
    [NumLean/Data/ByteRepr.lean]="imports Interfaces.ByteRepr from outside its directory"
    [NumLean/Data/Scalars/Complex32.lean]="omits Complex32.CNames"
    [NumLean/Data/Scalars/Complex64.lean]="omits Complex64.CNames"
    [NumLean/Meta/ForAll.lean]="the loop entry point: imports Interfaces.Fold, HTuple.Fold and HTuple.ForAllIn from outside its directory"
    [NumLean/Meta/Visualize.lean]="omits Visualize.JavaScript"
    [NumLean/Interfaces/Fold.lean]="imports Data.Prod.Fold from outside its directory"
    [NumLean/Interfaces/Algebra.lean]="lists only Axpy, Field, Module and RNorm of its directory; Layout plan Phase 2 replaces it"
)

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Perl helper. `ismod FILE...`: prints those that are modules. `scan FILE`: prints `OWN yes|no` (content of its own) and one
# `IMPORT <meta 0|1> <name>` per import line. `rewrite FILE GEN`: prints FILE with its import lines
# replaced by the modules listed in GEN. Comments (`--`, nested `/- -/`) are ignored.
PERL_HELPER='
use strict; use warnings;
my ($mode, @args) = @ARGV;
sub code_lines {
    my ($file) = @_;
    open(my $fh, "<", $file) or die "$file: $!";
    my @lines = <$fh>; close $fh;
    my $depth = 0;
    my @code;
    for my $l (@lines) {
        my $out = "";
        my $i = 0; my $n = length($l);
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
        $out =~ s/^\s+|\s+$//g;
        push @code, $out;
    }
    return (\@lines, \@code);
}
my $import_re = qr/^((?:(?:public|meta)\s+)*)import\s+(\S+)$/;
if ($mode eq "ismod") {
    for my $f (@args) {
        my (undef, $code) = code_lines($f);
        my ($first) = grep { $_ ne "" } @$code;
        print "$f\n" if defined $first && $first eq "module";
    }
} elsif ($mode eq "scan") {
    my ($file) = @args;
    my ($lines, $code) = code_lines($file);
    my @lines = @$lines; my @code = @$code;
    my ($first) = grep { $_ ne "" } @code;
    print "MODULE ", (defined $first && $first eq "module" ? "yes" : "no"), "\n";
    my $own = 0;
    for my $c (@code) {
        next if $c eq "" || $c eq "module" || $c eq q(@[expose] public section);
        next if $c =~ $import_re;
        $own = 1;
    }
    print "OWN ", ($own ? "yes" : "no"), "\n";
    for my $c (@code) {
        if ($c =~ $import_re) { my ($mods, $name) = ($1, $2); print "IMPORT ", ($mods =~ /meta/ ? 1 : 0), " $name\n"; }
    }
} else {
    my ($file, $gen) = @args;
    my ($lines, $code) = code_lines($file);
    my @lines = @$lines; my @code = @$code;
    my %meta;
    for my $c (@code) {
        if ($c =~ $import_re) { my ($mods, $name) = ($1, $2); $meta{$name} = 1 if $mods =~ /meta/; }
    }
    open(my $g, "<", $gen) or die "$gen: $!";
    my @mods = grep { $_ ne "" } map { chomp; $_ } <$g>; close $g;
    my @new;
    for my $m (@mods) {
        push @new, "public import $m\n";
        push @new, "public meta import $m\n" if $meta{$m};
    }
    my @out; my $done = 0;
    for my $k (0 .. $#lines) {
        if ($code[$k] =~ $import_re) {
            unless ($done) { push @out, @new; $done = 1; }
            next;
        }
        push @out, $lines[$k];
        if (!$done && $code[$k] eq "module" && !grep({ $_ =~ $import_re } @code)) {
            push @out, "\n", @new; $done = 1;
        }
    }
    print @out;
}
'

scan() { perl -e "$PERL_HELPER" scan "$1"; }

# Modules among `NumLean.lean` and the Lean files of `NumLean/`, computed once.
declare -A IS_MODULE=()
while read -r f; do
    IS_MODULE["$f"]=1
done < <(find NumLean.lean NumLean -type f -name '*.lean' -print0 | xargs -0 perl -e "$PERL_HELPER" ismod)

is_module() { [[ -n "${IS_MODULE[$1]+x}" ]]; }

module_name() { local f="${1%.lean}"; echo "${f//\//.}"; }

# Modules of $1 (a directory) and, recursively, of its subdirectories without own umbrella.
nearest_modules() {
    local dir="$1" f d
    for f in "$dir"/*.lean; do
        [[ -f "$f" ]] && is_module "$f" && module_name "$f"
    done
    for d in "$dir"/*/; do
        d="${d%/}"
        [[ -d "$d" && ! -f "$d.lean" ]] && nearest_modules "$d"
    done
    return 0
}

all_modules() {
    local f
    while read -r f; do
        is_module "$f" && module_name "$f"
    done < <(find "$1" -type f -name '*.lean' | LC_ALL=C sort)
    return 0
}

process() {
    local file="$1" gen="$2" info cur tmp
    if [[ -n "${HAND_KEPT[$file]+x}" ]]; then
        echo "hand-kept, skipped: $file (${HAND_KEPT[$file]})" >&2
        return
    fi
    info="$(scan "$file")"
    if ! is_module "$file"; then
        echo "not a module, skipped: $file" >&2
        return
    fi
    if ! grep -qx 'OWN no' <<< "$info"; then
        echo "content of its own, skipped: $file" >&2
        return
    fi
    gen="$(LC_ALL=C sort -u <<< "$gen" | sed '/^$/d')"
    cur="$(sed -n 's/^IMPORT [01] //p' <<< "$info" | LC_ALL=C sort -u)"
    if [[ "$cur" == "$gen" ]]; then
        return
    fi
    tmp="$(mktemp)"
    perl -e "$PERL_HELPER" rewrite "$file" <(printf '%s\n' "$gen") > "$tmp"
    cat "$tmp" > "$file"
    rm -f "$tmp"
    echo "updated: $file" >&2
}

# Root umbrella.
process NumLean.lean "$(all_modules NumLean)"

# Any `Foo.lean` with a sibling `Foo/` directory is a local umbrella.
while read -r file; do
    [[ -d "${file%.lean}" ]] || continue
    process "$file" "$(nearest_modules "${file%.lean}")"
done < <(find NumLean -type f -name '*.lean' | LC_ALL=C sort)
