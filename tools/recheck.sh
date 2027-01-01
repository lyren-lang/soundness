#!/usr/bin/env bash
# Checks the units of Lyren's tests a second time, with the checker of recheck/, and
# compares its verdicts with those of the kernel.
#
#   tools/recheck.sh             the newest main of Lyren, fetched and booted first
#   tools/recheck.sh --keep      the Lyren that .lyren holds now, without a fetch
#   tools/recheck.sh --update    also write recheck/accepted.txt again
#   tools/recheck.sh --export-v1 use native `lyr check --dependent --export` (lyren export 1)
#                                directly without recheck/export.patch or assemble.py
#   tools/recheck.sh --fixtures  only the records of recheck/tests, without Lyren
#   tools/recheck.sh --mutants N also change the records of each unit that both accept
#                                in N ways, and ask both checkers again (--seed S)
#   tools/recheck.sh --targeted  also run rule-targeted attacks (recheck/targeted.py)
#                                against each accepted unit (--targeted-max N, default 2)
#
# Lyren has no export yet. recheck/export.patch adds one, as a program of its own beside
# the standalone checker. This script applies it in a worktree next to the clone
# (.lyren-export) and builds it there. Never work in that directory: each run resets it.
#
# It fails if the two checkers disagree about a unit, if a unit of recheck/accepted.txt
# is no longer accepted by both, or if the kernel accepts changed records that the
# checker here rejects. Where the kernel alone rejects them, the script says why, as far
# as it can tell: the kernel also replays the calls that the reader saved, looks at each
# record and counts usages, and the checker here does none of that.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
. "$root/tools/lyren.sh"
keep=
update=
fixtures=
export_v1=
mutants=0
seed=1
targeted=
targeted_max=2

while [ $# -gt 0 ]; do
    case $1 in
        --keep) keep=1; shift ;;
        --update) update=1; shift ;;
        --fixtures) fixtures=1; shift ;;
        --export-v1) export_v1=1; shift ;;
        --mutants) mutants=$2; shift 2 ;;
        --seed) seed=$2; shift 2 ;;
        --targeted) targeted=1; shift ;;
        --targeted-max) targeted=1; targeted_max=$2; shift 2 ;;
        -h | --help) sed -n '2,22p' "$0" | cut -c3-; exit 0 ;;
        *) echo "recheck: unknown argument $1" >&2; exit 2 ;;
    esac
done

(cd "$root/recheck" && lake build) >&2
recheck=$root/recheck/.lake/build/bin/recheck

# The name of each file of recheck/tests says what has to become of its records.
bad=0
f1_bad=0
f2_bad=0
for file in "$root"/recheck/tests/*.rec; do
    base=$(basename "$file")
    case "$base" in
        f2_accepted_* | f2_rejected_*)
            case "$base" in
                f2_accepted_*) want=0 ;;
                f2_rejected_*) want=1 ;;
            esac
            f2_status=0
            "$recheck" --f2 "$file" > /dev/null 2>&1 || f2_status=$?
            if [ "$f2_status" != "$want" ]; then
                f2_bad=$((f2_bad + 1))
                echo "${file#"$root"/} (--f2): status $f2_status, and its name asks for $want"
            fi
            continue ;;
        accepted_*) want=0 ;;
        rejected_*) want=1 ;;
        unreadable_*) want=4 ;;
        *) want=none ;;
    esac
    status=0
    "$recheck" "$file" > /dev/null 2>&1 || status=$?
    if [ "$status" != "$want" ]; then
        bad=$((bad + 1))
        echo "${file#"$root"/}: status $status, and its name asks for $want"
    fi
    f1_status=0
    "$recheck" --f1 "$file" > /dev/null 2>&1 || f1_status=$?
    if [ "$f1_status" != "$want" ]; then
        f1_bad=$((f1_bad + 1))
        echo "${file#"$root"/} (--f1): status $f1_status, and its name asks for $want"
    fi
done
echo "fixtures: $(find "$root/recheck/tests" -name '*.rec' | wc -l) files, $bad wrong ($f1_bad wrong in --f1, $f2_bad wrong in --f2)"
[ "$bad" -eq 0 ] && [ "$f1_bad" -eq 0 ] && [ "$f2_bad" -eq 0 ] || exit 1
[ -z "$fixtures" ] || exit 0

if [ -n "$keep" ]; then
    dir=${LYREN_DIR:-$root/.lyren}
    head=$(git -C "$dir" rev-parse HEAD)
    lyr=$(cat "$dir/.work/boot-path")
    [ -x "$lyr" ] || { echo "recheck: $dir is not booted" >&2; exit 2; }
else
    lyren_main
fi
echo "lyren: main at ${head:0:10}"

if [ -n "$export_v1" ]; then
    tree=$dir
else
    tree=$dir-export
    if [ -e "$tree/.git" ]; then
        git -C "$tree" reset --quiet --hard
        git -C "$tree" clean --quiet -fd -- lyren/compiler
        git -C "$tree" checkout --quiet --detach "$head"
    else
        git -C "$dir" worktree prune
        git -C "$dir" worktree add --quiet --detach "$tree" "$head"
    fi
    git -C "$tree" apply "$root/recheck/export.patch" || {
        echo "recheck: recheck/export.patch does not apply to ${head:0:10}" >&2
        exit 2
    }
    (cd "$tree" && "$lyr" build //compiler:records_export --release) > "$tree/.git-export.log" 2>&1 || {
        tail -n 20 "$tree/.git-export.log" >&2
        echo "recheck: the export does not build" >&2
        exit 2
    }
    export=$tree/.work/release/compiler/records_export
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
: > "$work/accepted"
: > "$work/f1_accepted"
: > "$work/f2_accepted"
: > "$work/reasons"
units=0 before=0 apart=0 agreed=0 open=0 wrong=0 limits=0
f1_ver=0 f1_unsup=0 f1_lim=0 f1_wrong=0
f2_ver=0 f2_unsup=0 f2_lim=0 f2_wrong=0

# A unit that lyr rejects before its kernel has no records, and nothing to check again.
while IFS= read -r file; do
    name=${file#"$tree"/}
    units=$((units + 1))
    if [ -n "$export_v1" ]; then
        rm -f "$work/records"
        if ! (cd "$tree" && "$lyr" check --dependent --export "$work/records" "$file") > /dev/null 2>&1; then
            before=$((before + 1))
            continue
        fi
        if [ ! -s "$work/records" ]; then
            apart=$((apart + 1))
            echo "$name: lyr --export succeeded but produced no export file" >> "$work/reasons"
            continue
        fi
        kernel="kernel accepted"
        status=0
        "$recheck" --claims "$work/records" > "$work/lines" 2>&1 || status=$?
    else
        theirs=rejected
        "$lyr" check --dependent "$file" > /dev/null 2>&1 && theirs=accepted
        source=$file
        if ! "$export" < "$file" > "$work/records" 2> /dev/null; then
            if [ "$theirs" = accepted ]; then
                if python3 "$root/recheck/assemble.py" "$tree" "$file" > "$work/joined" 2> /dev/null &&
                    "$export" < "$work/joined" > "$work/records" 2> "$work/exp_err"; then
                    source=$work/joined
                elif grep -q '^E39@' "$work/records" "$work/exp_err" 2> /dev/null; then
                    limits=$((limits + 1))
                    continue
                else
                    apart=$((apart + 1))
                    echo "$name: lyr accepts it, but not exported even after module assembly" >> "$work/reasons"
                    continue
                fi
            else
                before=$((before + 1))
                continue
            fi
        fi
        kernel=$(tail -n 1 "$work/records")
        status=0
        "$recheck" --claims "$work/records" "$source" > "$work/lines" 2>&1 || status=$?
    fi
    ours=$(tail -n 1 "$work/lines")
    case "$kernel/$ours" in
        "kernel accepted/recheck accepted")
            agreed=$((agreed + 1))
            echo "$name" >> "$work/accepted"
            if grep -E '^  .*(\?|⟨)' "$work/lines" > /dev/null 2>&1; then
                wrong=$((wrong + 1))
                echo "$name: --claims emitted an unreadable fallback"
                grep -E '^  .*(\?|⟨)' "$work/lines" | head -n 3
            fi
            f1_st=0
            "$recheck" --f1 --f1-fuel 120 "$work/records" > "$work/f1_lines" 2>&1 || f1_st=$?
            case $f1_st in
                0)
                    f1_ver=$((f1_ver + 1))
                    echo "$name" >> "$work/f1_accepted" ;;
                2) f1_unsup=$((f1_unsup + 1)) ;;
                3) f1_lim=$((f1_lim + 1)) ;;
                *)
                    f1_wrong=$((f1_wrong + 1))
                    echo "$name: kernel/recheck accepted, but --f1 gave $(tail -n 1 "$work/f1_lines") (status $f1_st)" ;;
            esac ;;
        "kernel rejected"*"/recheck rejected")
            agreed=$((agreed + 1)) ;;
        "kernel rejected 39 "*)
            # The kernel met a limit of its own. That is no verdict about the unit.
            limits=$((limits + 1)) ;;
        *"/recheck unsupported" | *"/recheck limit")
            open=$((open + 1))
            sed -n -E 's/^(unsupported|limit) [a-z]+ [^ :]+:? ?//p' "$work/lines" |
                sort -u | sed "s|^|$name: |" >> "$work/reasons"
            if [ "$kernel" = "kernel accepted" ]; then
                f2_st=0
                timeout 15 "$recheck" --f2 "$work/records" > "$work/f2_lines" 2>&1 || f2_st=$?
                case $f2_st in
                    0)
                        f2_ver=$((f2_ver + 1))
                        echo "$name" >> "$work/f2_accepted" ;;
                    2) f2_unsup=$((f2_unsup + 1)) ;;
                    3 | 124) f2_lim=$((f2_lim + 1)) ;;
                    *)
                        f2_wrong=$((f2_wrong + 1))
                        echo "$name: kernel accepted, but --f2 gave $(tail -n 1 "$work/f2_lines") (status $f2_st)" ;;
                esac
            fi ;;
        *)
            wrong=$((wrong + 1))
            echo "$name: $kernel, but $ours (status $status)"
            sed -n 's/^rejected /    /p' "$work/lines" | head -n 3 ;;
    esac
done < <(find "$tree/tests/soundness/kernel" "$tree/tests/dependent" \
    "$tree/lyren/compiler/examples/dependent" "$tree/lyren/std/proof" \
    -name '*.lyr' ! -name '.*' | sort)

sort -o "$work/accepted" "$work/accepted"
sort -o "$work/f1_accepted" "$work/f1_accepted"
sort -o "$work/f2_accepted" "$work/f2_accepted"
lost=0
f1_lost=0
f2_lost=0
if [ -n "$update" ]; then
    cp "$work/accepted" "$root/recheck/accepted.txt"
    cp "$work/f1_accepted" "$root/recheck/f1_verified.txt"
    cp "$work/f2_accepted" "$root/recheck/f2_verified.txt"
else
    if [ -f "$root/recheck/accepted.txt" ]; then
        while IFS= read -r name; do
            [ -f "$tree/$name" ] || { echo "$name: gone from Lyren"; continue; }
            if [ -n "$export_v1" ] && ! (cd "$tree" && "$lyr" check --dependent "$tree/$name") > /dev/null 2>&1; then
                continue
            fi
            lost=$((lost + 1))
            echo "$name: was accepted by both, and is not now"
        done < <(comm -13 "$work/accepted" "$root/recheck/accepted.txt")
    fi
    if [ -f "$root/recheck/f1_verified.txt" ]; then
        while IFS= read -r name; do
            [ -f "$tree/$name" ] || { echo "$name: gone from Lyren"; continue; }
            if [ -n "$export_v1" ] && ! (cd "$tree" && "$lyr" check --dependent "$tree/$name") > /dev/null 2>&1; then
                continue
            fi
            f1_lost=$((f1_lost + 1))
            echo "$name: was verified by --f1, and is not now"
        done < <(comm -13 "$work/f1_accepted" "$root/recheck/f1_verified.txt")
    fi
    if [ -f "$root/recheck/f2_verified.txt" ]; then
        while IFS= read -r name; do
            [ -f "$tree/$name" ] || { echo "$name: gone from Lyren"; continue; }
            if [ -n "$export_v1" ] && ! (cd "$tree" && "$lyr" check --dependent "$tree/$name") > /dev/null 2>&1; then
                continue
            fi
            f2_lost=$((f2_lost + 1))
            echo "$name: was verified by --f2, and is not now"
        done < <(comm -13 "$work/f2_accepted" "$root/recheck/f2_verified.txt")
    fi
fi

echo "$units units: $before rejected before the kernel, $agreed with the same verdict," \
    "$open without a rule here, $apart not exported, $limits at a limit of the kernel," \
    "$wrong with another verdict"
echo "verified F1 (--f1 on accepted units): $f1_ver verified, $f1_unsup outside F1, $f1_lim at fuel limit, $f1_wrong wrong"
echo "verified F2 (--f2 on Glue/HIT units): $f2_ver verified, $f2_unsup outside F2 bridge, $f2_lim at limit, $f2_wrong wrong"
echo "without a rule:"
sed 's/^[^:]*: //' "$work/reasons" | sort | uniq -c | sort -rn | sed 's/^/  /'
[ "$wrong" -eq 0 ] && [ "$lost" -eq 0 ] && [ "$f1_wrong" -eq 0 ] && [ "$f2_wrong" -eq 0 ] && [ "$f1_lost" -eq 0 ] && [ "$f2_lost" -eq 0 ] || exit 1
[ "$mutants" -gt 0 ] || [ -n "$targeted" ] || exit 0

# The export takes changes to the records behind a zero byte: on each line an address
# and a value. So both checkers see the same changed records.
changed() {
    { cat "$1"; printf '\0'; cat "$2"; } | timeout 60 "$export" > "$3" 2> /dev/null || true
    tail -n 1 "$3"
}

if [ -n "$targeted" ]; then
    t_both=0 t_neither=0 t_ours_only=0 t_calls=0 t_unread=0 t_usage=0 t_other=0 t_norule=0 t_stopped=0 t_total=0
    t_f1_checked=0 t_f1_both_rej=0 t_f1_ours_only=0
    : > "$work/targeted_log"
    while IFS= read -r name; do
        file=$tree/$name
        source=$file
        if ! "$export" < "$file" > "$work/plain" 2> /dev/null; then
            python3 "$root/recheck/assemble.py" "$tree" "$file" > "$work/joined"
            source=$work/joined
            "$export" < "$source" > "$work/plain"
        fi
        awk '$2 == 32 { print $1, 25; print $1 + 1, 0 }' "$work/plain" > "$work/nocalls"
        in_f1=
        grep -qxF "$name" "$work/f1_accepted" && in_f1=1
        while IFS=$'\t' read -r rule change; do
            [ -n "$rule" ] || continue
            t_total=$((t_total + 1))
            echo "$change" | tr ' ' '\n' | paste -d ' ' - - > "$work/change"
            kernel=$(changed "$source" "$work/change" "$work/records")
            case $kernel in
                "kernel accepted") ;;
                "kernel rejected 39 "*)
                    t_stopped=$((t_stopped + 1))
                    printf '%s\tstopped\n' "$rule" >> "$work/targeted_log"
                    continue ;;
                "kernel rejected "*) ;;
                *)
                    t_stopped=$((t_stopped + 1))
                    printf '%s\tstopped\n' "$rule" >> "$work/targeted_log"
                    continue ;;
            esac
            "$recheck" "$work/records" "$source" > "$work/lines" 2>&1 || true
            ours=$(tail -n 1 "$work/lines")
            case "$kernel/$ours" in
                "kernel accepted/recheck accepted")
                    t_both=$((t_both + 1))
                    printf '%s\tboth_acc\n' "$rule" >> "$work/targeted_log" ;;
                "kernel rejected"*"/recheck rejected")
                    t_neither=$((t_neither + 1))
                    printf '%s\tboth_rej\n' "$rule" >> "$work/targeted_log" ;;
                *"/recheck unsupported" | *"/recheck limit")
                    t_norule=$((t_norule + 1))
                    printf '%s\tnorule\n' "$rule" >> "$work/targeted_log" ;;
                "kernel accepted/"*)
                    t_ours_only=$((t_ours_only + 1))
                    printf '%s\tours_only\n' "$rule" >> "$work/targeted_log"
                    echo "targeted [$rule] $name with $change: the kernel accepts, but $ours"
                    sed -n 's/^rejected /    /p' "$work/lines" | head -n 3 ;;
                *)
                    cat "$work/change" "$work/nocalls" > "$work/both"
                    first=${change%% *}
                    echo "$((first - first % 20)) 200" > "$work/poison"
                    if [ "$(changed "$source" "$work/both" "$work/again")" = "kernel accepted" ]; then
                        t_calls=$((t_calls + 1))
                        printf '%s\tkernel_only_calls\n' "$rule" >> "$work/targeted_log"
                    else
                        changed "$source" "$work/poison" "$work/again" > /dev/null
                        sed -i '$d' "$work/again"
                        echo "kernel accepted" >> "$work/again"
                        if "$recheck" "$work/again" "$source" > /dev/null 2>&1; then
                            t_unread=$((t_unread + 1))
                            printf '%s\tkernel_only_unread\n' "$rule" >> "$work/targeted_log"
                        elif [ $((first % 20)) -eq 2 ] &&
                            grep -q "^$((first - 2)) 19 " "$work/plain"; then
                            t_usage=$((t_usage + 1))
                            printf '%s\tkernel_only_usage\n' "$rule" >> "$work/targeted_log"
                        else
                            t_other=$((t_other + 1))
                            printf '%s\tkernel_only_other\n' "$rule" >> "$work/targeted_log"
                            echo "targeted [$rule] $name with $change: $kernel, but $ours"
                        fi
                    fi ;;
            esac
            if [ -n "$in_f1" ]; then
                f1_st=0
                "$recheck" --f1 --f1-fuel 80 "$work/records" > "$work/f1_lines" 2>&1 || f1_st=$?
                t_f1_checked=$((t_f1_checked + 1))
                case "$kernel/$f1_st" in
                    "kernel rejected"*"/1") t_f1_both_rej=$((t_f1_both_rej + 1)) ;;
                    "kernel accepted/1")
                        t_f1_ours_only=$((t_f1_ours_only + 1))
                        echo "targeted --f1 [$rule] $name with $change: kernel accepts, but f1 rejects: $(tail -n 2 "$work/f1_lines" | tr '\n' ' ')" ;;
                    *) ;;
                esac
            fi
        done < <(python3 "$root/recheck/targeted.py" "$work/plain" "$targeted_max")
    done < "$work/accepted"

    echo "targeted attacks: $t_total total, $t_neither rejected by both, $t_both accepted by both," \
        "$t_norule without a rule here, $t_stopped without a verdict of the kernel," \
        "$t_ours_only rejected here alone"
    echo "targeted rejected by kernel alone: $t_calls saved calls, $t_unread unread, $t_usage usage, $t_other other"
    echo "targeted --f1 (on F1 units): $t_f1_checked checked, $t_f1_both_rej rejected by both, $t_f1_ours_only rejected by f1 alone"
    echo "targeted breakdown by rule:"
    python3 - "$work/targeted_log" << 'PY'
from collections import defaultdict
import sys
counts = defaultdict(lambda: defaultdict(int))
with open(sys.argv[1]) as f:
    for line in f:
        parts = line.rstrip("\n").split("\t")
        if len(parts) == 2:
            counts[parts[0]][parts[1]] += 1
for rule in sorted(counts):
    c = counts[rule]
    tot = sum(c.values())
    ko = c["kernel_only_calls"] + c["kernel_only_unread"] + c["kernel_only_usage"] + c["kernel_only_other"]
    print(f"  {rule:28s} total={tot:4d} both_rej={c['both_rej']:4d} both_acc={c['both_acc']:4d} kern_only={ko:3d} ours_only={c['ours_only']:2d} stopped={c['stopped']:2d}")
PY
    [ "$t_ours_only" -eq 0 ] && [ "$t_f1_ours_only" -eq 0 ] || exit 1
fi

[ "$mutants" -gt 0 ] || exit 0

both=0 neither=0 ours_only=0 calls=0 unread=0 usage=0 other=0 norule=0 stopped=0 total=0
while IFS= read -r name; do
    file=$tree/$name
    source=$file
    if ! "$export" < "$file" > "$work/plain" 2> /dev/null; then
        python3 "$root/recheck/assemble.py" "$tree" "$file" > "$work/joined"
        source=$work/joined
        "$export" < "$source" > "$work/plain"
    fi
    # Without their tag and their obligation, the saved calls are bindings to the kernel.
    awk '$2 == 32 { print $1, 25; print $1 + 1, 0 }' "$work/plain" > "$work/nocalls"
    while IFS= read -r change; do
        total=$((total + 1))
        echo "$change" | tr ' ' '\n' | paste -d ' ' - - > "$work/change"
        kernel=$(changed "$source" "$work/change" "$work/records")
        case $kernel in
            "kernel accepted") ;;
            "kernel rejected 39 "*) stopped=$((stopped + 1)); continue ;;
            "kernel rejected "*) ;;
            # The kernel ran into a trap or out of steps, and gave no verdict.
            *) stopped=$((stopped + 1)); continue ;;
        esac
        "$recheck" "$work/records" "$source" > "$work/lines" 2>&1 || true
        ours=$(tail -n 1 "$work/lines")
        case "$kernel/$ours" in
            "kernel accepted/recheck accepted") both=$((both + 1)) ;;
            "kernel rejected"*"/recheck rejected") neither=$((neither + 1)) ;;
            *"/recheck unsupported" | *"/recheck limit") norule=$((norule + 1)) ;;
            "kernel accepted/"*)
                ours_only=$((ours_only + 1))
                echo "$name with $change: the kernel accepts, but $ours"
                sed -n 's/^rejected /    /p' "$work/lines" | head -n 3 ;;
            *)
                # Why does the kernel alone reject? First try it without the saved calls.
                cat "$work/change" "$work/nocalls" > "$work/both"
                first=${change%% *}
                echo "$((first - first % 20)) 200" > "$work/poison"
                if [ "$(changed "$source" "$work/both" "$work/again")" = "kernel accepted" ]; then
                    calls=$((calls + 1))
                    continue
                fi
                # Then ask whether the checker here reads the record at all: it knows
                # no tag 200.
                changed "$source" "$work/poison" "$work/again" > /dev/null
                sed -i '$d' "$work/again"
                echo "kernel accepted" >> "$work/again"
                if "$recheck" "$work/again" "$source" > /dev/null 2>&1; then
                    unread=$((unread + 1))
                elif [ $((first % 20)) -eq 2 ] &&
                    grep -q "^$((first - 2)) 19 " "$work/plain"; then
                    # The marks of an entry make it a demand for a usage.
                    usage=$((usage + 1))
                else
                    other=$((other + 1))
                    echo "$name with $change: $kernel, but $ours"
                fi ;;
        esac
    done < <(python3 "$root/recheck/mutants.py" "$work/plain" "$mutants" "$seed")
done < "$work/accepted"

echo "$total changed units: $both accepted by both, $neither rejected by both," \
    "$norule without a rule here, $stopped without a verdict of the kernel," \
    "$ours_only rejected here alone"
echo "rejected by the kernel alone: $calls by a saved call, $unread in a record that" \
    "no declaration reaches, $usage by a usage, $other for another reason (above)"
[ "$ours_only" -eq 0 ]
