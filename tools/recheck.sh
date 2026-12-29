#!/usr/bin/env bash
# Checks the units of Lyren's tests a second time, with the checker of recheck/, and
# compares its verdicts with those of the kernel.
#
#   tools/recheck.sh             the newest main of Lyren, fetched and booted first
#   tools/recheck.sh --keep      the Lyren that .lyren holds now, without a fetch
#   tools/recheck.sh --update    also write recheck/accepted.txt again
#   tools/recheck.sh --fixtures  only the records of recheck/tests, without Lyren
#   tools/recheck.sh --mutants N also change the records of each unit that both accept
#                                in N ways, and ask both checkers again (--seed S)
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
mutants=0
seed=1

while [ $# -gt 0 ]; do
    case $1 in
        --keep) keep=1; shift ;;
        --update) update=1; shift ;;
        --fixtures) fixtures=1; shift ;;
        --mutants) mutants=$2; shift 2 ;;
        --seed) seed=$2; shift 2 ;;
        -h | --help) sed -n '2,20p' "$0" | cut -c3-; exit 0 ;;
        *) echo "recheck: unknown argument $1" >&2; exit 2 ;;
    esac
done

(cd "$root/recheck" && lake build) >&2
recheck=$root/recheck/.lake/build/bin/recheck

# The name of each file of recheck/tests says what has to become of its records.
bad=0
for file in "$root"/recheck/tests/*.rec; do
    status=0
    "$recheck" "$file" > /dev/null 2>&1 || status=$?
    case $(basename "$file") in
        accepted_*) want=0 ;;
        rejected_*) want=1 ;;
        unreadable_*) want=4 ;;
        *) want=none ;;
    esac
    if [ "$status" != "$want" ]; then
        bad=$((bad + 1))
        echo "${file#"$root"/}: status $status, and its name asks for $want"
    fi
done
echo "fixtures: $(find "$root/recheck/tests" -name '*.rec' | wc -l) files, $bad wrong"
[ "$bad" -eq 0 ]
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
(cd "$tree" && "$lyr" build //compiler:export --release) > "$tree/.git-export.log" 2>&1 || {
    tail -n 20 "$tree/.git-export.log" >&2
    echo "recheck: the export does not build" >&2
    exit 2
}
export=$tree/.work/release/compiler/export

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
: > "$work/accepted"
: > "$work/reasons"
units=0 before=0 apart=0 agreed=0 open=0 wrong=0 limits=0

# A unit that lyr rejects before its kernel has no records, and nothing to check again.
while IFS= read -r file; do
    name=${file#"$tree"/}
    units=$((units + 1))
    theirs=rejected
    "$lyr" check --dependent "$file" > /dev/null 2>&1 && theirs=accepted
    if ! "$export" < "$file" > "$work/records" 2> /dev/null; then
        if [ "$theirs" = accepted ]; then
            apart=$((apart + 1))
            echo "$name: lyr accepts it, but not as a text of its own" >> "$work/reasons"
        else
            before=$((before + 1))
        fi
        continue
    fi
    kernel=$(tail -n 1 "$work/records")
    status=0
    "$recheck" "$work/records" "$file" > "$work/lines" 2>&1 || status=$?
    ours=$(tail -n 1 "$work/lines")
    case "$kernel/$ours" in
        "kernel accepted/recheck accepted")
            agreed=$((agreed + 1))
            echo "$name" >> "$work/accepted" ;;
        "kernel rejected"*"/recheck rejected")
            agreed=$((agreed + 1)) ;;
        "kernel rejected 39 "*)
            # The kernel met a limit of its own. That is no verdict about the unit.
            limits=$((limits + 1)) ;;
        *"/recheck unsupported" | *"/recheck limit")
            open=$((open + 1))
            sed -n -E 's/^(unsupported|limit) [a-z]+ [^ :]+:? ?//p' "$work/lines" |
                sort -u | sed "s|^|$name: |" >> "$work/reasons" ;;
        *)
            wrong=$((wrong + 1))
            echo "$name: $kernel, but $ours (status $status)"
            sed -n 's/^rejected /    /p' "$work/lines" | head -n 3 ;;
    esac
done < <(find "$tree/tests/soundness/kernel" "$tree/tests/dependent" -name '*.lyr' | sort)

sort -o "$work/accepted" "$work/accepted"
lost=0
if [ -n "$update" ]; then
    cp "$work/accepted" "$root/recheck/accepted.txt"
elif [ -f "$root/recheck/accepted.txt" ]; then
    while IFS= read -r name; do
        [ -f "$tree/$name" ] || { echo "$name: gone from Lyren"; continue; }
        lost=$((lost + 1))
        echo "$name: was accepted by both, and is not now"
    done < <(comm -13 "$work/accepted" "$root/recheck/accepted.txt")
fi

echo "$units units: $before rejected before the kernel, $agreed with the same verdict," \
    "$open without a rule here, $apart not exported, $limits at a limit of the kernel," \
    "$wrong with another verdict"
echo "without a rule:"
sed 's/^[^:]*: //' "$work/reasons" | sort | uniq -c | sort -rn | sed 's/^/  /'
[ "$wrong" -eq 0 ] && [ "$lost" -eq 0 ] || exit 1
[ "$mutants" -gt 0 ] || exit 0

# The export takes changes to the records behind a zero byte: on each line an address
# and a value. So both checkers see the same changed records.
changed() {
    { cat "$1"; printf '\0'; cat "$2"; } | timeout 60 "$export" > "$3" 2> /dev/null || true
    tail -n 1 "$3"
}

both=0 neither=0 ours_only=0 calls=0 unread=0 usage=0 other=0 norule=0 stopped=0 total=0
while IFS= read -r name; do
    file=$tree/$name
    "$export" < "$file" > "$work/plain"
    # Without their tag and their obligation, the saved calls are bindings to the kernel.
    awk '$2 == 32 { print $1, 25; print $1 + 1, 0 }' "$work/plain" > "$work/nocalls"
    while IFS= read -r change; do
        total=$((total + 1))
        echo "$change" | tr ' ' '\n' | paste -d ' ' - - > "$work/change"
        kernel=$(changed "$file" "$work/change" "$work/records")
        case $kernel in
            "kernel accepted") ;;
            "kernel rejected 39 "*) stopped=$((stopped + 1)); continue ;;
            "kernel rejected "*) ;;
            # The kernel ran into a trap or out of steps, and gave no verdict.
            *) stopped=$((stopped + 1)); continue ;;
        esac
        "$recheck" "$work/records" "$file" > "$work/lines" 2>&1 || true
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
                if [ "$(changed "$file" "$work/both" "$work/again")" = "kernel accepted" ]; then
                    calls=$((calls + 1))
                    continue
                fi
                # Then ask whether the checker here reads the record at all: it knows
                # no tag 200.
                changed "$file" "$work/poison" "$work/again" > /dev/null
                sed -i '$d' "$work/again"
                echo "kernel accepted" >> "$work/again"
                if "$recheck" "$work/again" "$file" > /dev/null 2>&1; then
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
