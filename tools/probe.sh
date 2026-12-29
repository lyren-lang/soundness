#!/usr/bin/env bash
# Runs the programs of probes/ through the dependent checker of Lyren and compares each
# verdict with the line "// expect:" of the program.
#
#   tools/probe.sh                 the newest main of Lyren, fetched and booted first
#   tools/probe.sh --lyr PATH      a lyr that you built, to try a patch or a fix
#
# The first form keeps a clone of its own in .lyren (or $LYREN_DIR) and moves it to
# origin/main at each run. Never point it at a checkout that you work in.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
. "$root/tools/lyren.sh"
lyr=

while [ $# -gt 0 ]; do
    case $1 in
        --lyr)
            [ $# -ge 2 ] || { echo "probe: --lyr needs a path" >&2; exit 2; }
            lyr=$2
            shift 2 ;;
        -h | --help) sed -n '2,9p' "$0" | cut -c3-; exit 0 ;;
        *) echo "probe: unknown argument $1" >&2; exit 2 ;;
    esac
done

if [ -n "$lyr" ]; then
    [ -x "$lyr" ] || { echo "probe: $lyr is no program" >&2; exit 2; }
    lyr=$(cd -- "$(dirname -- "$lyr")" && pwd -P)/$(basename -- "$lyr")
    echo "lyren: the chosen $lyr, which need not be main"
else
    lyren_main
    echo "lyren: main at ${head:0:10}"
fi

wrong=0
count=0
while IFS= read -r file; do
    count=$((count + 1))
    expect=$(sed -n 's|^// expect: ||p' "$file" | head -n 1)
    status=0
    output=$("$lyr" check --dependent "$file" 2>&1) || status=$?
    code=$(printf '%s\n' "$output" | sed -n 's/.*error\[\(E[0-9]*\)\].*/\1/p' | head -n 1)
    case $status in
        0) verdict=accepted ;;
        1) verdict="rejected ${code:-without a code}" ;;
        *) verdict="ended with status $status" ;;
    esac
    if [ "$verdict" != "$expect" ]; then
        wrong=$((wrong + 1))
        echo "${file#"$root"/}: expected $expect, but it is $verdict"
        printf '%s\n' "$output" | head -n 3 | sed 's/^/    /'
    fi
done < <(find "$root/probes" -name '*.lyr' | sort)

echo "$count programs, $wrong wrong"
[ "$wrong" -eq 0 ]
