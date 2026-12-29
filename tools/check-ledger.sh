#!/usr/bin/env bash
# Stage 6 ledger & integrity check.
# Verifies zero `sorry` / `axiom` / `native_decide` in proof modules, pinned revision
# consistency between lakefiles and docs/ledger.md, and `#guard_msgs` axiom checks.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
fail=0

# 1. No `sorry`, `admit`, `native_decide`, or custom `axiom` in Lean proof code
check_forbidden() {
    local pat=$1 label=$2
    local hits
    hits=$(python3 - "$root" "$pat" << 'PY'
import glob, os, re, sys
root, pat = sys.argv[1], sys.argv[2]
rx = re.compile(pat)
files = sorted(glob.glob(f"{root}/LyrenSoundness/**/*.lean", recursive=True) +
               glob.glob(f"{root}/audit/Audit/**/*.lean", recursive=True) +
               [f"{root}/audit/Audit.lean"])
for f in files:
    in_block = False
    for idx, line in enumerate(open(f), 1):
        # Strip line comments and block comments conservatively
        s = line
        if in_block:
            if "-/" in s:
                s = s.split("-/", 1)[1]
                in_block = False
            else:
                continue
        while "/-" in s:
            pre, rest = s.split("/-", 1)
            if "-/" in rest:
                s = pre + rest.split("-/", 1)[1]
            else:
                s = pre
                in_block = True
                break
        if "--" in s:
            s = s.split("--", 1)[0]
        if rx.search(s):
            print(f"{os.path.relpath(f, root)}:{idx}: {line.rstrip()}")
PY
)
    if [ -n "$hits" ]; then
        echo "ledger-check: forbidden $label found:"
        echo "$hits"
        fail=1
    fi
}

check_forbidden '\bsorry\b' 'sorry'
check_forbidden '\badmit\b' 'admit'
check_forbidden '\bnative_decide\b' 'native_decide'
check_forbidden '^\s*axiom\b' 'custom axiom'

# 2. Pinned Kubus revision matches across lakefile.toml, audit/lakefile.toml, and docs/ledger.md
rev_main=$(sed -n 's/^rev = "\([^"]*\)"/\1/p' "$root/lakefile.toml" | head -n 1)
rev_audit=$(sed -n 's/^rev = "\([^"]*\)"/\1/p' "$root/audit/lakefile.toml" | head -n 1)
if [ -z "$rev_main" ] || [ "$rev_main" != "$rev_audit" ]; then
    echo "ledger-check: Kubus rev mismatch between lakefile.toml ($rev_main) and audit/lakefile.toml ($rev_audit)"
    fail=1
fi
if ! grep -q "$rev_main" "$root/docs/ledger.md"; then
    echo "ledger-check: docs/ledger.md does not record pinned Kubus rev $rev_main"
    fail=1
fi

# 3. Lean toolchain matches docs/ledger.md
tc=$(tr -d '[:space:]' < "$root/lean-toolchain")
if ! grep -q "$tc" "$root/docs/ledger.md"; then
    echo "ledger-check: docs/ledger.md does not record lean-toolchain $tc"
    fail=1
fi

# 4. Headline theorems have `#guard_msgs in #print axioms`
for thm in \
    "LyrenSoundness.F1.consistent_le" \
    "LyrenSoundness.F1.checkUnit_sound" \
    "LyrenSoundness.F1.checker_consistent" \
    "LyrenSoundness.F2.checkUnit_sound" \
    "LyrenSoundness.F2.le10_to_all" \
    "LyrenSoundness.F2.true_eq_false_to_all"; do
    if ! grep -q "#guard_msgs in #print axioms $thm" "$root/LyrenSoundness/Axioms.lean"; then
        echo "ledger-check: missing axiom guard for $thm in LyrenSoundness/Axioms.lean"
        fail=1
    fi
done

for thm in \
    "consistent_le" \
    "checker_consistent" \
    "canonicity_bool" \
    "canonicity_nat" \
    "checker_consistent_true_eq_false" \
    "checker_canonicity_u32"; do
    if ! grep -q "#guard_msgs in #print axioms $thm" "$root/audit/Audit/F2Sound.lean"; then
        echo "ledger-check: missing axiom guard for $thm in audit/Audit/F2Sound.lean"
        fail=1
    fi
done

for entry in \
    "Discrete.lean:fib_discreteC" \
    "Discrete.lean:natSem_sameNumber_eq" \
    "Discrete.lean:leSem_irr" \
    "Discrete.lean:leSem_proves" \
    "Discrete.lean:leSem_refuted" \
    "StrictId.lean:fib_idC" \
    "StrictId.lean:idElimV_mem" \
    "StrictId.lean:idElimV_refl" \
    "IndexedMutual.lean:fib_fordedC" \
    "IndexedMutual.lean:fordedCon_mem" \
    "IndexedMutual.lean:fordedElim_beta" \
    "IndexedMutual.lean:fib_mutualLeft" \
    "IndexedMutual.lean:fib_mutualRight" \
    "HigherHIT.lean:fib_quotientC" \
    "HigherHIT.lean:classV_nat" \
    "HigherHIT.lean:spokePath_mem" \
    "HigherHIT.lean:flatPath_mem" \
    "HigherHIT.lean:quotientElim_beta"; do
    file="${entry%%:*}"
    thm="${entry##*:}"
    if ! grep -q "#guard_msgs in #print axioms $thm" "$root/audit/Audit/F2Model/$file"; then
        echo "ledger-check: missing axiom guard for $thm in audit/Audit/F2Model/$file"
        fail=1
    fi
done

if [ "$fail" -eq 0 ]; then
    echo "ledger-check: ok (kubus=${rev_main:0:10}, lean=$tc, zero sorry/axiom/native_decide, all axiom guards present)"
else
    exit 1
fi
