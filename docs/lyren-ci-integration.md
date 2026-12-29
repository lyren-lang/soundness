# Stage 6: CI Enforcement & Lyren Integration Guide

This document describes how `lyren-soundness` enforces soundness checks continuously on
every change and how to make the verified checker a required CI gate on `ubugeeei-prod/lyren`
once [ubugeeei-prod/lyren#7581](https://github.com/ubugeeei-prod/lyren/issues/7581) (`lyren export 1`)
is agreed and merged.

## 1. Automated Gates Active in `lyren-soundness`

1. **`check` ([.github/workflows/check.yml](../.github/workflows/check.yml)) — every push & PR:**
   - `lake build`: builds all F1 soundness/checker proofs, F2 core/numbers bridge/examples, and `#guard_msgs in #print axioms` in `LyrenSoundness/Axioms.lean`.
   - `tools/check-ledger.sh`: verifies zero `sorry` / `admit` / `native_decide` / custom `axiom`, pinned Kubus & Lean toolchain consistency with [docs/ledger.md](ledger.md), and presence of all headline axiom guards.
   - `tools/recheck.sh --fixtures`: runs all 22 standalone fixtures (default `recheck`, verified `--f1`, and verified `--f2`) with 0 wrong required.

2. **`audit` ([.github/workflows/audit.yml](../.github/workflows/audit.yml)) — every change to `audit/**`, `LyrenSoundness/Base.lean`, or `LyrenSoundness/F2/**`:**
   - `lake build -d audit`: builds Kubus's cubical sets model + `Audit.F2` consistency (`1 ≤ 0`, `true ≠ false`, `a > b`, `refuted` orders) and Stage 7 canonicity (`Bool`, `Nat`, `U32`), with `#guard_msgs in #print axioms` confirming standard 3 axioms only.

3. **`probes` ([.github/workflows/probes.yml](../.github/workflows/probes.yml)) — every push, PR, and daily schedule against newest Lyren `main`:**
   - `tools/probe.sh`: verifies all 23 probes (arithmetic, orders, Kan/Glue, HITs, `#6912` regression) on live `origin/main` of Lyren.
   - `tools/recheck.sh --mutants 10`: exports and checks every unit in Lyren's `tests/soundness/kernel/`, `tests/dependent/`, `lyren/compiler/examples/dependent/`, and `lyren/std/proof/` (assembling multi-module units via `recheck/assemble.py`), checks `--claims` (0 unreadable fallbacks), runs `--f1` and `--f2`, enforces regression lockfiles (`recheck/accepted.txt`, `recheck/f1_verified.txt`, `recheck/f2_verified.txt`), and runs mutated record attacks.

## 2. Making Verified Checking a Required Gate in `ubugeeei-prod/lyren`

When Lyren exposes `lyr check --dependent --export-v1` (per [#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)),
adding the following job to `ubugeeei-prod/lyren`'s CI makes kernel-rule changes automatically
require matching rule/proof updates in `lyren-soundness`:

```yaml
  soundness-recheck:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: actions/checkout@v4
      - uses: actions/checkout@v4
        with:
          repository: wogikaze/lyren-soundness
          path: soundness
      - name: Install elan
        run: |
          curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
            sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - name: Verify Lyren tests, examples, and std/proof
        run: |
          LYREN_DIR="$PWD" soundness/tools/recheck.sh --keep
```

If a PR on `ubugeeei-prod/lyren` changes a kernel rule in a way that breaks an existing probe,
produces a verdict disagreement, or drops a unit from `recheck/accepted.txt`,
`recheck/f1_verified.txt`, or `recheck/f2_verified.txt`, the check fails immediately until the
Lean rule set and proofs are updated alongside the kernel change.
