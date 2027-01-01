# Recheck — Independent Second Checker for Lyren

`recheck` is a standalone Lean 4 checker that shares no code with Lyren. It reads either:

- **Native `lyren export 1`** (`lyr check --dependent --export <PATH|->`, landed in Lyren `471f6e494e`, Refs [#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)) via [ExportV1.lean](Recheck/ExportV1.lean) — **no patch and no `assemble.py` required**, auto-detected from line 1 (`lyren export 1`).
- **Legacy `lyren records 0`** via [Records.lean](Recheck/Records.lean) + [export.patch](export.patch) (`//compiler:records_export`) — used for raw arena mutation testing (`--mutants` and `--targeted`).

## Verification Modes

- **Default (`recheck [--claims] FILE [TEXT]`):** Unverified independent re-implementation of Lyren's `ua`-free rules ([Term.lean](Recheck/Term.lean), [Value.lean](Recheck/Value.lean), [Check.lean](Recheck/Check.lean)). With `--claims`, prints every checked declaration's claim via [Show.lean](Recheck/Show.lean) (using embedded names for `lyren export 1`).
- **Verified F1 (`--f1 [--f1-fuel N]`):** [F1Bridge.lean](Recheck/F1Bridge.lean) translates the unit into `LyrenSoundness.F1.Sig` and runs the verified checker `F1.checkUnit`, producing a Lean proof `WfUnit sig` (guaranteeing no closed term proves `1 ≤ 0` via `F1.checker_consistent`).
- **Verified F2 (`--f2`):** [F2Bridge.lean](Recheck/F2Bridge.lean) translates units using `Glue`, `ua`, `unglue`, `hcompU`, 1D/2D HITs, `pelim`, `natrec`, `u32`, and monomorphized level-polymorphic declarations into `LyrenSoundness.F2` (`KubusCore.Sig`) and runs `F2.checkUnit`, producing a Lean proof `WfSig (f2Prelude ++ decls)` (consistency + `Bool`/`Nat`/`U32` canonicity via [Audit/F2Sound.lean](../audit/Audit/F2Sound.lean)).

Both bridges are untrusted: the verified checkers check the translated signatures from scratch and report out-of-fragment constructs as `unsupported` (exit 2), never silently accepting.

## Usage

```sh
tools/recheck.sh --fixtures          # 28 standalone fixtures (22 records 0 + 6 export 1), no Lyren required
tools/recheck.sh --keep --export-v1  # Full corpus via native `lyr check --dependent --export` (zero patch)
tools/recheck.sh                     # Fetch/boot latest Lyren main and compare via records_export
tools/recheck.sh --mutants 40        # Random single-field record mutations on accepted units
tools/recheck.sh --targeted          # 49-class rule-targeted attacks (recheck/targeted.py)
```

[accepted.txt](accepted.txt), [f1_verified.txt](f1_verified.txt), and [f2_verified.txt](f2_verified.txt) lock verified units against regressions in CI.

## Coverage

| Feature | Default `recheck` | `--f1` (verified) | `--f2` (verified) |
| --- | --- | --- | --- |
| Universes, levels, functions & pairs (with eta), `u32`/`bool`/`nat`/`opaque` | Checked | Checked (`level ≤ 4`) | Checked (`level ≤ 4`) |
| `x = y`, `refl`, `pelim`, `PathP`, `transp`, `hcomp` | Checked | Checked | Checked |
| Polynomial arithmetic, orders `x ≤ y`, order proofs/refutation, `natrec`/`recur` | Checked | Checked | Closed numerals & `natrec` |
| Indexed/mutual/higher-order sums, effect rows, two-clause overloads | Checked | `unsupported` | `unsupported` |
| `Glue`, `ua`, `unglue`, `hcompU`, 1D/2D HITs (`S1`, `Susp`, `Trunc`, `Torus`) | `unsupported` | `unsupported` | Checked |
| `usage`, braces, pair labels | Forgotten (soundness-neutral) | Forgotten | Forgotten |

## Fixtures & Verdicts

[tests/](tests) contains **28 fixtures**. Of these, 22 use `lyren records 0`
(including 10 rule-targeted attacks and 3 F2 Glue/HIT fixtures) and 6 use native
`lyren export 1`.

[The mixed recursors](tests/accepted_v1_mixed_natrec.rec) prove
`count n + row n 1 = row n 1 + count n` by reflexivity. The first recursor returns
a number and the second returns a function. When comparing summands, different
motives rule out a match before the checker compares the branches.
[The changed zero case](tests/rejected_v1_natrec_zero.rec) keeps the motive and
step fixed but starts one recursion at 1 instead of 0. At zero its claim would
give `0 = 1`.

| Last line | Exit status | Meaning |
| --- | --- | --- |
| `recheck accepted` / `f1 verified` / `f2 verified` | `0` | All declarations verified (with Lean proof in `--f1`/`--f2`) |
| `recheck rejected` / `f1 rejected` / `f2 rejected` | `1` | Rule violation or unproven `axiom` |
| `recheck unsupported` / `f1 unsupported` / `f2 unsupported` | `2` | Uses a construct outside the checker's fragment |
| `recheck limit` / `f1 limit` / `f2 limit` | `3` | Fuel or step budget exhausted |
| *(stderr)* | `4` | Malformed export file |
