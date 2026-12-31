# Lyren Soundness

Lean 4 soundness proofs and an independent proof-carrying rechecker for [Lyren](https://github.com/ubugeeei-prod/lyren)'s
[dependent type checker](https://github.com/ubugeeei-prod/lyren/tree/main/lyren/compiler/dependent)
([chapter 12 specification](https://github.com/ubugeeei-prod/lyren/blob/main/lyren/.x/spec/12-kernel.md)).

The main theorem has the form:

> If the verified checker of this repository accepts a unit, no closed term of that unit proves `1 ≤ 0`.

## Summary

- **F1 (`ua`-free fragment — complete, no Mathlib):** Consistency (`T1`), a derivation-producing checker (`T2`), and the end-to-end soundness theorem (`F1.checker_consistent`) are proved in Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **F2 cubical core (`ua`/Glue/`hcompU`, 1D/2D HITs, `Nat`/`Bool`/`Le`/`U32` — complete on Kubus):** Consistency for `1 ≤ 0`, arbitrary `a > b`, `Numbers.refuted`, `true = false`, `(A : U₀) → A`, `Empty`, and Stage 7 canonicity for `Bool`/`Nat`/`U32` are proved in [audit/Audit/F2Sound.lean](audit/Audit/F2Sound.lean) with zero `sorry` and standard axioms only.
- **F2 cubical sets model extensions (`Model.Fib` — complete):** All four Lyren-specific extensions beyond base Kubus—discrete presheaves + polynomial normal-form arithmetic & orders, CCHM 9.1 strict `refl`-computing `Id`/`J`, indexed families via strict-`Id` fording + mutual groups, and set-quotient / hub-and-spokes / 2D `flat` HITs—are constructed and proved fibrant directly in Kubus's cubical sets model ([audit/Audit/F2Model/](audit/Audit/F2Model)). Wiring them into a forked `KubusCore` syntax/checker is tracked as a deferred TODO in [Issue #1](https://github.com/lyren-lang/lyren-soundness/issues/1).
- **Independent rechecker (`recheck/`) on native `lyren export 1`:** Reads Lyren's native `lyr check --dependent --export` output ([ExportV1.lean](recheck/Recheck/ExportV1.lean), zero patches) as well as legacy `lyren records 0` for mutation attacks. Across all **969** dependent units in Lyren (`tests/soundness/kernel`, `tests/dependent`, `lyren/compiler/examples/dependent`, `lyren/std/proof`), **221 units** (`158` F1 + `63` F2) are verified end-to-end by the Lean proof-producing checkers with **0 disagreements** and **0 false rejections**.

Key documents:
- [Soundness Ledger](docs/ledger.md) — proved theorems, axiom audits, pinned revisions, empirical counts, and TCB
- [Stage 1 Rules Correspondence](docs/rules-correspondence.md) — 1-to-1 map of Lyren's `derive_step`, `convertible`, `moved_at`, and `composed_at`
- [Roadmap (Japanese)](docs/roadmap.md) — design, status, and remaining boundaries ([detailed audit/test logs](experiments/notes.md))
- [CI Integration Guide](docs/lyren-ci-integration.md) — CI gates in this repo and upstream Lyren integration
- [Recheck Reference](recheck/README.md) — export formats, verdicts, and mutation testing

## What is proved

| Result | Location |
| --- | --- |
| Polynomial normal-form arithmetic, order bounds, `Proves.sound`, `refuted_sound`, `recur_value`, `no_proof_of_empty` | [LyrenSoundness/Numbers/](LyrenSoundness/Numbers) |
| Core cubical fragment (`ua`-free) consistent in a Mathlib-free ZF set model | [LyrenSoundness/SetModel/Sound.lean](LyrenSoundness/SetModel/Sound.lean) |
| **F1 consistency (`T1`):** no closed proof of `1 ≤ 0`, `(A : U₀) → A`, or an empty `data` type | [LyrenSoundness/F1/Sound.lean](LyrenSoundness/F1/Sound.lean) |
| **F1 verified checker (`T2` + goal):** `F1.checkUnit_sound`, `F1.checker_consistent`, `F1.checker_consistent_ok` | [LyrenSoundness/F1/Checker.lean](LyrenSoundness/F1/Checker.lean) |
| **F2 cubical core & `Numbers` bridge:** `F2.checkUnit_sound`, `F2.le_gt_to_all`, `F2.true_eq_false_to_all` | [LyrenSoundness/F2/](LyrenSoundness/F2) |
| **F2 consistency & Stage 7 canonicity:** `checker_consistent`, `checker_consistent_true_eq_false`, `checker_consistent_refuted_order`, `canonicity_bool`, `canonicity_nat`, `checker_canonicity_u32` | [audit/Audit/F2Sound.lean](audit/Audit/F2Sound.lean) |
| **F2 cubical sets model extensions (`Model.Fib`):** discrete/numbers/orders, CCHM 9.1 strict `Id`/`J`, indexed fording & mutual groups, set-quotient/hub-and-spokes/2D `flat` HITs | [audit/Audit/F2Model/](audit/Audit/F2Model) |
| **Axiom & integrity guards:** `#guard_msgs in #print axioms` enforced in CI | [LyrenSoundness/Axioms.lean](LyrenSoundness/Axioms.lean), [tools/check-ledger.sh](tools/check-ledger.sh) |

## Upstream Lyren Cross-Checks & Contributions

- **Probes ([probes/](probes), `tools/probe.sh`):** 23 standalone regression probes covering Glue transport, Kan/`ua`, Kubus HIT boundary guards, and polynomial arithmetic/orders. All 23 were upstreamed into Lyren's `tests/soundness/kernel/` in [ubugeeei-prod/lyren#7656](https://github.com/ubugeeei-prod/lyren/pull/7656) (merged).
- **Bugs found & reported upstream:**
  - Glue transport masking a varying base on a face: [ubugeeei-prod/lyren#6912](https://github.com/ubugeeei-prod/lyren/issues/6912) (fixed in Lyren `8449cd2fa9`).
  - Missing `< 2` bounds check in `derive_projection`: [ubugeeei-prod/lyren#7585](https://github.com/ubugeeei-prod/lyren/issues/7585) (fixed in Lyren `3bd4a9cc71`).
  - Raw base-`10^9` limb leak in `export.lyr`'s `emit_level`: [ubugeeei-prod/lyren#7675](https://github.com/ubugeeei-prod/lyren/pull/7675).
- **Upstream export & CI:** Minimal `lyren export 1` ([ubugeeei-prod/lyren#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)) landed in Lyren `471f6e494e`; non-blocking upstream CI workflow proposed in [ubugeeei-prod/lyren#7679](https://github.com/ubugeeei-prod/lyren/pull/7679).

## Build & Run

```sh
lake build                            # F1 proofs, F2 core, and Axioms.lean (no Mathlib)
lake build -d audit                   # Kubus cubical sets model, Audit.F2, and Audit.F2Model (Mathlib)
tools/check-ledger.sh                 # Zero sorry/axiom/native_decide & axiom-guard integrity check
tools/recheck.sh --fixtures           # 26 standalone fixtures (default, --f1, --f2), no Lyren required
tools/recheck.sh --keep --export-v1   # Full corpus via native `lyr check --dependent --export`
tools/probe.sh                        # 23 probes against latest Lyren main
```

CI runs `check` on every push/PR (`lake build`, `tools/check-ledger.sh`, `--fixtures`), `audit` on changes to `audit/**` or `LyrenSoundness/F2/**`, and `probes` on pushes and a daily schedule against live Lyren `main`.
