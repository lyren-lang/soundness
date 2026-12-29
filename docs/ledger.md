# Soundness Ledger (`lyren-soundness`)

This ledger records the proved theorems, verified checker entrypoints, pinned revisions,
axiom audits, empirical cross-check counts, and remaining trusted computing base (TCB) /
gaps required by Lyren's `12-kernel.md` soundness obligations (Stage 6 of the
[roadmap](roadmap.md)).

## 1. Pinned Versions

| Component | Version / Revision | Notes |
| --- | --- | --- |
| Lean toolchain | `leanprover/lean4:v4.30.0` | [lean-toolchain](../lean-toolchain) |
| Kubus base (`KubusCore` + cubical sets model) | `3e301e1e93bd370d69f92133f05eebde36254c7f` | MIT; pinned in [lakefile.toml](../lakefile.toml) and [audit/lakefile.toml](../audit/lakefile.toml) |
| Lyren tested commit | `60b33e1075` | Latest `main` (includes `#6912` fix `8449cd2fa9`) |
| Export format | `lyren records 0` ([recheck/export.patch](../recheck/export.patch)) | Minimal `lyren export 1` proposed in [export-v1-proposal.md](export-v1-proposal.md) / [#7581](https://github.com/ubugeeei-prod/lyren/issues/7581) |

## 2. Proved Theorems and Axioms

Every theorem below is checked automatically by `#guard_msgs in #print axioms` in
[LyrenSoundness/Axioms.lean](../LyrenSoundness/Axioms.lean) (`lake build`, no Mathlib) and
[audit/Audit/F2Sound.lean](../audit/Audit/F2Sound.lean) + [audit/Audit.lean](../audit/Audit.lean)
(`lake build -d audit`, with Mathlib). Zero `sorry`, zero `native_decide`, zero custom axioms.

### 2.1 F1 (`ua`-free fragment — Mathlib-free ZF set model)

| Theorem | Module | Statement | Axioms |
| --- | --- | --- | --- |
| `Numbers.no_proof_of_empty` | `LyrenSoundness/Numbers/Orders.lean` | Arithmetic & order rules alone do not prove `1 ≤ 0` | `[propext]` |
| `SetModel.consistent` | `LyrenSoundness/SetModel/Sound.lean` | Core cubical fragment without `ua`/Glue is consistent | `[propext, Classical.choice, Quot.sound]` |
| `F1.consistent_le` | `LyrenSoundness/F1/Sound.lean` | **T1 (F1):** No closed term of a well-formed F1 unit proves `1 ≤ 0` | `[propext, Classical.choice, Quot.sound]` |
| `F1.consistent_all` | `LyrenSoundness/F1/Sound.lean` | No closed term of a well-formed F1 unit inhabits `(A : U₀) → A` | `[propext, Classical.choice, Quot.sound]` |
| `F1.consistent_empty` | `LyrenSoundness/F1/Sound.lean` | No closed term of a well-formed F1 unit inhabits an empty `data` type | `[propext, Classical.choice, Quot.sound]` |
| `F1.checkUnit_sound` | `LyrenSoundness/F1/Checker.lean` | **T2 (F1):** Every unit accepted by `F1.checkUnit` has a derivation `WfUnit S` | `[propext, Quot.sound]` |
| `F1.checker_consistent` / `checker_consistent_ok` | `LyrenSoundness/F1/Checker.lean` | **Goal (F1):** Every unit accepted by `F1.checkUnit` has no closed proof of `1 ≤ 0` | `[propext, Classical.choice, Quot.sound]` |

### 2.2 F2 (Full cubical core: `ua`/Glue/`hcompU`, 1D/2D HITs, `Nat`/`Bool`/`Le`/`U32` — Kubus cubical sets model)

| Theorem | Module | Statement | Axioms |
| --- | --- | --- | --- |
| `F2.checkUnit_sound` | `LyrenSoundness/F2/Core.lean` | **T2 (F2):** Every unit accepted by `F2.checkUnit` has a derivation `WfSig (f2Prelude ++ decls)` | `[propext, Quot.sound]` |
| `F2.le10_eq_empty` / `F2.le10_to_all` | `LyrenSoundness/F2/Core.lean` | In any signature extending `f2Prelude`, `le 1 0 ≡ Empty` and `1 ≤ 0` yields `(A : U₀) → A` | `[propext, Quot.sound]` |
| `Audit.F2.consistent_le` | `audit/Audit/F2Sound.lean` | **T1 (F2):** No closed term of a well-formed F2 signature extending `f2Prelude` proves `1 ≤ 0` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.checker_consistent` | `audit/Audit/F2Sound.lean` | **Goal (F2):** Every unit accepted by `F2.checkUnit` has no closed proof of `1 ≤ 0` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.checker_consistent_all` / `checker_consistent_empty` | `audit/Audit/F2Sound.lean` | Accepted F2 units have no closed term of `(A : U₀) → A` or `Empty` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.canonicity_bool` / `checker_canonicity_bool` | `audit/Audit/F2Sound.lean` | **Stage 7 (`Bool` canonicity):** Every closed `t : Bool` in an accepted F2 unit is judgmentally equal to `bfalse` or `btrue` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.canonicity_nat` / `checker_canonicity_nat` | `audit/Audit/F2Sound.lean` | **Stage 7 (`Nat` canonicity):** Every closed `t : Nat` in an accepted F2 unit is judgmentally equal to `natLit n` for some `n : Nat` | `[propext, Classical.choice, Quot.sound]` |

## 3. Empirical Cross-Checks (at Lyren `60b33e1075`)

| Suite | Command | Result |
| --- | --- | --- |
| Rule & regression probes (incl. `#6912` Glue + Kubus HIT probes) | `tools/probe.sh` | `23 programs, 0 wrong` |
| Standalone fixtures (no Lyren required) | `tools/recheck.sh --fixtures` | `22 files, 0 wrong (0 wrong in --f1, 0 wrong in --f2)` |
| Full Lyren test sweep (`tests/soundness/kernel` + `tests/dependent`, incl. 48 multi-module units via `recheck/assemble.py`) | `tools/recheck.sh --keep` | `859 units: 545 rejected before kernel, 212 same verdict (0 --claims fallbacks across 1,823 decls), 97 outside default recheck, 0 not exported, 5 kernel E39 limit, 0 wrong` |
| Verified F1 bridge (`recheck --f1`) on accepted units | `tools/recheck.sh --keep` | `143 verified, 69 outside F1, 0 fuel limit, 0 wrong` |
| Verified F2 bridge (`recheck --f2`) on Glue/HIT units | `tools/recheck.sh --keep` | `51 verified, 45 outside F2 bridge, 1 limit (glued_face.lyr), 0 wrong` |
| Rule-targeted attacks (49 rule classes) | `tools/recheck.sh --targeted` | `3,201 attacks` (uncovered `derive_projection` index ≥ 2 bug reported as [#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)) |

**Total real Lyren test units verified end-to-end by Lean proof-producing checkers:** `143` (F1) + `51` (F2) = **`194` units**, **`0` false rejections**.

## 4. CI Enforcement

| Workflow | Trigger | What it verifies |
| --- | --- | --- |
| [.github/workflows/check.yml](../.github/workflows/check.yml) | Every push to `main` and every PR | `lake build` (F1 T1/T2, F2 core & examples, `Axioms.lean` `#guard_msgs`) + `tools/recheck.sh --fixtures` (22 fixtures across default, `--f1`, and `--f2`) |
| [.github/workflows/audit.yml](../.github/workflows/audit.yml) | Push touching `audit/**`, `LyrenSoundness/Base.lean`, `LyrenSoundness/F2/**`, or workflow | `lake build -d audit` (Kubus cubical sets model + `Audit.F2` consistency & canonicity + `#guard_msgs` axiom checks) |
| [.github/workflows/probes.yml](../.github/workflows/probes.yml) | Push, PR, and daily cron | `tools/probe.sh` + `tools/recheck.sh --mutants 10` against newest Lyren `main` |

## 5. Trusted Computing Base (TCB) and Remaining Gaps

1. **Lean 4 kernel & standard 3 axioms** (`propext`, `Classical.choice`, `Quot.sound`) + compiled Lean runtime executing `F1.checkUnit` / `F2.checkUnit`.
2. **T3 (elaborator fidelity):** `F1Bridge` and `F2Bridge` are untrusted translators whose output is verified from scratch by `F1.checkUnit` / `F2.checkUnit`, so translation bugs cannot break soundness; however, verifying that an exported claim matches the human-intended source claim relies on `recheck --claims` inspection and minimal export (`lyren export 1`, [#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)).
3. **Remaining F2 model gaps:** Lyren's polynomial normal-form arithmetic, strict `refl`-computing `Id`, `flat` (path-typed constructor arguments), level polymorphism (41 multi-module `std` units), and indexed/mutual sums are proved in F1 (where applicable) or checked by `recheck`, and remain to be folded directly into Kubus's cubical sets model.
4. **Remaining Stage 7 obligations:** normalization / decidability of conversion, and usage/erasure correctness (currently usage is erased in F1/F2 soundness since it only restricts acceptance).
