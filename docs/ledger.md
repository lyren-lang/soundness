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
| Export format | Native `lyren export 1` (`lyr check --dependent --export`, landed in Lyren `471f6e494e`, parsed by [ExportV1.lean](../recheck/Recheck/ExportV1.lean)) + legacy `lyren records 0` ([export.patch](../recheck/export.patch) for raw record mutation attacks) | [#7581](https://github.com/ubugeeei-prod/lyren/issues/7581) |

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
| `F2.le_gt_to_all` / `proves_order_inhabited` / `refuted_order_to_all` | `LyrenSoundness/F2/NumbersBridge.lean` | Connects `LyrenSoundness/Numbers/` to F2: every `a > b` and `refuted` order yields `(A : U₀) → A`; every `Proves` order is inhabited | `[propext, Quot.sound]` |
| `F2.true_eq_false_to_empty` / `true_eq_false_to_all` | `LyrenSoundness/F2/NumbersBridge.lean` | Any closed path `true = false` transports `unitVal` to `Empty` and yields `(A : U₀) → A` | `[propext, Quot.sound]` |
| `Audit.F2.consistent_le` / `consistent_le_gt` | `audit/Audit/F2Sound.lean` | **T1 (F2):** No closed term of a well-formed F2 signature extending `f2Prelude` proves `1 ≤ 0` or any `a ≤ b` with `b < a` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.checker_consistent` / `checker_consistent_refuted_order` | `audit/Audit/F2Sound.lean` | **Goal (F2):** Every unit accepted by `F2.checkUnit` has no closed proof of `1 ≤ 0` or any `refuted` numeric inequality | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.checker_consistent_true_eq_false` | `audit/Audit/F2Sound.lean` | Accepted F2 units have no closed proof of `true = false` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.checker_consistent_all` / `checker_consistent_empty` | `audit/Audit/F2Sound.lean` | Accepted F2 units have no closed term of `(A : U₀) → A` or `Empty` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.canonicity_bool` / `checker_canonicity_bool` | `audit/Audit/F2Sound.lean` | **Stage 7 (`Bool` canonicity):** Every closed `t : Bool` in an accepted F2 unit is judgmentally equal to `bfalse` or `btrue` | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2.canonicity_nat` / `checker_canonicity_nat` / `checker_canonicity_u32` | `audit/Audit/F2Sound.lean` | **Stage 7 (`Nat`/`U32` canonicity):** Every closed `t : Nat` / `t : U32` in an accepted F2 unit is judgmentally equal to `natLit n` / `u32Lit n` | `[propext, Classical.choice, Quot.sound]` |

### 2.3 F2 Cubical Sets Model Extensions (`audit/Audit/F2Model/` — directly in Kubus `Model.Fib`)

All four Lyren-specific extensions beyond base Kubus are constructed and proved fibrant (`Model.Fib`) directly inside Kubus's cubical sets model (`Model.Fib`, `Model.PathFib`, `Model.SigmaFib`, `Model.Cube`), with strict computation rules and `#guard_msgs in #print axioms`:

| Theorem | Module | Statement | Axioms |
| --- | --- | --- | --- |
| `Audit.F2Model.fib_discreteC` / `discrete_tube_const` | `audit/Audit/F2Model/Discrete.lean` | Cubical discreteness: constant presheaves satisfy all 9 `Model.Fib` axioms; every `TubeOK` tube is constant | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.natSem_sameNumber_eq` / `natRecSem_recur` | `audit/Audit/F2Model/Discrete.lean` | Discrete `Nat` in `Model.Fib` validates Lyren's polynomial normal-form equality (`sameNumber`) and `recur` step | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.fib_leSemC` / `leSem_irr` / `leSem_proves` / `leSem_refuted` / `leSem_10_empty` | `audit/Audit/F2Model/Discrete.lean` | Discrete order types `x ≤ y` in `Model.Fib` validate proof irrelevance, `Numbers.Proves`, `Numbers.refuted`, and `1 ≤ 0` uninhabitability | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.fib_idC` / `sieve_isCof` | `audit/Audit/F2Model/StrictId.lean` | CCHM Section 9.1 strict `Id A a0 a1` (`(p, ψ)` pairs) satisfies all 9 `Model.Fib` axioms (with full Kleene sieve representability) | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.idElimV_mem` / `idElimV_refl` | `audit/Audit/F2Model/StrictId.lean` | Strict `J`-eliminator `idElimV` is well-typed and reduces **strictly on the nose** on `refl` (`idElimV m L d (reflV m a) = d`) | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.fib_fordedC` / `fordedCon_mem` / `fordedElim_beta` | `audit/Audit/F2Model/IndexedMutual.lean` | Indexed inductive families via strict-`Id` fording (`Σ (x : A), Id I (idx x) y`) are fibrant (`Model.Fib`) with strict constructor β-reduction | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.fib_mutualLeft` / `fib_mutualRight` | `audit/Audit/F2Model/IndexedMutual.lean` | Mutual inductive groups modeled as fibers over discrete 2-tag `tag2C` are fibrant (`Model.Fib`) | `[propext, Classical.choice, Quot.sound]` |
| `Audit.F2Model.fib_quotientC` / `classV_nat` / `spokePath_mem` / `flatPath_mem` / `quotientElim_beta` | `audit/Audit/F2Model/HigherHIT.lean` | Set-quotient HIT (`class`, `related`, hub-and-spokes `hub`/`spoke` from `std/proof/quotient.lyr`, and 2D `flat` set-truncation) is fibrant (`Model.Fib`) with natural `classV` and strict `quotientElim` β-reduction | `[propext, Classical.choice, Quot.sound]` |

## 3. Empirical Cross-Checks (at Lyren `60b33e1075`)

| Suite | Command | Result |
| --- | --- | --- |
| Ledger & axiom-guard check | `tools/check-ledger.sh` | `ok` (zero `sorry`/`admit`/`native_decide`/`axiom`, pinned revisions & all axiom guards verified) |
| Rule & regression probes (incl. `#6912` Glue + Kubus HIT probes) | `tools/probe.sh` | `23 programs, 0 wrong` |
| Standalone fixtures (no Lyren required) | `tools/recheck.sh --fixtures` | `28 files, 0 wrong (0 wrong in --f1, 0 wrong in --f2)` (22 `records 0` + 6 native `lyren export 1`) |
| Full Lyren corpus via native `lyren export 1` (`--export-v1`, zero patch, zero `assemble.py`, at `ce84fa2b7d` + big-level export fix) | `tools/recheck.sh --keep --export-v1` | `969 units: 593 rejected before kernel, 238 same verdict (0 --claims fallbacks), 138 outside default recheck, 0 not exported, 0 wrong; 158 F1 + 63 F2 = 221 verified (0 wrong)` |
| Full Lyren corpus (`tests/soundness/kernel`, `tests/dependent`, `lyren/compiler/examples/dependent`, `lyren/std/proof`) | `tools/recheck.sh --keep` | `943 units: 572 rejected before kernel, 232 same verdict (0 --claims fallbacks), 134 outside default recheck, 0 not exported, 5 kernel E39 limit, 0 wrong` |
| Verified F1 bridge (`recheck --f1`, locked in `recheck/f1_verified.txt`) | `tools/recheck.sh --keep` | `151 verified, 81 outside F1, 0 fuel limit, 0 wrong` |
| Verified F2 bridge (`recheck --f2`, locked in `recheck/f2_verified.txt`) | `tools/recheck.sh --keep` | `61 verified, 71 outside F2 bridge, 2 at limit, 0 wrong` |
| Rule-targeted attacks (49 rule classes) | `tools/recheck.sh --targeted` | `3,201 attacks` (uncovered `derive_projection` index ≥ 2 bug reported as [#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)) |

**Total real Lyren units verified end-to-end by Lean proof-producing checkers:** `151` (F1) + `61` (F2) = **`212` units**, **`0` false rejections**, locked against regressions in CI via [accepted.txt](../recheck/accepted.txt), [f1_verified.txt](../recheck/f1_verified.txt), and [f2_verified.txt](../recheck/f2_verified.txt).

## 4. CI Enforcement

| Workflow | Trigger | What it verifies |
| --- | --- | --- |
| [.github/workflows/check.yml](../.github/workflows/check.yml) | Every push to `main` and every PR | `lake build` (F1 T1/T2, F2 core & `NumbersBridge`, `Axioms.lean` `#guard_msgs`) + `tools/check-ledger.sh` + `tools/recheck.sh --fixtures` (22 fixtures across default, `--f1`, and `--f2`) |
| [.github/workflows/audit.yml](../.github/workflows/audit.yml) | Push touching `audit/**`, `LyrenSoundness/Base.lean`, `LyrenSoundness/F2/**`, or workflow | `lake build -d audit` (Kubus cubical sets model + `Audit.F2` consistency & canonicity + `#guard_msgs` axiom checks) |
| [.github/workflows/probes.yml](../.github/workflows/probes.yml) | Push, PR, and daily cron | `tools/probe.sh` + `tools/recheck.sh --mutants 10` across all 943 Lyren units (`tests/`, `examples/dependent/`, `std/proof/`) against newest Lyren `main` |

See [rules-correspondence.md](rules-correspondence.md) for the complete 1-to-1 branch map of Lyren's kernel (`derive_step`, `convertible`, `moved_at`, `composed_at`), and [lyren-ci-integration.md](lyren-ci-integration.md) for the Lyren-side required CI workflow template.

## 5. Trusted Computing Base (TCB) and Remaining Gaps

1. **Lean 4 kernel & standard 3 axioms** (`propext`, `Classical.choice`, `Quot.sound`) + compiled Lean runtime executing `F1.checkUnit` / `F2.checkUnit`.
2. **T3 (elaborator fidelity):** `F1Bridge` and `F2Bridge` are untrusted translators whose output is verified from scratch by `F1.checkUnit` / `F2.checkUnit`, so translation bugs cannot break soundness; however, verifying that an exported claim matches the human-intended source claim relies on `recheck --claims` inspection and minimal export (`lyren export 1`, [#7581](https://github.com/ubugeeei-prod/lyren/issues/7581)).
3. **Remaining F2 syntax/checker wiring gap:** The cubical sets semantics (`Model.Fib` + strict computation rules) for all four Lyren extensions beyond base Kubus—polynomial normal-form arithmetic & order types (`Discrete.lean`), CCHM 9.1 strict `refl`-computing `Id` (`StrictId.lean`), indexed fording & mutual inductive groups (`IndexedMutual.lean`), and set-quotient / hub-and-spokes / 2D `flat` HITs (`HigherHIT.lean`)—are now formally proved in `audit/Audit/F2Model/` with zero `sorry` and standard 3 axioms only. What remains to make `F2.checkUnit` directly accept those constructs without monomorphization or prelude encoding is extending `KubusCore`'s syntax, `Kernel.checkSig`, and `Model.Sound`/`Model.Whnf` evaluation proofs to wire in these four new type formers (plus unbounded universe polymorphism beyond a single ZF Grothendieck level).
4. **Remaining Stage 7 obligations:** normalization / decidability of conversion, and usage/erasure correctness (currently usage is erased in F1/F2 soundness since it only restricts acceptance).
