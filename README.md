# Lyren Soundness

Proofs in Lean about the kernel of [Lyren](https://github.com/ubugeeei-prod/lyren), its
[dependent checker](https://github.com/ubugeeei-prod/lyren/tree/main/lyren/compiler/dependent).

The goal is a theorem of this form, for the rules of
[chapter 12](https://github.com/ubugeeei-prod/lyren/blob/main/lyren/.x/spec/12-kernel.md):

> If the checker of this repository accepts a unit, then no closed term of the unit
> proves `1 ≤ 0`.

**It is now proved for both the `ua`-free fragment (F1)** (without Mathlib, without `sorry`,
standard axioms only, connected via `recheck --f1` verifying 151 real Lyren units)
**and the Kubus-backed F2 cubical core** (`ua`/Glue/`hcompU`, 1D/2D higher inductive types
`S1`/`Susp`/`Trunc`/`Torus`, `Nat`/`Bool`/`Le`/`U32`, proving `1 ≤ 0`, `a > b`, `refuted`
orders, `true ≠ false`, and Stage 7 `Nat`/`Bool`/`U32` canonicity in
`audit/Audit/F2Sound.lean` with zero `sorry` and standard axioms only, connected via
`recheck --f2` verifying 61 real Glue/HIT Lyren units — **212 units verified end-to-end**
across Lyren's tests, dependent examples, and `std/proof`). See the
[soundness ledger](docs/ledger.md), the [Stage 1 rules correspondence table](docs/rules-correspondence.md),
the [Stage 6 CI integration guide](docs/lyren-ci-integration.md), and the
[roadmap](docs/roadmap.md) (in Japanese).

## What is proved

| Result | File |
| --- | --- |
| Normalizing a number changes no value | [Forms.lean](LyrenSoundness/Numbers/Forms.lean) `normal_value` |
| Two numbers that convert are equal, and an order that holds by counting is true | [Forms.lean](LyrenSoundness/Numbers/Forms.lean) `sameNumber_eq`, `atMost_le` |
| Each proof of an order is right: `refl`, `h + k`, `h * k`, `n * h` and what follows by counting | [Orders.lean](LyrenSoundness/Numbers/Orders.lean) `Proves.sound` |
| No number satisfies an order that the kernel refutes | [Orders.lean](LyrenSoundness/Numbers/Orders.lean) `refuted_sound` |
| An induction over a number may take the steps of its last numeral | [Induction.lean](LyrenSoundness/Numbers/Induction.lean) `recur_value` |
| These rules alone do not prove `1 ≤ 0` | [Orders.lean](LyrenSoundness/Numbers/Orders.lean) `no_proof_of_empty` |
| Core cubical fragment (functions, pairs, universes, paths, systems, Kan operations without Glue or `hcompU`) is consistent in a set model (no Mathlib) | [Sound.lean](LyrenSoundness/SetModel/Sound.lean) `SetModel.consistent` |
| **F1 consistency (T1):** the full `ua`-free fragment (core cubical + definitions, `opaque`, parameterized inductive `data`, `nat` with normal-form arithmetic and `natElim`/`recur`, `x ≤ y` with order proofs and proof irrelevance, `bool`, `u32`, `Id` computing on `refl`) has no closed proof of `1 ≤ 0`, `(A : U₀) → A`, or an empty data type | [Sound.lean](LyrenSoundness/F1/Sound.lean) `F1.consistent_le`, `F1.consistent_all`, `F1.consistent_empty` |
| **F1 verified checker (T2 + T1):** a fuel-bounded Lean checker returns a derivation for every unit it accepts; any F1 unit accepted by `checkUnit` has no closed term proving `1 ≤ 0` | [Checker.lean](LyrenSoundness/F1/Checker.lean) `F1.checkUnit_sound`, `F1.checker_consistent`, `F1.checker_consistent_ok` |
| **Bridge from Lyren export to F1 (`recheck --f1`):** translates exported Lyren arenas to `F1.Sig` and runs `F1.checkUnit`, verifying 151 real Lyren units (0 false rejections, 0 fuel limits) | [F1Bridge.lean](recheck/Recheck/F1Bridge.lean) `verifyDump`, `verifyDump_consistent` |
| Executable examples accepted and rejected by `checkUnit` (arithmetic normal forms, `cell`, `squares`, `double` with `recur`, `Id`, `PathP`/`transp`/`hcomp`, `bool`, `u32`, `opaque`, `Empty`, `List`) | [Examples.lean](LyrenSoundness/F1/Examples.lean) `mainUnit_accepted`, `mainUnit_consistent` |
| **F2 cubical core & `Numbers` bridge (Stage 5):** Kubus-backed prelude with `Empty`/`Unit`/`Bool`/`Nat`/`U32`/`natAdd`/`natMul`/`le`, `ua` via `Glue`, `hcompU`, and 1D/2D HITs (`S1`, `Susp`, `Trunc`, `Torus`); proves `le a b ≡ Empty` for all `b < a`, `Numbers.Proves`/`refuted` bridge, and `true = false → Empty` | [Core.lean](LyrenSoundness/F2/Core.lean), [NumbersBridge.lean](LyrenSoundness/F2/NumbersBridge.lean), [Examples.lean](LyrenSoundness/F2/Examples.lean) `F2.checkUnit_sound`, `F2.le_gt_to_all`, `F2.true_eq_false_to_all` |
| **F2 consistency & Stage 7 canonicity on Kubus cubical sets model:** any F2 unit accepted by `F2.checkUnit` has no closed proof of `1 ≤ 0`, any `a > b`, any `refuted` order, `true = false`, `(A : U₀) → A`, or `Empty`, and every closed `Bool`/`Nat`/`U32` term is judgmentally equal to a canonical value (standard 3 axioms only, no `sorry`) | [F2Sound.lean](audit/Audit/F2Sound.lean) `Audit.F2.checker_consistent`, `checker_consistent_true_eq_false`, `checker_consistent_refuted_order`, `canonicity_bool`, `canonicity_nat`, `checker_canonicity_u32` |
| **Bridge from Lyren export to F2 (`recheck --f2`):** translates exported Lyren units with `Glue`/`ua`/HITs/`pelim`/`natrec`/`u32` and on-demand level-polymorphism monomorphization into `F2` (`KubusCore.Sig`) and verifies them with `F2.checkUnit` (verifying 61 real Glue/HIT Lyren units, 0 false rejections) | [F2Bridge.lean](recheck/Recheck/F2Bridge.lean) `verifyDump` |
| **F2 cubical sets model extensions (`Model.Fib`):** proves fibrancy and strict computation rules directly inside Kubus's cubical sets model for all four Lyren-specific extensions beyond base Kubus — (1) discrete presheaves, polynomial normal-form `Nat`/`recur`, and proof-irrelevant orders `x ≤ y`; (2) CCHM 9.1 strict `refl`-computing `Id` and `J`; (3) indexed inductive families via strict-`Id` fording and mutual inductive groups; (4) set-quotient HITs with hub-and-spokes (`std/proof/quotient.lyr`) and 2D `flat` set-truncation (zero `sorry`, standard 3 axioms only) | [Discrete.lean](audit/Audit/F2Model/Discrete.lean), [StrictId.lean](audit/Audit/F2Model/StrictId.lean), [IndexedMutual.lean](audit/Audit/F2Model/IndexedMutual.lean), [HigherHIT.lean](audit/Audit/F2Model/HigherHIT.lean) |

They are about the rules, written again in Lean, and not about the code of the kernel. The
kernel also has quicker ways to the same results, such as an index of products, which these
functions leave out. Factors are compared by a test that is assumed to be right.
[Axioms.lean](LyrenSoundness/Axioms.lean) lists what each theorem rests on.

## Against the kernel itself

The proofs are about rules that were written again in Lean. [probes/](probes) has programs
of Lyren for the same rules, each with the verdict that the Lean side gives, and
`tools/probe.sh` runs them through `lyr check --dependent`:

```sh
tools/probe.sh                # the newest main of Lyren, fetched and booted first
tools/probe.sh --lyr PATH     # a lyr that you built, to try a patch or a fix
```

The first form keeps a clone of its own in `.lyren` and moves it to `origin/main` at each
run, so a result is always about the Lyren of that moment. It prints the commit. The
workflow `probes` runs it for each change and once a day.

[probes/kan](probes/kan) holds values that a transport along `ua` computes. The `.ktt` files
beside them state the same claims for the checker of Kubus, which agrees on each of them;
the script does not run those.

[probes/glue](probes/glue) and [probes/sums](probes/sums) are of another kind. They try
errors that the authors of Kubus found in their own rules. Lyren rejects those of `sums`,
apart from a twin that has to pass.
Those of `glue` exposed a transport along glued types that had no meaning in the model of
Kubus; reported as [#6912](https://github.com/ubugeeei-prod/lyren/issues/6912) and fixed
in Lyren `8449cd2fa9` (which keeps the outer transport neutral when the base varies on
the face). Both probes in `probes/glue/` are now rejected with `E38` on latest `main`.

## A second checker

[recheck/](recheck) checks a unit again, after the kernel of Lyren. It is written in Lean
and shares no code with Lyren. Lyren has no export yet, so a
[patch](recheck/export.patch) adds one (134 lines) and [assemble.py](recheck/assemble.py)
assembles multi-module units. A minimal "terms and claims only" v1 format proposal is in
[docs/export-v1-proposal.md](docs/export-v1-proposal.md) and proposed in
[#7581](https://github.com/ubugeeei-prod/lyren/issues/7581).

```sh
tools/recheck.sh              # the newest main of Lyren, with the export built from the patch
tools/recheck.sh --mutants 40 # also change the records in 40 ways for each unit
tools/recheck.sh --targeted   # run 49 rule-targeted attacks against each accepted unit
tools/recheck.sh --fixtures   # only the 22 records in recheck/tests (default, --f1, --f2), without Lyren
```

**The default checker has no proof yet** (while `--f1` and `--f2` run the verified Lean
checkers). At `60b33e1075` of Lyren (943 units across `tests/soundness/kernel`,
`tests/dependent`, `lyren/compiler/examples/dependent`, and `lyren/std/proof`), both
checkers accept 232 units (`--claims` verified with 0 unreadable fallbacks, of which 151
are verified by `--f1` with 0 wrong), 134 are outside default `recheck` (Glue or sums with
paths, of which 61 are verified by `--f2` with 0 wrong and 2 hit the 15s Kubus limit),
5 hit single-arena E39 limits, 0 fail to export, and 0 disagree. All three sets are locked
against regressions in `recheck/accepted.txt`, `recheck/f1_verified.txt`, and
`recheck/f2_verified.txt`.

`tools/recheck.sh --targeted` runs 3,201 rule-targeted attacks across 49 rule classes
(3,122 rejected by both, 1,665 also rejected by `--f1`). This uncovered a missing bounds
check in Lyren's `derive_projection` accepting projection indices `≥ 2` (reported as
[#7585](https://github.com/ubugeeei-prod/lyren/issues/7585)).

[Its own page](recheck/README.md) has the format and the list of what it checks, and the
[roadmap](docs/roadmap.md#段階2-書き出しと二つ目の検査器) what is left to do.

## The base

Paths, transport, composition, glued types, universes and higher sums come from
[Kubus](https://github.com/mitschabaude-bot/kubus) (MIT), a cubical type theory in Lean 4
that follows the same papers as Lyren. It is pinned to one commit. Its authors state that
their checker returns a derivation for all that it accepts, and that the theory is
consistent. [audit/](audit) builds their model and checks both statements and their axioms.

Lyren has rules that Kubus lacks. The [roadmap](docs/roadmap.md) lists them.

## Build

```sh
lake build                # the proofs, without Mathlib
cd audit && lake build    # the model of Kubus, with Mathlib, which takes hours
```

The workflow `check` runs the first one for each change, and `audit` the second one when
the base changes.
