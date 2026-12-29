# Lyren Soundness

Proofs in Lean about the kernel of [Lyren](https://github.com/ubugeeei-prod/lyren), its
[dependent checker](https://github.com/ubugeeei-prod/lyren/tree/main/lyren/compiler/dependent).

The goal is a theorem of this form, for the rules of
[chapter 12](https://github.com/ubugeeei-prod/lyren/blob/main/lyren/.x/spec/12-kernel.md):

> If the checker of this repository accepts a unit, then no closed term of the unit
> proves `1 ≤ 0`.

**It is now proved for both the `ua`-free fragment (F1)** (without Mathlib, without `sorry`,
standard axioms only, connected via `recheck --f1` verifying 143 real Lyren test units)
**and the Kubus-backed F2 cubical core** (`ua`/Glue/`hcompU`, 1D/2D higher inductive types
`S1`/`Susp`/`Trunc`/`Torus`, `Nat`/`Bool`/`Le`/`U32`, proving both `1 ≤ 0` uninhabited and
Stage 7 `Nat`/`Bool` canonicity in `audit/Audit/F2Sound.lean` with zero `sorry` and standard
axioms only, connected via `recheck --f2` verifying 51 real Glue/HIT Lyren test units —
194 units verified end-to-end). See the [soundness ledger](docs/ledger.md) and the
[roadmap](docs/roadmap.md) (in Japanese) for exact statements, axioms, and remaining F2
model extensions (polynomial normal-form arithmetic, strict `Id`, and `flat` path-typed
inputs directly inside Kubus's model).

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
| **Bridge from Lyren export to F1 (`recheck --f1`):** translates exported Lyren arenas to `F1.Sig` and runs `F1.checkUnit`, verifying 143 real Lyren test units (0 false rejections, 0 fuel limits) | [F1Bridge.lean](recheck/Recheck/F1Bridge.lean) `verifyDump`, `verifyDump_consistent` |
| Executable examples accepted and rejected by `checkUnit` (arithmetic normal forms, `cell`, `squares`, `double` with `recur`, `Id`, `PathP`/`transp`/`hcomp`, `bool`, `u32`, `opaque`, `Empty`, `List`) | [Examples.lean](LyrenSoundness/F1/Examples.lean) `mainUnit_accepted`, `mainUnit_consistent` |
| **F2 cubical core & verified checker (Stage 5):** Kubus-backed prelude with `Empty`/`Unit`/`Bool`/`Nat`/`U32`/`natAdd`/`natMul`/`le`, univalence `ua` via `Glue`, `hcompU`, and 1D/2D HITs (`S1`, `Susp`, `Trunc`, `Torus`); `le 1 0 ≡ Empty` and `le10_to_all` proved for any extension of `f2Prelude` | [Core.lean](LyrenSoundness/F2/Core.lean), [Examples.lean](LyrenSoundness/F2/Examples.lean) `F2.checkUnit_sound`, `F2.le10_to_all` |
| **F2 consistency & Stage 7 canonicity on Kubus cubical sets model:** any F2 unit accepted by `F2.checkUnit` has no closed proof of `1 ≤ 0`, `(A : U₀) → A`, or `Empty`, and every closed `Bool`/`Nat` term is judgmentally equal to `bfalse`/`btrue` or `natLit n` (standard 3 axioms only, no `sorry`) | [F2Sound.lean](audit/Audit/F2Sound.lean) `Audit.F2.consistent_le`, `Audit.F2.checker_consistent`, `Audit.F2.canonicity_bool`, `Audit.F2.canonicity_nat` |
| **Bridge from Lyren export to F2 (`recheck --f2`):** translates exported Lyren units with `Glue`/`ua`/HITs/`pelim`/`u32` into `F2` (`KubusCore.Sig`) and verifies them with `F2.checkUnit` (verifying 51 real Glue/HIT Lyren test units, 0 false rejections) | [F2Bridge.lean](recheck/Recheck/F2Bridge.lean) `verifyDump` |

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
checkers). At `60b33e1075` of Lyren (859 units across `tests/soundness/kernel` and
`tests/dependent`, including 48 multi-module units), both checkers accept 212 units
(`--claims` verified across all 1,823 declarations with 0 unreadable fallbacks, of which 143
are verified by `--f1` with 0 wrong), 97 are outside F1 (Glue or sums with paths, of which
51 are verified by `--f2` with 0 wrong and 1 hits the 15s Kubus limit on `glued_face.lyr`),
5 hit single-arena E39 limits, 0 fail to export, and 0 disagree.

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
