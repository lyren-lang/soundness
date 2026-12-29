# Lyren Soundness

Proofs in Lean about the kernel of [Lyren](https://github.com/ubugeeei-prod/lyren), its
[dependent checker](https://github.com/ubugeeei-prod/lyren/tree/main/lyren/compiler/dependent).

The goal is a theorem of this form, for the rules of
[chapter 12](https://github.com/ubugeeei-prod/lyren/blob/main/lyren/.x/spec/12-kernel.md):

> If the checker of this repository accepts a unit, then no closed term of the unit
> proves `1 ≤ 0`.

**It is now proved for the `ua`-free fragment (F1)** — without Mathlib, without `sorry`,
and using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The
full theory (F2, adding `ua`/Glue/`hcompU` and higher inductive types) and the connection
to `lyr`'s export are not finished yet. The [roadmap](docs/roadmap.md) (in Japanese) has
the steps and what each one needs.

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
| Executable examples accepted and rejected by `checkUnit` (arithmetic normal forms, `cell`, `squares`, `double` with `recur`, `Id`, `PathP`/`transp`/`hcomp`, `bool`, `u32`, `opaque`, `Empty`, `List`) | [Examples.lean](LyrenSoundness/F1/Examples.lean) `mainUnit_accepted`, `mainUnit_consistent` |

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
Those of `glue` make the kernel compute a transport along glued types that has no meaning
in the model of Kubus. No false statement that the kernel accepts there has been found,
and it is reported as [#6912](https://github.com/ubugeeei-prod/lyren/issues/6912). The
[roadmap](docs/roadmap.md#段階0-既知の誤りを先に当てる) has the details, and the patch
beside the programs stops that transport, to show that the kernel computes it.

## A second checker

[recheck/](recheck) checks a unit again, after the kernel of Lyren. It is written in Lean
and shares no code with Lyren. Lyren has no export, so a
[patch](recheck/export.patch) adds one, a program of 134 lines that writes the records
which the kernel is about to see.

```sh
tools/recheck.sh              # the newest main of Lyren, with the export built from the patch
tools/recheck.sh --mutants 40 # also change the records in 40 ways for each unit
tools/recheck.sh --fixtures   # only the records in recheck/tests, without Lyren
```

**This checker has no proof yet.** It knows the rules of the first theorem's range:
all but glued types, `ua` and sums with paths. At `afe362c3ef` of Lyren, of the 299 units
in its tests that `lyr` accepts, both checkers accept 208. For 55 this one has no rule,
and each of them uses a glued type or a sum with paths. 34 need other modules, 2 end at
a limit of the kernel, and none has two verdicts.

No unit of those tests passes the reader of Lyren and fails in its kernel. So the script
can also change the records, which the export then shows to both checkers. Of 8320
changed units, both accept 4634, both reject 2817, and the kernel alone rejects 844,
nearly all because it replays the saved calls and looks at each record, as this checker
does not. The kernel accepts none that this checker rejects.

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
