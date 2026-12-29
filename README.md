# Lyren Soundness

Proofs in Lean about the kernel of [Lyren](https://github.com/ubugeeei-prod/lyren), its
[dependent checker](https://github.com/ubugeeei-prod/lyren/tree/main/lyren/compiler/dependent).

The goal is a theorem of this form, for the rules of
[chapter 12](https://github.com/ubugeeei-prod/lyren/blob/main/lyren/.x/spec/12-kernel.md):

> If the checker of this repository accepts a unit, then no closed term of the unit
> proves `1 ≤ 0`.

**It is not proved yet.** So far there are the parts below. The [roadmap](docs/roadmap.md)
(in Japanese) has the steps and what each one needs.

## What is proved

| Result | File |
| --- | --- |
| Normalizing a number changes no value | [Forms.lean](LyrenSoundness/Numbers/Forms.lean) `normal_value` |
| Two numbers that convert are equal, and an order that holds by counting is true | [Forms.lean](LyrenSoundness/Numbers/Forms.lean) `sameNumber_eq`, `atMost_le` |
| Each proof of an order is right: `refl`, `h + k`, `h * k`, `n * h` and what follows by counting | [Orders.lean](LyrenSoundness/Numbers/Orders.lean) `Proves.sound` |
| No number satisfies an order that the kernel refutes | [Orders.lean](LyrenSoundness/Numbers/Orders.lean) `refuted_sound` |
| An induction over a number may take the steps of its last numeral | [Induction.lean](LyrenSoundness/Numbers/Induction.lean) `recur_value` |
| These rules alone do not prove `1 ≤ 0` | [Orders.lean](LyrenSoundness/Numbers/Orders.lean) `no_proof_of_empty` |
| Functions, pairs, universes, paths, systems, and Kan operations without Glue or `hcompU` are consistent in a set model (no Mathlib) | [Sound.lean](LyrenSoundness/SetModel/Sound.lean) `SetModel.consistent` |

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
