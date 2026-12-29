# A second checker

`recheck` checks a unit of Lyren again, after the kernel of Lyren. It is written in Lean,
shares no code with Lyren, and reads what an export of Lyren writes. It is stage 2 of the
[roadmap](../docs/roadmap.md#段階2-書き出しと二つ目の検査器).

**The default mode has no proof yet.** It is a program that was written from the rules a
second time. Where it and the kernel give another verdict, one of the two is wrong.

**With `--f1`**, [F1Bridge.lean](Recheck/F1Bridge.lean) translates the exported records
into `LyrenSoundness.F1.Sig` and runs the verified F1 checker
(`LyrenSoundness.F1.checkUnit`), which produces a Lean proof `WfUnit sig` for every unit
it accepts (guaranteeing no closed term proves `1 ≤ 0` by `F1.checker_consistent`).
The translation itself is untrusted: `F1.checkUnit` verifies the translated unit from
scratch. Units using features outside F1 (level polymorphism, effect rows,
indexed/mutual/paired/higher-order sums, `maxLevel > 4`, or sum parameters in a larger
universe than the sum) are reported as `f1 unsupported` (exit 2). (`usage` types are
translated to an opaque `Usage : U₀` data type, since usage annotations only restrict
acceptance.)

**With `--f2`**, [F2Bridge.lean](Recheck/F2Bridge.lean) translates exported units using
`Glue`, `ua`, `unglue`, `hcompU`, higher inductive types, `pelim` (via CCHM `transp` along
singleton contraction), and `u32` into `LyrenSoundness.F2` (`KubusCore.Sig` extending
`f2Prelude`) and runs `LyrenSoundness.F2.checkUnit` (`KubusCore.Kernel.checkSig`), which
produces a Lean proof `WfSig (f2Prelude ++ decls)` for every unit it accepts (guaranteeing
no closed term proves `1 ≤ 0` and `Bool`/`Nat` canonicity in Kubus's cubical sets model by
`Audit.F2.checker_consistent`, `checker_canonicity_bool`, and `checker_canonicity_nat`).

For multi-module units, [assemble.py](assemble.py) resolves `let env.std.*` and sibling
imports into the joined unit text with `let env.module := ...` headers before passing it
to `export`.

```sh
tools/recheck.sh             # the newest main of Lyren, fetched and booted first
tools/recheck.sh --keep      # the Lyren that .lyren holds now
tools/recheck.sh --update    # also write recheck/accepted.txt again
tools/recheck.sh --mutants 40   # also change the records of each unit in 40 ways
tools/recheck.sh --targeted     # run rule-targeted attacks (recheck/targeted.py) on each unit
tools/recheck.sh --fixtures  # only the records of recheck/tests, without Lyren
```

The script builds the export and this checker, runs both on every unit of
`tests/soundness/kernel`, `tests/dependent`, `lyren/compiler/examples/dependent`, and
`lyren/std/proof` of Lyren, and fails if the verdicts differ. [accepted.txt](accepted.txt),
[f1_verified.txt](f1_verified.txt), and [f2_verified.txt](f2_verified.txt) lock the units
accepted by both checkers and verified by `--f1` / `--f2`; any regression fails CI.

## The export

Lyren has no export. [export.patch](export.patch) adds one: a program beside the
standalone checker, `//compiler:export`, of 134 lines. It changes no file of the kernel.
It reads a unit from stdin and writes

```text
lyren records 0
text 139
65620 21 0 0 8 9 0 0
...
end 67220
kernel accepted
```

- `text` is the length of the unit in bytes.
- Each line between is one record of the arena, in the order of the addresses: its
  address, its tag, its obligation, its marks (byte two), its place in the text and its
  three fields. These are all the bytes of a record that the kernel reads.
- The records are written **before** the kernel runs, so no cache or mark of the kernel
  is in them. The last line is what the kernel then said: `kernel accepted`, or
  `kernel rejected` with the code and the place.
- A unit that the reader of Lyren rejects has no records. The program writes the error
  and ends with status 1, like the standalone checker.

A zero byte ends the unit. Behind it, stdin can hold changes to the records: on each line
an address and a value, for the byte of a tag, an obligation or the marks, or for the
word of a field. The program makes them before it writes a record and before the kernel
runs. So both checkers can be asked about the same records that no reader makes.

```sh
{ cat unit.lyr; printf '\0'; echo '66140 5'; } | export > changed.rec
```

This is version 0, and it is the arena as it is. It follows the rule of Lyren's
[notes on second checkers](https://github.com/ubugeeei-prod/lyren/blob/main/tests/soundness/sources/small_kernels.md)
to export nothing that can be derived: the export derives nothing at all. It does not
follow the rule to export terms and statements alone, since it also holds the records of
the reader. [docs/export-v1-proposal.md](../docs/export-v1-proposal.md) has the design
and consultation draft for a version 1 format (`lyren export 1`) holding terms and
statements alone.

The reader in [Records.lean](Recheck/Records.lean) fails at each line that it does not
know, at an address out of order and at a line behind the verdict.

## What it checks

First each field that can name a record must name one, in each record, as the kernel
asks. Then it goes through the records in the order of the kernel's chain. For a definition (31) it
checks the value against the type that the declaration states, for an opaque definition
(67) the body against the type, and for a sum (49) the family and each constructor, with
strict positivity. [Term.lean](Recheck/Term.lean) makes terms with indices out of the
records and checks the scope of each variable. [Value.lean](Recheck/Value.lean) computes
and compares, and [Check.lean](Recheck/Check.lean) has the rules.

| Part of the theory | State |
| --- | --- |
| Universes with levels, and functions of levels | checked |
| Functions and pairs, with eta | checked |
| `u32`, `bool`, `nat` and their literals, induction over `bool` | checked |
| `x = y`, `refl`, path induction | checked |
| Paths by points, also with a face, paths over a line of types, dimensions | checked |
| Transport | checked. It computes over functions, pairs, paths and constructors |
| Composition | checked. It computes over functions, pairs, paths, orders and the types of numbers. No rule for equal constructors with inputs |
| Opaque definitions, declarations with two clauses | checked |
| Sums: groups, indices, functions into the sum, constructors, induction | checked |
| Sums and products of numbers, orders, their proofs and refutation, induction over `nat` | checked |
| Function types with a row of effects | checked |
| Glued types, `ua`, sums with paths | no rule, and outside of the first theorem |

With `--claims`, each declaration that checks is followed by what it states, written out
from the records:

```text
$ recheck --claims unit.rec unit.lyr
ok definition id
  id : (∀ (a : type 0) -> (a -> a))
ok definition x
  x : bool
```

This display is checked by nothing. It reads the same records as the checker, but in
code of its own (`Recheck/Show.lean`), and it shows an input without a name as an arrow.

A unit with a part that has no rule is `unsupported`. The checker says nothing about it.
It never says `accepted` in doubt.

## What it does not check

- **Usages and braces.** The theory forgets them, since each only makes the kernel
  reject more. So this checker also computes a transport where the kernel lets it stay
  because of a usage. What the kernel takes for equal is still equal here.
- **The saved calls (32).** The kernel replays each application that the reader
  computed, so that a constant function cannot hide a wrong argument. The value of a
  declaration is a normal form with the type that is stated, with or without them. They
  matter for what the text says, not for consistency. The checker counts them.
- **A record that no declaration reaches**, but for its fields. The kernel checks more
  of each, such as the lists of a dimension.
- **A unit that the reader rejects.** It has no records, and no unit of Lyren's tests
  passes the reader and fails in the kernel. So those tests compare the two checkers on
  what `lyr` accepts alone.

## Changed records

`tools/recheck.sh --mutants N` makes up for the last point. For each unit that both
checkers accept, [mutants.py](mutants.py) picks N changes of one place in the records:
two fields change places, a field names another record or nothing, a tag becomes one
with the same fields, a mark or an obligation flips. The export shows the changed
records to the kernel and writes them for this checker.

`tools/recheck.sh --targeted` runs rule-targeted attacks from [targeted.py](targeted.py)
instead of random edits: it walks records reachable from declarations (`31`, `49`, `67`)
and constructs named single- or multi-record attacks across 49 rule classes (unproven
opaque assumptions, forged opaque self-proofs, negative sum occurrences, constructor
universe overflow, missing/swapped induction methods, invalid order bounds, refutation of
satisfiable orders, swapped path endpoints, forged non-constant faces, out-of-range
projections, lowered universe levels, duplicate/escaped binder keys, etc.), comparing the
kernel against both `recheck` and `recheck --f1`.

The script fails if the kernel accepts what this checker (or `--f1`) rejects. Where the
kernel alone rejects, it finds out why. It takes the saved calls out and asks the kernel
again. It gives the record a tag that this checker does not know, to see whether the
record is read here at all. What is left is listed.

[tests/](tests) holds 22 fixtures (19 F1/core fixtures including 10 rule-targeted
rejections such as `rejected_sum_negative_occurrence.rec`, `rejected_order_does_not_follow.rec`,
`rejected_refuted_order_holds.rec`, and `rejected_proj_index_out_of_range.rec`, plus 3 F2
Glue/HIT fixtures `f2_accepted_circle.rec`, `f2_accepted_ua.rec`, and
`f2_rejected_type_as_value.rec`). The name of each file says what has to become of it.

## Verdicts

The last line of `recheck [--claims] [--f1] [--f2] [--f1-fuel N] RECORDS [TEXT]` is the
verdict, and the status says the same.

| Verdict | Status | Meaning |
| --- | --- | --- |
| `recheck accepted` / `f1 verified` / `f2 verified` | 0 | Each declaration has the type that it states (in `--f1` / `--f2`, proved by `F1.checkUnit` / `F2.checkUnit`) |
| `recheck rejected` / `f1 rejected` / `f2 rejected` | 1 | A declaration breaks a rule |
| `recheck unsupported` / `f1 unsupported` / `f2 unsupported` | 2 | A declaration needs a rule that is not here / is outside F1 or F2 |
| `recheck limit` / `f1 limit` / `f2 limit` | 3 | The steps / fuel of one unit are used up |
| | 4 | The records cannot be read |
