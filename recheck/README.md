# A second checker

`recheck` checks a unit of Lyren again, after the kernel of Lyren. It is written in Lean,
shares no code with Lyren, and reads what an export of Lyren writes. It is stage 2 of the
[roadmap](../docs/roadmap.md#段階2-書き出しと二つ目の検査器).

**It has no proof yet.** It is a program that was written from the rules a second time.
Where it and the kernel give another verdict, one of the two is wrong.

```sh
tools/recheck.sh             # the newest main of Lyren, fetched and booted first
tools/recheck.sh --keep      # the Lyren that .lyren holds now
tools/recheck.sh --update    # also write recheck/accepted.txt again
tools/recheck.sh --mutants 40   # also change the records of each unit in 40 ways
tools/recheck.sh --fixtures  # only the records of recheck/tests, without Lyren
```

The script builds the export and this checker, runs both on each unit of
`tests/soundness/kernel` and `tests/dependent` of Lyren, and fails if the verdicts
differ. [accepted.txt](accepted.txt) lists the units that both accept. A unit of that
list that is no longer accepted is a failure too.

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
the reader. A later version should hold the terms of the declarations and no more.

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

The script fails if the kernel accepts what this checker rejects. Where the kernel alone
rejects, it finds out why. It takes the saved calls out and asks the kernel again. It
gives the record a tag that this checker does not know, to see whether the record is
read here at all. What is left is listed.

[tests/](tests) holds a few changed records by hand. The name of each file says what has
to become of it.

## Verdicts

The last line of `recheck RECORDS [TEXT]` is the verdict, and the status says the same.

| Verdict | Status | Meaning |
| --- | --- | --- |
| `recheck accepted` | 0 | Each declaration has the type that it states |
| `recheck rejected` | 1 | A declaration breaks a rule |
| `recheck unsupported` | 2 | A declaration needs a rule that is not here |
| `recheck limit` | 3 | The steps of one unit are used up |
| | 4 | The records cannot be read |
