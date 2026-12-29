#!/usr/bin/env python3
"""Changes to the records of a unit, for tools/recheck.sh --mutants.

    mutants.py RECORDS COUNT SEED

RECORDS is what the export of Lyren writes. Each line of the output is one change that
the export takes behind the text: the address of a byte or of a field, and its new value.
The changes go to the records that hold terms, entries and declarations. Most of them
break a rule, and some do not: that is for the two checkers to say.
"""
import random
import sys

# The tags of terms, and of the records that carry them to a declaration.
TERMS = {2, 3, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 34, 36, 39, 46, 47, 48, 51, 53, 64,
         65, 66, 79}
CARRIERS = {19, 31, 49, 50, 67}
# A tag and one that has the same fields with another meaning.
OTHER = {7: 8, 8: 7, 5: 6, 6: 5, 34: 5, 11: 12, 12: 11, 46: 11, 47: 10, 10: 47,
         3: 15, 36: 47, 64: 12, 17: 11}


def main():
    path, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    records = []
    for line in open(path):
        parts = line.split()
        if len(parts) == 8 and all(p.isdigit() for p in parts):
            records.append([int(p) for p in parts])
    rng = random.Random(seed)
    targets = [r for r in records if r[1] in TERMS | CARRIERS]
    places = [r[0] for r in records if r[1] in TERMS | {1}]
    if not targets or not places:
        return
    seen = set()
    for _ in range(count * 20):
        if len(seen) == count:
            break
        r = rng.choice(targets)
        kind = rng.choice(["swap", "point", "point", "zero", "tag", "more", "byte"])
        field = rng.choice([0, 1, 2])
        at, old = r[0] + 8 + 4 * field, r[5 + field]
        if kind == "swap":
            other = rng.choice([f for f in [0, 1, 2] if f != field])
            change = (at, r[5 + other], r[0] + 8 + 4 * other, old)
        elif kind == "point":
            change = (at, rng.choice(places))
        elif kind == "zero":
            change = (at, 0)
        elif kind == "more":
            change = (at, old + 1)
        elif kind == "tag":
            if r[1] not in OTHER:
                continue
            at, old = r[0], r[1]
            change = (at, OTHER[r[1]])
        else:
            byte = rng.choice([1, 2])
            at, old = r[0] + byte, r[1 + byte]
            change = (at, 0 if old else 1)
        if change[1] == old or change in seen:
            continue
        seen.add(change)
        print(" ".join(str(n) for n in change))


main()
