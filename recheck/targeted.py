#!/usr/bin/env python3
"""Rule-targeted mutations of exported Lyren records.

    targeted.py RECORDS [MAX_PER_RULE]

Unlike `mutants.py` (which flips random bytes/fields one spot at a time), this script
walks the records actually reachable from the declarations (31, 49, 67) of a unit and
constructs named attacks that violate specific kernel rules while keeping the rest of
the arena structurally well-formed.

Each output line has the form:

    <rule_name>\t<addr1> <val1> [<addr2> <val2> ...]

where each `<addr> <val>` pair is an edit understood by `//compiler:export` behind the
zero byte separating source text and edits.
"""
from collections import defaultdict
import sys


def load_records(path):
    recs = []
    by_addr = {}
    with open(path) as f:
        for line in f:
            parts = line.split()
            if len(parts) == 8 and all(p.isdigit() for p in parts):
                r = tuple(int(p) for p in parts)
                # (addr, tag, oblig, marks, pos, x, y, z)
                recs.append(r)
                by_addr[r[0]] = r
    return recs, by_addr


def field_addr(addr, idx):
    # idx: 0 -> x (+8), 1 -> y (+12), 2 -> z (+16)
    return addr + 8 + 4 * idx


def walk_term(by_addr, addr, scope, dim_scope, level_scope, visits, depth=0):
    """Collect reachable term records along with an enclosing binder scope (O(|recs|))."""
    if depth > 250 or addr < 3 or addr not in by_addr:
        return
    if addr in visits:
        return
    visits[addr] = (scope, dim_scope, level_scope)
    r = by_addr[addr]
    _, tag, _, _, _, x, y, z = r

    if tag in (11, 17, 12, 46):
        # Binder: x = binder key, y = domain, z = body (or 94 for pirow)
        walk_term(by_addr, y, scope, dim_scope, level_scope, visits, depth + 1)
        is_lvl = tag == 17 or (tag == 12 and y in by_addr and by_addr[y][1] == 4)
        new_scope = scope + (x,)
        new_lvl = level_scope + (x,) if is_lvl else level_scope
        if tag == 11 and z in by_addr and by_addr[z][1] == 94:
            res = by_addr[z]
            walk_term(by_addr, res[5], new_scope, dim_scope, new_lvl, visits, depth + 1)
            row = res[6]
            seen_row = set()
            while row >= 3 and row in by_addr and row not in seen_row:
                seen_row.add(row)
                er = by_addr[row]
                if er[1] != 95:
                    break
                if er[5] >= 3:
                    walk_term(by_addr, er[5], new_scope, dim_scope, new_lvl, visits, depth + 1)
                row = er[6]
        else:
            walk_term(by_addr, z, new_scope, dim_scope, new_lvl, visits, depth + 1)
    elif tag == 64:
        # plam: x = dim key, y = face, z = body
        walk_dim(by_addr, y, scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, z, scope + (x,), dim_scope + (x,), level_scope, visits, depth + 1)
    elif tag == 76:
        # tr: x = line (64), y = face, z = base
        walk_dim(by_addr, y, scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, z, scope, dim_scope, level_scope, visits, depth + 1)
        if x in by_addr and by_addr[x][1] == 64:
            line = by_addr[x]
            walk_term(by_addr, line[7], scope + (line[5],), dim_scope + (line[5],), level_scope, visits, depth + 1)
    elif tag == 77:
        # comp: x = type, y = tube (78), z = base
        walk_term(by_addr, x, scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, z, scope, dim_scope, level_scope, visits, depth + 1)
        if y in by_addr and by_addr[y][1] == 78:
            tube = by_addr[y]
            tkey = tube[5]
            side = tube[7]
            seen_s = set()
            while side >= 3 and side in by_addr and side not in seen_s:
                seen_s.add(side)
                sr = by_addr[side]
                if sr[1] != 61:
                    break
                walk_dim(by_addr, sr[5], scope, dim_scope, level_scope, visits, depth + 1)
                walk_term(by_addr, sr[6], scope + (tkey,), dim_scope + (tkey,), level_scope, visits, depth + 1)
                side = sr[7]
    elif tag == 65:
        # papp: x = path, y = ends (66), z = dim
        walk_term(by_addr, x, scope, dim_scope, level_scope, visits, depth + 1)
        if y in by_addr and by_addr[y][1] == 66:
            er = by_addr[y]
            walk_term(by_addr, er[5], scope, dim_scope, level_scope, visits, depth + 1)
            walk_term(by_addr, er[6], scope, dim_scope, level_scope, visits, depth + 1)
        walk_dim(by_addr, z, scope, dim_scope, level_scope, visits, depth + 1)
    elif tag in (10, 69, 70, 72, 73, 74, 75):
        walk_term(by_addr, x, scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, y, scope, dim_scope, level_scope, visits, depth + 1)
    elif tag in (36, 39, 47, 68):
        walk_term(by_addr, x, scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, y, scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, z, scope, dim_scope, level_scope, visits, depth + 1)
    elif tag in (3, 15, 16, 48):
        walk_term(by_addr, x, scope, dim_scope, level_scope, visits, depth + 1)
        if tag == 16:
            walk_term(by_addr, y, scope, dim_scope, level_scope, visits, depth + 1)
    elif tag in (71, 79):
        # natrec / cases: x = motive, y = link (53) of branches, z = target
        walk_term(by_addr, x, scope, dim_scope, level_scope, visits, depth + 1)
        if y in by_addr and by_addr[y][1] == 53:
            lr = by_addr[y]
            walk_term(by_addr, lr[5], scope, dim_scope, level_scope, visits, depth + 1)
            walk_term(by_addr, lr[6], scope, dim_scope, level_scope, visits, depth + 1)
        walk_term(by_addr, z, scope, dim_scope, level_scope, visits, depth + 1)
    elif tag == 51:
        # ind: x = motives (53 list), y = methods (53 list), z = target
        walk_term(by_addr, z, scope, dim_scope, level_scope, visits, depth + 1)
        m = x
        seen_m = set()
        while m >= 3 and m in by_addr and m not in seen_m:
            seen_m.add(m)
            mr = by_addr[m]
            if mr[1] != 53:
                break
            walk_term(by_addr, mr[5], scope, dim_scope, level_scope, visits, depth + 1)
            m = mr[6]
        m = y
        seen_m = set()
        while m >= 3 and m in by_addr and m not in seen_m:
            seen_m.add(m)
            mr = by_addr[m]
            if mr[1] != 53:
                break
            walk_term(by_addr, mr[5], scope, dim_scope, level_scope, visits, depth + 1)
            m = mr[6]


def walk_dim(by_addr, addr, scope, dim_scope, level_scope, visits, depth):
    if depth > 250 or addr < 3 or addr not in by_addr or addr in visits:
        return
    r = by_addr[addr]
    if r[1] != 55:
        return
    visits[addr] = (scope, dim_scope, level_scope)
    walk_dim(by_addr, r[6], scope, dim_scope, level_scope, visits, depth + 1)


def collect_reachable(recs, by_addr):
    """Collect all term nodes reachable from 31 (def), 67 (opaque), 49 (sum) declarations."""
    visits = {}
    decls_31 = []
    decls_67 = []
    decls_49 = []
    for r in recs:
        addr, tag, _, _, _, x, y, z = r
        if tag == 31:
            decls_31.append(r)
            if y in by_addr and by_addr[y][1] == 19:
                entry = by_addr[y]
                claim = by_addr.get(entry[6])
                if claim and claim[1] == 29:
                    arms = by_addr.get(entry[5])
                    if arms and arms[1] == 28:
                        for arm_addr, sig_addr in ((arms[5], claim[5]), (arms[6], claim[6])):
                            arm = by_addr.get(arm_addr)
                            if arm and arm[1] == 19:
                                walk_term(by_addr, arm[5], (), (), (), visits)
                            walk_term(by_addr, sig_addr, (), (), (), visits)
                else:
                    walk_term(by_addr, entry[5], (), (), (), visits)
                    walk_term(by_addr, entry[6], (), (), (), visits)
        elif tag == 67:
            decls_67.append(r)
            walk_term(by_addr, x, (), (), (), visits)
            walk_term(by_addr, y, (), (), (), visits)
        elif tag == 49:
            decls_49.append(r)
            walk_term(by_addr, x, (), (), (), visits)
            c = y
            seen_c = set()
            while c >= 3 and c in by_addr and c not in seen_c:
                seen_c.add(c)
                cr = by_addr[c]
                if cr[1] != 50:
                    break
                walk_term(by_addr, cr[6], (), (), (), visits)
                c = cr[7]
    return visits, decls_31, decls_67, decls_49


def generate_attacks(recs, by_addr, max_per_rule=2):
    visits, decls_31, decls_67, decls_49 = collect_reachable(recs, by_addr)
    # Deterministic order by record address
    ordered_visits = [
        (addr, sc, dsc, lsc)
        for addr, (sc, dsc, lsc) in sorted(visits.items())
    ]

    # Useful pools from the arena
    prim_types = {}
    for r in recs:
        if r[1] in (5, 6, 34) and r[1] not in prim_types:
            prim_types[r[1]] = r[0]
    nat_addr = prim_types.get(34)
    u32_addr = prim_types.get(5)
    bool_addr = prim_types.get(6)
    all_binder_keys = sorted({
        r[5] for r in recs
        if r[1] in (11, 12, 17, 46, 64) and r[5] in by_addr and by_addr[r[5]][1] == 1 and by_addr[r[5]][5] == 0
    })
    lam_addrs = [r[0] for r in recs if r[1] == 12]
    univ0_addrs = [
        r[0] for r in recs
        if r[1] == 3 and r[5] in by_addr and by_addr[r[5]][1] == 15
        and by_addr[r[5]][5] == 0 and by_addr[r[5]][6] == 0
    ]
    dim_records_by_scope = defaultdict(list)
    for addr, scope, dim_scope, _ in ordered_visits:
        r = by_addr[addr]
        if r[1] == 55 and r[5] >= 3:
            # Non-empty face cell; check which dim vars it references
            atom = r[5]
            atoms_ok = True
            needed = set()
            seen_a = set()
            while atom >= 3 and atom in by_addr and atom not in seen_a:
                seen_a.add(atom)
                ar = by_addr[atom]
                if ar[1] != 54:
                    atoms_ok = False
                    break
                needed.add(ar[5])
                atom = ar[7]
            if atoms_ok and needed:
                dim_records_by_scope[frozenset(needed)].append(addr)

    emitted_per_rule = defaultdict(int)
    seen_edits = set()
    results = []

    def emit(rule, *pairs):
        if emitted_per_rule[rule] >= max_per_rule:
            return
        flat = tuple(pairs)
        if not flat or flat in seen_edits:
            return
        # Sanity: no no-op edits
        changed = False
        for i in range(0, len(flat), 2):
            at, val = flat[i], flat[i + 1]
            base = at - (at % 20)
            off = at % 20
            if base not in by_addr:
                return
            rec = by_addr[base]
            old = (
                rec[1] if off == 0 else
                rec[2] if off == 1 else
                rec[3] if off == 2 else
                rec[4] if off == 4 else
                rec[5] if off == 8 else
                rec[6] if off == 12 else
                rec[7] if off == 16 else None
            )
            if old is None:
                return
            if old != val:
                changed = True
        if not changed:
            return
        seen_edits.add(flat)
        emitted_per_rule[rule] += 1
        results.append((rule, flat))

    # --- Category A: Definitions, Opaque Seals & Obligations ---
    for r in decls_67:
        addr, _, _, _, _, x, y, _ = r
        if x != 0:
            # Turn a proved opaque theorem into an unproven axiom/assumption
            emit("opaque_drop_body", field_addr(addr, 0), 0)
            # Forge verified mark (marks=1) and self-reference body (circular opaque proof)
            emit("opaque_forge_self_proof", addr + 2, 1, field_addr(addr, 0), addr)
        # Clear obligation byte on opaque declaration
        emit("obligation_clear", addr + 1, 0)

    # Forward reference: use a later opaque seal inside an earlier definition's body
    if decls_67 and decls_31:
        later_opaque = decls_67[-1][0]
        for r in decls_31:
            if r[0] < later_opaque and r[6] in by_addr and by_addr[r[6]][1] == 19:
                entry = by_addr[r[6]]
                claim = by_addr.get(entry[6])
                if claim and claim[1] not in (4, 29):
                    emit("opaque_use_before_defined", field_addr(entry[0], 0), later_opaque)

    for r in decls_31:
        addr, _, _, _, _, _, y, _ = r
        emit("obligation_clear", addr + 1, 0)
        if y not in by_addr or by_addr[y][1] != 19:
            continue
        entry = by_addr[y]
        claim = by_addr.get(entry[6])
        if not claim:
            continue
        if claim[1] == 29:
            # Two-clause overloaded declaration
            emit("split_same_arm_sig", field_addr(claim[0], 1), claim[5])
            emit("split_wrong_shared_count", field_addr(claim[0], 2), claim[7] + 1)
        elif claim[1] != 4:
            # Swap value and type on a definition
            if entry[5] != entry[6]:
                emit(
                    "decl_swap_val_type",
                    field_addr(entry[0], 0), entry[6],
                    field_addr(entry[0], 1), entry[5],
                )
            # Replace value with a mismatched primitive literal/type
            if claim[1] == 6 and u32_addr:
                emit("decl_wrong_value", field_addr(entry[0], 0), u32_addr)
            elif claim[1] == 5 and bool_addr:
                emit("decl_wrong_value", field_addr(entry[0], 0), bool_addr)

    # --- Category D: Sums, Strict Positivity, Universes & Constructors ---
    sum_addrs = [r[0] for r in decls_49]
    for r in decls_49:
        addr, _, _, marks, _, fam_addr, ctors_addr, _ = r
        emit("obligation_clear", addr + 1, 0)
        # Parameter count tampering
        emit("sum_param_count_bump", addr + 2, marks + 1)
        if marks > 0:
            emit("sum_param_count_drop", addr + 2, marks - 1)
        # Family mentions its own sum (self-referential family)
        if fam_addr in by_addr and by_addr[fam_addr][1] == 11:
            emit("sum_self_in_family", field_addr(fam_addr, 1), addr)

        # Inspect constructors of this sum
        c = ctors_addr
        seen_c = set()
        ctors = []
        while c >= 3 and c in by_addr and c not in seen_c:
            seen_c.add(c)
            cr = by_addr[c]
            if cr[1] != 50:
                break
            ctors.append(cr)
            c = cr[7]

        for cr in ctors:
            caddr, _, _, _, _, owner, cty_addr, _ = cr
            # Point constructor owner to a different sum
            for other_sum in sum_addrs:
                if other_sum != owner:
                    emit("sum_ctor_wrong_owner", field_addr(caddr, 0), other_sum)
                    break

            # Peel `marks` parameters to reach constructor inputs
            cur = cty_addr
            peeled = 0
            while peeled < marks and cur in by_addr and by_addr[cur][1] in (11, 17):
                cur = by_addr[cur][7]
                peeled += 1
            if peeled < marks:
                continue

            # Walk constructor input arrows
            inp = cur
            seen_i = set()
            while inp in by_addr and by_addr[inp][1] == 11 and inp not in seen_i:
                seen_i.add(inp)
                ir = by_addr[inp]
                dom = by_addr.get(ir[6])
                if dom:
                    # 1. Negative occurrence: if input domain is a function `A -> B`, put sum `owner` in `A`
                    if dom[1] == 11:
                        emit("sum_negative_occurrence", field_addr(dom[0], 1), owner)
                    # 2. Universe overflow: if sum is in type 0 and we have a `type 0` record,
                    #    put `type 0` (which has type `type 1`) as a constructor input!
                    if univ0_addrs and dom[1] != 3:
                        emit("sum_ctor_universe_overflow", field_addr(ir[0], 1), univ0_addrs[0])
                inp = ir[7]

            # Final return type of constructor: swap to a wrong type (e.g. bool/u32/nat/other sum)
            if inp in by_addr:
                # Find the arrow whose codomain is `inp`, or `caddr.y` directly
                wrong_ret = next((s for s in sum_addrs if s != owner), None) or bool_addr or u32_addr or nat_addr
                if wrong_ret and wrong_ret != inp:
                    if cur == inp and marks == 0:
                        emit("sum_ctor_wrong_result", field_addr(caddr, 1), wrong_ret)
                    else:
                        # Find parent arrow pointing to `inp`
                        p = cty_addr
                        seen_p = set()
                        while p in by_addr and by_addr[p][1] in (11, 17) and p not in seen_p:
                            seen_p.add(p)
                            if by_addr[p][7] == inp:
                                emit("sum_ctor_wrong_result", field_addr(p, 2), wrong_ret)
                                break
                            p = by_addr[p][7]

    # --- Category B, C, E, F: Reachable Term-level Rule Attacks ---
    for addr, scope, dim_scope, level_scope in ordered_visits:
        r = by_addr[addr]
        _, tag, _, _, _, x, y, z = r

        # B. Universe / level attacks
        if tag == 3 and x in by_addr:
            lr = by_addr[x]
            if lr[1] == 15 and lr[5] == 0 and lr[6] > 0 and lr[6] < 1000000000:
                emit("univ_lower_level", field_addr(lr[0], 1), lr[6] - 1)
        elif tag == 15:
            if x != 0:
                # Point a level variable to a non-level binder in scope
                term_binders = [k for k in scope if k not in level_scope and k not in dim_scope]
                if term_binders:
                    emit("level_var_to_term_binder", field_addr(addr, 0), term_binders[-1])
                # Or to an out-of-scope key
                outside = [k for k in all_binder_keys if k not in scope]
                if outside:
                    emit("level_unbound_var", field_addr(addr, 0), outside[0])
            else:
                outside = [k for k in all_binder_keys if k not in scope]
                if outside:
                    emit("level_unbound_var", field_addr(addr, 0), outside[0])

        # C. Binder / scope / beta attacks
        if tag in (11, 12, 17, 46, 64) and scope:
            # Reuse an enclosing binder key (duplicate binder key)
            if scope[-1] != x:
                emit("binder_reuse_key", field_addr(addr, 0), scope[-1])
        if tag == 12:
            # Lambda domain mismatch
            dom = by_addr.get(y)
            if dom and dom[1] in (5, 6, 34):
                alt = next((a for t, a in prim_types.items() if t != dom[1]), None)
                if alt:
                    emit("lam_wrong_domain", field_addr(addr, 1), alt)
        if tag == 10:
            # Unreduced beta-redex (app headed by lam)
            if lam_addrs and x in by_addr and by_addr[x][1] != 12:
                emit("app_unreduced_beta", field_addr(addr, 0), lam_addrs[0])
            # Variable out of scope in argument
            if y in by_addr and by_addr[y][1] == 1 and y in scope:
                outside = [k for k in all_binder_keys if k not in scope]
                if outside:
                    emit("var_escape_scope", field_addr(addr, 1), outside[0])
                if level_scope:
                    emit("level_used_as_term", field_addr(addr, 1), level_scope[-1])
                if dim_scope:
                    emit("dim_used_as_term", field_addr(addr, 1), dim_scope[-1])

        # D (elim). Inductive elimination attacks
        if tag == 51:
            # Drop all methods or drop second method
            if y >= 3 and y in by_addr and by_addr[y][1] == 53:
                m1 = by_addr[y]
                if m1[6] >= 3 and m1[6] in by_addr and by_addr[m1[6]][1] == 53:
                    m2 = by_addr[m1[6]]
                    emit("ind_drop_method", field_addr(m1[0], 1), 0)
                    if m1[5] != m2[5]:
                        emit(
                            "ind_swap_methods",
                            field_addr(m1[0], 0), m2[5],
                            field_addr(m2[0], 0), m1[5],
                        )
                else:
                    emit("ind_drop_method", field_addr(addr, 1), 0)
            # Point motive to a wrong sum
            if x >= 3 and x in by_addr and by_addr[x][1] == 53 and len(sum_addrs) >= 2:
                mot = by_addr[x]
                other_sum = next((s for s in sum_addrs if s != mot[7]), None)
                if other_sum:
                    emit("ind_wrong_motive_sum", field_addr(mot[0], 2), other_sum)

        # E. Numbers & Order Proof attacks (Lyren-specific rules)
        if tag == 68:
            # sumterm: x = prod, y = coeff numeral (2), z = rest
            if y in by_addr and by_addr[y][1] == 2 and nat_addr:
                emit("sumterm_non_numeral_coeff", field_addr(addr, 1), nat_addr)
        if tag == 2:
            if y == 0 and nat_addr:
                emit("u32_mark_as_nat", field_addr(addr, 1), nat_addr)
            elif y >= 3 and y in by_addr and by_addr[y][1] == 34:
                emit("nat_drop_mark", field_addr(addr, 1), 0)
        if tag == 72:
            # bound: x = order (70), y = given proof or 0
            if y != 0:
                emit("bound_drop_given", field_addr(addr, 1), 0)
            ord_r = by_addr.get(x)
            if ord_r and ord_r[1] == 70:
                if ord_r[5] != ord_r[6]:
                    emit(
                        "order_flip_sides",
                        field_addr(ord_r[0], 0), ord_r[6],
                        field_addr(ord_r[0], 1), ord_r[5],
                    )
                lhs = by_addr.get(ord_r[5])
                if lhs and lhs[1] == 2 and lhs[5] < 999999999:
                    emit("order_bump_lhs", field_addr(lhs[0], 0), lhs[5] + 1)
                rhs = by_addr.get(ord_r[6])
                if rhs and rhs[1] == 2 and rhs[5] > 0 and rhs[5] < 1000000000:
                    emit("order_drop_rhs", field_addr(rhs[0], 0), rhs[5] - 1)
        if tag == 75:
            # refuted: x = motive, y = proof of impossible order.
            # Flip all reachable order (70) records in the unit together so that
            # surrounding signatures/motives stay well-typed and only `refuted` fails.
            order_addrs = sorted({
                a for a, _, _, _ in ordered_visits
                if by_addr[a][1] == 70 and by_addr[a][5] != by_addr[a][6]
            })
            if order_addrs:
                pairs = []
                for oa in order_addrs:
                    or_r = by_addr[oa]
                    pairs.extend([field_addr(oa, 0), or_r[6], field_addr(oa, 1), or_r[5]])
                emit("refuted_flip_order", *pairs)
        if tag == 71:
            # natrec: y = link (53) with x = zero, y = step
            lr = by_addr.get(y)
            if lr and lr[1] == 53 and lr[5] != lr[6]:
                emit(
                    "natrec_swap_methods",
                    field_addr(lr[0], 0), lr[6],
                    field_addr(lr[0], 1), lr[5],
                )

        # F. Paths, Cubical, Pairs, Bool, Effects
        if tag == 36:
            if z != 0:
                if y != z:
                    emit(
                        "path_swap_ends",
                        field_addr(addr, 1), z,
                        field_addr(addr, 2), y,
                    )
                if x != 0:
                    emit("path_drop_end", field_addr(addr, 2), 0)
        if tag == 64 and y == 0 and dim_scope:
            # Attach an in-scope non-empty face to a plam so verify_constant runs
            ds = frozenset(dim_scope)
            for needed, dim_addrs in dim_records_by_scope.items():
                if needed.issubset(ds):
                    emit("plam_forge_face", field_addr(addr, 1), dim_addrs[0])
                    break
        if tag == 76 and y == 0 and dim_scope:
            ds = frozenset(dim_scope)
            for needed, dim_addrs in dim_records_by_scope.items():
                if needed.issubset(ds):
                    emit("tr_forge_face", field_addr(addr, 1), dim_addrs[0])
                    break
        if tag == 65:
            # papp: x = path, y = ends (66), z = dim
            er = by_addr.get(y)
            if er and er[1] == 66 and er[5] != er[6]:
                emit(
                    "papp_swap_ends",
                    field_addr(er[0], 0), er[6],
                    field_addr(er[0], 1), er[5],
                )
            if z != 0:
                emit("papp_zero_dim", field_addr(addr, 2), 0)
        if tag == 77:
            # comp: x = type, y = tube (78), z = base
            if scope:
                alt = next((k for k in scope if k not in dim_scope and k not in level_scope and k != z), None)
                if alt:
                    emit("comp_swap_base", field_addr(addr, 2), alt)
        if tag == 48:
            # proj: y = 0 or 1
            emit("proj_flip_index", field_addr(addr, 1), 1 if y == 0 else 0)
            emit("proj_oob_index", field_addr(addr, 1), 2)
        if tag == 79:
            lr = by_addr.get(y)
            if lr and lr[1] == 53 and lr[5] != lr[6]:
                emit(
                    "cases_swap_branches",
                    field_addr(lr[0], 0), lr[6],
                    field_addr(lr[0], 1), lr[5],
                )
        if tag == 55 and x >= 3 and x in by_addr and by_addr[x][1] == 54:
            # Dimension atom polarity outside {0, 1}
            emit("dim_atom_bad_polarity", field_addr(x, 1), 2)
        if tag == 11 and z in by_addr and by_addr[z][1] == 94:
            res = by_addr[z]
            if res[6] != 0:
                emit("effect_row_drop", field_addr(res[0], 1), 0)
                er = by_addr.get(res[6])
                if er and er[1] == 95 and er[7] in by_addr and by_addr[er[7]][1] == 2:
                    emit("effect_row_bad_code", field_addr(er[7], 0), 99)

    return results


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: targeted.py RECORDS [MAX_PER_RULE]")
    path = sys.argv[1]
    max_per_rule = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    recs, by_addr = load_records(path)
    for rule, flat in generate_attacks(recs, by_addr, max_per_rule):
        print(f"{rule}\t" + " ".join(str(n) for n in flat))


if __name__ == "__main__":
    main()
