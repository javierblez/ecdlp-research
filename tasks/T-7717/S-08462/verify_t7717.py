#!/usr/bin/env python3
"""T-7717 pure-stdlib deterministic verifier for ECDLP.R981.H1.

Checks, over diverse deterministic acceptance tables A : Fin N x Fin h -> Bool:
  * a_x = # accepting challenges on tape x
  * exact variance-excess identity
      2 * (N * sum_x a_x^2 - (sum_x a_x)^2)
        = sum_x sum_y (a_x - a_y)^2
  * forkPairs = sum_x a_x * (a_x - 1) equals by brute force the cardinality
    of ordered distinct-challenge fork triples {(x,c1,c2) : A x c1, A x c2, c1 != c2}
  * integer splitting bound (totalAcc)^2 <= N * forkPairs + N * totalAcc
  * equality in the bound iff the count profile a is constant across Fin N
  * rational Bellare-Neven single-query bound frk >= acc * (acc - 1/h),
    and rational equality iff a is constant (for N > 0, h > 0)

Profiles include uniform, skewed, sparse, checkerboard, pseudo-random biased,
pseudo-random sparse, and boundary near-constant tables over boundary and
interior (N, h) pairs.  Uses only the Python standard library and prints a
flat timing-free ECDLP_RESULT_JSON object on stdout.
"""
import json
from fractions import Fraction


PAIRS = [
    (1, 1), (1, 8), (1, 64),
    (2, 1), (2, 5), (3, 2),
    (4, 4), (7, 5), (8, 1),
    (8, 8), (13, 7), (16, 16),
    (32, 8), (64, 1), (8, 64), (64, 16),
]


def all_rows(n, h, bit):
    return [[bool(bit)] * h for _ in range(n)]


def linear_skew(n, h):
    rows = []
    for x in range(n):
        lim = (3 * x + 2) % (h + 1)
        rows.append([c < lim for c in range(h)])
    return rows


def saw_skew(n, h):
    rows = []
    for x in range(n):
        lim = x % (h + 1)
        rows.append([c < lim for c in range(h)])
    return rows


def sparse_one(n, h):
    return [[c == 0 and (x % 4 == 0) for c in range(h)] for x in range(n)]


def sparse_band(n, h):
    rows = []
    for x in range(n):
        active = (x % 3 == 0)
        rows.append([active and (c == 0 or c == h - 1) for c in range(h)])
    return rows


def checker(n, h):
    return [[(x + c) % 2 == 0 for c in range(h)] for x in range(n)]


def pseudo_rows(n, h, seed, num, den):
    rows = []
    for x in range(n):
        state = (seed + 0x9E3779B9 * (x + 1)) & 0xFFFFFFFF
        row = []
        for _ in range(h):
            state = (1664525 * state + 1013904223) & 0xFFFFFFFF
            state ^= (state >> 15)
            row.append((state % den) < num)
        rows.append(row)
    return rows


def near_constant(n, h):
    rows = all_rows(n, h, True)
    if h > 1:
        rows[0][h - 1] = False
    return rows


def profiles_for(n, h):
    return [
        ("uniform_all", all_rows(n, h, True)),
        ("uniform_none", all_rows(n, h, False)),
        ("linear_skew", linear_skew(n, h)),
        ("saw_skew", saw_skew(n, h)),
        ("sparse_one", sparse_one(n, h)),
        ("sparse_band", sparse_band(n, h)),
        ("checker", checker(n, h)),
        ("pseudo_biased", pseudo_rows(n, h, 7717, 3, 4)),
        ("pseudo_sparse", pseudo_rows(n, h, 981, 1, 8)),
        ("near_constant", near_constant(n, h)),
    ]


def main():
    tables = 0
    constant_tables = 0
    nonconstant_tables = 0
    variance_failures = 0
    triple_failures = 0
    bound_failures = 0
    equality_failures = 0
    rational_bound_failures = 0
    rational_eq_failures = 0
    triples_total = 0
    max_n = 0
    max_h = 0
    profile_names = set()

    for n, h in PAIRS:
        assert n > 0 and h > 0
        max_n = max(max_n, n)
        max_h = max(max_h, h)
        for name, a_table in profiles_for(n, h):
            assert len(a_table) == n
            assert all(len(row) == h for row in a_table)
            profile_names.add(name)
            tables += 1

            a = [sum(1 for bit in row if bit) for row in a_table]
            total = sum(a)
            sumsq = sum(v * v for v in a)
            fork = sum(v * (v - 1) for v in a)

            # Exact variance-excess identity.
            var_lhs = 2 * (n * sumsq - total * total)
            var_rhs = sum((a[x] - a[y]) ** 2 for x in range(n) for y in range(n))
            if var_lhs != var_rhs:
                variance_failures += 1
            assert var_lhs == var_rhs, (name, n, h, "variance")
            assert var_lhs >= 0

            # Brute-force ordered distinct-challenge fork triple cardinality.
            triple = 0
            for x in range(n):
                row = a_table[x]
                for c1 in range(h):
                    if not row[c1]:
                        continue
                    for c2 in range(h):
                        if c1 != c2 and row[c2]:
                            triple += 1
            triples_total += triple
            if fork != triple:
                triple_failures += 1
            assert fork == triple, (name, n, h, "triple", fork, triple)

            # Integer quantitative splitting bound.
            rhs_bound = n * fork + n * total
            bound_ok = total * total <= rhs_bound
            if not bound_ok:
                bound_failures += 1
            assert bound_ok, (name, n, h, "bound")

            # Equality in the bound iff constant profile.
            is_const = all(v == a[0] for v in a)
            eq_flag = (total * total == rhs_bound)
            if eq_flag != is_const:
                equality_failures += 1
            assert eq_flag == is_const, (name, n, h, "equality", a)

            # Rational Bellare-Neven single-query bound.
            acc = Fraction(total, n * h)
            frk = Fraction(fork, n * h * h)
            rat_rhs = acc * (acc - Fraction(1, h))
            if not (frk >= rat_rhs):
                rational_bound_failures += 1
            assert frk >= rat_rhs, (name, n, h, "rat_bound", acc, frk)
            rat_eq = (frk == rat_rhs)
            if rat_eq != is_const:
                rational_eq_failures += 1
            assert rat_eq == is_const, (name, n, h, "rat_eq", a)

            if is_const:
                constant_tables += 1
            else:
                nonconstant_tables += 1

    ok = (
        variance_failures == 0
        and triple_failures == 0
        and bound_failures == 0
        and equality_failures == 0
        and rational_bound_failures == 0
        and rational_eq_failures == 0
        and constant_tables > 0
        and nonconstant_tables > 0
    )
    result = {
        "ok": ok,
        "task": "T-7717",
        "lean_theorem": "ECDLP.R981.H1",
        "pairs_checked": len(PAIRS),
        "profiles_per_pair": len(profile_names),
        "tables_checked": tables,
        "constant_tables": constant_tables,
        "nonconstant_tables": nonconstant_tables,
        "variance_identity_failures": variance_failures,
        "fork_triple_cardinality_failures": triple_failures,
        "integer_bound_failures": bound_failures,
        "equality_iff_constant_failures": equality_failures,
        "rational_bound_failures": rational_bound_failures,
        "rational_equality_iff_constant_failures": rational_eq_failures,
        "triples_enumerated_total": triples_total,
        "max_N": max_n,
        "max_h": max_h,
        "profile_count": len(profile_names),
        "all_checks_pass": ok,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
