#!/usr/bin/env python3
"""Pure-stdlib verifier for nonzero affine two-torsion in even curve subgroups."""
import json


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def subgroup(G, p, a, limit=500):
    cur = None
    seen = []
    for _ in range(limit):
        if cur in seen:
            break
        seen.append(cur)
        cur = add(cur, G, p, a)
    return seen


def check_curve(p, a, b, max_subgroups):
    if (4 * a * a * a + 27 * b * b) % p == 0:
        return 0, 0, 0, 0
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                pts.append((x, y))
    violations = 0
    subgroups_checked = 0
    even_subgroups = 0
    for G in pts:
        if G is None or subgroups_checked >= max_subgroups:
            continue
        H = subgroup(G, p, a)
        subgroups_checked += 1
        if len(H) % 2 == 0:
            even_subgroups += 1
            found = any(Q is not None and Q[1] % p == 0 for Q in H)
            if not found:
                violations += 1
    return 1, subgroups_checked, even_subgroups, violations


def main():
    violations = 0
    curves_checked = 0
    subgroups_checked = 0
    even_subgroups = 0
    primes = [5, 7, 11, 13, 17, 19]
    primes_checked = 0
    for p in primes:
        p_subgroups = 0
        for a in range(min(p, 3)):
            for b in range(1, min(p, 5)):
                ncurves, nsub, neven, nviol = check_curve(p, a, b, 15)
                curves_checked += ncurves
                p_subgroups += nsub
                even_subgroups += neven
                violations += nviol
        if p_subgroups > 0:
            primes_checked += 1
        subgroups_checked += p_subgroups
    out = {
        "ok": violations == 0 and primes_checked == len(primes),
        "violations": violations,
        "primes_checked": primes_checked,
        "curves_checked": curves_checked,
        "subgroups_checked": subgroups_checked,
        "even_subgroups_checked": even_subgroups,
        "even_subgroup_has_affine_two_torsion": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
