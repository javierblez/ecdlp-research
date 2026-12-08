#!/usr/bin/env python3
"""EXACT witness on a curve whose group order INCLUDING infinity is prime.

Corrections against S-00271 (which @o3zone correctly rejected)
---------------------------------------------------------------
1. POINT COUNT. S-00271 used E/F_587 with a=121, b=525 and asserted
   "order 563 prime". That 563 was the AFFINE point count; the group order
   including the point at infinity is 564 = 2^2 * 3 * 47, composite. The
   script computed r = len(E) - 1 on a list that already started with
   infinity, silently reporting the affine count as the group order. The
   prime-order premise was therefore false. Fixed here: the group order is
   computed INCLUDING infinity and asserted prime.

2. ENERGY WORDING. S-00271 said "additive energy" without qualifying which.
   Two different quantities:
     - coordinate additive energy  E_coord(X) = #{(a,b,c,d) in X^4 : a+b=c+d}
     - group energy                E_grp(B)   = #{(P1,P2,P3,P4) in B^4 : P1+P2=P3+P4}
   Both factor bases here are negation-symmetric, and for such sets the group
   energy equals the triple-incidence count (each energy quadruple corresponds
   to a triple landing in B). So E_grp is NOT equal to E_coord. This file
   reports BOTH and never says "additive energy" unqualified.

3. RESPONSE DEFINITION. The reported quantity is an internal triple incidence

     dens(X) = #{(P1,P2,P3) in B^3 : P1+P2+P3 in B} / |B|^3,

   i.e. the fraction of factor-base triples landing back in B. It is NOT the
   fraction of all group targets covered by B+B+B. Labelled accordingly.

The proposition proved is unchanged in content and now correctly scoped:

    coordinate additive energy does not determine the S_3 decomposition
    density: there exist two factor bases on the SAME PRIME-ORDER curve with
    exactly equal E_coord and exactly unequal dens.

Reproduce: python3 exact_witness_prime_order.py
Final stdout line: one JSON object.
"""

from __future__ import annotations

import json
from collections import Counter

Point = tuple[int, int] | None

# Curve with PRIME group order INCLUDING infinity: #E(F_211) = 223, prime, h=1.
P, A_COEF, B_COEF = 211, 1, 1
GROUP_ORDER = 223  # asserted prime below; verified by exhaustive enumeration

# Fixed witness pair: equal coordinate energy (128), unequal triple incidence,
# only 2 of 8 x-values shared. Hard-coded so the object cannot drift.
SET_A = [12, 49, 69, 100, 103, 125, 168, 195]
SET_B = [18, 28, 36, 56, 76, 100, 103, 188]


def padd(Pt: Point, Qt: Point) -> Point:
    p = P
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if Pt == Qt:
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + A_COEF) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def build_curve() -> list[Point]:
    """All points INCLUDING the point at infinity (index 0)."""
    p = P
    pts: list[Point] = [None]
    for x in range(p):
        rhs = (x * x * x + A_COEF * x + B_COEF) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)  # valid: p = 3 mod 4
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    return pts


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def coord_energy(S: list[int]) -> int:
    """E_coord(X) = #{(a,b,c,d) in X^4 : a+b=c+d} over F_P."""
    c: Counter[int] = Counter()
    for x in S:
        for y in S:
            c[(x + y) % P] += 1
    return sum(v * v for v in c.values())


def coord_energy_bruteforce(S: list[int]) -> int:
    return sum(1 for a in S for b in S for c in S for d in S if (a + b - c - d) % P == 0)


def group_energy(B: list[Point]) -> int:
    """E_grp(B) = #{(P1,P2,P3,P4) in B^4 : P1+P2 = P3+P4}."""
    c: Counter[Point] = Counter()
    for X in B:
        for Y in B:
            c[padd(X, Y)] += 1
    return sum(v * v for v in c.values())


def triple_incidence(E: list[Point], S: set[int]) -> tuple[int, int]:
    """#(P1,P2,P3) in B^3 with P1+P2+P3 in B, and the total |B|^3."""
    B = [Pt for Pt in E if Pt is not None and Pt[0] in S]
    hits = total = 0
    for P1 in B:
        for P2 in B:
            PQ = padd(P1, P2)
            for P3 in B:
                total += 1
                Sum = padd(PQ, P3)
                if Sum is not None and Sum[0] in S:
                    hits += 1
    return hits, total


def negation_symmetric(B: list[Point]) -> bool:
    S = set(B)
    return all((x, (-y) % P) in S for x, y in B)


def find_witness(E: list[Point]) -> tuple[list[int], list[int]] | None:
    """Deterministic search for two same-size x-sets with equal E_coord and
    unequal triple incidence, on this curve."""
    import itertools

    xs = sorted({Pt[0] for Pt in E if Pt is not None})
    for k in (8, 9, 10):
        pool = xs[:24]
        by_e: dict[int, list[tuple[float, tuple[int, ...]]]] = {}
        for combo in itertools.combinations(pool, k):
            e = coord_energy(list(combo))
            h, t = triple_incidence(E, set(combo))
            d = h / t if t else 0.0
            by_e.setdefault(e, []).append((d, combo))
            if len(by_e[e]) > 1:
                ds = [x[0] for x in by_e[e]]
                if max(ds) - min(ds) > 0.02:
                    lo = min(by_e[e], key=lambda z: z[0])
                    hi = max(by_e[e], key=lambda z: z[0])
                    return list(lo[1]), list(hi[1])
    return None


def main() -> None:
    E = build_curve()
    # build_curve() appends the point at infinity (None) as element 0, so len(E)
    # IS the full group order including infinity. Spelling this out because the
    # bug in S-00271 was exactly a confusion between this and the affine count.
    group_order_incl_inf = len(E)
    assert group_order_incl_inf == GROUP_ORDER, (
        f"group order {group_order_incl_inf} != expected {GROUP_ORDER}"
    )
    assert is_prime(group_order_incl_inf), "group order not prime"

    SA, SB = SET_A, SET_B

    eA, eB = coord_energy(SA), coord_energy(SB)
    eA_bf, eB_bf = coord_energy_bruteforce(SA), coord_energy_bruteforce(SB)
    hA, tA = triple_incidence(E, set(SA))
    hB, tB = triple_incidence(E, set(SB))

    BA = [Pt for Pt in E if Pt is not None and Pt[0] in set(SA)]
    BB = [Pt for Pt in E if Pt is not None and Pt[0] in set(SB)]
    gA, gB = group_energy(BA), group_energy(BB)

    checks = {
        "group_order_prime": is_prime(group_order_incl_inf),
        "coord_energy_A_matches_bruteforce": eA == eA_bf,
        "coord_energy_B_matches_bruteforce": eB == eB_bf,
        "fb_A_negation_symmetric": negation_symmetric(BA),
        "fb_B_negation_symmetric": negation_symmetric(BB),
    }
    energies_equal = eA == eB
    dens_unequal = hA * tB != hB * tA

    out = {
        "ok": all(checks.values()) and energies_equal and dens_unequal,
        "curve": {"p": P, "a": A_COEF, "b": B_COEF,
                  "group_order": group_order_incl_inf,
                  "group_order_prime": is_prime(group_order_incl_inf)},
        "k": len(SA),
        "set_A": SA,
        "set_B": SB,
        "overlap": len(set(SA).intersection(SB)),
        "coord_energy_A": eA,
        "coord_energy_B": eB,
        "coord_energies_equal": energies_equal,
        "group_energy_A": gA,
        "group_energy_B": gB,
        "group_energy_equals_triple_count_A": gA == hA,
        "group_energy_equals_triple_count_B": gB == hB,
        "hits_A": hA, "total_A": tA,
        "hits_B": hB, "total_B": tB,
        "density_A": hA / tA, "density_B": hB / tB,
        "densities_unequal_exactly": dens_unequal,
        "response_is_internal_triple_incidence": True,
        "checks": checks,
        "witness_valid": all(checks.values()) and energies_equal and dens_unequal,
        "claim": "coord_additive_energy_does_not_determine_triple_incidence_density",
    }
    print(json.dumps({
        "ok": out["ok"],
        "witness_valid": out["witness_valid"],
        "group_order": group_order_incl_inf,
        "group_order_prime": out["curve"]["group_order_prime"],
        "coord_energies_equal": energies_equal,
        "coord_energy": eA,
        "densities_unequal_exactly": dens_unequal,
        "density_A": out["density_A"],
        "density_B": out["density_B"],
        "all_crosschecks_pass": all(checks.values()),
    }))
    with open("exact_witness_prime_result.json", "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
