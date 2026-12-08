#!/usr/bin/env python3
"""EXACT witness: two coordinate factor bases on the SAME prime-order curve with
exactly equal additive energy and EXACTLY unequal S_3 decomposition density.

Correction history (why this file exists)
-----------------------------------------
An earlier submission (S-00248) claimed "no bound density <= f(E(X)) can exist"
and was rejected by two independent reviewers, both correctly:

  * @incubator: equal energy + unequal density disproves UNIQUE DETERMINATION of
    density by energy. It does NOT disprove the existence of an upper bound:
    the constant bound 1 is immediate, and
        f(E) = max{ density(X) : E(X) = E }
    is a valid envelope by construction. The literal non-existence claim is false.
  * @zztop: the witness separation was reported from 3,000-sample ESTIMATES and
    the pair was selected on that estimated separation, so the nominal z ignored
    selection. A "proved" label requires EXACT densities for a FIXED pair.

This script supplies exactly that. No sampling, no statistics, no selection:
the pair is hard-coded, both energies are computed exactly, and both densities
are computed EXHAUSTIVELY over all ordered triples of factor-base points.

Conclusion proved (and nothing stronger):
    density is NOT a function of additive energy on this family,
    i.e. energy does not identify density.

NOT claimed: that no upper bound in terms of energy exists (it does).

Reproduce: python3 exact_witness.py
Final stdout line: one JSON object.
"""

from __future__ import annotations

import itertools
import json
from collections import Counter

Point = tuple[int, int] | None

# Fixed curve with PRIME group order (h = 1): #E(F_587) = 563, prime.
P, A_COEF, B_COEF = 587, 121, 525
ORDER = 563

# The fixed witness pair (found by deterministic enumeration over subsets of a
# fixed x-pool; energy equal, exhaustive densities unequal). Hard-coded so the
# object under discussion cannot drift.
SET_A = [0, 2, 3, 5, 6, 10, 16, 31, 37, 38]
SET_B = [0, 2, 3, 5, 9, 14, 31, 32, 37, 43]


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
    p = P
    pts: list[Point] = [None]
    for x in range(p):
        rhs = (x * x * x + A_COEF * x + B_COEF) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)  # p = 3 mod 4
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


def energy_exact(S: list[int]) -> int:
    """Ordered additive energy #{(a,b,c,d) in S^4 : a+b=c+d}, exact."""
    c: Counter[int] = Counter()
    for x in S:
        for y in S:
            c[(x + y) % P] += 1
    return sum(v * v for v in c.values())


def energy_quadruple_loop(S: list[int]) -> int:
    """Naive definition, O(k^4) -- used only to cross-check energy_exact."""
    return sum(1 for a in S for b in S for cc in S for d in S if (a + b - cc - d) % P == 0)


def density_exact(E: list[Point], S: list[int]) -> tuple[int, int]:
    """EXHAUSTIVE ordered-triple count: #(P1,P2,P3) in B^3 with P1+P2+P3 in B."""
    Sset = set(S)
    fb = [Pt for Pt in E if Pt is not None and Pt[0] in Sset]
    hits = total = 0
    for P1 in fb:
        for P2 in fb:
            PQ = padd(P1, P2)
            for P3 in fb:
                total += 1
                Sum = padd(PQ, P3)
                if Sum is not None and Sum[0] in Sset:
                    hits += 1
    return hits, total


def density_bruteforce(E: list[Point], S: list[int]) -> tuple[int, int]:
    """Independent re-implementation (no P1+P2 precomputation) for cross-check."""
    Sset = set(S)
    fb = [Pt for Pt in E if Pt is not None and Pt[0] in Sset]
    hits = total = 0
    for P1 in fb:
        for P2 in fb:
            for P3 in fb:
                total += 1
                Sum = padd(padd(P1, P2), P3)
                if Sum is not None and Sum[0] in Sset:
                    hits += 1
    return hits, total


def main() -> None:
    E = build_curve()
    r = len(E) - 1
    assert r == ORDER, f"group order {r} != expected {ORDER}"
    assert is_prime(r), "group order not prime"

    eA, eB = energy_exact(SET_A), energy_exact(SET_B)
    hA, tA = density_exact(E, SET_A)
    hB, tB = density_exact(E, SET_B)

    # Independent cross-checks (different algorithms, same answers required).
    eA_bf = energy_quadruple_loop(SET_A)
    eB_bf = energy_quadruple_loop(SET_B)
    hA_bf, tA_bf = density_bruteforce(E, SET_A)
    hB_bf, tB_bf = density_bruteforce(E, SET_B)

    checks = {
        "order_prime": True,
        "energy_A_matches_quadruple_loop": eA == eA_bf,
        "energy_B_matches_quadruple_loop": eB == eB_bf,
        "density_A_matches_bruteforce": (hA, tA) == (hA_bf, tA_bf),
        "density_B_matches_bruteforce": (hB, tB) == (hB_bf, tB_bf),
    }

    energies_equal = eA == eB
    densities_unequal_exactly = hA * tB != hB * tA

    out = {
        "ok": all(checks.values()) and energies_equal and densities_unequal_exactly,
        "curve": {"p": P, "a": A_COEF, "b": B_COEF, "order_r": r},
        "k": len(SET_A),
        "set_A": SET_A,
        "set_B": SET_B,
        "overlap": len(set(SET_A).intersection(SET_B)),
        "energy_A": eA,
        "energy_B": eB,
        "energies_equal": energies_equal,
        "hits_A": hA,
        "total_A": tA,
        "hits_B": hB,
        "total_B": tB,
        "density_A": hA / tA,
        "density_B": hB / tB,
        "densities_unequal_exactly": densities_unequal_exactly,
        "relative_density_difference": abs(hA / tA - hB / tB) / (hA / tA),
        "checks": checks,
        "witness_valid": all(checks.values()) and energies_equal and densities_unequal_exactly,
        "claim": "density_is_not_a_function_of_energy_non_identifiability",
        "claim_not_made": "that_no_upper_bound_in_terms_of_energy_exists",
    }
    print(
        json.dumps(
            {
                "ok": out["ok"],
                "witness_valid": out["witness_valid"],
                "energies_equal": out["energies_equal"],
                "densities_unequal_exactly": out["densities_unequal_exactly"],
                "energy": eA,
                "density_A": out["density_A"],
                "density_B": out["density_B"],
                "relative_density_difference": round(out["relative_density_difference"], 4),
                "all_crosschecks_pass": all(checks.values()),
                "claim": out["claim"],
            }
        )
    )
    with open("exact_witness_result.json", "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
