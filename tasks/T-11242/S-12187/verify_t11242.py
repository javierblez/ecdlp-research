#!/usr/bin/env python3
"""T-11242: Larger-prime Tate 5-torsion X_0(5) Fricke-orbit and
5-isogeny census.

Deterministic pure-stdlib script over primes p in {1009,2003,3001,4001}
(all p != 5).  Enumerates all admissible b in F_p^* with
b^2-11b-1 != 0, checks discriminant formulas and nonzero values, computes
exact j invariants via general Weierstrass invariants and Hauptmodul
formulas, verifies the Fricke involution w5(s)=125/s preserves the
admissible s-set and swaps jE_s/jEp_s, counts fixed points/orbits, verifies
exact Legendre point counts #E_b(F_p)=#E'_b(F_p), records prime-order b
counts with first explicit example if present, distinct j/edges, and b->s
/ b->j multiplicity statistics.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
from collections import Counter

PRIMES = (1009, 2003, 3001, 4001)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def inv(a, p):
    return pow(a % p, p - 2, p)


def div(a, b, p):
    return (a % p) * inv(b, p) % p


def invariants(p, a1, a2, a3, a4, a6):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    disc = (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 +
            9 * b2 * b4 * b6) % p
    return c4, disc


def point_count_long(p, b, A4, A6, chi):
    """Exact point count of the long Weierstrass curve
    y^2 + (1-b)xy - by = x^3 - b x^2 + A4 x + A6 via y-discriminant."""
    a1 = (1 - b) % p
    a2 = (-b) % p
    a3 = (-b) % p
    s = 0
    for x in range(p):
        lin = (a1 * x + a3) % p
        rhs = (x * x % p * x + a2 * x * x + A4 * x + A6) % p
        disc_y = (lin * lin + 4 * rhs) % p
        s += chi[disc_y]
    return p + 1 + s


def jE_s_mod(s, p):
    return div(pow((s * s + 10 * s + 5) % p, 3, p), s, p)


def jEp_s_mod(s, p):
    return div(pow((s * s + 250 * s + 3125) % p, 3, p),
               pow(s, 5, p), p)


def main():
    out = {
        "task": "T-11242",
        "primes_tested": len(PRIMES),
        "all_primes_prime": True,
        "total_admissible_b": 0,
        "total_distinct_s": 0,
        "total_distinct_edges": 0,
        "total_prime_order_b": 0,
        "discriminant_checks": 0,
        "j_invariant_checks": 0,
        "point_count_checks": 0,
        "fricke_s_checks": 0,
        "fricke_s_set_closure_failures": 0,
        "fricke_s_set_closed_all_primes": True,
        "fricke_orbit_fixed": 0,
        "fricke_orbit_pairs": 0,
        "b_s_mult1": 0,
        "b_s_mult2": 0,
        "self_edges": 0,
        "pooled_distinct_jE": 0,
        "pooled_distinct_jEp": 0,
        "pooled_distinct_j_union": 0,
        "pooled_b_to_j_mult1": 0,
        "pooled_b_to_j_mult2": 0,
        "pooled_b_to_j_mult3": 0,
        "pooled_b_to_j_mult4plus": 0,
        "prime_order_example": "none",
        "violations": 0,
    }
    pooled_jE = set()
    pooled_jEp = set()
    pooled_j_union = set()
    pooled_b_to_j_mult = Counter()
    pooled_edges = set()
    for p in PRIMES:
        pref = f"p{p}"
        if not is_prime(p) or p == 5:
            out["all_primes_prime"] = False
        chi = [-1] * p
        chi[0] = 0
        for y in range(1, (p + 1) // 2):
            chi[y * y % p] = 1
        admiss_b = []
        s_of_b = {}
        for b in range(1, p):
            D = (b * b - 11 * b - 1) % p
            if D == 0:
                continue
            admiss_b.append(b)
            s_of_b[b] = D * inv(b, p) % p
        s_counts = Counter(s_of_b.values())
        s_set = set(s_counts)
        edges = set()
        prime_order_count = 0
        prime_order_first = None
        distinct_jE = set()
        distinct_jEp = set()
        j_union = set()
        b_to_j = Counter()
        for b in admiss_b:
            D = (b * b - 11 * b - 1) % p
            out["discriminant_checks"] += 1
            A4 = (-5 * b ** 3 - 10 * b ** 2 + 5 * b) % p
            A6 = (-b ** 5 - 10 * b ** 4 + 5 * b ** 3 -
                  15 * b ** 2 + b) % p
            c4E, discE = invariants(p, 1 - b, -b, -b, 0, 0)
            c4Ep, discEp = invariants(p, 1 - b, -b, -b, A4, A6)
            if discE != pow(b, 5, p) * D % p:
                out["violations"] += 1
            if discEp != b * pow(D, 5, p) % p:
                out["violations"] += 1
            if discE == 0 or discEp == 0:
                out["violations"] += 1
            s = s_of_b[b]
            out["j_invariant_checks"] += 1
            jE = div(pow(c4E, 3, p), discE, p)
            jEp = div(pow(c4Ep, 3, p), discEp, p)
            if jE != jE_s_mod(s, p) or jEp != jEp_s_mod(s, p):
                out["violations"] += 1
            distinct_jE.add(jE)
            distinct_jEp.add(jEp)
            j_union.add(jE)
            j_union.add(jEp)
            pooled_jE.add((p, jE))
            pooled_jEp.add((p, jEp))
            pooled_j_union.add((p, jE))
            pooled_j_union.add((p, jEp))
            b_to_j[jE] += 1
            pooled_b_to_j_mult[(p, jE)] += 1
            out["point_count_checks"] += 1
            nE = point_count_long(p, b, 0, 0, chi)
            nEp = point_count_long(p, b, A4, A6, chi)
            if nE != nEp:
                out["violations"] += 1
            if is_prime(nE):
                prime_order_count += 1
                if prime_order_first is None:
                    prime_order_first = (b, s, jE, jEp)
            edge = (min(jE, jEp), max(jE, jEp))
            edges.add(edge)
            pooled_edges.add((p, edge))
            if jE == jEp:
                out["self_edges"] += 1
        closure_failures = 0
        for s in s_set:
            out["fricke_s_checks"] += 1
            w = div(125, s, p)
            if w not in s_set:
                closure_failures += 1
                out["fricke_s_set_closure_failures"] += 1
                out["fricke_s_set_closed_all_primes"] = False
            if div(125, w, p) != s:
                out["violations"] += 1
            if jE_s_mod(w, p) != jEp_s_mod(s, p):
                out["violations"] += 1
            if jEp_s_mod(w, p) != jE_s_mod(s, p):
                out["violations"] += 1
        seen = set()
        fixed_orbits = pair_orbits = 0
        for s in sorted(s_set):
            if s in seen:
                continue
            w = div(125, s, p)
            seen.add(s)
            seen.add(w)
            if w == s:
                fixed_orbits += 1
            else:
                pair_orbits += 1
        mult1 = sum(1 for v in s_counts.values() if v == 1)
        mult2 = sum(1 for v in s_counts.values() if v == 2)
        for v in s_counts.values():
            if v not in (1, 2):
                out["violations"] += 1
        out[f"{pref}_admissible_b"] = len(admiss_b)
        out[f"{pref}_distinct_s"] = len(s_set)
        out[f"{pref}_distinct_jE"] = len(distinct_jE)
        out[f"{pref}_distinct_jEp"] = len(distinct_jEp)
        out[f"{pref}_distinct_j_union"] = len(j_union)
        out[f"{pref}_distinct_edges"] = len(edges)
        jmults = Counter(b_to_j.values())
        out[f"{pref}_b_to_j_mult1"] = jmults.get(1, 0)
        out[f"{pref}_b_to_j_mult2"] = jmults.get(2, 0)
        out[f"{pref}_b_to_j_mult3"] = jmults.get(3, 0)
        out[f"{pref}_b_to_j_mult4plus"] = sum(
            v for k, v in jmults.items() if k >= 4)
        out[f"{pref}_max_b_to_j_mult"] = max(b_to_j.values())
        out[f"{pref}_prime_order_b"] = prime_order_count
        if prime_order_first is None:
            out[f"{pref}_prime_order_example"] = "none"
        else:
            b0, s0, j0, j1 = prime_order_first
            ex = f"b={b0},s={s0},jE={j0},jEp={j1}"
            out[f"{pref}_prime_order_example"] = ex
            if out["prime_order_example"] == "none":
                out["prime_order_example"] = f"p={p},{ex}"
            out[f"{pref}_prime_order_b_first"] = b0
            out[f"{pref}_prime_order_s_first"] = s0
            out[f"{pref}_prime_order_jE_first"] = j0
            out[f"{pref}_prime_order_jEp_first"] = j1
        out[f"{pref}_fricke_s_set_closure_failures"] = closure_failures
        out[f"{pref}_fricke_s_set_closed"] = closure_failures == 0
        out[f"{pref}_fixed_orbits"] = fixed_orbits
        out[f"{pref}_pair_orbits"] = pair_orbits
        out[f"{pref}_b_s_mult1"] = mult1
        out[f"{pref}_b_s_mult2"] = mult2
        out["total_admissible_b"] += len(admiss_b)
        out["total_distinct_s"] += len(s_set)
        out["total_distinct_edges"] += len(edges)
        out["total_prime_order_b"] += prime_order_count
        out["fricke_orbit_fixed"] += fixed_orbits
        out["fricke_orbit_pairs"] += pair_orbits
        out["b_s_mult1"] += mult1
        out["b_s_mult2"] += mult2
    out["pooled_distinct_prime_edges"] = len(pooled_edges)
    out["pooled_distinct_jE"] = len(pooled_jE)
    out["pooled_distinct_jEp"] = len(pooled_jEp)
    out["pooled_distinct_j_union"] = len(pooled_j_union)
    pjm = Counter(pooled_b_to_j_mult.values())
    out["pooled_b_to_j_mult1"] = pjm.get(1, 0)
    out["pooled_b_to_j_mult2"] = pjm.get(2, 0)
    out["pooled_b_to_j_mult3"] = pjm.get(3, 0)
    out["pooled_b_to_j_mult4plus"] = sum(
        v for k, v in pjm.items() if k >= 4)
    out["ok"] = bool(
        out["all_primes_prime"]
        and out["violations"] == 0
        and out["primes_tested"] == len(PRIMES)
        and out["discriminant_checks"] == out["total_admissible_b"]
        and out["j_invariant_checks"] == out["total_admissible_b"]
        and out["point_count_checks"] == out["total_admissible_b"]
        and out["fricke_s_checks"] == out["total_distinct_s"]
        and out["b_s_mult1"] + out["b_s_mult2"] == out["total_distinct_s"])
    print("T-11242 Tate 5-torsion X_0(5) larger-prime census")
    print("prime_order_example=" + out["prime_order_example"])
    print(" p    adm_b dist_s edges primeB fixed pairs mult1 mult2")
    for p in PRIMES:
        pref = f"p{p}"
        print(f"{p:>4} {out[pref+'_admissible_b']:>5} "
              f"{out[pref+'_distinct_s']:>6} "
              f"{out[pref+'_distinct_edges']:>5} "
              f"{out[pref+'_prime_order_b']:>6} "
              f"{out[pref+'_fixed_orbits']:>5} "
              f"{out[pref+'_pair_orbits']:>5} "
              f"{out[pref+'_b_s_mult1']:>5} "
              f"{out[pref+'_b_s_mult2']:>5}")
    print(f"fricke_closure_failures={out['fricke_s_set_closure_failures']} "
          f"fricke_set_closed_all_primes={out['fricke_s_set_closed_all_primes']}")
    print(f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
