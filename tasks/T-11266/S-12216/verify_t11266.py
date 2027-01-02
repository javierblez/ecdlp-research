#!/usr/bin/env python3
"""Deterministic pure-stdlib census for T-11266 (Tate 3-torsion X_0(3)).

For odd primes p in {101,211,401,601,809,1009,2003} (all p != 3), enumerate
every admissible c in F_p^* with 1 - 27 c != 0 for

    E_c  : y^2 + x y + c y = x^3,
    E'_c : y^2 + x y + c y = x^3 - 5 c x - c (1 + 7 c).

For every admissible c verify:
  * general-Weierstrass invariants:
      Delta(E_c) = c^3 (1-27c), Delta(E'_c) = c (1-27c)^3, both nonzero;
      c4(E_c) = 1-24c, c4(E'_c) = 1+216c;
  * exact j invariants against the X_0(3) Hauptmodul u=(1-27c)/c:
      j(E_c) = (u+3)^3 (u+27)/u,
      j(E'_c) = (u+243)^3 (u+27)/u^3;
  * Fricke map w3(u)=729/u preserves the admissible u-set
    F_p \\ {0,-27}, satisfies w3(w3(u))=u, and swaps the two j invariants:
    jMain(w3(u))=j(E'_c) and jCodomain(w3(u))=j(E_c);
  * exact Legendre point counts #E_c(F_p)=#E'_c(F_p), and records whether
    #E_c(F_p) is prime (all orders are divisible by 3 because (0,0) is a
    rational 3-torsion point, so prime-order count should be 0).

Reports per-prime and pooled counts of admissible c, distinct u, distinct j,
distinct unordered 3-isogeny edge pairs {j(E_c), j(E'_c)}, prime-order curves
(with first example if any), Fricke fixed and 2-element orbits, and
c->u / c->j multiplicity histograms.  All values in the final JSON are flat
timing-free scalars.  No ECDLP security, hardness, or asymptotic claim is made.
"""
import json
from collections import Counter

PRIMES = (101, 211, 401, 601, 809, 1009, 2003)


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


def weierstrass_invariants(p, a1, a2, a3, a4, a6):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 +
          a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    disc = (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 +
            9 * b2 * b4 * b6) % p
    return c4, disc


def hist_string(hist):
    return ",".join(f"{m}:{hist[m]}" for m in sorted(hist))


def main():
    out = {
        "task": "T-11266",
        "deterministic": True,
        "primes_tested": len(PRIMES),
        "primes_csv": ",".join(str(p) for p in PRIMES),
        "total_admissible_c": 0,
        "total_distinct_u": 0,
        "total_distinct_j_E": 0,
        "total_distinct_j_Ep": 0,
        "total_distinct_edges": 0,
        "total_prime_order_curves": 0,
        "total_fricke_fixed": 0,
        "total_fricke_two_cycles": 0,
        "total_fricke_orbits": 0,
        "total_point_count_equality_checks": 0,
        "total_orders_divisible_by_3": 0,
        "total_fricke_checks": 0,
        "total_violations": 0,
    }
    pooled_u_hist = Counter()
    pooled_j_hist = Counter()
    for p in PRIMES:
        pref = f"p{p}"
        # Character table for exact Legendre point counting.
        chi = [-1] * p
        chi[0] = 0
        for y in range(1, (p + 1) // 2):
            chi[y * y % p] = 1
        inv = [0] * p
        inv[1] = 1
        for i in range(2, p):
            inv[i] = p - (p // i) * inv[p % i] % p
        x2 = [x * x % p for x in range(p)]
        x3 = [x2[x] * x % p for x in range(p)]
        # base[x] = x^2 + 4x^3, used in both quadratic discriminants in y.
        base = [(x2[x] + 4 * x3[x]) % p for x in range(p)]

        admissible = [c for c in range(1, p) if (1 - 27 * c) % p != 0]
        u_by_c = {c: (1 - 27 * c) % p * inv[c] % p for c in admissible}
        u_set = set(u_by_c.values())
        viol = 0

        # Admissible u-set is exactly F_p \ {0,-27}; u map is injective.
        if len(admissible) != p - 2 or len(u_set) != len(admissible):
            viol += 1
        if 0 in u_set or (-27) % p in u_set:
            viol += 1
        u_multi = Counter(u_by_c.values())
        for mult in u_multi.values():
            if mult != 1:
                viol += 1
        u_hist = Counter(u_multi.values())

        jE_list = []
        jEp_list = []
        jmulti_E = Counter()
        edge_set = set()
        prime_order_count = 0
        first_prime_c = -1
        first_prime_r = -1
        fixed = 0
        two_cycles = 0
        fricke_checks = 0
        point_checks = 0
        orders_div3 = 0

        for c in admissible:
            u = u_by_c[c]
            sh = (1 - 27 * c) % p
            a4 = (-5 * c) % p
            a6 = (-c * (1 + 7 * c)) % p
            c4E, dE = weierstrass_invariants(p, 1, 0, c, 0, 0)
            c4Ep, dEp = weierstrass_invariants(p, 1, 0, c, a4, a6)

            # Discriminants and c4 values.
            if dE != (pow(c, 3, p) * sh) % p:
                viol += 1
            if dEp != (c * pow(sh, 3, p)) % p:
                viol += 1
            if dE == 0 or dEp == 0:
                viol += 1
            if c4E != (1 - 24 * c) % p or c4Ep != (1 + 216 * c) % p:
                viol += 1

            # j invariants by general invariants vs Hauptmodul formulas.
            jE = pow(c4E, 3, p) * inv[dE] % p
            jEp = pow(c4Ep, 3, p) * inv[dEp] % p
            j_main = (pow((u + 3) % p, 3, p) * ((u + 27) % p) % p *
                      inv[u]) % p
            j_cod = (pow((u + 243) % p, 3, p) * ((u + 27) % p) % p *
                     pow(inv[u], 3, p)) % p
            if jE != j_main or jEp != j_cod:
                viol += 1
            jE_list.append(jE)
            jEp_list.append(jEp)
            jmulti_E[jE] += 1
            edge_set.add((min(jE, jEp), max(jE, jEp)))

            # Fricke involution and j-swap identities.
            w = 729 * inv[u] % p
            fricke_checks += 1
            if w not in u_set or w == 0 or w == (-27) % p:
                viol += 1
            if 729 * inv[w] % p != u:
                viol += 1
            j_main_w = (pow((w + 3) % p, 3, p) * ((w + 27) % p) % p *
                        inv[w]) % p
            j_cod_w = (pow((w + 243) % p, 3, p) * ((w + 27) % p) % p *
                       pow(inv[w], 3, p)) % p
            if j_main_w != jEp or j_cod_w != jE:
                viol += 1

            # Exact Legendre point counts for E_c and E'_c.
            # For y^2+(x+c)y-(x^3+A4 x+A6)=0 the y-discriminant is
            # (x+c)^2 + 4(x^3+A4 x+A6); #points = p+1+sum_x chi(disc).
            me = (2 * c) % p
            ce = (c * c) % p
            mp = (-18 * c) % p
            cp = (-27 * c * c - 4 * c) % p
            sE = 0
            sEp = 0
            for x in range(p):
                bx = base[x]
                sE += chi[(bx + me * x + ce) % p]
                sEp += chi[(bx + mp * x + cp) % p]
            rE = p + 1 + sE
            rEp = p + 1 + sEp
            point_checks += 1
            if rE != rEp:
                viol += 1
            if rE % 3 == 0:
                orders_div3 += 1
            else:
                viol += 1
            if is_prime(rE):
                prime_order_count += 1
                if first_prime_c < 0:
                    first_prime_c = c
                    first_prime_r = rE

        # Admissible u-set closure under w3 and Frobenius-free orbit counts.
        for u in u_set:
            w = 729 * inv[u] % p
            if w not in u_set:
                viol += 1
        seen = set()
        for u in sorted(u_set):
            if u in seen:
                continue
            w = 729 * inv[u] % p
            if w == u:
                fixed += 1
                seen.add(u)
            else:
                two_cycles += 1
                seen.add(u)
                seen.add(w)

        distinct_j_E = len(set(jE_list))
        distinct_j_Ep = len(set(jEp_list))
        if set(jE_list) != set(jEp_list):
            viol += 1
        j_hist = Counter(jmulti_E.values())

        out[f"{pref}_admissible_c"] = len(admissible)
        out[f"{pref}_distinct_u"] = len(u_set)
        out[f"{pref}_distinct_j_E"] = distinct_j_E
        out[f"{pref}_distinct_j_Ep"] = distinct_j_Ep
        out[f"{pref}_distinct_edges"] = len(edge_set)
        out[f"{pref}_prime_order_curves"] = prime_order_count
        out[f"{pref}_first_prime_order_c"] = first_prime_c
        out[f"{pref}_first_prime_order_r"] = first_prime_r
        out[f"{pref}_fricke_fixed"] = fixed
        out[f"{pref}_fricke_two_cycles"] = two_cycles
        out[f"{pref}_fricke_orbits"] = fixed + two_cycles
        out[f"{pref}_c_to_u_mult_hist"] = hist_string(u_hist)
        out[f"{pref}_c_to_j_mult_hist"] = hist_string(j_hist)
        out[f"{pref}_fricke_checks"] = fricke_checks
        out[f"{pref}_point_count_equality_checks"] = point_checks
        out[f"{pref}_orders_divisible_by_3"] = orders_div3
        out[f"{pref}_violations"] = viol

        out["total_admissible_c"] += len(admissible)
        out["total_distinct_u"] += len(u_set)
        out["total_distinct_j_E"] += distinct_j_E
        out["total_distinct_j_Ep"] += distinct_j_Ep
        out["total_distinct_edges"] += len(edge_set)
        out["total_prime_order_curves"] += prime_order_count
        out["total_fricke_fixed"] += fixed
        out["total_fricke_two_cycles"] += two_cycles
        out["total_fricke_orbits"] += fixed + two_cycles
        out["total_point_count_equality_checks"] += point_checks
        out["total_orders_divisible_by_3"] += orders_div3
        out["total_fricke_checks"] += fricke_checks
        out["total_violations"] += viol
        for m, cnt in u_hist.items():
            pooled_u_hist[m] += cnt
        for m, cnt in j_hist.items():
            pooled_j_hist[m] += cnt

    out["pooled_c_to_u_mult_hist"] = hist_string(pooled_u_hist)
    out["pooled_c_to_j_mult_hist"] = hist_string(pooled_j_hist)
    out["violations"] = out["total_violations"]
    out["ok"] = bool(
        out["total_violations"] == 0
        and out["primes_tested"] == len(PRIMES)
        and out["total_admissible_c"] > 0
        and out["total_point_count_equality_checks"] ==
            out["total_admissible_c"]
        and out["total_orders_divisible_by_3"] == out["total_admissible_c"]
        and out["total_fricke_checks"] == out["total_admissible_c"]
        and out["total_prime_order_curves"] <= out["total_admissible_c"])
    print("T-11266 Tate 3-torsion X_0(3) Fricke census")
    print(f"primes={out['primes_csv']} admissible={out['total_admissible_c']} "
          f"prime_order={out['total_prime_order_curves']} "
          f"distinct_u={out['total_distinct_u']} "
          f"distinct_j={out['total_distinct_j_E']} "
          f"edges={out['total_distinct_edges']} "
          f"fricke_fixed={out['total_fricke_fixed']} "
          f"fricke_pairs={out['total_fricke_two_cycles']} "
          f"c_to_j_hist={out['pooled_c_to_j_mult_hist']} "
          f"violations={out['total_violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
