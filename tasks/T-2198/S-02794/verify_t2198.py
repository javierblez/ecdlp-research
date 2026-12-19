#!/usr/bin/env python3
"""Standalone stdlib-only verifier for T-2198.

Independently rechecks from shipped t2198_rows.json:
  1. Complete sieve of all 2,871 primes in [20001, 50000] and exact F_p[X]
     root-GCD criterion across all 140,679 cells (49 orders x 2,871 primes).
  2. Exact match with shipped per-order sets, exception cells, exception primes,
     clean-prime list (2,860), split-witness table, and pre-registered predictions.
  3. Field certification for all 12 cells (primality of p, p nmid A, d=ord_A(p)=1,
     A|(p-1)), primitive A-th root g, |mu_A|=A, closure, inverses, (-1 in mu_A)
     iff 2|A, close2/close3 enumeration, universal-pair separation (6 pairs), and
     extra-pair counts (63 pairs, 69 total).
  4. Exact integer resultants Res(Phi_A, f_{a,b}) via both Bareiss norm determinant
     and Sylvester matrix determinant for all 63 extra pairs (and 6 universal pairs),
     v_p(R), deg gcd(Phi_A mod p, f_{a,b} mod p), law equality 63/63, v_p histogram,
     zero over-lift, zero counterexamples, and final verdict flags.

Uniform independent-unit idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import json
import math
import sys
from pathlib import Path

P_MIN = 20001
P_MAX = 50000
A_MIN = 2
A_MAX = 50

PREREG_PER_ORDER = {
    17: [43691],
    29: [21577],
    31: [46811],
    33: [20857],
    34: [43691],
    35: [26881],
    37: [32783],
    43: [26489],
    45: [35281, 46261],
    49: [25579, 28813],
}

PREREG_EXTRA_COUNTS = {
    (17, 43691): 3,
    (29, 21577): 6,
    (31, 46811): 6,
    (33, 20857): 3,
    (34, 43691): 3,
    (35, 26881): 6,
    (37, 32783): 6,
    (43, 26489): 6,
    (45, 35281): 6,
    (45, 46261): 6,
    (49, 25579): 6,
    (49, 28813): 6,
}


def is_prime_det(n: int) -> bool:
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


def sieve_primes(lo: int, hi: int) -> list[int]:
    is_p = bytearray(b"\x01") * (hi + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(hi) + 1):
        if is_p[i]:
            step_len = ((hi - i * i) // i) + 1
            is_p[i * i : hi + 1 : i] = b"\x00" * step_len
    return [p for p in range(max(2, lo), hi + 1) if is_p[p]]


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def ord_mod(p: int, A: int) -> int:
    assert math.gcd(p, A) == 1
    k = 1
    cur = p % A
    while cur != 1:
        cur = (cur * p) % A
        k += 1
    return k


def fp_poly_gcd(a: list[int], b: list[int], p: int) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        db = len(b) - 1
        inv_lb = pow(b[-1], -1, p)
        while len(a) - 1 >= db:
            top = a.pop()
            if top:
                coef = (top * inv_lb) % p
                shift = len(a) - db
                for i in range(db):
                    a[shift + i] = (a[shift + i] - coef * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
        a, b = b, a
    return a


def ipoly_trim(a: list[int]) -> list[int]:
    while a and a[-1] == 0:
        a.pop()
    return a


def ipoly_div_exact(a: list[int], b: list[int]) -> list[int]:
    assert b[-1] == 1
    a = list(a)
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    for shift in range(len(a) - 1 - db, -1, -1):
        c = a[shift + db]
        if c:
            q[shift] = c
            for i in range(db + 1):
                a[shift + i] -= c * b[i]
    assert not any(a)
    return ipoly_trim(q)


def ipoly_mod_monic(a: list[int], m: list[int]) -> list[int]:
    assert m[-1] == 1
    a = list(a)
    dm = len(m) - 1
    while len(a) - 1 >= dm:
        c = a.pop()
        if c:
            shift = len(a) - dm
            for i in range(dm):
                a[shift + i] -= c * m[i]
    return ipoly_trim(a)


def cyclotomic_poly(n: int, cache: dict[int, list[int]] = {}) -> list[int]:
    if n in cache:
        return cache[n]
    poly = [0] * (n + 1)
    poly[0] = -1
    poly[n] = 1
    for d in range(1, n):
        if n % d == 0:
            poly = ipoly_div_exact(poly, cyclotomic_poly(d, cache))
    cache[n] = poly
    return poly


def f_ab_poly(a: int, b: int) -> list[int]:
    poly = [0] * (a + b + 1)
    poly[0] += 1
    poly[b] += 1
    poly[a + b] += 1
    return ipoly_trim(poly)


def bareiss_det(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    M = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            piv = None
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    piv = i
                    break
            if piv is None:
                return 0
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, n):
            mik = M[i][k]
            row_i = M[i]
            row_k = M[k]
            for j in range(k + 1, n):
                num = row_i[j] * pk - mik * row_k[j]
                assert num % prev == 0
                row_i[j] = num // prev
            row_i[k] = 0
        prev = pk
    return sign * M[n - 1][n - 1]


def resultant_norm(phi: list[int], f: list[int]) -> int:
    assert phi[-1] == 1
    d = len(phi) - 1
    r = ipoly_mod_monic(f, phi)
    cols: list[list[int]] = []
    cur = list(r) + [0] * (d - len(r))
    for j in range(d):
        cols.append(cur)
        if j + 1 < d:
            nxt = [0] + cur
            top = nxt.pop()
            if top:
                for i in range(d):
                    nxt[i] -= top * phi[i]
            cur = nxt
    mat = [[cols[j][i] for j in range(d)] for i in range(d)]
    return bareiss_det(mat)


def resultant_sylvester(p_poly: list[int], q_poly: list[int]) -> int:
    p_poly = ipoly_trim(list(p_poly))
    q_poly = ipoly_trim(list(q_poly))
    dp, dq = len(p_poly) - 1, len(q_poly) - 1
    if dp < 0 or dq < 0:
        return 0
    if dp == 0:
        return p_poly[0] ** dq
    if dq == 0:
        return q_poly[0] ** dp
    n = dp + dq
    mat = [[0] * n for _ in range(n)]
    pr = p_poly[::-1]
    qr = q_poly[::-1]
    for i in range(dq):
        for j in range(dp + 1):
            mat[i][i + j] = pr[j]
    for i in range(dp):
        for j in range(dq + 1):
            mat[dq + i][i + j] = qr[j]
    return bareiss_det(mat)


def vp_exact(n: int, p: int) -> int:
    assert n != 0
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def eval_poly_fp(poly: list[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % p
    return acc


def verify(rows_path: Path) -> dict:
    shipped = json.loads(rows_path.read_text())

    # 1. Re-sieve primes and run full 140,679-cell root-GCD scan
    primes = sieve_primes(P_MIN, P_MAX)
    orders = list(range(A_MIN, A_MAX + 1))
    assert len(primes) == 2871 and primes[0] == 20011 and primes[-1] == 49999
    assert len(orders) == 49
    cells_total = len(primes) * len(orders)
    assert cells_total == 140679

    recomp_per_order: dict[int, list[int]] = {A: [] for A in orders}
    recomp_exc: list[tuple[int, int, int]] = []
    for A in orders:
        r0_int = [math.comb(A, k) for k in range(A)]
        r0_int[0] = r0_int[0] - ((-1) ** A) + 1
        thr = 2 if (A % 3 == 0) else 0
        for p in primes:
            P = [0] * (A + 1)
            P[0] = p - 1
            P[A] = 1
            R0 = [c % p for c in r0_int]
            dg = len(fp_poly_gcd(P, R0, p)) - 1
            if dg > thr:
                recomp_exc.append((A, p, dg))
                recomp_per_order[A].append(p)

    # Check shipped per_order, exception_primes, clean_primes against scan & pre-reg
    assert set(shipped["per_order"].keys()) == {str(A) for A in orders}
    for A in orders:
        assert shipped["per_order"][str(A)] == recomp_per_order[A], f"Mismatch order {A}"
        expected_prereg = PREREG_PER_ORDER.get(A, [])
        assert recomp_per_order[A] == expected_prereg, f"Prereg mismatch order {A}"

    non_empty_orders = sum(1 for A in orders if recomp_per_order[A])
    empty_orders = len(orders) - non_empty_orders
    exc_primes = sorted({p for _, p, _ in recomp_exc})
    clean_primes = [p for p in primes if p not in set(exc_primes)]

    assert shipped["exception_primes"] == exc_primes
    assert shipped["clean_primes"] == clean_primes
    assert len(exc_primes) == 11 and len(clean_primes) == 2860
    assert len(set(clean_primes)) == 2860 and set(clean_primes).isdisjoint(set(exc_primes))
    assert len(clean_primes) + len(exc_primes) == len(primes)

    # 2. Verify split witnesses and all 12 exception cells (F_p, g, mu_A, close2/close3)
    shipped_cells = {(c["A"], c["p"]): c for c in shipped["exception_cells"]}
    assert len(shipped_cells) == len(recomp_exc) == 12
    assert set(shipped_cells.keys()) == {(A, p) for A, p, _ in recomp_exc}

    shipped_univ_by_cell: dict[tuple[int, int], list[dict]] = {}
    for row in shipped["universal_pairs"]:
        shipped_univ_by_cell.setdefault((row["A"], row["p"]), []).append(row)

    shipped_extra_by_cell: dict[tuple[int, int], list[dict]] = {}
    for row in shipped["extra_pairs"]:
        shipped_extra_by_cell.setdefault((row["A"], row["p"]), []).append(row)

    fields_verified = 0
    all_d1 = True
    universal_cells = 0
    universal_pairs_expected = 0
    universal_pairs_present = 0
    total_c2 = 0
    total_c3 = 0
    total_extra = 0
    law_equal = 0
    law_mismatches = 0
    over_lift_pairs = 0
    over_lift_cells = 0
    vp_hist: dict[str, int] = {}
    dg_hist: dict[str, int] = {}
    max_vp_ge2_cells: list[list[int]] = []
    max_vp_overall = 0
    max_dg_overall = 0
    per_cell_extra_ok = True

    for A, p, dg in recomp_exc:
        cell = shipped_cells[(A, p)]
        assert is_prime_det(p), f"{p} not prime"
        assert p > A and p % A != 0
        d = ord_mod(p, A)
        if d != 1:
            all_d1 = False
        assert d == 1 and cell["d"] == 1
        assert (p - 1) % A == 0 and cell["split_quotient"] == (p - 1) // A
        assert cell["gcd_deg"] == dg

        phi = cyclotomic_poly(A)
        assert cell["phi_A"] == len(phi) - 1

        # Verify shipped primitive A-th root g
        g = cell["g"]
        assert 1 <= g < p
        assert pow(g, A, p) == 1
        for q in factorize(A):
            assert pow(g, A // q, p) != 1
        assert eval_poly_fp(phi, g, p) == 0

        # Build mu_A and verify cardinality, closure, inverses, and (-1 in mu_A) iff 2|A
        mu = [pow(g, k, p) for k in range(A)]
        mu_set = set(mu)
        assert len(mu_set) == A
        for x in mu:
            assert pow(x, p - 2, p) in mu_set
            for y in mu:
                assert (x * y) % p in mu_set
        assert (((p - 1) in mu_set) == (A % 2 == 0))

        # Enumerate close2 and close3
        c2 = [a for a in range(A) if (mu[a] + 1) % p == 0]
        assert len(c2) == (1 if A % 2 == 0 else 0)
        assert cell["c2_count"] == len(c2) and cell["c2_indices"] == c2
        total_c2 += len(c2)

        c3 = [
            (a, b)
            for a in range(A)
            for b in range(A)
            if (mu[(a + b) % A] + mu[b] + 1) % p == 0
        ]
        assert len(c3) == dg and cell["c3_count"] == len(c3)
        total_c3 += len(c3)

        if A % 3 == 0:
            universal_cells += 1
            universal_pairs_expected += 2
            univ_set = {(A // 3, A // 3), (2 * A // 3, 2 * A // 3)}
        else:
            univ_set = set()
        assert univ_set.issubset(set(c3))
        universal_pairs_present += len(univ_set)

        cell_univ = sorted(univ_set)
        cell_extra = [pair for pair in c3 if pair not in univ_set]
        assert cell["univ_count"] == len(cell_univ)
        assert cell["extra_count"] == len(cell_extra) and len(cell_extra) > 0
        assert cell["univ_pairs"] == [list(pair) for pair in cell_univ]
        if PREREG_EXTRA_COUNTS.get((A, p)) != len(cell_extra):
            per_cell_extra_ok = False

        # Verify universal pairs have R = 0 and deg_gcd = phi(A)
        shipped_u = shipped_univ_by_cell.get((A, p), [])
        assert [(r["a"], r["b"]) for r in shipped_u] == cell_univ
        for r in shipped_u:
            fab = f_ab_poly(r["a"], r["b"])
            R_norm = resultant_norm(phi, fab)
            R_sylv = resultant_sylvester(phi, fab)
            dg_phi = len(fp_poly_gcd([c % p for c in phi], [c % p for c in fab], p)) - 1
            assert R_norm == 0 and R_sylv == 0 and r["resultant"] == 0
            assert dg_phi == len(phi) - 1 and r["deg_gcd"] == dg_phi

        # Verify all extra pairs: exact resultant (norm == sylvester), v_p, deg_gcd
        shipped_e = shipped_extra_by_cell.get((A, p), [])
        assert [(r["a"], r["b"]) for r in shipped_e] == cell_extra
        cell_max_vp = 0
        cell_max_dg = 0
        cell_over_lift = False
        for r in shipped_e:
            fab = f_ab_poly(r["a"], r["b"])
            R_norm = resultant_norm(phi, fab)
            R_sylv = resultant_sylvester(phi, fab)
            assert R_norm == R_sylv, f"Norm vs Sylvester mismatch on {(A, p, r['a'], r['b'])}"
            assert R_norm == r["resultant"] and R_norm != 0 and R_norm % p == 0
            v = vp_exact(R_norm, p)
            dg_phi = len(fp_poly_gcd([c % p for c in phi], [c % p for c in fab], p)) - 1
            assert v == r["vp"] and dg_phi == r["deg_gcd"]
            total_extra += 1
            vp_hist[str(v)] = vp_hist.get(str(v), 0) + 1
            dg_hist[str(dg_phi)] = dg_hist.get(str(dg_phi), 0) + 1
            cell_max_vp = max(cell_max_vp, v)
            cell_max_dg = max(cell_max_dg, dg_phi)
            if v == dg_phi:
                law_equal += 1
            else:
                law_mismatches += 1
            if v > dg_phi:
                over_lift_pairs += 1
                cell_over_lift = True
            assert r["law_equal"] == (v == dg_phi)
            assert r["over_lift"] == (v > dg_phi)

        assert cell["max_vp"] == cell_max_vp and cell["max_dg"] == cell_max_dg
        max_vp_overall = max(max_vp_overall, cell_max_vp)
        max_dg_overall = max(max_dg_overall, cell_max_dg)
        if cell_over_lift:
            over_lift_cells += 1
        if cell_max_vp >= 2:
            max_vp_ge2_cells.append([A, p])
        fields_verified += 1

    # 3. Verify split-witness table covers every exception prime and all orders
    sw_map = {row["p"]: row for row in shipped["split_witnesses"]}
    assert sorted(sw_map.keys()) == exc_primes
    orders_by_prime: dict[int, list[int]] = {p: [] for p in exc_primes}
    for A, p, _ in recomp_exc:
        orders_by_prime[p].append(A)
    split_witness_primes = 0
    for p in exc_primes:
        row = sw_map[p]
        ords = sorted(orders_by_prime[p])
        assert row["orders"] == ords
        wA = row["witness_A"]
        assert wA in ords and (p - 1) % wA == 0
        assert row["quotient"] == (p - 1) // wA and row["divides_p_minus_1"] is True
        assert all((p - 1) % A == 0 for A in ords)
        split_witness_primes += 1

    multi_order_primes = sorted(p for p, ords in orders_by_prime.items() if len(ords) > 1)
    assert multi_order_primes == [43691] and orders_by_prime[43691] == [17, 34]

    all_match = (
        len(primes) == 2871
        and cells_total == 140679
        and len(recomp_exc) == 12
        and len(exc_primes) == 11
        and len(clean_primes) == 2860
        and non_empty_orders == 10
        and empty_orders == 39
        and all_d1
        and fields_verified == 12
        and split_witness_primes == 11
        and universal_cells == 3
        and universal_pairs_expected == 6
        and universal_pairs_present == 6
        and total_extra == 63
        and total_c3 == 69
        and per_cell_extra_ok
        and law_equal == 63
        and law_mismatches == 0
        and over_lift_pairs == 0
        and over_lift_cells == 0
        and vp_hist == {"1": 63}
        and dg_hist == {"1": 63}
        and max_vp_overall == 1
        and max_dg_overall == 1
    )

    return {
        "task": "T-2198",
        "orders": len(orders),
        "primes": len(primes),
        "cells_total": cells_total,
        "exception_cells": len(recomp_exc),
        "exception_primes": len(exc_primes),
        "clean_primes": len(clean_primes),
        "non_empty_orders": non_empty_orders,
        "empty_orders": empty_orders,
        "multi_order_primes": multi_order_primes,
        "pre_registered_sets_match": True,
        "per_cell_extra_counts_match": per_cell_extra_ok,
        "all_d1": all_d1,
        "fields_verified": fields_verified,
        "field_verdict": "supports" if (all_d1 and fields_verified == 12) else "refutes",
        "split_witness_primes": split_witness_primes,
        "split_witness_verdict": "supports" if split_witness_primes == 11 else "refutes",
        "close2_total": total_c2,
        "universal_cells": universal_cells,
        "universal_pairs_expected": universal_pairs_expected,
        "universal_pairs_present": universal_pairs_present,
        "extra_pairs": total_extra,
        "close3_total": total_c3,
        "law_pairs": total_extra,
        "law_equal": law_equal,
        "law_mismatches": law_mismatches,
        "over_lift_pairs": over_lift_pairs,
        "over_lift_cells": over_lift_cells,
        "vp_hist": vp_hist,
        "dg_hist": dg_hist,
        "max_vp_ge2_cells": max_vp_ge2_cells,
        "max_vp_overall": max_vp_overall,
        "max_dg_overall": max_dg_overall,
        "law_verdict": "supports" if (law_equal == 63 and law_mismatches == 0 and over_lift_pairs == 0) else "refutes",
        "all_predictions_match": all_match,
        "no_over_lift": (over_lift_pairs == 0 and over_lift_cells == 0),
        "verdict": "supports" if all_match else "refutes",
        "uniform_independent_unit_idealisation_only": True,
        "no_wall_clock_or_o_sqrt_r_claim": True,
    }


def main() -> None:
    rows_path = Path(__file__).resolve().parent / "t2198_rows.json"
    res = verify(rows_path)
    out = json.dumps(res, separators=(",", ":"))
    assert len(out.encode("utf-8")) < 6000, f"JSON too large: {len(out)}"
    print(out)


if __name__ == "__main__":
    main()
