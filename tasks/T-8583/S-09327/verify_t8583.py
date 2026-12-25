#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-8583 (ECDLP.R375.H3):
Verifies over p in {1009, 2029} (and exhaustively over all (a, b) in F_37^2):
  1. Both Lean algebraic identities:
     - 12*x*f(x) - f'(x)^2 = psi3(x)
     - (27*b - 18*a*x)*f(x) + (6*a*x^2 - 9*b*x + 4*a^2)*f'(x) = 4*a^3 + 27*b^2
  2. Smooth curves (4*a^3 + 27*b^2 != 0 mod p): 1,000 deterministic curves per
     prime (2,000 total) satisfy gcd(f, f') = 1 in F_p[x] (100%) and exact
     normalized Bezout certificate (u*f + v*f') * disc^{-1} = 1 in F_p[x].
  3. Nodal singular cubics (a = -3*c^2, b = -2*c^3, all c in 1..p-1; 3,036 total):
     100% satisfy 4*a^3 + 27*b^2 = 0 mod p and gcd(f, f') = x + c (deg = 1).
  4. Cuspidal singular cubics (a = 0, b = 0): 100% satisfy 4*a^3 + 27*b^2 = 0
     and gcd(f, f') = x^2 (deg = 2).
  5. Complete exhaustive (a, b) in F_37^2 (1,369 pairs) verifying the exact iff
     equivalence: gcd(f, f') = 1 <-> 4*a^3 + 27*b^2 != 0 mod 37.

Pure Python stdlib only; deterministic seeds; flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time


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


# Polynomial arithmetic over F_p[x], represented as low-degree-first lists [c0, c1, ...]

def poly_trim(poly, p):
    res = [c % p for c in poly]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_is_zero(poly):
    return len(poly) == 1 and poly[0] == 0


def poly_deg(poly):
    if poly_is_zero(poly):
        return -1
    return len(poly) - 1


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            out[i + j] = (out[i + j] + ca * cb) % p
    return poly_trim(out, p)


def poly_mod(a, b, p):
    rem = poly_trim(list(a), p)
    b = poly_trim(b, p)
    db = poly_deg(b)
    assert db >= 0
    inv_lc = pow(b[-1], -1, p)
    while not poly_is_zero(rem) and poly_deg(rem) >= db:
        shift = poly_deg(rem) - db
        coef = (rem[-1] * inv_lc) % p
        for i in range(db + 1):
            rem[shift + i] = (rem[shift + i] - coef * b[i]) % p
        rem = poly_trim(rem, p)
    return rem


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while not poly_is_zero(b):
        a, b = b, poly_mod(a, b, p)
    if not poly_is_zero(a):
        inv_lc = pow(a[-1], -1, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def verify_prime(p, seed):
    assert is_prime(p) and p > 3
    rng = random.Random(seed)

    # 1. Pointwise identity checks on 500 random (a, b, x) triples
    id_tested = 500
    id1_ok = 0
    id2_ok = 0
    for _ in range(id_tested):
        a = rng.randrange(p)
        b = rng.randrange(p)
        x = rng.randrange(p)
        f = (x * x * x + a * x + b) % p
        fp = (3 * x * x + a) % p
        psi3 = (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p
        if (12 * x * f - fp * fp) % p == psi3:
            id1_ok += 1
        lhs = ((27 * b - 18 * a * x) * f + (6 * a * x * x - 9 * b * x + 4 * a * a) * fp) % p
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        if lhs == disc:
            id2_ok += 1

    # 2. 1,000 deterministic smooth curves: gcd(f, f') == [1] & Bezout poly identity == [1]
    smooth_target = 1000
    smooth_checked = 0
    smooth_gcd1_ok = 0
    smooth_bezout_ok = 0
    while smooth_checked < smooth_target:
        a = rng.randrange(p)
        b = rng.randrange(p)
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        if disc == 0:
            continue
        smooth_checked += 1
        f_poly = [b, a, 0, 1]
        fp_poly = [a, 0, 3 % p]
        g = poly_gcd(f_poly, fp_poly, p)
        if g == [1]:
            smooth_gcd1_ok += 1
        u_poly = [(27 * b) % p, (-18 * a) % p]
        v_poly = [(4 * a * a) % p, (-9 * b) % p, (6 * a) % p]
        bez = poly_add(poly_mul(u_poly, f_poly, p), poly_mul(v_poly, fp_poly, p), p)
        if bez == [disc]:
            smooth_bezout_ok += 1

    # 3. Exhaustive nodal singular cubics: a = -3*c^2, b = -2*c^3 for ALL c in 1..p-1
    nodal_tested = p - 1
    nodal_disc0_ok = 0
    nodal_deg_ge1_ok = 0
    nodal_exact_factor_ok = 0
    for c in range(1, p):
        a = (-3 * c * c) % p
        b = (-2 * pow(c, 3, p)) % p
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        if disc == 0:
            nodal_disc0_ok += 1
        f_poly = [b, a, 0, 1]
        fp_poly = [a, 0, 3 % p]
        g = poly_gcd(f_poly, fp_poly, p)
        if poly_deg(g) >= 1:
            nodal_deg_ge1_ok += 1
        if g == [c % p, 1]:
            nodal_exact_factor_ok += 1

    # 4. Cuspidal singular cubic: a = 0, b = 0
    disc_cusp = 0
    g_cusp = poly_gcd([0, 0, 0, 1], [0, 0, 3 % p], p)
    cusp_ok = (disc_cusp == 0 and poly_deg(g_cusp) == 2 and g_cusp == [0, 0, 1])

    return {
        "p": p,
        "id_tested": id_tested,
        "id1_ok": id1_ok,
        "id2_ok": id2_ok,
        "smooth_checked": smooth_checked,
        "smooth_gcd1_ok": smooth_gcd1_ok,
        "smooth_bezout_ok": smooth_bezout_ok,
        "nodal_tested": nodal_tested,
        "nodal_disc0_ok": nodal_disc0_ok,
        "nodal_deg_ge1_ok": nodal_deg_ge1_ok,
        "nodal_exact_factor_ok": nodal_exact_factor_ok,
        "cusp_ok": cusp_ok,
    }


def verify_exhaustive_small(p=37):
    """Exhaustively test ALL p^2 pairs (a, b) in F_p^2 for exact iff smoothness criterion."""
    assert is_prime(p) and p > 3
    total = 0
    iff_ok = 0
    smooth_cnt = 0
    nodal_cnt = 0
    cusp_cnt = 0
    for a in range(p):
        for b in range(p):
            total += 1
            disc = (4 * pow(a, 3, p) + 27 * b * b) % p
            g = poly_gcd([b, a, 0, 1], [a, 0, 3 % p], p)
            dg = poly_deg(g)
            if (dg == 0) == (disc != 0):
                iff_ok += 1
            if dg == 0:
                smooth_cnt += 1
            elif dg == 1:
                nodal_cnt += 1
            elif dg == 2:
                cusp_cnt += 1
    return {
        "p": p,
        "total": total,
        "iff_ok": iff_ok,
        "smooth_cnt": smooth_cnt,
        "nodal_cnt": nodal_cnt,
        "cusp_cnt": cusp_cnt,
    }


def main():
    t0 = time.perf_counter()

    r1 = verify_prime(1009, seed=858301)
    r2 = verify_prime(2029, seed=858302)
    ex = verify_exhaustive_small(37)
    elapsed = time.perf_counter() - t0

    all_ok = (
        r1["id1_ok"] == r1["id_tested"]
        and r1["id2_ok"] == r1["id_tested"]
        and r1["smooth_gcd1_ok"] == r1["smooth_checked"]
        and r1["smooth_bezout_ok"] == r1["smooth_checked"]
        and r1["nodal_disc0_ok"] == r1["nodal_tested"]
        and r1["nodal_deg_ge1_ok"] == r1["nodal_tested"]
        and r1["nodal_exact_factor_ok"] == r1["nodal_tested"]
        and r1["cusp_ok"]
        and r2["id1_ok"] == r2["id_tested"]
        and r2["id2_ok"] == r2["id_tested"]
        and r2["smooth_gcd1_ok"] == r2["smooth_checked"]
        and r2["smooth_bezout_ok"] == r2["smooth_checked"]
        and r2["nodal_disc0_ok"] == r2["nodal_tested"]
        and r2["nodal_deg_ge1_ok"] == r2["nodal_tested"]
        and r2["nodal_exact_factor_ok"] == r2["nodal_tested"]
        and r2["cusp_ok"]
        and ex["iff_ok"] == ex["total"]
        and ex["smooth_cnt"] == 37 * 36
        and ex["nodal_cnt"] == 36
        and ex["cusp_cnt"] == 1
    )

    out = {
        "task": "T-8583",
        "theorem": "ECDLP.R375.H3",
        "p1": r1["p"],
        "p1_id1_passed": r1["id1_ok"],
        "p1_id2_passed": r1["id2_ok"],
        "p1_smooth_tested": r1["smooth_checked"],
        "p1_smooth_gcd1_passed": r1["smooth_gcd1_ok"],
        "p1_smooth_bezout_passed": r1["smooth_bezout_ok"],
        "p1_nodal_tested": r1["nodal_tested"],
        "p1_nodal_exact_gcd_passed": r1["nodal_exact_factor_ok"],
        "p1_cusp_ok": r1["cusp_ok"],
        "p2": r2["p"],
        "p2_id1_passed": r2["id1_ok"],
        "p2_id2_passed": r2["id2_ok"],
        "p2_smooth_tested": r2["smooth_checked"],
        "p2_smooth_gcd1_passed": r2["smooth_gcd1_ok"],
        "p2_smooth_bezout_passed": r2["smooth_bezout_ok"],
        "p2_nodal_tested": r2["nodal_tested"],
        "p2_nodal_exact_gcd_passed": r2["nodal_exact_factor_ok"],
        "p2_cusp_ok": r2["cusp_ok"],
        "exhaustive_p": ex["p"],
        "exhaustive_pairs_total": ex["total"],
        "exhaustive_iff_passed": ex["iff_ok"],
        "exhaustive_smooth_count": ex["smooth_cnt"],
        "exhaustive_nodal_count": ex["nodal_cnt"],
        "exhaustive_cusp_count": ex["cusp_cnt"],
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8583 verification in {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
