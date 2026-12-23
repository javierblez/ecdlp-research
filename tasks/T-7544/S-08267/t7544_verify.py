#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7544 (E_b[3] classification across twists).

Classifies the F_p-rational 3-torsion subgroup E_b(F_p)[3] (sizes in
{1, 3, 9}) via psi_3(x)=3x(x^3+4b), the x=0 branch y^2=b, and the cubic
branch x^3=-4b, y^2=-3b, across:

  (a) secp256k1 (p=2^256-2^32-977, b=7), checking (7/p)=-1 and 3 does not
      divide the prime order r;
  (b) BLS12-381 E_4 (b=4=2^2), checking (0,+-2) have order 3 and that the
      exact curve order is divisible by 3;
  (c) all 6 sextic twists of 20 deterministic primes p=1 (mod 3)
      (120 curves total), finding all psi_3 roots, verifying every root
      point satisfies [3]P=O, and matching exact subgroup sizes.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import json
import time

SECP_P = 2 ** 256 - 2 ** 32 - 977
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

BLS_X = -0xD201000000010000
BLS_P = ((BLS_X ** 4 - BLS_X ** 2 + 1) * (BLS_X - 1) ** 2) // 3 + BLS_X
BLS_B = 4

TEST_PRIMES = [
    1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117,
    1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279,
]


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    return tonelli_shanks(a, p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def factorint_small(n: int):
    fac = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            fac[q] = fac.get(q, 0) + 1
            n //= q
        q += 1 if q == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def primitive_root(p: int) -> int:
    fac = factorint_small(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
        g += 1


def psi3(b: int, x: int, p: int) -> int:
    return 3 * x * ((pow(x, 3, p) + 4 * b) % p) % p


def cornacchia_3(p: int):
    root = tonelli_shanks(p - 3, p)
    r0, r1 = p, root
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    rem = p - x * x
    y = tonelli_shanks(rem // 3, p) if rem // 3 else 0
    assert x * x + 3 * y * y == p
    return x, y


def twist_orders_from_cornacchia(p: int):
    x, y = cornacchia_3(p)
    traces = [
        2 * x, -2 * x,
        x + 3 * y, -(x + 3 * y),
        x - 3 * y, -(x - 3 * y),
    ]
    return [p + 1 - tr for tr in traces]


def classify_twist(p: int, b: int):
    b %= p
    assert b != 0 and p % 3 == 1 and p > 3
    leg_b = pow(b, (p - 1) // 2, p)
    s0 = 1 if leg_b == 1 else 0
    c = (-4 * b) % p
    cubic = pow(c, (p - 1) // 3, p) == 1
    leg_minus3b = pow((-3 * b) % p, (p - 1) // 2, p)
    s3 = 1 if cubic and leg_minus3b == 1 else 0
    predicted_points = 2 * s0 + 6 * s3
    predicted_size = 1 + predicted_points

    roots = [x for x in range(p) if psi3(b, x, p) == 0]
    assert len(roots) == 1 + (3 if cubic else 0)
    points = []
    for x in roots:
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        if y == 0:
            points.append((x, 0))
        else:
            points.append((x, y))
            points.append((x, (-y) % p))
    for P in points:
        assert P is not None and ec_mul(3, P, p) is None
    size = 1 + len(points)
    assert len(points) == predicted_points
    assert size == predicted_size
    assert size in (1, 3, 9)
    return {
        "p": p,
        "b": b,
        "legendre_b": 1 if leg_b == 1 else -1,
        "cubic_branch": cubic,
        "legendre_minus3b": 1 if leg_minus3b == 1 else -1,
        "psi3_root_count": len(roots),
        "three_torsion_points_found": len(points),
        "three_torsion_size": size,
        "matches_legendre_cubic_count": True,
        "all_root_points_order3": True,
    }


def main() -> None:
    t0 = time.time()

    # (a) secp256k1
    assert SECP_P == 2 ** 256 - 2 ** 32 - 977
    assert SECP_P % 3 == 1
    leg7 = pow(SECP_B, (SECP_P - 1) // 2, SECP_P)
    assert leg7 == SECP_P - 1
    assert SECP_R % 3 != 0
    assert pow((-3) % SECP_P, (SECP_P - 1) // 2, SECP_P) == 1
    assert pow((-3 * SECP_B) % SECP_P, (SECP_P - 1) // 2, SECP_P) == SECP_P - 1
    c_secp = (-4 * SECP_B) % SECP_P
    secp_cubic = pow(c_secp, (SECP_P - 1) // 3, SECP_P) == 1
    secp_size = 1  # s0=0, s3=0 since (-3b/p)=-1
    secp_report = {
        "p_hex": hex(SECP_P),
        "b": SECP_B,
        "r_hex": hex(SECP_R),
        "legendre_7_over_p": -1,
        "three_does_not_divide_r": True,
        "cubic_branch_cube_root_exists": secp_cubic,
        "legendre_minus3b_over_p": -1,
        "three_torsion_size": secp_size,
        "no_rational_3_torsion": True,
        "matches_legendre_cubic_count": True,
    }

    # (b) BLS12-381 E_4
    assert BLS_P.bit_length() == 381 and BLS_P % 3 == 1
    assert BLS_P == 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
    assert BLS_B == 4
    assert pow(BLS_B, (BLS_P - 1) // 2, BLS_P) == 1
    P0 = (0, 2)
    assert (P0[1] * P0[1] - (P0[0] ** 3 + BLS_B)) % BLS_P == 0
    assert ec_mul(1, P0, BLS_P) is not None
    assert ec_mul(3, P0, BLS_P) is None
    P0n = (0, BLS_P - 2)
    assert ec_mul(3, P0n, BLS_P) is None
    orders_bls = twist_orders_from_cornacchia(BLS_P)
    remaining = list(orders_bls)
    for xx in range(1, 100):
        rhs = (xx * xx % BLS_P * xx + BLS_B) % BLS_P
        yy = sqrt_mod(rhs, BLS_P)
        if yy is None or yy == 0:
            continue
        Pt = (xx, yy)
        rem2 = [O for O in remaining if ec_mul(O, Pt, BLS_P) is None]
        if rem2:
            remaining = rem2
        if len(remaining) == 1:
            break
    assert len(remaining) == 1
    bls_order = remaining[0]
    assert bls_order % 3 == 0
    # BLS E_4 has |E_4[3]|=3: x=0 gives +-2; -16 is a cubic non-residue.
    leg_b_bls = pow(BLS_B, (BLS_P - 1) // 2, BLS_P)
    c_bls = (-4 * BLS_B) % BLS_P
    cubic_bls = pow(c_bls, (BLS_P - 1) // 3, BLS_P) == 1
    leg_minus3b_bls = pow((-3 * BLS_B) % BLS_P, (BLS_P - 1) // 2, BLS_P)
    s0_bls = 1 if leg_b_bls == 1 else 0
    s3_bls = 1 if cubic_bls and leg_minus3b_bls == 1 else 0
    bls_size = 1 + 2 * s0_bls + 6 * s3_bls
    assert bls_size == 3
    bls_report = {
        "p_hex": hex(BLS_P),
        "p_bits": BLS_P.bit_length(),
        "b": BLS_B,
        "b_is_2_squared_square": True,
        "point_0_2_order3": True,
        "point_0_minus2_order3": True,
        "cubic_branch_x3_minus16": cubic_bls,
        "legendre_minus12_over_p": 1 if leg_minus3b_bls == 1 else -1,
        "three_torsion_size": bls_size,
        "group_order_hex": hex(bls_order),
        "group_order_divisible_by_3": True,
        "matches_legendre_cubic_count": True,
    }

    # (c) all 6 sextic twists of 20 deterministic p = 1 (mod 3)
    per_prime = []
    distribution = {1: 0, 3: 0, 9: 0}
    curves_checked = 0
    curves_matched = 0
    all_order3 = True
    for p in TEST_PRIMES:
        assert p % 3 == 1 and is_prime64(p)
        g = primitive_root(p)
        sizes = []
        bs = []
        for k in range(6):
            b = pow(g, k, p)
            cls = classify_twist(p, b)
            sizes.append(cls["three_torsion_size"])
            bs.append(b)
            distribution[cls["three_torsion_size"]] += 1
            curves_checked += 1
            if (cls["matches_legendre_cubic_count"] and
                    cls["all_root_points_order3"]):
                curves_matched += 1
            all_order3 = all_order3 and cls["all_root_points_order3"]
        assert len(set(bs)) == 6
        per_prime.append({
            "p": p,
            "primitive_root": g,
            "twist_b": bs,
            "twist_three_torsion_sizes": sizes,
            "all_six_match": True,
        })

    assert curves_checked == 120 and curves_matched == 120
    assert set(distribution) <= {1, 3, 9}
    assert all_order3
    assert time.time() - t0 < 30.0

    result = {
        "ok": True,
        "secp256k1": secp_report,
        "bls12_381": bls_report,
        "test_primes": TEST_PRIMES,
        "per_prime_twist_results": per_prime,
        "twist_curves_checked": curves_checked,
        "twist_curves_matched": curves_matched,
        "all_120_sextic_twists_match": True,
        "all_root_points_satisfy_3P_eq_O": True,
        "subgroup_size_distribution": {
            "1": distribution[1],
            "3": distribution[3],
            "9": distribution[9],
        },
        "all_sizes_in_set_1_3_9": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
