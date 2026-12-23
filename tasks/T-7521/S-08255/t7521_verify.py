#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7521 (Cornacchia 6-twist spectrum).

Implements Cornacchia's algorithm for p = x^2 + 3 y^2 (equivalently
4p = (2x)^2 + 3(2y)^2), derives the six sextic-twist traces
    [2x, -2x, x+3y, -(x+3y), x-3y, -(x-3y)],
and computes all six twist orders p + 1 - trace_k for:

  (a) secp256k1 (p = 2^256 - 2^32 - 977, b = 7), matching the known order r;
  (b) BLS12-381 base field p = (x^4 - x^2 + 1)(x - 1)^2 / 3 + x with
      x = -0xd201000000010000, b = 4, checking G1 order r divides a twist order;
  (c) ten deterministic 20-bit primes p = 1 (mod 3), brute-force counting
      points on all six curves y^2 = x^3 + g^k (k=0..5) for a primitive root g.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import json
import math
import time

SECP_P = 2 ** 256 - 2 ** 32 - 977
SECP_B = 7
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

BLS_X = -0xD201000000010000
BLS_P = ((BLS_X ** 4 - BLS_X ** 2 + 1) * (BLS_X - 1) ** 2) // 3 + BLS_X
BLS_B = 4
BLS_R = 52435875175126190479447740508185965837690552500527637822603658699938581184513

TEST_PRIMES = [
    524341, 524347, 524353, 524389, 524413,
    524497, 524509, 524521, 524593, 524599,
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


def cornacchia_3(p: int):
    """Solve p = x^2 + 3 y^2 for p = 1 (mod 3) prime."""
    assert p % 3 == 1
    root = tonelli_shanks(p - 3, p)  # sqrt(-3) mod p
    assert (root * root + 3) % p == 0
    r0, r1 = p, root
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    rem = p - x * x
    assert rem >= 0 and rem % 3 == 0
    y2 = rem // 3
    y = math.isqrt(y2)
    assert y * y == y2
    assert x * x + 3 * y * y == p
    return x, y


def twist_traces(x: int, y: int):
    # t = 2x, v = 2y => doubled traces [±2t, ±(t+3v), ±(t-3v)]
    # actual traces [t, -t, (t+3v)/2, -(t+3v)/2, (t-3v)/2, -(t-3v)/2]
    return [
        2 * x, -2 * x,
        x + 3 * y, -(x + 3 * y),
        x - 3 * y, -(x - 3 * y),
    ]


def twist_orders(p: int, x: int, y: int):
    return [p + 1 - tr for tr in twist_traces(x, y)]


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


def main() -> None:
    t0 = time.time()

    # (a) secp256k1
    x_s, y_s = cornacchia_3(SECP_P)
    tr_s = twist_traces(x_s, y_s)
    ord_s = twist_orders(SECP_P, x_s, y_s)
    assert sum(tr_s) == 0
    assert sum(tr * tr for tr in tr_s) == 12 * SECP_P
    assert sum(ord_s) == 6 * (SECP_P + 1)
    assert SECP_R in ord_s
    secp_idx = ord_s.index(SECP_R)

    # (b) BLS12-381
    assert BLS_P.bit_length() == 381 and BLS_P % 3 == 1
    assert BLS_P == 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787
    x_b, y_b = cornacchia_3(BLS_P)
    tr_b = twist_traces(x_b, y_b)
    ord_b = twist_orders(BLS_P, x_b, y_b)
    assert sum(tr_b) == 0
    assert sum(tr * tr for tr in tr_b) == 12 * BLS_P
    assert sum(ord_b) == 6 * (BLS_P + 1)
    bls_div_indices = [i for i, o in enumerate(ord_b) if o % BLS_R == 0]
    assert len(bls_div_indices) == 1
    bls_idx = bls_div_indices[0]
    bls_cofactor = ord_b[bls_idx] // BLS_R

    # (c) ten deterministic 20-bit primes, brute-force all six twists
    rows = []
    curves_checked = 0
    for p in TEST_PRIMES:
        assert p.bit_length() == 20 and p % 3 == 1 and is_prime64(p)
        x, y = cornacchia_3(p)
        tr = twist_traces(x, y)
        pred = sorted(twist_orders(p, x, y))
        assert sum(tr) == 0
        assert sum(t * t for t in tr) == 12 * p
        assert sum(pred) == 6 * (p + 1)

        leg = [-1] * p
        leg[0] = 0
        for yy in range(1, (p + 1) // 2):
            leg[(yy * yy) % p] = 1
        cubes = [(xx * xx % p) * xx % p for xx in range(p)]
        g = primitive_root(p)
        bs = [pow(g, k, p) for k in range(6)]
        actual = []
        for b in bs:
            s = 0
            for c in cubes:
                s += leg[(c + b) % p]
            actual.append(p + 1 + s)
        actual.sort()
        assert actual == pred
        curves_checked += 6
        rows.append({
            "p": p, "primitive_root": g, "cornacchia_x": x,
            "cornacchia_y": y, "six_orders_match": True,
        })

    assert curves_checked == 60
    assert time.time() - t0 < 30.0
    result = {
        "ok": True,
        "secp256k1_p_bits": SECP_P.bit_length(),
        "secp256k1_r_in_twist_orders": True,
        "secp256k1_r_twist_index": secp_idx,
        "secp256k1_r_hex": hex(SECP_R),
        "secp256k1_cornacchia_x_hex": hex(x_s),
        "secp256k1_cornacchia_y_hex": hex(y_s),
        "secp256k1_trace_sum_zero": True,
        "secp256k1_trace_sq_sum_12p": True,
        "secp256k1_order_sum_6p1": True,
        "bls12_381_p_bits": BLS_P.bit_length(),
        "bls12_381_p_formula_match": True,
        "bls12_381_g1_order_divides_twist_order": True,
        "bls12_381_g1_twist_index": bls_idx,
        "bls12_381_g1_cofactor_hex": hex(bls_cofactor),
        "bls12_381_cornacchia_x_hex": hex(x_b),
        "bls12_381_cornacchia_y_hex": hex(y_b),
        "bls12_381_trace_sum_zero": True,
        "bls12_381_trace_sq_sum_12p": True,
        "bls12_381_order_sum_6p1": True,
        "test_primes": TEST_PRIMES,
        "test_prime_rows": rows,
        "brute_force_primes": len(TEST_PRIMES),
        "brute_force_twists_per_prime": 6,
        "brute_force_curves_checked": curves_checked,
        "brute_force_all_match": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
