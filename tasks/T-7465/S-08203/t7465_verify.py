#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7465 (Eisenstein Euclidean contraction and GLV).

Implements Euclidean gcd in Z[omega] with nearest-Eisenstein rounding,
verifies 4 N(r) <= 3 N(b) at every division step, factors p = pi*conj(pi)
via gcd(p, s-omega), and computes short GLV decompositions on secp256k1,
BN254, BLS12-381, Pallas, Vesta, and 20 generated primes p = 1 mod 3.
"""
from __future__ import annotations

import json
import math
import random
import time

UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
DIV_STEPS = 0


def zmul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def zconj(x):
    a, b = x
    return a - b, -b


def znorm(x):
    a, b = x
    return a * a - a * b + b * b


def zsub(x, y):
    return x[0] - y[0], x[1] - y[1]


def zdivmod(alpha, beta):
    """Nearest-Eisenstein Euclidean division with contraction assertion."""
    global DIV_STEPS
    N = znorm(beta)
    prod = zmul(alpha, zconj(beta))
    u, v = prod
    m0, n0 = u // N, v // N
    best = None
    bq = (0, 0)
    for m in range(m0 - 2, m0 + 4):
        for n in range(n0 - 2, n0 + 4):
            nr = znorm((u - m * N, v - n * N))
            if best is None or nr < best:
                best = nr
                bq = (m, n)
    q = bq
    r = zsub(alpha, zmul(q, beta))
    assert 4 * znorm(r) <= 3 * znorm(beta)
    DIV_STEPS += 1
    return q, r


def zgcd(alpha, beta):
    a, b = alpha, beta
    while b != (0, 0):
        q, r = zdivmod(a, b)
        a, b = b, r
    return a


def factor_p(p: int):
    g = 2
    while True:
        s = pow(g, (p - 1) // 3, p)
        if s != 1 and (s * s + s + 1) % p == 0:
            break
        g += 1
    pi = zgcd((p, 0), (s, -1))
    assert znorm(pi) == p
    assert zmul(pi, zconj(pi)) == (p, 0)
    return pi


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def round_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    q, r = divmod(num, den)
    if 2 * r >= den:
        q += 1
    return q


def gauss_reduce(b1, b2):
    def dot(x, y):
        return x[0] * y[0] + x[1] * y[1]

    def n2(x):
        return x[0] * x[0] + x[1] * x[1]

    while True:
        if n2(b2) < n2(b1):
            b1, b2 = b2, b1
        mu = round_div(dot(b1, b2), n2(b1))
        if mu == 0:
            break
        b2 = (b2[0] - mu * b1[0], b2[1] - mu * b1[1])
    return b1, b2


def glv_decompose(k: int, r: int, lam: int):
    alpha = zgcd((r, 0), (lam, -1))
    assert znorm(alpha) == r
    u, v = alpha
    assert (u + v * lam) % r == 0
    b1 = (u, v)
    b2 = (-v, u - v)
    assert (b1[0] + b1[1] * lam) % r == 0
    assert (b2[0] + b2[1] * lam) % r == 0
    assert abs(b1[0] * b2[1] - b1[1] * b2[0]) == r
    rb1, rb2 = gauss_reduce(b1, b2)
    det = rb1[0] * rb2[1] - rb1[1] * rb2[0]
    c1 = round_div(k * rb2[1], det)
    c2 = round_div(-rb1[1] * k, det)
    best = None
    best_pair = None
    for d1 in range(-2, 3):
        for d2 in range(-2, 3):
            m1, m2 = c1 + d1, c2 + d2
            x = m1 * rb1[0] + m2 * rb2[0]
            y = m1 * rb1[1] + m2 * rb2[1]
            k1, k2 = k - x, -y
            val = k1 * k1 + k2 * k2
            if best is None or val < best:
                best = val
                best_pair = (k1, k2)
    k1, k2 = best_pair
    assert (k1 + k2 * lam - k) % r == 0
    assert k1 * k1 + k2 * k2 <= r
    return k1, k2


def lambda_from_pi(pi, r: int) -> int:
    a, b = pi
    b %= r
    assert math.gcd(b, r) == 1
    lam = ((1 - a) % r) * pow(b, -1, r) % r
    assert (lam * lam + lam + 1) % r == 0
    return lam


def main() -> None:
    t0 = time.time()
    production = [
        ("secp256k1",
         2 ** 256 - 2 ** 32 - 977,
         0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
         0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
        ("BN254",
         21888242871839275222246405745257275088696311157297823662689037894645226208583,
         21888242871839275222246405745257275088548364400416034343698204186575808495617,
         21888242871839275222246405745257275088548364400416034343698204186575808495617),
        ("BLS12-381",
         4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787,
         76329603384216526031706109802092473003 *
         52435875175126190479447740508185965837690552500527637822603658699938581184513,
         52435875175126190479447740508185965837690552500527637822603658699938581184513),
        ("Pallas",
         0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
         0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001,
         0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001),
        ("Vesta",
         0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001,
         0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
         0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001),
    ]

    prod_ok = 0
    glv_checked = 0
    max_norm_ratio = 0.0

    for ci, (name, p, group_order, r_glv) in enumerate(production):
        pi0 = factor_p(p)
        chosen = None
        for u in UNITS:
            cand = zmul(u, pi0)
            if znorm(zsub(cand, (1, 0))) == group_order:
                chosen = cand
                break
        assert chosen is not None
        assert znorm(chosen) == p
        assert zmul(chosen, zconj(chosen)) == (p, 0)
        prod_ok += 1

        lam = lambda_from_pi(chosen, r_glv)
        rng = random.Random(7465 + 100 * ci)
        for _ in range(10):
            k = rng.randrange(1, r_glv)
            k1, k2 = glv_decompose(k, r_glv, lam)
            max_norm_ratio = max(max_norm_ratio, (k1 * k1 + k2 * k2) / r_glv)
            glv_checked += 1

    # Generate 20 primes p = 1 mod 3 with a prime-order j=0 twist using CM units.
    gen_records = []
    q = 1009
    while len(gen_records) < 20 and q < 5000:
        if q % 3 == 1 and is_prime(q):
            pi0 = factor_p(q)
            for u in UNITS:
                pi = zmul(u, pi0)
                r = znorm(zsub(pi, (1, 0)))
                if r > 3 and r % 3 == 1 and is_prime(r):
                    a, b = pi
                    if b % r != 0 and math.gcd(b % r, r) == 1:
                        lam = lambda_from_pi(pi, r)
                        gen_records.append((q, pi, r, lam))
                        break
        q += 1
    assert len(gen_records) == 20

    gen_ok = 0
    for gi, (p, pi, r, lam) in enumerate(gen_records):
        assert znorm(pi) == p
        assert zmul(pi, zconj(pi)) == (p, 0)
        assert znorm(zsub(pi, (1, 0))) == r
        gen_ok += 1
        rng = random.Random(7465 + 5000 + gi)
        for _ in range(10):
            k = rng.randrange(1, r)
            k1, k2 = glv_decompose(k, r, lam)
            max_norm_ratio = max(max_norm_ratio, (k1 * k1 + k2 * k2) / r)
            glv_checked += 1

    assert prod_ok == 5 and gen_ok == 20
    assert DIV_STEPS > 0
    assert max_norm_ratio <= 1.0
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "division_steps_checked": DIV_STEPS,
        "all_division_steps_contraction": True,
        "production_curves_factorized": prod_ok,
        "generated_primes_factorized": gen_ok,
        "exact_p_eq_pi_conj_pi_all": True,
        "glv_decompositions_checked": glv_checked,
        "all_glv_decompositions_valid": True,
        "all_glv_decompositions_short": True,
        "max_glv_norm_sq_over_r": round(max_norm_ratio, 4),
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
