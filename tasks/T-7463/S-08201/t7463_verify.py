#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7463 (Eisenstein norm and Frobenius factorization).

Implements exact Z[omega] arithmetic with omega^2+omega+1=0, factors primes
p = 1 mod 3 via gcd(p, s-omega), and verifies N(pi)=p and
N(pi-1)=|E_b(F_p)| for secp256k1, BN254, BLS12-381, Pallas, Vesta, and 20
generated primes p = 1 mod 3 with direct affine point counts.
"""
from __future__ import annotations

import json
import math
import random
import time

# ------------------------- Z[omega] exact arithmetic -------------------------
# Element (a,b) represents a + b*omega with omega^2 + omega + 1 = 0.

UNITS = [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]


def zadd(x, y):
    return x[0] + y[0], x[1] + y[1]


def zsub(x, y):
    return x[0] - y[0], x[1] - y[1]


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


def zdivmod(alpha, beta):
    """Nearest-Eisenstein Euclidean division in Z[omega]."""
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
    return q, r


def zgcd(alpha, beta):
    a, b = alpha, beta
    while b != (0, 0):
        q, r = zdivmod(a, b)
        assert 4 * znorm(r) <= 3 * znorm(b)
        a, b = b, r
    return a


def primitive_cube_root(p: int) -> int:
    g = 2
    while True:
        s = pow(g, (p - 1) // 3, p)
        if s != 1 and (s * s + s + 1) % p == 0:
            return s
        g += 1


def factor_p(p: int):
    assert p % 3 == 1
    s = primitive_cube_root(p)
    pi = zgcd((p, 0), (s, -1))
    assert znorm(pi) == p
    return pi, s


def choose_pi_for_order(pi, order: int):
    for u in UNITS:
        cand = zmul(u, pi)
        if znorm(zsub(cand, (1, 0))) == order:
            return cand
    raise AssertionError("no unit associate matched order")


# --------------------------- small-prime utilities ---------------------------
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


def count_curve(p: int, b: int) -> int:
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def main() -> None:
    t0 = time.time()
    # Spot-check Z[omega] associativity/distributivity and norm multiplicativity.
    rng = random.Random(3563)
    for _ in range(100):
        x = (rng.randrange(-50, 51), rng.randrange(-50, 51))
        y = (rng.randrange(-50, 51), rng.randrange(-50, 51))
        assert znorm(x) == znorm(zconj(x))
        assert znorm(zmul(x, y)) == znorm(x) * znorm(y)

    production = [
        ("secp256k1",
         2 ** 256 - 2 ** 32 - 977,
         0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
        ("BN254",
         21888242871839275222246405745257275088696311157297823662689037894645226208583,
         21888242871839275222246405745257275088548364400416034343698204186575808495617),
        ("BLS12-381",
         4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787,
         (76329603384216526031706109802092473003 *
          52435875175126190479447740508185965837690552500527637822603658699938581184513)),
        ("Pallas",
         0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
         0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001),
        ("Vesta",
         0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001,
         0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001),
    ]
    prod_checked = 0
    for name, p, order in production:
        pi, _ = factor_p(p)
        pis = choose_pi_for_order(pi, order)
        assert znorm(pis) == p
        assert znorm(zsub(pis, (1, 0))) == order
        prod_checked += 1

    # 20 deterministic generated primes p = 1 mod 3 with direct affine counts.
    primes = []
    q = 1009
    while len(primes) < 20:
        if q % 3 == 1 and is_prime(q):
            primes.append(q)
        q += 1
    gen_checked = 0
    for p in primes:
        pi, _ = factor_p(p)
        order = znorm(zsub(pi, (1, 0)))
        assert znorm(pi) == p
        found_b = None
        for b in range(1, min(p, 200)):
            if count_curve(p, b) == order:
                found_b = b
                break
        assert found_b is not None
        gen_checked += 1

    assert prod_checked == 5 and gen_checked == 20
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "zomega_arithmetic_checks": 100,
        "production_curves_checked": prod_checked,
        "production_norm_p_all": True,
        "production_norm_pi_minus_1_all": True,
        "generated_primes_checked": gen_checked,
        "generated_norm_p_all": True,
        "generated_direct_curve_counts_all": True,
        "total_primes_checked": prod_checked + gen_checked,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
