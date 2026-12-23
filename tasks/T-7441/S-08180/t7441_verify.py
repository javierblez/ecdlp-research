#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7441 (Pasta 2-cycle trace invariant).

Verifies exact primality of the 255-bit Pallas/Vesta primes via recursive
Lucas primality certificates, t_p + t_q = 2, the curve y^2 = x^3 + 5,
[q]G_Pallas = O, [p]G_Vesta = O, and the GLV endomorphisms phi(G) = lambda G.
"""
from __future__ import annotations

import json
import math
import time

P_PALLAS = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
Q_VESTA = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

# Complete factorizations of n-1 needed for rigorous recursive Lucas proofs.
FACTORIZATIONS = {
    P_PALLAS: {
        2: 32, 3: 1, 463: 1,
        539204044132271846773: 1,
        8999194758858563409123804352480028797519453: 1,
    },
    Q_VESTA: {
        2: 32, 3: 2, 1709: 1, 24859: 1,
        1690502597179744445941507: 1,
        10427374428728808478656897599072717: 1,
    },
    539204044132271846773: {
        2: 2, 3: 5, 89: 1, 14923: 1, 417677162933: 1,
    },
    8999194758858563409123804352480028797519453: {
        2: 2, 3: 4, 11: 1, 2531: 1, 115603: 1, 1197907: 1,
        22160661629: 1, 325086459374267: 1,
    },
    1690502597179744445941507: {
        2: 1, 3: 1, 13: 1, 4129989133: 1, 5247740253619: 1,
    },
    10427374428728808478656897599072717: {
        2: 2, 294793: 1, 4229279: 1, 399082391: 1, 5239247429827: 1,
    },
}

LUCAS_WITNESSES = {
    P_PALLAS: {
        2: 5, 3: 2, 463: 2,
        539204044132271846773: 2,
        8999194758858563409123804352480028797519453: 2,
    },
    Q_VESTA: {
        2: 5, 3: 2, 1709: 2, 24859: 2,
        1690502597179744445941507: 2,
        10427374428728808478656897599072717: 2,
    },
    539204044132271846773: {
        2: 2, 3: 3, 89: 2, 14923: 2, 417677162933: 2,
    },
    8999194758858563409123804352480028797519453: {
        2: 2, 3: 2, 11: 2, 2531: 2, 115603: 2, 1197907: 2,
        22160661629: 2, 325086459374267: 2,
    },
    1690502597179744445941507: {
        2: 2, 3: 2, 13: 2, 4129989133: 2, 5247740253619: 2,
    },
    10427374428728808478656897599072717: {
        2: 2, 294793: 2, 4229279: 2, 399082391: 2, 5239247429827: 2,
    },
}


def is_prime_mr64(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 2^64 (known seven-base set)."""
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


def is_prime_exact(n: int, _stack: tuple[int, ...] = ()) -> bool:
    """Exact primality via recursive Lucas certificate / deterministic 64-bit MR."""
    if n < (1 << 64):
        return is_prime_mr64(n)
    if n in _stack:
        raise ValueError("cycle in primality certificate")
    factors = FACTORIZATIONS[n]
    product = 1
    for pr, exp in factors.items():
        if not is_prime_exact(pr, _stack + (n,)):
            return False
        product *= pr ** exp
    if product != n - 1:
        return False
    for pr in factors:
        a = LUCAS_WITNESSES[n][pr]
        if pow(a, n - 1, n) != 1:
            return False
        if math.gcd(pow(a, (n - 1) // pr, n) - 1, n) != 1:
            return False
    return True


def ec_add(Pt, Qt, mod: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, mod) % mod
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def ec_mul(k: int, Pt, mod: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = ec_add(R, Q, mod)
        Q = ec_add(Q, Q, mod)
        k >>= 1
    return R


def primitive_cube_root(mod: int) -> int:
    for g in range(2, 100):
        b = pow(g, (mod - 1) // 3, mod)
        if b != 1:
            assert (b * b + b + 1) % mod == 0
            return b
    raise RuntimeError("no cube root found")


def main() -> None:
    t0 = time.time()
    p, q = P_PALLAS, Q_VESTA
    # Exact prime proofs (recursive Lucas certificates, no probabilistic claim).
    assert is_prime_exact(p) and is_prime_exact(q)
    tp = p + 1 - q
    tq = q + 1 - p
    assert tp + tq == 2
    # Generator points on y^2 = x^3 + 5: G = (-1, 2).
    G_pal = (p - 1, 2)
    G_ves = (q - 1, 2)
    assert (G_pal[1] ** 2 - (G_pal[0] ** 3 + 5)) % p == 0
    assert (G_ves[1] ** 2 - (G_ves[0] ** 3 + 5)) % q == 0
    assert ec_mul(q, G_pal, p) is None
    assert ec_mul(p, G_ves, q) is None
    # GLV cube roots and endomorphisms phi(x, y) = (beta * x, y).
    beta_p = primitive_cube_root(p)
    beta_q = primitive_cube_root(q)
    phi_pal = ((beta_p * G_pal[0]) % p, G_pal[1])
    phi_ves = ((beta_q * G_ves[0]) % q, G_ves[1])
    lambda_pal = beta_q * beta_q % q
    lambda_ves = beta_p * beta_p % p
    assert (lambda_pal * lambda_pal + lambda_pal + 1) % q == 0
    assert (lambda_ves * lambda_ves + lambda_ves + 1) % p == 0
    assert ec_mul(lambda_pal, G_pal, p) == phi_pal
    assert ec_mul(lambda_ves, G_ves, q) == phi_ves
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "p_prime_exact": True,
        "q_prime_exact": True,
        "trace_sum_equal_2": True,
        "pallas_exact_order_q": True,
        "vesta_exact_order_p": True,
        "glv_pallas": True,
        "glv_vesta": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
