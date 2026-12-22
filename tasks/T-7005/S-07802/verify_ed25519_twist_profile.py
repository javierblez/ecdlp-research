#!/usr/bin/env python3
"""Pure-stdlib verifier for the Ed25519 twist-order/cofactor/torsion profile.

The Lean artifact proves primality of p, l, and Q with full Lucas certificate
trees.  This verifier performs an independent arithmetic check: Miller-Rabin
screening plus the top-level Lucas root congruences, the exact twist-order
factorization and trace/size/cofactor arithmetic, and the explicit rational
2- and 4-torsion point equations and doubling relation on the twist.
"""
from __future__ import annotations

import json
import math
import time

P = 2 ** 255 - 19
L = 2 ** 252 + 27742317777372353535851937790883648493
Q = 14474011154664524427946373126085988481603263447650325797860494125407373907997
MAIN_ORDER = 8 * L
TWIST_ORDER = 2 * P + 2 - 8 * L
MAIN_TRACE = P + 1 - MAIN_ORDER
TWIST_TRACE = P + 1 - TWIST_ORDER

SHORT_A4_INT = 27 * (-486664) ** 2 * (3 - 486662 ** 2)
SHORT_A6_INT = 27 * 486662 * (-486664) ** 3 * (2 * 486662 ** 2 - 9)
TWIST_A4 = (4 * SHORT_A4_INT) % P
TWIST_A6 = (8 * SHORT_A6_INT) % P

TORSION2_X = -1421045253408
TORSION4_X = -1421036493456
TORSION4_Y = 26055112261112442687307428143986484350843444809434932773392435474245342789190


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in small + [41, 43, 47, 53, 59, 61, 67, 71]:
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


def check_lucas_top(n: int, root: int, prime_factors: list[int]) -> bool:
    if pow(root, n - 1, n) != 1:
        return False
    for q in prime_factors:
        if (n - 1) % q != 0:
            return False
        if pow(root, (n - 1) // q, n) == 1:
            return False
    return True


def twist_rhs(x: int) -> int:
    return (x * x * x + TWIST_A4 * x + TWIST_A6) % P


def main() -> None:
    t0 = time.time()

    assert P == 2 ** 255 - 19
    assert L == 2 ** 252 + 27742317777372353535851937790883648493
    assert MAIN_ORDER == 8 * L
    assert TWIST_ORDER == 2 * P + 2 - 8 * L
    assert TWIST_ORDER == 4 * Q
    assert MAIN_TRACE == -221938542218978828286815502327069187962
    assert TWIST_TRACE == 221938542218978828286815502327069187962
    assert TWIST_TRACE == -MAIN_TRACE
    assert TWIST_ORDER == P + 1 + MAIN_TRACE

    assert 2 ** 254 < P < 2 ** 255
    assert 2 ** 252 < L < 2 ** 253
    assert 2 ** 252 < Q < 2 ** 253
    assert 2 ** 254 < TWIST_ORDER < 2 ** 255
    assert (P.bit_length(), L.bit_length(), Q.bit_length(), TWIST_ORDER.bit_length()) == (255, 253, 253, 255)

    assert math.gcd(4, Q) == 1
    assert math.gcd(8, L) == 1
    assert TWIST_ORDER % 8 == 4
    assert TWIST_ORDER % 8 != 0

    assert is_probable_prime(P) and is_probable_prime(L) and is_probable_prime(Q)
    assert check_lucas_top(P, 2, [
        2, 3, 65147,
        74058212732561358302231226437062788676166966415465897661863160754340907,
    ])
    assert check_lucas_top(L, 2, [
        2, 3, 11,
        198211423230930754013084525763697,
        276602624281642239937218680557139826668747,
    ])
    assert check_lucas_top(Q, 2, [
        2, 79, 117223, 6418733, 2220636239,
        27413359092552162435694767700453926735143482401279781,
    ])

    # Nonsingular twist short Weierstrass model.
    disc = (-16 * (4 * TWIST_A4 ** 3 + 27 * TWIST_A6 ** 2)) % P
    assert disc != 0

    # Explicit rational 2-torsion point (x2, 0).
    x2 = TORSION2_X % P
    assert x2 != 0
    assert (0 - twist_rhs(x2)) % P == 0

    # Explicit rational 4-torsion point (x4, y4): nonzero denominator and
    # tangent doubling equals (x2, 0), so 2*P4 = P2 and 4*P4 = O.
    x4 = TORSION4_X % P
    y4 = TORSION4_Y % P
    assert x4 != x2 and y4 != 0
    assert (y4 * y4 - twist_rhs(x4)) % P == 0
    slope = (3 * x4 * x4 + TWIST_A4) * pow(2 * y4, -1, P) % P
    x_double = (slope * slope - 2 * x4) % P
    y_double = (slope * (x4 - x_double) - y4) % P
    assert (x_double, y_double) == (x2, 0)

    assert time.time() - t0 < 10.0
    print(json.dumps({
        "cofactor_coprime": True,
        "four_torsion_doubling": True,
        "ok": True,
        "prime_checks": True,
        "twist_order_factorization": True,
        "two_torsion_point": True,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
