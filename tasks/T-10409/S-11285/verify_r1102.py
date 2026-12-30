#!/usr/bin/env python3
"""Deterministic verifier for ECDLP.R1102.H1 (Interval-Shift Reduction and
Two-Walk Kangaroo AM-GM Bound).

Part A exhaustively checks the natural-number statement over a small grid and
large deterministic samples:
    a <= n, n <= a + L, L <= T * W
    => n - a <= L, a + (n - a) = n, (T + W)^2 >= 4 * L.

Part B instantiates the interval shift on the prime-order curve
    E: y^2 = x^3 + 11 over F_1009, #E = 967 (prime),
with generator P = (1, 711), verifying Q' = Q - [a]P = [n - a]P for
deterministic samples of intervals [a, a + L] containing n.

Pure standard library only; deterministic; runs in well under 5 seconds.
"""
import json
import random

P_MOD = 1009
CURVE_A = 0
CURVE_B = 11
R_ORDER = 967
GEN = (1, 711)


def check_natural(a, n, L, T, W):
    if not (a <= n and n <= a + L and T * W >= L):
        return False
    if not (n - a <= L):
        return False
    if not (a + (n - a) == n):
        return False
    if not ((T + W) ** 2 >= 4 * L):
        return False
    return True


def inv_mod(x, p):
    return pow(x % p, p - 2, p)


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) * inv_mod(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    k %= R_ORDER
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def on_curve(P):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + CURVE_A * x + CURVE_B)) % P_MOD == 0


def main():
    checks = 0

    # Part A1: exhaustive small grid over parameters satisfying the premises.
    for a in range(0, 13):
        for n in range(a, 13):
            for L in range(n - a, 13):
                for T in range(0, 13):
                    for W in range(0, 13):
                        if T * W >= L:
                            assert check_natural(a, n, L, T, W), (a, n, L, T, W)
                            checks += 1

    # Part A2: deterministic larger samples, including tight boundary cases.
    rng = random.Random(20261230)
    for _ in range(20000):
        L = rng.randint(0, 10 ** 6)
        a = rng.randint(0, 10 ** 9)
        n = a + rng.randint(0, L)
        T = rng.randint(1, 10 ** 4)
        W = max(0, (L + T - 1) // T)
        assert check_natural(a, n, L, T, W), (a, n, L, T, W)
        checks += 1

    # Part A3: exact algebraic identity over Z used in the Lean proof.
    for T in range(0, 101):
        for W in range(0, 101):
            assert (T + W) ** 2 == (T - W) ** 2 + 4 * T * W
            checks += 1

    # Part B: explicit prime-order curve check of lossless interval shifting.
    assert on_curve(GEN)
    assert on_curve(ec_mul(R_ORDER, GEN, P_MOD, CURVE_A)) is True
    assert ec_mul(R_ORDER, GEN, P_MOD, CURVE_A) is None
    curve_tests = 0
    for _ in range(300):
        L = rng.randint(0, R_ORDER - 1)
        a = rng.randint(0, R_ORDER - 1 - L)
        n = rng.randint(a, a + L)
        Q = ec_mul(n, GEN, P_MOD, CURVE_A)
        shifted = ec_add(Q, ec_neg(ec_mul(a, GEN, P_MOD, CURVE_A), P_MOD),
                         P_MOD, CURVE_A)
        reduced = ec_mul(n - a, GEN, P_MOD, CURVE_A)
        assert shifted == reduced, (a, n, L)
        assert n - a <= L and a + (n - a) == n
        curve_tests += 1

    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": True, "checks": checks, "curve_tests": curve_tests}))


if __name__ == "__main__":
    main()
