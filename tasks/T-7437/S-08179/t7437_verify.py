#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7437 (extended Ed25519 coordinates).

Implements Hisil-Wong-Carter-Dawson extended twisted Edwards coordinates
(X:Y:Z:T), T = XY/Z, for a = -1, compares 50 random 256-bit scalar
multiplications with affine Ed25519 arithmetic, and verifies the RFC 8032
Ed25519 basepoint has exact prime order ell with [ell]B = (0,1).
"""
from __future__ import annotations

import json
import random
import time

P = 2 ** 255 - 19
A_ED = (-1) % P
D_ED = (-121665 * pow(121666, -1, P)) % P
ELL = 2 ** 252 + 0x14def9dea2f79cd65812631a5cf5d3ed
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960
MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in MR_BASES[:12]:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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


def on_curve(Pt) -> bool:
    x, y = Pt
    return (A_ED * x * x + y * y - 1 - D_ED * x * x * y * y) % P == 0


def aff_add(Pt, Qt):
    x1, y1 = Pt
    x2, y2 = Qt
    t = x1 * x2 * y1 * y2 % P
    dx = (1 + D_ED * t) % P
    dy = (1 - D_ED * t) % P
    assert dx != 0 and dy != 0
    x3 = (x1 * y2 + y1 * x2) * pow(dx, -1, P) % P
    y3 = (y1 * y2 - A_ED * x1 * x2) * pow(dy, -1, P) % P
    return x3, y3


def aff_mul(k: int, Pt):
    R = (0, 1)
    Q = Pt
    while k:
        if k & 1:
            R = aff_add(R, Q)
        Q = aff_add(Q, Q)
        k >>= 1
    return R


def ext_identity():
    return 0, 1, 1, 0


def ext_from_aff(x: int, y: int):
    return x, y, 1, x * y % P


def ext_add(E1, E2):
    X1, Y1, Z1, T1 = E1
    X2, Y2, Z2, T2 = E2
    A = X1 * X2 % P
    B = Y1 * Y2 % P
    C = D_ED * T1 * T2 % P
    D = Z1 * Z2 % P
    E = ((X1 + Y1) * (X2 + Y2) - A - B) % P
    F = (D - C) % P
    G = (D + C) % P
    H = (B - A_ED * A) % P
    X3 = E * F % P
    Y3 = G * H % P
    T3 = E * H % P
    Z3 = F * G % P
    return X3, Y3, Z3, T3


def ext_mul(k: int, E):
    R = ext_identity()
    Q = E
    while k:
        if k & 1:
            R = ext_add(R, Q)
        Q = ext_add(Q, Q)
        k >>= 1
    return R


def ext_to_aff(E):
    X, Y, Z, T = E
    assert Z % P != 0
    assert T * Z % P == X * Y % P
    x = X * pow(Z, -1, P) % P
    y = Y * pow(Z, -1, P) % P
    assert on_curve((x, y))
    return x, y


def main() -> None:
    t0 = time.time()
    base_aff = (BX, BY)
    assert on_curve(base_aff)
    assert base_aff != (0, 1)
    base_ext = ext_from_aff(BX, BY)
    rng = random.Random(7437)
    checked = 0
    for _ in range(50):
        k = rng.randrange(1, 2 ** 256)
        E = ext_mul(k, base_ext)
        ep = ext_to_aff(E)
        ap = aff_mul(k, base_aff)
        assert ep == ap
        checked += 1
    assert checked == 50
    # RFC 8032 Ed25519 basepoint exact prime order ell.
    assert is_probable_prime(ELL)
    ell_ext = ext_mul(ELL, base_ext)
    ell_aff = ext_to_aff(ell_ext)
    assert ell_aff == (0, 1)
    assert aff_mul(ELL, base_aff) == (0, 1)
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "extended_scalars_checked": checked,
        "affine_matches": checked,
        "basepoint_order_ell": True,
        "ell_prime_probable": True,
        "extended_T_relation": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
