#!/usr/bin/env python3
"""Pure-stdlib verifier for the T-3367 Semaev S4 secp256k1 checks.

Checks:
  1. 20 deterministic secp256k1 4-tuples of affine points summing to O
     satisfy the explicit quadratic-resultant Semaev S4 evaluation = 0 mod p.
  2. On the same tuples, scaling all x-coordinates by a nontrivial cube root
     beta of unity in F_{p^2} (beta^2 + beta + 1 = 0) leaves S4 invariant.
"""

from __future__ import annotations

import json
import random
import time

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
A = 0
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


def inv(x: int) -> int:
    return pow(x % P, P - 2, P)


def point_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1) % P
    else:
        lam = (y2 - y1) * inv(x2 - x1) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def point_neg(p):
    if p is None:
        return None
    x, y = p
    return (x, (-y) % P)


def scalar_mul(k: int, pt):
    k %= N
    result = None
    addend = pt
    while k:
        if k & 1:
            result = point_add(result, addend)
        addend = point_add(addend, addend)
        k >>= 1
    return result


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


# F_{p^2} = F_p[beta] / (beta^2 + beta + 1): elements represented (re, im).
# Multiplication uses beta^2 = -beta - 1.
def fp2_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def fp2_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def fp2_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def fp2_mul(a, b):
    ar, ai = a
    br, bi = b
    # (ar + ai*beta)(br + bi*beta) = (ar*br - ai*bi) + (ar*bi + ai*br - ai*bi)*beta
    return (
        (ar * br - ai * bi) % P,
        (ar * bi + ai * br - ai * bi) % P,
    )


def fp2_pow(a, e: int):
    result = (1, 0)
    base = a
    while e:
        if e & 1:
            result = fp2_mul(result, base)
        base = fp2_mul(base, base)
        e >>= 1
    return result


FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)


def fp_embed(x: int):
    return (x % P, 0)


def pairA(u, v):
    d = fp2_sub(u, v)
    return fp2_mul(d, d)


def pairB(a, b, u, v):
    uv = fp2_mul(u, v)
    uva = fp2_add(uv, fp_embed(a))
    sumuv = fp2_add(u, v)
    term = fp2_add(fp2_mul(sumuv, uva), fp2_add(fp_embed(2 * b), FP2_ZERO))
    return fp2_mul(fp_embed((-2) % P), term)


def pairC(a, b, u, v):
    uv = fp2_mul(u, v)
    uva = fp2_sub(uv, fp_embed(a))
    sq = fp2_mul(uva, uva)
    lin = fp2_mul(fp_embed(4 * b), fp2_add(u, v))
    return fp2_sub(sq, lin)


def s4eval_fp2(a: int, b: int, x0, x1, x2, x3):
    A1 = pairA(x0, x1)
    B1 = pairB(a, b, x0, x1)
    C1 = pairC(a, b, x0, x1)
    A2 = pairA(x2, x3)
    B2 = pairB(a, b, x2, x3)
    C2 = pairC(a, b, x2, x3)
    D1 = fp2_sub(fp2_mul(A1, C2), fp2_mul(C1, A2))
    D2 = fp2_sub(fp2_mul(A1, B2), fp2_mul(B1, A2))
    D3 = fp2_sub(fp2_mul(B1, C2), fp2_mul(C1, B2))
    return fp2_sub(fp2_mul(D1, D1), fp2_mul(D2, D3))


def main() -> None:
    t0 = time.time()
    rng = random.Random(20261221)
    beta = (0, 1)  # root of beta^2 + beta + 1 = 0 in F_{p^2}
    beta_ok = fp2_pow(beta, 3) == FP2_ONE and beta != FP2_ONE
    tuples = []
    while len(tuples) < 20:
        a1 = rng.randrange(1, N)
        a2 = rng.randrange(1, N)
        a3 = rng.randrange(1, N)
        P1 = scalar_mul(a1, (GX, GY))
        P2 = scalar_mul(a2, (GX, GY))
        P3 = scalar_mul(a3, (GX, GY))
        P4 = point_neg(point_add(point_add(P1, P2), P3))
        pts = (P1, P2, P3, P4)
        if any(pt is None or not on_curve(pt) for pt in pts):
            continue
        if point_add(point_add(P1, P2), point_add(P3, P4)) is not None:
            continue
        xs = [pt[0] for pt in pts]
        if len(set(xs)) != 4:
            continue
        tuples.append(tuple(xs))

    vanishing = 0
    beta_equivariant = 0
    for xs in tuples:
        x_fp2 = [fp_embed(x) for x in xs]
        val = s4eval_fp2(A, B, *x_fp2)
        if val == FP2_ZERO:
            vanishing += 1
        scaled = [fp2_mul(beta, x) for x in x_fp2]
        scaled_val = s4eval_fp2(A, B, *scaled)
        if scaled_val == val:
            beta_equivariant += 1

    assert beta_ok
    assert vanishing == 20
    assert beta_equivariant == 20
    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "tuples": len(tuples),
        "vanishing": vanishing,
        "beta_equivariant": beta_equivariant,
        "beta_cubed_one": beta_ok,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
