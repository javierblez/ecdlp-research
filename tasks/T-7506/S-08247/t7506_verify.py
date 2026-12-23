#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7506 (exact 2D GLV Babai on secp256k1).

Computes a Gauss/Eisenstein-reduced short GLV basis for secp256k1 with
det(v1,v2)=r, checks 2,000 SHA-256-seeded Babai decompositions and norm
bounds, and verifies [k1]G + [k2]phi(G) = [k]G on 20 scalars.
"""
from __future__ import annotations

import hashlib
import json
import math
import time

P = 2 ** 256 - 2 ** 32 - 977
A = 0
B = 7
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
OMEGA = 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
LAMBDA = 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72
G = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

# ----------------------- Z[omega] arithmetic and gcd -----------------------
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
    return q, zsub(alpha, zmul(q, beta))


def zgcd(alpha, beta):
    a, b = alpha, beta
    while b != (0, 0):
        q, rem = zdivmod(a, b)
        assert 4 * znorm(rem) <= 3 * znorm(b)
        a, b = b, rem
    return a


def round_div(num: int, den: int) -> int:
    if den < 0:
        num, den = -num, -den
    q, rem = divmod(num, den)
    if 2 * rem <= den:
        return q
    return q + 1


def gauss_reduce(v1, v2):
    def dot(x, y):
        return x[0] * y[0] + x[1] * y[1]

    def norm2(x):
        return x[0] * x[0] + x[1] * x[1]

    while True:
        if norm2(v2) < norm2(v1):
            v1, v2 = v2, v1
        mu = round_div(dot(v1, v2), norm2(v1))
        if mu == 0:
            break
        v2 = (v2[0] - mu * v1[0], v2[1] - mu * v1[1])
    return v1, v2


def compute_basis():
    alpha = zgcd((R, 0), (LAMBDA, -1))
    assert znorm(alpha) == R
    u, v = alpha
    v1 = (u, v)
    v2 = (-v, u - v)
    assert v1[0] * v2[1] - v1[1] * v2[0] == R
    v1, v2 = gauss_reduce(v1, v2)
    det = v1[0] * v2[1] - v1[1] * v2[0]
    if det == -R:
        v2 = (-v2[0], -v2[1])
    assert v1[0] * v2[1] - v1[1] * v2[0] == R
    # Both basis vectors satisfy a + lambda*b = 0 mod R.
    for a, b in (v1, v2):
        assert (a + LAMBDA * b) % R == 0
    return v1, v2


def babai_decompose(k: int, v1, v2):
    a1, b1 = v1
    a2, b2 = v2
    det = a1 * b2 - b1 * a2
    assert det == R
    c1 = round_div(k * b2, det)
    c2 = round_div(-k * b1, det)
    x = c1 * a1 + c2 * a2
    y = c1 * b1 + c2 * b2
    k1 = k - x
    k2 = -y
    return k1, k2


# ---------------------------- secp256k1 arithmetic ----------------------------
def ec_add(Pt, Qt):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return x3, (lam * (x1 - x3) - y1) % P


def ec_mul(k: int, Pt):
    if k < 0:
        if Pt is None:
            return None
        Pt = (Pt[0], (-Pt[1]) % P)
        k = -k
    R0 = None
    Q = Pt
    while k:
        if k & 1:
            R0 = ec_add(R0, Q)
        Q = ec_add(Q, Q)
        k >>= 1
    return R0


def main() -> None:
    t0 = time.time()
    assert P % 4 == 3
    assert pow(OMEGA, 3, P) == 1
    assert (OMEGA * OMEGA + OMEGA + 1) % P == 0
    assert (LAMBDA * LAMBDA + LAMBDA + 1) % R == 0
    v1, v2 = compute_basis()
    a1, b1 = v1
    a2, b2 = v2
    assert a1 * b2 - b1 * a2 == R
    assert znorm(v1) == R and znorm(v2) == R

    # 2,000 deterministic SHA-256-seeded scalars.
    seed = hashlib.sha256(b"ECDLP-R327-T7506-GLV-Babai").digest()
    scalars = []
    ctr = 0
    while len(scalars) < 2000:
        h = hashlib.sha256(seed + ctr.to_bytes(4, "big")).digest()
        ctr += 1
        k = int.from_bytes(h, "big") % (R - 1) + 1
        scalars.append(k)

    congruence_ok = 0
    linbound_ok = 0
    l2bound_ok = 0
    max_abs_k1 = 0
    max_abs_k2 = 0
    for k in scalars:
        k1, k2 = babai_decompose(k, v1, v2)
        assert (k1 + LAMBDA * k2 - k) % R == 0
        congruence_ok += 1
        assert 2 * abs(k1) <= abs(a1) + abs(a2)
        assert 2 * abs(k2) <= abs(b1) + abs(b2)
        linbound_ok += 1
        assert 2 * (k1 * k1 + k2 * k2) <= (
            a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2
        )
        l2bound_ok += 1
        assert max(abs(k1), abs(k2)) < (1 << 128)
        max_abs_k1 = max(max_abs_k1, abs(k1))
        max_abs_k2 = max(max_abs_k2, abs(k2))

    phiG = ((OMEGA * G[0]) % P, G[1])
    assert (phiG[1] * phiG[1] - (phiG[0] ** 3 + B)) % P == 0
    assert ec_mul(LAMBDA, G) == phiG

    point_checks = 0
    for k in scalars[:20]:
        k1, k2 = babai_decompose(k, v1, v2)
        L = ec_add(ec_mul(k1, G), ec_mul(k2, phiG))
        assert L == ec_mul(k, G)
        point_checks += 1

    assert congruence_ok == 2000 and linbound_ok == 2000 and l2bound_ok == 2000
    assert point_checks == 20
    assert time.time() - t0 < 30.0
    result = {
        "ok": True,
        "basis_det_eq_r": True,
        "omega_cube_mod_p": True,
        "lambda_quadratic_mod_r": True,
        "basis_v1_hex": [hex(a1), hex(b1)],
        "basis_v2_hex": [hex(a2), hex(b2)],
        "basis_norm_v1_eq_r": True,
        "basis_norm_v2_eq_r": True,
        "scalars_checked": 2000,
        "congruence_checks": congruence_ok,
        "linf_bound_checks": linbound_ok,
        "l2_bound_checks": l2bound_ok,
        "all_k1_k2_below_2p128": True,
        "max_abs_k1_bits": max_abs_k1.bit_length(),
        "max_abs_k2_bits": max_abs_k2.bit_length(),
        "point_reconstruction_checks": point_checks,
        "all_point_reconstructions_exact": True,
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
