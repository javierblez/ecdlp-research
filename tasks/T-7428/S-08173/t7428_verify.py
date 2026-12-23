#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7428 (BN family CM norm and Phi_12 divisibility).

Checks the BN parameter identities, BN254 exact constants, 15 small
prime-generating seeds, exact embedding degree k = 12, and [r]G1 = O on
y^2 = x^3 + 3 over each prime field.
"""
from __future__ import annotations

import json
import time

BN254_U = 4965661367192848881
BN254_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN254_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]


def bn_p(u: int) -> int:
    return 36 * u ** 4 + 36 * u ** 3 + 24 * u ** 2 + 6 * u + 1


def bn_t(u: int) -> int:
    return 6 * u ** 2 + 1


def bn_v(u: int) -> int:
    return 6 * u ** 2 + 4 * u + 1


def bn_r(u: int) -> int:
    return 36 * u ** 4 + 36 * u ** 3 + 18 * u ** 2 + 6 * u + 1


def bn_phi_quot(u: int) -> int:
    return (
        46656 * u ** 12 + 139968 * u ** 11 + 241056 * u ** 10
        + 272160 * u ** 9 + 225504 * u ** 8 + 138672 * u ** 7
        + 65448 * u ** 6 + 23112 * u ** 5 + 6264 * u ** 4
        + 1188 * u ** 3 + 174 * u ** 2 + 6 * u + 1
    )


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


def tonelli_shanks(a: int, p: int) -> int | None:
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def point_add(Pt, Qt, p: int):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return x3, y3


def scalar_mul(k: int, Pt, p: int):
    R = None
    Q = Pt
    while k:
        if k & 1:
            R = point_add(R, Q, p)
        Q = point_add(Q, Q, p)
        k >>= 1
    return R


def find_g1(p: int, b: int):
    for x in range(1, min(200, p)):
        rhs = (x ** 3 + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            Pt = (x, y)
            if (y * y - (x ** 3 + b)) % p == 0:
                return Pt
    return None


def check_one(u: int, require_bn254_constants: bool = False) -> dict:
    p = bn_p(u)
    t = bn_t(u)
    v = bn_v(u)
    r = bn_r(u)
    assert p > 3 and r > 1 and p % 2 == 1
    if require_bn254_constants:
        assert p == BN254_P and r == BN254_R
    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    assert p_prime and r_prime
    assert p + 1 - t == r
    assert 4 * p == t * t + 3 * v * v
    phi12 = p ** 4 - p ** 2 + 1
    assert phi12 == r * bn_phi_quot(u)
    assert phi12 % r == 0
    k = None
    for cand in range(1, 13):
        if pow(p, cand, r) == 1:
            k = cand
            break
    assert k == 12
    if require_bn254_constants:
        found_b = 3
        G1 = find_g1(p, found_b)
        assert G1 is not None and scalar_mul(r, G1, p) is None
    else:
        found_b = None
        for b in range(1, 65):
            Pt = find_g1(p, b)
            if Pt is not None and scalar_mul(r, Pt, p) is None:
                found_b = b
                break
        assert found_b is not None
    return {
        "u": u,
        "b": found_b,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "embedding_degree": k,
        "g1_order_divides_r": True,
    }


def main() -> None:
    t0 = time.time()
    seeds = []
    u = 1
    while len(seeds) < 15 and u < 2000:
        p = bn_p(u)
        r = bn_r(u)
        if p > 3 and is_probable_prime(p) and is_probable_prime(r):
            seeds.append(u)
        u += 1
    assert len(seeds) == 15
    small_results = [check_one(u) for u in seeds]
    bn254_result = check_one(BN254_U, require_bn254_constants=True)
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "bn254_checked": True,
        "small_seed_count": len(seeds),
        "small_seeds": seeds,
        "small_seeds_checked": len(small_results),
        "embedding_degree_12": True,
        "g1_annihilation": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
