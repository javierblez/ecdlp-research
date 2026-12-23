#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7489 (prime-order barrier and PH vs BSGS).

Certifies exact primality of five standardized prime subgroup orders via
recursive Lucas/Pocklington certificates, and benchmarks Pohlig-Hellman on
smooth-order j=0 curves against BSGS on a matched prime-order curve over the
same 20-bit prime modulus p = 1048627.
"""
from __future__ import annotations

import json
import math
import random
import time

# Complete recursive factorizations of q-1 for the standardized prime orders
# and the large prime factors in their Lucas certificates.
FACTORIZATIONS = {
    115792089237316195423570985008687907852837564279074904382605163141518161494336: {2: 6, 3: 1, 149: 1, 631: 1, 107361793816595537: 1, 174723607534414371449: 1, 341948486974166000522343609283189: 1},
    115792089210356248762697446949407573529996955224135760342422259061068512044368: {2: 4, 3: 1, 71: 1, 131: 1, 373: 1, 3407: 1, 17449: 1, 38189: 1, 187019741: 1, 622491383: 1, 1002328039319: 1, 2624747550333869278416773953: 1},
    7237005577332262213973186563042994240857116359379907606001950938285454250988: {2: 2, 3: 1, 11: 1, 198211423230930754013084525763697: 1, 276602624281642239937218680557139826668747: 1},
    21888242871839275222246405745257275088548364400416034343698204186575808495616: {2: 28, 3: 2, 13: 1, 29: 1, 983: 1, 11003: 1, 237073: 1, 405928799: 1, 1670836401704629: 1, 13818364434197438864469338081: 1},
    52435875175126190479447740508185965837690552500527637822603658699938581184512: {2: 32, 3: 1, 11: 1, 19: 1, 10177: 1, 125527: 1, 859267: 1, 906349: 2, 2508409: 1, 2529403: 1, 52437899: 1, 254760293: 2},
    174723607534414371448: {2: 3, 17: 1, 59: 1, 4051: 1, 120233: 1, 44706919: 1},
    341948486974166000522343609283188: {2: 2, 3: 3, 109: 1, 29047611873442575647497758179: 1},
    29047611873442575647497758178: {2: 1, 293: 1, 305873: 1, 545358713: 1, 297159362677: 1},
    2624747550333869278416773952: {2: 6, 3: 2, 1297: 1, 16879: 1, 208150935158385979: 1},
    198211423230930754013084525763696: {2: 4, 3: 1, 23: 1, 58964693: 1, 3044861653679985063343: 1},
    3044861653679985063342: {2: 1, 3: 1, 11: 1, 30703: 1, 82163: 1, 132667: 1, 137849: 1},
    276602624281642239937218680557139826668746: {2: 1, 7: 1, 19757330305831588566944191468367130476339: 1},
    13818364434197438864469338080: {2: 5, 5: 1, 823: 1, 1593227: 1, 65865678001877903: 1},
    19757330305831588566944191468367130476338: {2: 1, 269: 1, 213441916511: 1, 172054593956031949258510691: 1},
    172054593956031949258510690: {2: 1, 5: 1, 1361: 1, 2851: 1, 4434155615661930479: 1},
}


def is_prime_mr64(n: int) -> bool:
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


_WITNESS_CACHE: dict[int, int] = {}


def is_prime_lucas(n: int) -> bool:
    if n < (1 << 64):
        return is_prime_mr64(n)
    fac = FACTORIZATIONS[n - 1]
    prod = 1
    for p, e in fac.items():
        if not is_prime_lucas(p):
            return False
        prod *= p ** e
    assert prod == n - 1
    if n in _WITNESS_CACHE:
        a = _WITNESS_CACHE[n]
    else:
        a = None
        for cand in range(2, 500):
            if pow(cand, n - 1, n) != 1:
                continue
            if all(math.gcd(pow(cand, (n - 1) // p, n) - 1, n) == 1
                   for p in fac):
                a = cand
                break
        assert a is not None
        _WITNESS_CACHE[n] = a
    for p in fac:
        if pow(a, n - 1, n) != 1:
            return False
        if math.gcd(pow(a, (n - 1) // p, n) - 1, n) != 1:
            return False
    return True


class EC:
    def __init__(self, p: int):
        self.p = p
        self.ops = 0

    def add(self, P, Q):
        self.ops += 1
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return x3, (lam * (x1 - x3) - y1) % p

    def neg(self, P):
        if P is None:
            return None
        return P[0], (-P[1]) % self.p

    def mul(self, k: int, P):
        R = None
        Q = P
        while k:
            if k & 1:
                R = self.add(R, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return R


def bsgs_order(ec: EC, P, Q, order: int):
    m = math.isqrt(order) + 1
    baby = {}
    cur = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec.add(cur, P)
    factor = ec.neg(ec.mul(m, P))
    gamma = Q
    for i in range(m + 1):
        if gamma in baby:
            k = (i * m + baby[gamma]) % order
            if ec.mul(k, P) == Q:
                return k
        gamma = ec.add(gamma, factor)
    raise RuntimeError("BSGS failed")


def crt_pair(a: int, m: int, b: int, n: int):
    # m, n coprime
    t = ((b - a) % n) * pow(m, -1, n) % n
    return a + m * t, m * n


def solve_ph(ec: EC, P, Q, N: int, factors: dict):
    residues = []
    for q in factors:
        Pq = ec.mul(N // q, P)
        Qq = ec.mul(N // q, Q)
        d = bsgs_order(ec, Pq, Qq, q)
        residues.append((d, q))
    k = 0
    mod = 1
    for d, q in residues:
        k, mod = crt_pair(k, mod, d, q)
    assert mod == N
    assert ec.mul(k, P) == Q
    return k


def solve_bsgs(ec: EC, P, Q, N: int):
    k = bsgs_order(ec, P, Q, N)
    return k


def main() -> None:
    t0 = time.time()
    # Part 1: exact primality of five standardized curve subgroup orders.
    standard_orders = [
        ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
        ("NIST-P256", 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551),
        ("Curve25519", 2 ** 252 + 27742317777372353535851937790883648493),
        ("BN254", 21888242871839275222246405745257275088548364400416034343698204186575808495617),
        ("BLS12-381", 52435875175126190479447740508185965837690552500527637822603658699938581184513),
    ]
    for name, n in standard_orders:
        assert is_prime_lucas(n)

    # Part 2: smooth-order PH vs matched prime-order BSGS at 20-bit modulus.
    p = 1048627
    smooth_specs = [
        (9, (2, 277994), 1046883, {3: 1, 151: 1, 2311: 1}),
        (81, (10, 113957), 1050429, {3: 1, 337: 1, 1039: 1}),
    ]
    prime_b = 3
    prime_G = (1, 1048625)
    prime_R = 1046827

    ph_ops_all = []
    ph_recoveries = 0
    for ci, (b, G, N, factors) in enumerate(smooth_specs):
        assert is_prime_mr64(p)
        assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
        ec_check = EC(p)
        assert ec_check.mul(N, G) is None
        assert all(ec_check.mul(N // q, G) is not None for q in factors)
        rng = random.Random(7489 + 100 * ci)
        for _ in range(5):
            k_true = rng.randrange(1, N)
            Q = EC(p).mul(k_true, G)
            ec = EC(p)
            k_rec = solve_ph(ec, G, Q, N, factors)
            assert k_rec == k_true
            ph_ops_all.append(ec.ops)
            ph_recoveries += 1

    assert (prime_G[1] * prime_G[1] -
            (prime_G[0] ** 3 + prime_b)) % p == 0
    ec_check = EC(p)
    assert ec_check.mul(prime_R, prime_G) is None
    bsgs_ops_all = []
    bsgs_recoveries = 0
    rng = random.Random(7489 + 999)
    for _ in range(5):
        k_true = rng.randrange(1, prime_R)
        Q = EC(p).mul(k_true, prime_G)
        ec = EC(p)
        k_rec = solve_bsgs(ec, prime_G, Q, prime_R)
        assert k_rec == k_true
        bsgs_ops_all.append(ec.ops)
        bsgs_recoveries += 1

    ph_mean = sum(ph_ops_all) / len(ph_ops_all)
    bsgs_mean = sum(bsgs_ops_all) / len(bsgs_ops_all)
    assert ph_recoveries == len(ph_ops_all)
    assert bsgs_recoveries == len(bsgs_ops_all)
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "standard_curve_orders_checked": len(standard_orders),
        "all_five_orders_exact_prime": True,
        "twenty_bit_modulus": p,
        "smooth_curves_checked": len(smooth_specs),
        "prime_curve_checked": 1,
        "ph_targets_solved": ph_recoveries,
        "bsgs_targets_solved": bsgs_recoveries,
        "ph_mean_group_ops": round(ph_mean, 3),
        "bsgs_mean_group_ops": round(bsgs_mean, 3),
        "bsgs_to_ph_op_ratio": round(bsgs_mean / ph_mean, 4),
        "all_recoveries_exact": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
