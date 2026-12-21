#!/usr/bin/env python3
"""
Pure-Python stdlib companion verifier for TwinDiffieHellman.lean
(Cash-Kiltz-Shoup EUROCRYPT 2008 Twin-DH Trapdoor Test, Strong Twin-DH <-> CDH,
Hashed Twin-ElGamal KEM, & Random Self-Reducibility):
  1. Exhaustive ZMod 7 & ZMod 11 trapdoor-test verification across ALL (y, z1, z2) tuples
     and ALL trapdoor slopes u: exact 0 false negatives, exact 1/r false-positive rate when
     z1 != x1*y, exact 0/r when z1 == x1*y & z2 != x2*y, exact zero-TVD trapdoor hiding
     over all r^2 pairs (u, s), and exact q-query union bound <= q/r.
  2. Live elliptic-curve verification on certified 24-bit E/F_16777213 (r = 16776623) and
     secp256k1: Twin-ElGamal KEM encapsulation/decapsulation, trapdoor test acceptance &
     forgery rejection, constructive CDH extraction, and random self-reducibility recovery.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import json
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_sub(P, Q, a, p):
    return ec_add(P, ec_neg(Q, p), a, p)


def ec_mul(k, P, a, p):
    assert k >= 0
    R, B = None, P
    while k:
        if k & 1:
            R = ec_add(R, B, a, p)
        B = ec_add(B, B, a, p)
        k >>= 1
    return R


def ec_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def check_exhaustive_small_field(r: int):
    x1, x2 = 2 % r, 5 % r
    # 1. Exact zero-TVD trapdoor slope hiding bijection on (ZMod r)^2
    real_dist = {}
    ideal_dist = {}
    for u in range(r):
        for s in range(r):
            pk2 = (u * x1 + s) % r
            real_dist[(u, pk2)] = real_dist.get((u, pk2), 0) + 1
            ideal_dist[(u, s)] = ideal_dist.get((u, s), 0) + 1
    assert real_dist == ideal_dist and len(real_dist) == r * r

    # 2. Exhaustive trapdoor test over ALL (y, z1, z2) in (ZMod r)^3 and ALL u in ZMod r
    true_tuples = 0
    false_z1_wrong = 0
    false_z1_right = 0
    for y in range(r):
        z1_ok = (x1 * y) % r
        z2_ok = (x2 * y) % r
        for z1 in range(r):
            for z2 in range(r):
                passes = 0
                for u in range(r):
                    s = (x2 - u * x1) % r
                    if z2 == (u * z1 + s * y) % r:
                        passes += 1
                if z1 == z1_ok and z2 == z2_ok:
                    assert passes == r
                    true_tuples += 1
                elif z1 == z1_ok and z2 != z2_ok:
                    assert passes == 0
                    false_z1_right += 1
                else:
                    assert passes == 1
                    false_z1_wrong += 1
    assert true_tuples == r
    assert false_z1_right == r * (r - 1)
    assert false_z1_wrong == r * (r - 1) * r

    # 3. Exhaustive q-query union bound check (q = 3 distinct false queries)
    queries = [(1, (x1 + 1) % r, (x2 + 2) % r), (2, (2 * x1 + 3) % r, 0), (3, (3 * x1) % r, (3 * x2 + 1) % r)]
    bad_u = 0
    for u in range(r):
        s = (x2 - u * x1) % r
        if any(z2 == (u * z1 + s * y) % r for (y, z1, z2) in queries):
            bad_u += 1
    assert bad_u <= len(queries)
    return {
        "r": r,
        "hiding_pairs": len(real_dist),
        "true_tuples_100pct": true_tuples,
        "false_z1_wrong_exact_1_of_r": false_z1_wrong,
        "false_z1_right_exact_0_of_r": false_z1_right,
        "q3_bad_trapdoors": bad_u,
    }


def check_live_curve(name, p, a, b, r, P, seed):
    assert is_prime(p) and is_prime(r)
    assert ec_on_curve(P, a, b, p) and P is not None
    assert ec_mul(r, P, a, p) is None
    assert ec_mul(r - 1, P, a, p) == ec_neg(P, p)

    rng = random.Random(seed)
    trials = 8
    for _ in range(trials):
        x1 = rng.randrange(2, r - 1)
        u = rng.randrange(2, r - 1)
        s = rng.randrange(2, r - 1)
        x2 = (u * x1 + s) % r
        y = rng.randrange(2, r - 1)

        X1 = ec_mul(x1, P, a, p)
        X2 = ec_mul(x2, P, a, p)
        # Reparameterization check: X2 == [u]X1 + [s]P
        assert X2 == ec_add(ec_mul(u, X1, a, p), ec_mul(s, P, a, p), a, p)

        # Twin-ElGamal KEM encapsulation & decapsulation
        C = ec_mul(y, P, a, p)
        Z1 = ec_mul(y, X1, a, p)
        Z2 = ec_mul(y, X2, a, p)
        assert ec_mul(x1, C, a, p) == Z1
        assert ec_mul(x2, C, a, p) == Z2

        # Trapdoor test accepts honest tuple and rejects forged tuples
        assert Z2 == ec_add(ec_mul(u, Z1, a, p), ec_mul(s, C, a, p), a, p)
        Z1_bad = ec_add(Z1, P, a, p)
        Z2_bad = ec_add(Z2, P, a, p)
        assert Z2 != ec_add(ec_mul(u, Z1_bad, a, p), ec_mul(s, C, a, p), a, p)
        assert Z2_bad != ec_add(ec_mul(u, Z1, a, p), ec_mul(s, C, a, p), a, p)

        # CDH extraction identity: Z2 - [s]C == [u]Z1
        assert ec_sub(Z2, ec_mul(s, C, a, p), a, p) == ec_mul(u, Z1, a, p)

        # Twin-DH random self-reducibility
        a1 = rng.randrange(2, r - 1)
        b1 = rng.randrange(1, r - 1)
        a2 = rng.randrange(2, r - 1)
        b2 = rng.randrange(1, r - 1)
        c = rng.randrange(2, r - 1)
        d = rng.randrange(1, r - 1)
        x1p = (a1 * x1 + b1) % r
        x2p = (a2 * x2 + b2) % r
        yp = (c * y + d) % r
        Z1p = ec_mul((x1p * yp) % r, P, a, p)
        Z2p = ec_mul((x2p * yp) % r, P, a, p)

        t1 = ec_sub(ec_sub(ec_sub(Z1p, ec_mul((a1 * d) % r, X1, a, p), a, p),
                           ec_mul((b1 * c) % r, C, a, p), a, p),
                    ec_mul((b1 * d) % r, P, a, p), a, p)
        t2 = ec_sub(ec_sub(ec_sub(Z2p, ec_mul((a2 * d) % r, X2, a, p), a, p),
                           ec_mul((b2 * c) % r, C, a, p), a, p),
                    ec_mul((b2 * d) % r, P, a, p), a, p)
        Z1_rec = ec_mul(pow((a1 * c) % r, -1, r), t1, a, p)
        Z2_rec = ec_mul(pow((a2 * c) % r, -1, r), t2, a, p)
        assert Z1_rec == Z1 and Z2_rec == Z2
    return {"curve": name, "trials": trials, "ok": True}


def main():
    t0 = time.perf_counter()
    z7 = check_exhaustive_small_field(7)
    z11 = check_exhaustive_small_field(11)

    # Certified 24-bit curve E/F_16777213 : y^2 = x^3 + x + 94 (r = 16776623)
    p24, a24, b24, r24 = 16777213, 1, 94, 16776623
    P24 = None
    for x in range(1, 50):
        rhs = (x * x * x + a24 * x + b24) % p24
        if pow(rhs, (p24 - 1) // 2, p24) == 1:
            q, s = p24 - 1, 0
            while q % 2 == 0:
                q //= 2
                s += 1
            z = 2
            while pow(z, (p24 - 1) // 2, p24) != p24 - 1:
                z += 1
            m, c, t, rr = s, pow(z, q, p24), pow(rhs, q, p24), pow(rhs, (q + 1) // 2, p24)
            while t != 1:
                i, tmp = 1, (t * t) % p24
                while tmp != 1:
                    tmp = (tmp * tmp) % p24
                    i += 1
                bb = pow(c, 1 << (m - i - 1), p24)
                m, c, t, rr = i, (bb * bb) % p24, (t * bb * bb) % p24, (rr * bb) % p24
            P24 = (x, rr)
            break
    assert P24 is not None
    c24 = check_live_curve("E_F16777213", p24, a24, b24, r24, P24, 202612201)

    # secp256k1
    p256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    c256 = check_live_curve("secp256k1", p256, 0, 7, r256, G256, 202612202)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "zmod7": z7,
        "zmod11": z11,
        "curve_24bit": c24,
        "secp256k1": c256,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
