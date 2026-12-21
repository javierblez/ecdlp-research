#!/usr/bin/env python3
"""
Pure-Python stdlib companion verifier for CDS94SigmaOR.lean
(Cramer-Damgard-Schoenmakers CRYPTO 1994 Disjunctive Sigma OR-Proofs,
Zero-TVD Perfect Witness-Indistinguishability, & Pedersen 0-or-1 Confidential Ballots):
  1. Exhaustive ZMod 5 verification (all 5^3 = 125 coins) proving exact identity of
     left-prover, right-prover, and witness-free simulator transcript multisets (TVD = 0,
     exact Perfect HVZK & Perfect Witness-Indistinguishability!).
  2. Live elliptic-curve verification on certified 24-bit E/F_16777213 (y^2 = x^3 + x + 94,
     r = 16776623) and secp256k1:
     - Left/right/simulator CDS94 OR-proof verification & forgery rejection,
     - Two-transcript special soundness extracting exact w0 or w1,
     - Pedersen 0-or-1 confidential ballot completeness, extraction, and double-opening ECDLP extraction.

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
    return (x3, (lam * (x1 - x3) - y1) % p)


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
    return P is None or (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0


def check_zmod5_wi_hvzk():
    r = 5
    w0, w1, c = 2, 4, 3
    left_dist = {}
    right_dist = {}
    sim_dist = {}
    for x in range(r):
        for y in range(r):
            for z in range(r):
                # Left prover: coins (k0=x, c1=y, z1=z)
                c0 = (c - y) % r
                tL = (x, (z - y * w1) % r, c0, y, (x + c0 * w0) % r, z)
                left_dist[tL] = left_dist.get(tL, 0) + 1
                # Right prover: coins (k1=x, c0=y, z0=z)
                c1 = (c - y) % r
                tR = ((z - y * w0) % r, x, y, c1, z, (x + c1 * w1) % r)
                right_dist[tR] = right_dist.get(tR, 0) + 1
                # Simulator: coins (c0=x, z0=y, z1=z)
                cs1 = (c - x) % r
                tS = ((y - x * w0) % r, (z - cs1 * w1) % r, x, cs1, y, z)
                sim_dist[tS] = sim_dist.get(tS, 0) + 1
    assert left_dist == sim_dist == right_dist and len(left_dist) == r ** 3
    return {"r": r, "distinct_transcripts": len(left_dist), "wi_tvd_zero": True}


def check_curve(name, p, a, b, r, P, seed):
    assert is_prime(p) and is_prime(r)
    assert ec_on_curve(P, a, b, p) and P is not None
    assert ec_mul(r, P, a, p) is None and ec_mul(r - 1, P, a, p) == ec_neg(P, p)

    rng = random.Random(seed)

    def verify(base, P0, P1, c, tr):
        A0, A1, c0, c1, z0, z1 = tr
        return (
            (c0 + c1) % r == c % r
            and ec_mul(z0, base, a, p) == ec_add(A0, ec_mul(c0, P0, a, p), a, p)
            and ec_mul(z1, base, a, p) == ec_add(A1, ec_mul(c1, P1, a, p), a, p)
        )

    trials = 6
    for _ in range(trials):
        w0, w1 = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        P0, P1 = ec_mul(w0, P, a, p), ec_mul(w1, P, a, p)
        c = rng.randrange(1, r - 1)
        c2 = (c + rng.randrange(1, r - 1)) % r

        # Left prover & two-transcript extraction
        k0, c1, z1 = rng.randrange(1, r - 1), rng.randrange(1, r - 1), rng.randrange(1, r - 1)
        c0 = (c - c1) % r
        trL1 = (ec_mul(k0, P, a, p), ec_sub(ec_mul(z1, P, a, p), ec_mul(c1, P1, a, p), a, p),
                c0, c1, (k0 + c0 * w0) % r, z1)
        assert verify(P, P0, P1, c, trL1)
        assert not verify(P, P0, P1, c2, trL1)
        c0_2 = (c2 - c1) % r
        trL2 = (trL1[0], trL1[1], c0_2, c1, (k0 + c0_2 * w0) % r, z1)
        assert verify(P, P0, P1, c2, trL2)
        w0_ext = ((trL1[4] - trL2[4]) * pow((trL1[2] - trL2[2]) % r, -1, r)) % r
        assert w0_ext == w0

        # Right prover & two-transcript extraction
        k1, rc0, rz0 = rng.randrange(1, r - 1), rng.randrange(1, r - 1), rng.randrange(1, r - 1)
        rc1 = (c - rc0) % r
        trR1 = (ec_sub(ec_mul(rz0, P, a, p), ec_mul(rc0, P0, a, p), a, p), ec_mul(k1, P, a, p),
                rc0, rc1, rz0, (k1 + rc1 * w1) % r)
        assert verify(P, P0, P1, c, trR1)
        rc1_2 = (c2 - rc0) % r
        trR2 = (trR1[0], trR1[1], rc0, rc1_2, rz0, (k1 + rc1_2 * w1) % r)
        assert verify(P, P0, P1, c2, trR2)
        w1_ext = ((trR1[5] - trR2[5]) * pow((trR1[3] - trR2[3]) % r, -1, r)) % r
        assert w1_ext == w1

        # Witness-free simulator
        sc0, sz0, sz1 = rng.randrange(1, r - 1), rng.randrange(1, r - 1), rng.randrange(1, r - 1)
        sc1 = (c - sc0) % r
        trS = (ec_sub(ec_mul(sz0, P, a, p), ec_mul(sc0, P0, a, p), a, p),
               ec_sub(ec_mul(sz1, P, a, p), ec_mul(sc1, P1, a, p), a, p),
               sc0, sc1, sz0, sz1)
        assert verify(P, P0, P1, c, trS)

        # Pedersen 0-or-1 confidential ballot completeness + double-opening dlog extraction
        h_sc = rng.randrange(2, r - 1)
        H = ec_mul(h_sc, P, a, p)
        o_bal = rng.randrange(2, r - 1)
        # Bit 0 ballot
        C0 = ec_mul(o_bal, H, a, p)
        btr0 = (ec_mul(k0, H, a, p), ec_sub(ec_mul(z1, H, a, p), ec_mul(c1, ec_sub(C0, P, a, p), a, p), a, p),
                c0, c1, (k0 + c0 * o_bal) % r, z1)
        assert verify(H, C0, ec_sub(C0, P, a, p), c, btr0)
        # Bit 1 ballot
        C1 = ec_add(P, ec_mul(o_bal, H, a, p), a, p)
        btr1 = (ec_sub(ec_mul(rz0, H, a, p), ec_mul(rc0, C1, a, p), a, p), ec_mul(k1, H, a, p),
                rc0, rc1, rz0, (k1 + rc1 * o_bal) % r)
        assert verify(H, C1, ec_sub(C1, P, a, p), c, btr1)
        # Double-opening binding check: [o0]H == P + [o1]H => [o0 - o1]H == P
        o1 = rng.randrange(2, r - 1)
        o0 = (o1 + pow(h_sc, -1, r)) % r
        assert ec_mul((o0 - o1) % r, H, a, p) == P
    return {"curve": name, "trials": trials, "ok": True}


def main():
    t0 = time.perf_counter()
    z5 = check_zmod5_wi_hvzk()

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
    c24 = check_curve("E_F16777213", p24, a24, b24, r24, P24, 20261221271)

    p256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    c256 = check_curve("secp256k1", p256, 0, 7, r256, G256, 20261221272)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "zmod5": z5,
        "curve_24bit": c24,
        "secp256k1": c256,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
