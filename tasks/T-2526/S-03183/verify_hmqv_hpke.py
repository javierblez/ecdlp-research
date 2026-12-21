#!/usr/bin/env python3
"""
Pure-Python stdlib companion verifier for HMQVAndHPKE.lean
(Krawczyk CRYPTO 2005 HMQV & RFC 9180 HPKE AuthDHKEM):
  1. Exhaustive ZMod 7 verification of zero-TVD HMQV ephemeral masking (49/49 pairs)
     and zero-TVD HPKE ROM KDF hiding (49/49 pairs).
  2. Live elliptic-curve verification on certified 24-bit E/F_16777213 (y^2 = x^3 + x + 94,
     r = 16776623) and secp256k1:
     - HMQV session-key agreement, KCI CDH extraction, eCK static-CDH extraction,
       scalar/group single-forking extraction, and 4-transcript double-forking CDH(A,B) extraction;
     - RFC 9180 HPKE Base & Auth DHKEM completeness and affine random self-reducibility.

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


def check_zmod7():
    r = 7
    d = 3
    hmqv_pairs = 0
    hpke_pairs = 0
    for a0 in range(r):
        for a1 in range(r):
            s0 = sorted((x + d * a0) % r for x in range(r))
            s1 = sorted((x + d * a1) % r for x in range(r))
            assert s0 == s1 == list(range(r))
            hmqv_pairs += 1
            k0 = sorted((a0 + k) % r for k in range(r))
            k1 = sorted((a1 + k) % r for k in range(r))
            assert k0 == k1 == list(range(r))
            hpke_pairs += 1
    return {"hmqv_mask_pairs": hmqv_pairs, "hpke_kdf_pairs": hpke_pairs}


def check_curve(name, p, a, b, r, P, seed):
    assert is_prime(p) and is_prime(r)
    assert ec_on_curve(P, a, b, p) and P is not None
    assert ec_mul(r, P, a, p) is None and ec_mul(r - 1, P, a, p) == ec_neg(P, p)

    rng = random.Random(seed)
    trials = 6
    for _ in range(trials):
        ak, bk = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        xk, yk = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        d1, d2 = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        while d2 == d1:
            d2 = rng.randrange(2, r - 1)
        e1, e2 = rng.randrange(2, r - 1), rng.randrange(2, r - 1)
        while e2 == e1:
            e2 = rng.randrange(2, r - 1)

        A, B = ec_mul(ak, P, a, p), ec_mul(bk, P, a, p)
        X, Y = ec_mul(xk, P, a, p), ec_mul(yk, P, a, p)

        # 1. HMQV completeness
        sigA = ec_mul((xk + d1 * ak) % r, ec_add(Y, ec_mul(e1, B, a, p), a, p), a, p)
        sigB = ec_mul((yk + e1 * bk) % r, ec_add(X, ec_mul(d1, A, a, p), a, p), a, p)
        assert sigA == sigB

        # 2. HMQV KCI CDH extraction (Alice static key ak leaked)
        Y_eff = ec_add(Y, ec_mul(e1, B, a, p), a, p)
        kci_ext = ec_sub(sigA, ec_mul((d1 * ak) % r, Y_eff, a, p), a, p)
        assert kci_ext == ec_mul((xk * (yk + e1 * bk)) % r, P, a, p)

        # 3. HMQV eCK static CDH(A, B) extraction (ephemerals xk, yk leaked)
        eck_num = ec_sub(
            ec_sub(ec_sub(sigA, ec_mul(xk, Y, a, p), a, p), ec_mul((xk * e1) % r, B, a, p), a, p),
            ec_mul((d1 * yk) % r, A, a, p),
            a, p,
        )
        eck_ext = ec_mul(pow((d1 * e1) % r, -1, r), eck_num, a, p)
        AB = ec_mul((ak * bk) % r, P, a, p)
        assert eck_ext == AB

        # 4. HMQV scalar & group single-forking extraction
        s1_sc = (xk + d1 * ak) % r
        s2_sc = (xk + d2 * ak) % r
        a_rec = ((s1_sc - s2_sc) * pow((d1 - d2) % r, -1, r)) % r
        x_rec = (s1_sc - d1 * a_rec) % r
        assert a_rec == ak and x_rec == xk

        s11 = sigA
        s21 = ec_mul(((xk + d2 * ak) * (yk + e1 * bk)) % r, P, a, p)
        s12 = ec_mul(((xk + d1 * ak) * (yk + e2 * bk)) % r, P, a, p)
        s22 = ec_mul(((xk + d2 * ak) * (yk + e2 * bk)) % r, P, a, p)
        fork_g = ec_mul(pow((d1 - d2) % r, -1, r), ec_sub(s11, s21, a, p), a, p)
        assert fork_g == ec_mul((ak * (yk + e1 * bk)) % r, P, a, p)

        # 5. HMQV 4-transcript double-forking static CDH(A, B) extraction
        sq = ec_sub(ec_sub(s11, s21, a, p), ec_sub(s12, s22, a, p), a, p)
        df_ext = ec_mul(pow(((d1 - d2) * (e1 - e2)) % r, -1, r), sq, a, p)
        assert df_ext == AB

        # 6. RFC 9180 HPKE Base & Auth DHKEM completeness + random self-reducibility
        skE, skS, skR = xk, ak, bk
        enc = X
        pkS, pkR = A, B
        dh1 = ec_mul(skE, pkR, a, p)
        dh2 = ec_mul(skS, pkR, a, p)
        assert ec_mul(skR, enc, a, p) == dh1 and ec_mul(skR, pkS, a, p) == dh2

        uE, vE = rng.randrange(2, r - 1), rng.randrange(1, r - 1)
        uS, vS = rng.randrange(2, r - 1), rng.randrange(1, r - 1)
        uR, vR = rng.randrange(2, r - 1), rng.randrange(1, r - 1)
        dh1p = ec_mul(((uE * skE + vE) * (uR * skR + vR)) % r, P, a, p)
        dh2p = ec_mul(((uS * skS + vS) * (uR * skR + vR)) % r, P, a, p)
        r1 = ec_mul(
            pow((uE * uR) % r, -1, r),
            ec_sub(ec_sub(ec_sub(dh1p, ec_mul((uE * vR) % r, enc, a, p), a, p),
                          ec_mul((vE * uR) % r, pkR, a, p), a, p),
                   ec_mul((vE * vR) % r, P, a, p), a, p),
            a, p,
        )
        r2 = ec_mul(
            pow((uS * uR) % r, -1, r),
            ec_sub(ec_sub(ec_sub(dh2p, ec_mul((uS * vR) % r, pkS, a, p), a, p),
                          ec_mul((vS * uR) % r, pkR, a, p), a, p),
                   ec_mul((vS * vR) % r, P, a, p), a, p),
            a, p,
        )
        assert r1 == dh1 and r2 == dh2
    return {"curve": name, "trials": trials, "ok": True}


def main():
    t0 = time.perf_counter()
    z7 = check_zmod7()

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
    c24 = check_curve("E_F16777213", p24, a24, b24, r24, P24, 20261221261)

    p256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    r256 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G256 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    c256 = check_curve("secp256k1", p256, 0, 7, r256, G256, 20261221262)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "zmod7": z7,
        "curve_24bit": c24,
        "secp256k1": c256,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
