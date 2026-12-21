#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for SignedDigitAndGLVScalarMul.lean (Library #45)."""
import json
import math
import time


def naf_encode(n: int):
    digits = []
    while n > 0:
        if n % 2 == 0:
            digits.append(0)
            n //= 2
        elif n % 4 == 1:
            digits.append(1)
            n = (n - 1) // 2
        else:
            digits.append(-1)
            n = (n + 1) // 2
    return digits


def eval_bits(ds):
    return sum(d * (1 << i) for i, d in enumerate(ds))


def wnaf_encode(n: int, w: int):
    digits = []
    mod = 1 << w
    half = 1 << (w - 1)
    while n > 0:
        if n % 2 == 0:
            digits.append(0)
            n //= 2
        else:
            d = n % mod
            if d >= half:
                d -= mod
            digits.append(d)
            n = (n - d) // 2
    return digits


def jsf_encode(k1: int, k2: int):
    """Solinas (2001) Joint Sparse Form for nonnegative (k1, k2)."""
    cols = []
    d1, d2 = 0, 0
    while k1 + d1 > 0 or k2 + d2 > 0:
        m1, m2 = k1 + d1, k2 + d2
        u1 = 0 if m1 % 2 == 0 else (2 - (m1 % 4) if not (m1 % 8 in (3, 5) and m2 % 4 == 2) else (m1 % 4) - 2)
        u2 = 0 if m2 % 2 == 0 else (2 - (m2 % 4) if not (m2 % 8 in (3, 5) and m1 % 4 == 2) else (m2 % 4) - 2)
        cols.append((u1, u2))
        d1 = 1 - d1 if 2 * d1 == 1 + u1 else d1
        d2 = 1 - d2 if 2 * d2 == 1 + u2 else d2
        k1 >>= 1
        k2 >>= 1
    return cols


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    R, A = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def ec_joint_eval(cols, P, Q, p):
    R = None
    for d1, d2 in reversed(cols):
        R = ec_add(R, R, p)
        if d1 == 1:
            R = ec_add(R, P, p)
        elif d1 == -1:
            R = ec_add(R, ec_neg(P, p), p)
        if d2 == 1:
            R = ec_add(R, Q, p)
        elif d2 == -1:
            R = ec_add(R, ec_neg(Q, p), p)
    return R


def check_naf_wnaf_jsf():
    # Exhaustive NAF & w-NAF check for n = 0..1023
    for n in range(1024):
        naf = naf_encode(n)
        assert eval_bits(naf) == n
        for i in range(len(naf) - 1):
            assert naf[i] == 0 or naf[i + 1] == 0
        wt = sum(1 for d in naf if d != 0)
        assert 2 * wt <= len(naf) + 1
        for w in (3, 4):
            wn = wnaf_encode(n, w)
            assert eval_bits(wn) == n
            wt_w = sum(1 for d in wn if d != 0)
            assert w * wt_w <= len(wn) + w - 1
    # JSF check on 256 pairs
    max_ratio = 0.0
    for a in range(1, 33):
        for b in range(1, 9):
            k1, k2 = a * 97 + 13, b * 131 + 7
            cols = jsf_encode(k1, k2)
            assert eval_bits([c[0] for c in cols]) == k1
            assert eval_bits([c[1] for c in cols]) == k2
            for i in range(len(cols) - 2):
                assert (0, 0) in (cols[i], cols[i + 1], cols[i + 2])
            jw = sum(1 for c in cols if c != (0, 0))
            assert 3 * jw <= 2 * len(cols) + 2
            max_ratio = max(max_ratio, jw / len(cols))
    return {"naf_checked": 1024, "jsf_pairs": 256, "jsf_max_density": round(max_ratio, 4), "passed": True}


def check_secp256k1_glv_babai_jsf():
    # Live secp256k1 j = 0 GLV Babai lattice decomposition + Solinas JSF dual-scalar evaluation!
    p = 2**256 - 2**32 - 977
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    assert pow(beta, 3, p) == 1 and (beta**2 + beta + 1) % p == 0
    assert (lam**2 + lam + 1) % r == 0
    # Standard Gallant-Lambert-Vanstone reduced 2D basis for secp256k1 (a1*b2 - b1*a2 == r):
    a1 = 0x3086D221A7D46BCDE86C90E49284EB15
    b1 = -0xE4437ED6010E88286F547FA90ABFE4C3
    a2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
    b2 = 0x3086D221A7D46BCDE86C90E49284EB15
    assert (a1 + b1 * lam) % r == 0
    assert (a2 + b2 * lam) % r == 0
    assert a1 * b2 - b1 * a2 == r

    G = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    phiG = ((beta * G[0]) % p, G[1])
    assert phiG == ec_mul(lam, G, p)

    bound_k1 = (abs(a1) + abs(a2)) / 2
    bound_k2 = (abs(b1) + abs(b2)) / 2
    max_bits = 0
    for idx in range(1, 17):
        k = (idx * 0x123456789ABCDEF0FEDCBA9876543211 + 0xABCDEF) % r
        c1 = (2 * b2 * k + r) // (2 * r)
        c2 = (2 * (-b1) * k + r) // (2 * r)
        k1 = k - c1 * a1 - c2 * a2
        k2 = -c1 * b1 - c2 * b2
        assert (k1 + k2 * lam - k) % r == 0
        assert abs(k1) <= bound_k1 and abs(k2) <= bound_k2
        max_bits = max(max_bits, abs(k1).bit_length(), abs(k2).bit_length())
        # Evaluate [k]G via Solinas JSF on (|k1|, |k2|) with sign-adjusted (G, phiG)!
        P1 = G if k1 >= 0 else ec_neg(G, p)
        P2 = phiG if k2 >= 0 else ec_neg(phiG, p)
        cols = jsf_encode(abs(k1), abs(k2))
        Q_jsf = ec_joint_eval(cols, P1, P2, p)
        assert Q_jsf == ec_mul(k, G, p)
    assert max_bits <= 128
    return {"tested_scalars": 16, "max_glv_halfsize_bits": max_bits, "passed": True}


def main():
    t0 = time.perf_counter()
    r_sd = check_naf_wnaf_jsf()
    r_glv = check_secp256k1_glv_babai_jsf()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "naf_wnaf_jsf": r_sd,
        "secp256k1_glv_babai_jsf": r_glv,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()
