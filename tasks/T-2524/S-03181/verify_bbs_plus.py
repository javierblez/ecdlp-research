#!/usr/bin/env python3
"""
Independent Pure-Python Stdlib Verifier for BBS+ Anonymous Credentials & Selective-Disclosure
Zero-Knowledge Signatures over a live Miller distorted reduced Tate pairing on E/F_262147 (r=65537).

Checks:
1. Multi-message BBS+ (L = 5 attributes): 10/10 honest signing/verification, 10/10 tampered-attribute
   pairing rejections, 10/10 blind-issuance unblinding completions.
2. Exact q-SDH forgery reduction algebra (q = 4 signed queries + fresh e*): polynomial division
   f(X) = q_poly(X)*(X + e*) + c (c != 0) and exact on-curve extraction of [(x + e*)^{-1}]P1.
3. Selective-disclosure randomized presentation (A', A_bar): 10/10 randomized 2-pairing checks,
   unblinding soundness back to valid BBS+ signature A, and tampered A_bar rejection.
4. Exhaustive ZMod 7 zero-TVD presentation unlinkability across all 6*6 = 36 nonzero pairs (a0, a1).

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import json
import random
import time

P = 262147
R = 65537


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def fp2_sub(u, v):
    return ((u[0] - v[0]) % P, (u[1] - v[1]) % P)


def fp2_mul(u, v):
    return ((u[0] * v[0] - u[1] * v[1]) % P, (u[0] * v[1] + u[1] * v[0]) % P)


def fp2_inv(u):
    nrm = (u[0] * u[0] + u[1] * u[1]) % P
    inv = pow(nrm, -1, P)
    return ((u[0] * inv) % P, (-u[1] * inv) % P)


def fp2_div(u, v):
    return fp2_mul(u, fp2_inv(v))


def fp2_pow(u, e):
    res, base = (1, 0), u
    while e:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res


def ec_add(A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        m = ((3 * x1 * x1 + 1) * pow((2 * y1) % P, -1, P)) % P
    else:
        m = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (m * m - x1 - x2) % P
    return (x3, (m * (x1 - x3) - y1) % P)


def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)


def ec_sub(A, B):
    return ec_add(A, ec_neg(B))


def ec_mul(k, A):
    k %= R
    res, base = None, A
    while k:
        if k & 1:
            res = ec_add(res, base)
        base = ec_add(base, base)
        k >>= 1
    return res


def distort(Q):
    return (((-Q[0]) % P, 0), (0, Q[1] % P))


def miller_tate(A, B):
    if A is None or B is None:
        return (1, 0)
    Qx, Qy = distort(B)
    f = (1, 0)
    T = A
    for bit in bin(R)[3:]:
        xT, yT = T
        lam = ((3 * xT * xT + 1) * pow((2 * yT) % P, -1, P)) % P
        line = fp2_sub(fp2_sub(Qy, (yT, 0)), fp2_mul((lam, 0), fp2_sub(Qx, (xT, 0))))
        x2T = (lam * lam - 2 * xT) % P
        y2T = (lam * (xT - x2T) - yT) % P
        vert = fp2_sub(Qx, (x2T, 0))
        f = fp2_mul(fp2_mul(f, f), fp2_div(line, vert))
        T = (x2T, y2T)
        if bit == "1":
            x1, y1 = T
            x2, y2 = A
            if x1 == x2 and (y1 + y2) % P == 0:
                f = fp2_mul(f, fp2_sub(Qx, (x1, 0)))
                T = None
            else:
                lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
                line = fp2_sub(fp2_sub(Qy, (y1, 0)), fp2_mul((lam, 0), fp2_sub(Qx, (x1, 0))))
                x3 = (lam * lam - x1 - x2) % P
                y3 = (lam * (x1 - x3) - y1) % P
                vert = fp2_sub(Qx, (x3, 0))
                f = fp2_mul(f, fp2_div(line, vert))
                T = (x3, y3)
    assert T is None
    return fp2_pow(f, (P * P - 1) // R)


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] = (out[i + j] + u * v) % R
    return out


def poly_eval(poly, x):
    acc = 0
    for c in reversed(poly):
        acc = (acc * x + c) % R
    return acc


def poly_div_linear(poly, e_star):
    """Divide poly(X) by (X + e_star) mod R: returns (quot, rem)."""
    deg = len(poly) - 1
    q = [0] * deg
    rem = poly[-1]
    for i in range(deg - 1, -1, -1):
        q[i] = rem
        rem = (poly[i] - rem * e_star) % R
    return q, rem


def main():
    t0 = time.perf_counter()
    assert is_prime(P) and is_prime(R) and (P + 1) == 4 * R
    G = None
    for x in range(1, 50):
        rhs = (x * x * x + x) % P
        if pow(rhs, (P - 1) // 2, P) == 1:
            y = pow(rhs, (P + 1) // 4, P)
            Q = ec_add(ec_add((x, y), (x, y)), ec_add((x, y), (x, y)))
            if Q is not None and ec_mul(R, Q) is None:
                G = Q
                break
    assert G is not None
    gt = miller_tate(G, G)
    assert gt != (1, 0) and fp2_pow(gt, R) == (1, 0)

    rng = random.Random(2026122022)
    L = 5
    H0 = ec_mul(rng.randrange(2, R - 1), G)
    Hs = [ec_mul(rng.randrange(2, R - 1), G) for _ in range(L)]

    sign_ok = 0
    tamper_rej = 0
    blind_ok = 0
    qsdh_ok = 0
    sd_ok = 0
    sd_tamper_rej = 0

    for _ in range(10):
        x = rng.randrange(2, R - 1)
        W = ec_mul(x, G)
        e_sc = rng.randrange(2, R - 1)
        while (x + e_sc) % R == 0:
            e_sc = rng.randrange(2, R - 1)
        s_u = rng.randrange(2, R - 1)
        s_i = rng.randrange(2, R - 1)
        s = (s_u + s_i) % R
        msgs = [rng.randrange(1, R) for _ in range(L)]

        # Full commitment B
        B = ec_add(G, ec_mul(s, H0))
        for mi, Hi in zip(msgs, Hs):
            B = ec_add(B, ec_mul(mi, Hi))
        A = ec_mul(pow((x + e_sc) % R, -1, R), B)

        # 1. Honest verification & tampered message rejection
        if miller_tate(A, ec_add(W, ec_mul(e_sc, G))) == miller_tate(B, G):
            sign_ok += 1
        B_bad = ec_add(B, Hs[0])
        if miller_tate(A, ec_add(W, ec_mul(e_sc, G))) != miller_tate(B_bad, G):
            tamper_rej += 1

        # 2. Blind issuance (hide indices 0, 2, 4; disclose 1, 3)
        C_user = ec_mul(s_u, H0)
        for i in (0, 2, 4):
            C_user = ec_add(C_user, ec_mul(msgs[i], Hs[i]))
        B_iss = ec_add(ec_add(G, C_user), ec_mul(s_i, H0))
        for i in (1, 3):
            B_iss = ec_add(B_iss, ec_mul(msgs[i], Hs[i]))
        A_iss = ec_mul(pow((x + e_sc) % R, -1, R), B_iss)
        if B_iss == B and miller_tate(A_iss, ec_add(W, ec_mul(e_sc, G))) == miller_tate(B, G):
            blind_ok += 1

        # 3. q-SDH polynomial division & on-curve point extraction
        e_qs = [rng.randrange(2, R - 1) for _ in range(4)]
        e_star = rng.randrange(2, R - 1)
        while e_star in e_qs or (x + e_star) % R == 0:
            e_star = rng.randrange(2, R - 1)
        f_poly = [1]
        for ej in e_qs:
            f_poly = poly_mul(f_poly, [ej, 1])
        q_poly, c_rem = poly_div_linear(f_poly, e_star)
        assert c_rem != 0
        Af = ec_mul((poly_eval(f_poly, x) * pow((x + e_star) % R, -1, R)) % R, G)
        Aq = ec_mul(poly_eval(q_poly, x), G)
        extracted = ec_mul(pow(c_rem, -1, R), ec_sub(Af, Aq))
        expected_qsdh = ec_mul(pow((x + e_star) % R, -1, R), G)
        if extracted == expected_qsdh:
            qsdh_ok += 1

        # 4. Selective-disclosure randomized presentation (A', A_bar) & unblinding soundness
        r1 = rng.randrange(1, R)
        Ap = ec_mul(r1, A)
        Abar = ec_sub(ec_mul(r1, B), ec_mul(e_sc, Ap))
        pair_ok = miller_tate(Ap, W) == miller_tate(Abar, G)
        lin_ok = ec_add(Abar, ec_mul(e_sc, Ap)) == ec_mul(r1, B)
        A_unblind = ec_mul(pow(r1, -1, R), Ap)
        if pair_ok and lin_ok and A_unblind == A:
            sd_ok += 1
        if miller_tate(Ap, W) != miller_tate(ec_add(Abar, G), G):
            sd_tamper_rej += 1

    # 5. Exhaustive ZMod 7 zero-TVD presentation unlinkability
    r7 = 7
    x7 = 3
    z7_pairs = 0
    for a0 in range(1, r7):
        for a1 in range(1, r7):
            d0 = {((r1 * a0) % r7, (r1 * x7 * a0) % r7) for r1 in range(1, r7)}
            d1 = {((r1 * a1) % r7, (r1 * x7 * a1) % r7) for r1 in range(1, r7)}
            assert d0 == d1 and len(d0) == r7 - 1
            z7_pairs += 1

    all_ok = (
        sign_ok == 10
        and tamper_rej == 10
        and blind_ok == 10
        and qsdh_ok == 10
        and sd_ok == 10
        and sd_tamper_rej == 10
        and z7_pairs == 36
    )
    out = {
        "all_checks_passed": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "p": P,
        "r": R,
        "sign_ok": sign_ok,
        "tamper_rej": tamper_rej,
        "blind_ok": blind_ok,
        "qsdh_ok": qsdh_ok,
        "sd_ok": sd_ok,
        "sd_tamper_rej": sd_tamper_rej,
        "zmod7_unlink_pairs": z7_pairs,
    }
    assert all_ok
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
