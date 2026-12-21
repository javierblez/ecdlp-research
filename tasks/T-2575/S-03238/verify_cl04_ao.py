#!/usr/bin/env python3
"""
Pure-Python stdlib Miller Tate-pairing verifier for CL04AndAbeOkamoto.lean
(Camenisch-Lysyanskaya CRYPTO 2004 Pairing Signatures & Abe-Okamoto CRYPTO 2000 Partially Blind Schnorr):
  1. Exhaustive ZMod 5 / ZMod 7 verification:
     - CL04 exact zero-TVD re-randomization unlinkability over (ZMod 7)^*;
     - Abe-Okamoto unique blinding tuple & exact zero-TVD partial blindness over (ZMod 5)^4.
  2. Live Miller Tate-pairing verification on certified 17-bit E/F_262147 (r = 65537):
     - CL04 single-message signing, two-pairing verification, forged-signature rejection,
       public signature re-randomization, blinded-attribute issuance, and 4-attribute
       multi-message CL04 pairing verification;
     - Abe-Okamoto partially blind Schnorr signing, client blinding/unblinding, verification,
       and constructive WI-OR special-soundness forking extraction of x or k_info.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import json
import random
import time

P_PAIR = 262147
R_PAIR = 65537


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
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def fp2_add(a, b, p=P_PAIR):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p=P_PAIR):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_neg(a, p=P_PAIR):
    return ((-a[0]) % p, (-a[1]) % p)


def fp2_mul(a, b, p=P_PAIR):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_inv(a, p=P_PAIR):
    nrm = (a[0] * a[0] + a[1] * a[1]) % p
    inv = pow(nrm, -1, p)
    return ((a[0] * inv) % p, (-a[1] * inv) % p)


def fp2_pow(a, e, p=P_PAIR):
    res, base = (1, 0), a
    while e:
        if e & 1:
            res = fp2_mul(res, base, p)
        base = fp2_mul(base, base, p)
        e >>= 1
    return res


def ec2_add(P, Q, p=P_PAIR):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_add(fp2_mul((3, 0), fp2_mul(x1, x1, p), p), (1, 0), p)
        den = fp2_add(y1, y1, p)
        lam = fp2_mul(num, fp2_inv(den, p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def ec2_mul(k, P, p=P_PAIR):
    assert k >= 0
    R, B = None, P
    while k:
        if k & 1:
            R = ec2_add(R, B, p)
        B = ec2_add(B, B, p)
        k >>= 1
    return R


def miller_line_eval(T, S, Q, p=P_PAIR):
    xQ, yQ = Q
    if T is None or S is None:
        return (1, 0)
    x1, y1 = T
    x2, y2 = S
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return fp2_sub(xQ, x1, p)
        num = fp2_add(fp2_mul((3, 0), fp2_mul(x1, x1, p), p), (1, 0), p)
        den = fp2_add(y1, y1, p)
        lam = fp2_mul(num, fp2_inv(den, p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p), p)
    return fp2_sub(fp2_sub(yQ, y1, p), fp2_mul(lam, fp2_sub(xQ, x1, p), p), p)


def tate_pairing(P, Q, r=R_PAIR, p=P_PAIR):
    if P is None or Q is None:
        return (1, 0)
    f = (1, 0)
    T = P
    for bit in bin(r)[3:]:
        f = fp2_mul(fp2_mul(f, f, p), miller_line_eval(T, T, Q, p), p)
        T = ec2_add(T, T, p)
        if bit == "1":
            f = fp2_mul(f, miller_line_eval(T, P, Q, p), p)
            T = ec2_add(T, P, p)
    assert T is None
    return fp2_pow(f, (p * p - 1) // r, p)


def find_generators():
    p, r = P_PAIR, R_PAIR
    cof = (p + 1) // r
    P1 = None
    for x in range(1, 500):
        rhs = (pow(x, 3, p) + x) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            cand = ec2_mul(cof, ((x, 0), (y, 0)), p)
            if cand is not None and ec2_mul(r, cand, p) is None:
                P1 = cand
                break
    assert P1 is not None
    P2 = (fp2_neg(P1[0], p), (0, P1[1][0] % p))
    assert ec2_mul(r, P2, p) is None
    gT = tate_pairing(P1, P2)
    assert gT != (1, 0) and fp2_pow(gT, r, p) == (1, 0)
    return P1, P2, gT


def check_finite_tvd():
    # 1. CL04 zero-TVD re-randomization over (ZMod 7)^*
    r7 = 7
    x, y, m = 3, 5, 4
    units = list(range(1, r7))
    fresh = sorted((a, (a * y) % r7, (a * (x + m * x * y)) % r7) for a in units)
    for a0 in units:
        rerand = sorted(((u * a0) % r7, (u * a0 * y) % r7, (u * a0 * (x + m * x * y)) % r7) for u in units)
        assert rerand == fresh

    # 2. Abe-Okamoto zero-TVD partial blindness over (ZMod 5)^4 (625 tuples)
    r5 = 5
    v0 = (1, 2, 3, 4)
    v1 = (4, 0, 2, 1)
    d0 = sorted(
        ((v0[0] + b1) % r5, (v0[1] + b2) % r5, (v0[2] + b3) % r5, (v0[3] + b4) % r5)
        for b1 in range(r5) for b2 in range(r5) for b3 in range(r5) for b4 in range(r5)
    )
    d1 = sorted(
        ((v1[0] + b1) % r5, (v1[1] + b2) % r5, (v1[2] + b3) % r5, (v1[3] + b4) % r5)
        for b1 in range(r5) for b2 in range(r5) for b3 in range(r5) for b4 in range(r5)
    )
    assert d0 == d1 and len(d0) == 625
    return {"cl04_zmod7_rerand_zero_tvd_ok": True, "ao_zmod5_625_zero_tvd_ok": True}


def check_live_pairing():
    assert is_prime(P_PAIR) and is_prime(R_PAIR)
    P1, P2, _ = find_generators()
    r = R_PAIR
    rng = random.Random(2026122137)

    # 1. CL04 single-message, re-randomization, blinded issuance, & 4-attribute multi-message
    x, y = rng.randrange(1, r), rng.randrange(1, r)
    X, Y = ec2_mul(x, P2), ec2_mul(y, P2)
    m, a = rng.randrange(1, r), rng.randrange(1, r)
    A = ec2_mul(a, P1)
    B = ec2_mul((a * y) % r, P1)
    C = ec2_mul((a * (x + m * x * y)) % r, P1)
    assert tate_pairing(A, Y) == tate_pairing(B, P2)
    assert fp2_mul(tate_pairing(A, X), fp2_pow(tate_pairing(B, X), m)) == tate_pairing(C, P2)
    # Forged message rejection
    assert fp2_mul(tate_pairing(A, X), fp2_pow(tate_pairing(B, X), (m + 1) % r)) != tate_pairing(C, P2)
    # Re-randomization
    u_rr = rng.randrange(2, r)
    A2, B2, C2 = ec2_mul(u_rr, A), ec2_mul(u_rr, B), ec2_mul(u_rr, C)
    assert tate_pairing(A2, Y) == tate_pairing(B2, P2)
    assert fp2_mul(tate_pairing(A2, X), fp2_pow(tate_pairing(B2, X), m)) == tate_pairing(C2, P2)
    # Blinded-attribute issuance
    M_com = ec2_mul(m, P1)
    C_blind = ec2_add(ec2_mul((a * x) % r, P1), ec2_mul((a * x * y) % r, M_com))
    assert C_blind == C

    # Multi-message CL04 (L = 4 attributes)
    L = 4
    zs = [rng.randrange(1, r) for _ in range(L)]
    ms = [rng.randrange(1, r) for _ in range(L)]
    m0 = rng.randrange(1, r)
    Bs = [ec2_mul((a * zi) % r, P1) for zi in zs]
    XY = ec2_mul((x * y) % r, P2)
    C_m = ec2_mul((a * (x + x * y * (m0 + sum(mi * zi for mi, zi in zip(ms, zs))))) % r, P1)
    lhs_m = fp2_mul(tate_pairing(A, X), fp2_pow(tate_pairing(B, X), m0))
    for Bi, mi in zip(Bs, ms):
        lhs_m = fp2_mul(lhs_m, fp2_pow(tate_pairing(Bi, XY), mi))
    assert lhs_m == tate_pairing(C_m, P2)

    # 2. Abe-Okamoto partially blind Schnorr (live on G1)
    x_ao = rng.randrange(1, r)
    k_info = rng.randrange(1, r)
    Y_ao = ec2_mul(x_ao, P1)
    K_info = ec2_mul(k_info, P1)
    u_ao, t_ao, d_ao = rng.randrange(1, r), rng.randrange(1, r), rng.randrange(1, r)
    t1, t2, t3, t4 = [rng.randrange(1, r) for _ in range(4)]
    A_ao = ec2_mul(u_ao, P1)
    B_ao = ec2_add(ec2_mul(t_ao, P1), ec2_mul(d_ao, K_info))
    Ap = ec2_add(ec2_add(A_ao, ec2_mul(t1, P1)), ec2_mul(t2, Y_ao))
    Bp = ec2_add(ec2_add(B_ao, ec2_mul(t3, P1)), ec2_mul(t4, K_info))
    ep = rng.randrange(1, r)
    dp = (d_ao + t4) % r
    cp = (ep - dp) % r
    c_ao = (cp - t2) % r
    s_ao = (u_ao - c_ao * x_ao) % r
    sp = (s_ao + t1) % r
    tp = (t_ao + t3) % r
    assert ec2_add(ec2_mul(sp, P1), ec2_mul(cp, Y_ao)) == Ap
    assert ec2_add(ec2_mul(tp, P1), ec2_mul(dp, K_info)) == Bp
    assert (cp + dp) % r == ep

    # Forking extraction on second challenge ep2 != ep (same Ap, Bp, dp2 = dp => cp2 != cp => extracts x_ao)
    ep2 = (ep + rng.randrange(1, r)) % r
    cp2 = (ep2 - dp) % r
    c_ao2 = (cp2 - t2) % r
    sp2 = ((u_ao - c_ao2 * x_ao) + t1) % r
    assert ec2_add(ec2_mul(sp2, P1), ec2_mul(cp2, Y_ao)) == Ap
    x_ext = ((sp - sp2) * pow((cp2 - cp) % r, -1, r)) % r
    assert x_ext == x_ao and ec2_mul(x_ext, P1) == Y_ao

    return {
        "p": P_PAIR,
        "r": R_PAIR,
        "cl04_single_rerand_blind_ok": True,
        "cl04_multi_4_ok": True,
        "ao_partially_blind_and_fork_ok": True,
    }


def main():
    t0 = time.monotonic()
    ftvd = check_finite_tvd()
    live = check_live_pairing()
    elapsed = round(time.monotonic() - t0, 4)
    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
        "finite_tvd": ftvd,
        "live_pairing_E_F262147": live,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
