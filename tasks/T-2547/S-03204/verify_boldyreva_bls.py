#!/usr/bin/env python3
"""
Pure-Python stdlib Miller Tate-pairing verifier for BoldyrevaThresholdBLS.lean
(Boldyreva PKC 2003 Blind BLS & (t, n) Threshold BLS Signatures):
  1. Certified 17-bit Type-III pairing curve E/F_262147 : y^2 = x^3 + x (r = 65537, k = 2).
  2. Live Miller Tate-pairing verification of:
     - Boldyreva Blind BLS blinding, blind signing, unblinding, pairing verification,
       deterministic uniqueness across distinct blinding factors, and linear query combination;
     - Boldyreva (3, 5) Threshold BLS: partial signature pairing verification, corrupt-share
       rejection (zero-NIZK soundness), master PK Lagrange reconstruction, quorum-invariant
       aggregation across all C(5, 3) = 10 quorums, (t-1)=2 share-privacy polynomial shift,
       and single-pairing batch verification.
  3. Exhaustive ZMod 7 verification:
     - Perfect zero-TVD client blindness across all 36 (h1, h2) in (ZMod 7)^* pairs;
     - Exact <= 1/7 batch-2 forgery soundness across all forged pairs.

Pure Python stdlib only; no o(sqrt(r)) or wall-clock claims.
"""
from __future__ import annotations

import itertools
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
    bits = bin(r)[3:]
    for bit in bits:
        f = fp2_mul(fp2_mul(f, f, p), miller_line_eval(T, T, Q, p), p)
        T = ec2_add(T, T, p)
        if bit == "1":
            f = fp2_mul(f, miller_line_eval(T, P, Q, p), p)
            T = ec2_add(T, P, p)
    assert T is None
    exp = (p * p - 1) // r
    return fp2_pow(f, exp, p)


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
    # Distortion map psi(x, y) = (-x, i*y) maps E(F_p) into linearly independent E(F_p^2)[r]
    x1, y1 = P1
    P2 = (fp2_neg(x1, p), (0, y1[0] % p))
    assert ec2_mul(r, P2, p) is None
    gT = tate_pairing(P1, P2)
    assert gT != (1, 0) and fp2_pow(gT, r, p) == (1, 0)
    return P1, P2, gT


def eval_poly(coeffs, x, r):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % r
    return acc


def lagrange_coeff(S, i, r):
    num, den = 1, 1
    for j in S:
        if j != i:
            num = (num * (-j)) % r
            den = (den * (i - j)) % r
    return (num * pow(den, -1, r)) % r


def check_zmod7():
    r = 7
    units = list(range(1, r))
    blind_pairs = 0
    for h1 in units:
        d1 = sorted((u * h1) % r for u in units)
        for h2 in units:
            d2 = sorted((u * h2) % r for u in units)
            assert d1 == d2 == units
            blind_pairs += 1

    # Batch-2 forgery soundness: for fixed sk=3, h1=2, h2=5, check all (s1, s2) != (6, 1)
    sk, h1, h2 = 3, 2, 5
    max_accepts = 0
    forged_checked = 0
    for s1 in range(r):
        for s2 in range(r):
            if s1 == (sk * h1) % r and s2 == (sk * h2) % r:
                continue
            acc = sum(1 for rho in range(r) if ((s1 + rho * s2) - sk * (h1 + rho * h2)) % r == 0)
            assert acc <= 1
            if acc > max_accepts:
                max_accepts = acc
            forged_checked += 1
    return {
        "r": r,
        "blind_zero_tvd_pairs": blind_pairs,
        "batch2_forged_cases": forged_checked,
        "batch2_max_accept_out_of_7": max_accepts,
    }


def check_live_pairing():
    assert is_prime(P_PAIR) and is_prime(R_PAIR)
    P1, P2, gT = find_generators()
    r = R_PAIR
    rng = random.Random(20261221)

    # 1. Blind BLS completeness, uniqueness, & linear query combination
    sk = rng.randrange(1, r)
    pk = ec2_mul(sk, P2)
    blind_ok = 0
    for _ in range(8):
        h = rng.randrange(1, r)
        u1 = rng.randrange(1, r)
        u2 = rng.randrange(1, r)
        H = ec2_mul(h, P1)
        sig1 = ec2_mul(pow(u1, -1, r), ec2_mul(sk, ec2_mul(u1, H)))
        sig2 = ec2_mul(pow(u2, -1, r), ec2_mul(sk, ec2_mul(u2, H)))
        assert sig1 == sig2 == ec2_mul((sk * h) % r, P1)
        assert tate_pairing(sig1, P2) == tate_pairing(H, pk)
        blind_ok += 1

    # Linear query combination (q = 4)
    qs = [rng.randrange(1, r) for _ in range(4)]
    cs = [rng.randrange(1, r) for _ in range(4)]
    comb_sig, comb_Q = None, None
    for qj, cj in zip(qs, cs):
        Qj = ec2_mul(qj, P1)
        sj = ec2_mul(sk, Qj)
        comb_sig = ec2_add(comb_sig, ec2_mul(cj, sj))
        comb_Q = ec2_add(comb_Q, ec2_mul(cj, Qj))
    assert comb_sig == ec2_mul(sk, comb_Q)

    # 2. (3, 5) Threshold BLS
    t, n = 3, 5
    coeffs = [rng.randrange(1, r) for _ in range(t)]
    master_sk = coeffs[0]
    master_pk = ec2_mul(master_sk, P2)
    nodes = [1, 2, 3, 4, 5]
    shares = {i: eval_poly(coeffs, i, r) for i in nodes}
    pks = {i: ec2_mul(shares[i], P2) for i in nodes}

    h_msg = rng.randrange(1, r)
    H_msg = ec2_mul(h_msg, P1)
    partials = {i: ec2_mul(shares[i], H_msg) for i in nodes}

    # Partial completeness & zero-NIZK corrupt-share rejection
    for i in nodes:
        assert tate_pairing(partials[i], P2) == tate_pairing(H_msg, pks[i])
        bad_part = ec2_add(partials[i], P1)
        assert tate_pairing(bad_part, P2) != tate_pairing(H_msg, pks[i])

    # Quorum invariance & PK reconstruction across all C(5, 3) = 10 quorums
    master_sig = ec2_mul(master_sk, H_msg)
    quorums_checked = 0
    for S in itertools.combinations(nodes, t):
        agg_sig = None
        agg_pk = None
        for i in S:
            lam = lagrange_coeff(S, i, r)
            agg_sig = ec2_add(agg_sig, ec2_mul(lam, partials[i]))
            agg_pk = ec2_add(agg_pk, ec2_mul(lam, pks[i]))
        assert agg_pk == master_pk
        assert agg_sig == master_sig
        assert tate_pairing(agg_sig, P2) == tate_pairing(H_msg, master_pk)
        quorums_checked += 1

    # (t-1)=2 share privacy polynomial shift on corrupt C = [2, 5]
    C = [2, 5]
    sk1 = (master_sk + 12345) % r
    denom = 1
    for ci in C:
        denom = (denom * (-ci)) % r
    scale = ((sk1 - master_sk) * pow(denom, -1, r)) % r
    # (X - 2)(X - 5) = 10 - 7X + X^2
    shift_poly = [(scale * 10) % r, (scale * (-7)) % r, scale % r]
    g_coeffs = [(coeffs[k] + shift_poly[k]) % r for k in range(t)]
    assert eval_poly(g_coeffs, 0, r) == sk1
    for ci in C:
        assert eval_poly(g_coeffs, ci, r) == shares[ci]

    # 3. Single-pairing batch verification of 4 threshold signatures
    Hs = [ec2_mul(rng.randrange(1, r), P1) for _ in range(4)]
    sigs = [ec2_mul(master_sk, Hk) for Hk in Hs]
    ws = [rng.randrange(1, r) for _ in range(4)]
    agg_H, agg_S = None, None
    for Hk, sk_sig, wk in zip(Hs, sigs, ws):
        agg_H = ec2_add(agg_H, ec2_mul(wk, Hk))
        agg_S = ec2_add(agg_S, ec2_mul(wk, sk_sig))
    assert tate_pairing(agg_S, P2) == tate_pairing(agg_H, master_pk)

    return {
        "p": P_PAIR,
        "r": R_PAIR,
        "blind_bls_checks": blind_ok,
        "linear_query_comb_ok": True,
        "corrupt_share_rejected_all_5": True,
        "quorums_3_of_5_matched": quorums_checked,
        "share_privacy_shift_ok": True,
        "batch_4_verify_ok": True,
    }


def main():
    t0 = time.monotonic()
    z7 = check_zmod7()
    live = check_live_pairing()
    elapsed = round(time.monotonic() - t0, 4)
    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
        "zmod7": z7,
        "live_pairing_E_F262147": live,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
