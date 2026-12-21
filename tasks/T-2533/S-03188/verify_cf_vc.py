#!/usr/bin/env python3
"""
Pure-Python stdlib Miller Tate-pairing verifier for CatalanoFioreVC.lean
(Catalano-Fiore PKC 2013 CDH Pairing Vector Commitments):
  1. Certified 17-bit Type-III pairing curve E/F_262147 : y^2 = x^3 + x (r = 65537, k = 2).
  2. Live Miller Tate-pairing verification (q = 6 vector slots):
     - Vector commitment & single-pairing opening verification at ALL 6 positions,
     - Forged value rejection,
     - O(1) homomorphic position update (updating slot 2 -> commitment + all 5 other proofs +
       slot 2 unchanged proof),
     - Constructive Square-CDH extraction [(m2 - m1)^-1](Lambda1 - Lambda2) == [z_i^2]P1 from
       a double opening at position i,
     - Single-pairing batch subvector opening on subset S = {0, 2, 4, 5}.
  3. Exhaustive ZMod 7 exact zero-TVD blinded vector hiding across all 49 vector pairs.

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


def ec2_neg(P, p=P_PAIR):
    return None if P is None else (P[0], fp2_neg(P[1], p))


def ec2_sub(P, Q, p=P_PAIR):
    return ec2_add(P, ec2_neg(Q, p), p)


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
    line = fp2_sub(fp2_sub(yQ, y1, p), fp2_mul(lam, fp2_sub(xQ, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p), x1, p), x2, p)
    vert = fp2_sub(xQ, x3, p)
    return fp2_mul(line, fp2_inv(vert, p), p)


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


def certify_curve():
    p, r = P_PAIR, R_PAIR
    assert is_prime(p) and is_prime(r) and p == 4 * r - 1 and p % 4 == 3
    P1 = None
    for x in range(1, 100):
        rhs = (x * x * x + x) % p
        if pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            pt = ec2_mul(4, ((x, 0), (y, 0)), p)
            if pt is not None:
                P1 = pt
                break
    assert P1 is not None and ec2_mul(r, P1, p) is None
    P2 = (fp2_neg(P1[0], p), fp2_mul((0, 1), P1[1], p))
    assert ec2_mul(r, P2, p) is None
    gt = tate_pairing(P1, P2, r, p)
    assert gt != (1, 0) and fp2_pow(gt, r, p) == (1, 0)
    return P1, P2, gt


def check_zmod7_blind_hiding():
    r = 7
    zs = [3, 5, 2]
    checked = 0
    for a0 in range(r):
        for a1 in range(r):
            d0 = sorted((b * zs[0] + a0 * zs[1] + 4 * zs[2]) % r for b in range(r))
            d1 = sorted((b * zs[0] + a1 * zs[1] + 1 * zs[2]) % r for b in range(r))
            assert d0 == d1 == list(range(r))
            checked += 1
    return {"hiding_pairs": checked}


def main():
    t0 = time.perf_counter()
    P1, P2, _ = certify_curve()
    z7 = check_zmod7_blind_hiding()

    r = R_PAIR
    q = 6
    rng = random.Random(2026122129)
    zs = [rng.randrange(2, r - 1) for _ in range(q)]
    ms = [rng.randrange(1, r - 1) for _ in range(q)]

    h1 = [ec2_mul(z, P1) for z in zs]
    H2 = [ec2_mul(z, P2) for z in zs]
    h12 = [[ec2_mul((zs[i] * zs[j]) % r, P1) for j in range(q)] for i in range(q)]

    def commit(vec):
        acc = None
        for i in range(q):
            acc = ec2_add(acc, ec2_mul(vec[i] % r, h1[i]))
        return acc

    def open_pos(vec, i):
        acc = None
        for j in range(q):
            if j != i:
                acc = ec2_add(acc, ec2_mul(vec[j] % r, h12[i][j]))
        return acc

    def verify(C, i, mi, lam_pt):
        lhs = tate_pairing(ec2_sub(C, ec2_mul(mi % r, h1[i])), H2[i])
        rhs = tate_pairing(lam_pt, P2)
        return lhs == rhs

    C = commit(ms)
    proofs = [open_pos(ms, i) for i in range(q)]
    for i in range(q):
        assert verify(C, i, ms[i], proofs[i])
        assert not verify(C, i, (ms[i] + 1) % r, proofs[i])

    # O(1) homomorphic position update at k = 2
    k_upd = 2
    delta = rng.randrange(2, r - 1)
    ms_new = list(ms)
    ms_new[k_upd] = (ms[k_upd] + delta) % r
    C_upd = ec2_add(C, ec2_mul(delta, h1[k_upd]))
    assert C_upd == commit(ms_new)
    for i in range(q):
        p_upd = proofs[i] if i == k_upd else ec2_add(proofs[i], ec2_mul(delta, h12[i][k_upd]))
        assert p_upd == open_pos(ms_new, i)
        assert verify(C_upd, i, ms_new[i], p_upd)

    # Constructive Square-CDH extraction from double opening at position i_f = 3
    i_f = 3
    c_sc = sum(ms[j] * zs[j] for j in range(q)) % r
    m1 = ms[i_f]
    m2 = (m1 + 7) % r
    lam1 = ((c_sc - m1 * zs[i_f]) * zs[i_f]) % r
    lam2 = ((c_sc - m2 * zs[i_f]) * zs[i_f]) % r
    L1, L2 = ec2_mul(lam1, P1), ec2_mul(lam2, P1)
    assert verify(C, i_f, m1, L1) and verify(C, i_f, m2, L2)
    sq_cdh = ec2_mul(pow((m2 - m1) % r, -1, r), ec2_sub(L1, L2))
    assert sq_cdh == ec2_mul((zs[i_f] * zs[i_f]) % r, P1)

    # Batch subvector opening on subset S = [0, 2, 4, 5]
    S = [0, 2, 4, 5]
    ws = [rng.randrange(2, r - 1) for _ in S]
    lhs_b = (1, 0)
    agg_L = None
    for idx_s, w in zip(S, ws):
        lhs_b = fp2_mul(lhs_b, fp2_pow(tate_pairing(ec2_sub(C, ec2_mul(ms[idx_s], h1[idx_s])), H2[idx_s]), w))
        agg_L = ec2_add(agg_L, ec2_mul(w, proofs[idx_s]))
    assert lhs_b == tate_pairing(agg_L, P2)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "curve_p": P_PAIR,
        "curve_r": R_PAIR,
        "q_slots": q,
        "zmod7": z7,
        "homomorphic_update_ok": True,
        "square_cdh_extraction_ok": True,
        "batch_subvector_ok": True,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
