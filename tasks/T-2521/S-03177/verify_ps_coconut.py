#!/usr/bin/env python3
"""
Pure-Python stdlib Miller Tate-pairing verifier for PointchevalSandersCoconut.lean:
  1. Certified 17-bit Type-III pairing curve E/F_262147 : y^2 = x^3 + x (r = 65537, k = 2).
  2. Multi-message Pointcheval-Sanders (L = 4 attributes): live pairing verification,
     forgery rejection, keyless 1-scalar re-randomization, blind issuance + unblinding,
     Coconut (3, 5) threshold Shamir-Lagrange issuance (with malicious share detection via
     pairing check), and randomized 2-signature batch verification.
  3. Exhaustive ZMod 7 verification: exact zero-TVD re-randomization unlinkability over all
     6 nonzero scalars, exact zero-TVD blind commitment hiding over all 7 blindings, and
     exact 1/7 batch-verification false-acceptance rate on forged signature.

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
            cand = ((x, 0), (y, 0))
            pt = ec2_mul(4, cand, p)
            if pt is not None:
                P1 = pt
                break
    assert P1 is not None and ec2_mul(r, P1, p) is None
    P2 = (fp2_neg(P1[0], p), fp2_mul((0, 1), P1[1], p))
    assert ec2_mul(r, P2, p) is None
    gt = tate_pairing(P1, P2, r, p)
    assert gt != (1, 0) and fp2_pow(gt, r, p) == (1, 0)
    return P1, P2, gt


def poly_eval(coeffs, x, r):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % r
    return acc


def lagrange_zero(ids, r):
    lams = []
    for i, xi in enumerate(ids):
        num, den = 1, 1
        for j, xj in enumerate(ids):
            if i != j:
                num = (num * (-xj)) % r
                den = (den * (xi - xj)) % r
        lams.append((num * pow(den, -1, r)) % r)
    return lams


def check_zmod7():
    r = 7
    x = 3
    ys = [2, 5, 4]
    m0 = [1, 3, 6]
    m1 = [4, 2, 1]
    comb = (x + sum(y * m for y, m in zip(ys, m0))) % r
    # 1. Exact zero-TVD re-randomization unlinkability over t in 1..r-1
    u1, u2 = 2, 5
    d1 = sorted(((t * u1) % r, (t * u1 * comb) % r) for t in range(1, r))
    d2 = sorted(((t * u2) % r, (t * u2 * comb) % r) for t in range(1, r))
    assert d1 == d2 and len(d1) == r - 1
    # 2. Exact zero-TVD blind commitment hiding over o in 0..r-1
    c0 = sorted((o + sum(y * m for y, m in zip(ys, m0))) % r for o in range(r))
    c1 = sorted((o + sum(y * m for y, m in zip(ys, m1))) % r for o in range(r))
    assert c0 == c1 and len(c0) == r
    # 3. Exact 1/r batch soundness on forged signature
    uA, vA = 3, (3 * comb) % r
    combB = (x + sum(y * m for y, m in zip(ys, m1))) % r
    uB, vB_bad = 4, (4 * combB + 2) % r
    bad_passes = sum(
        1 for rho in range(r)
        if (uA * comb + rho * uB * combB) % r == (vA + rho * vB_bad) % r
    )
    assert bad_passes == 1
    return {"rerand_nonzero": len(d1), "blind_hiding": len(c0), "batch_forge_passes": bad_passes}


def check_live_ps_coconut(P1, P2):
    r = R_PAIR
    rng = random.Random(2026122024)
    L = 4
    # Coconut (3, 5) threshold sharing (degree 2 polynomials)
    fx = [rng.randrange(2, r - 1) for _ in range(3)]
    fys = [[rng.randrange(2, r - 1) for _ in range(3)] for _ in range(L)]
    x_master = fx[0]
    y_master = [fy[0] for fy in fys]

    X2_m = ec2_mul(x_master, P2)
    Y2_m = [ec2_mul(yi, P2) for yi in y_master]
    Y1_m = [ec2_mul(yi, P1) for yi in y_master]

    def vk_pt(X2, Y2s, msg):
        acc = X2
        for mi, Y2i in zip(msg, Y2s):
            acc = ec2_add(acc, ec2_mul(mi % r, Y2i))
        return acc

    def ps_verify(X2, Y2s, msg, sig):
        s1, s2 = sig
        if s1 is None:
            return False
        return tate_pairing(s1, vk_pt(X2, Y2s, msg)) == tate_pairing(s2, P2)

    m = [rng.randrange(1, r - 1) for _ in range(L)]
    comb = (x_master + sum(yi * mi for yi, mi in zip(y_master, m))) % r
    u = rng.randrange(2, r - 1)
    sig = (ec2_mul(u, P1), ec2_mul((u * comb) % r, P1))
    assert ps_verify(X2_m, Y2_m, m, sig)
    # Forgery rejection (wrong message & tampered sig2)
    m_bad = [(m[0] + 1) % r] + m[1:]
    assert not ps_verify(X2_m, Y2_m, m_bad, sig)
    assert not ps_verify(X2_m, Y2_m, m, (sig[0], ec2_add(sig[1], P1)))

    # Keyless 1-scalar re-randomization
    t_rand = rng.randrange(2, r - 1)
    sig_r = (ec2_mul(t_rand, sig[0]), ec2_mul(t_rand, sig[1]))
    assert sig_r != sig and ps_verify(X2_m, Y2_m, m, sig_r)

    # Blind issuance + unblinding
    o = rng.randrange(2, r - 1)
    C = ec2_mul(o, P1)
    for mi, Y1i in zip(m, Y1_m):
        C = ec2_add(C, ec2_mul(mi, Y1i))
    bsig = (ec2_mul(u, P1), ec2_mul(u, ec2_add(ec2_mul(x_master, P1), C)))
    unblinded = (bsig[0], ec2_sub(bsig[1], ec2_mul(o, bsig[0])))
    assert unblinded == sig and ps_verify(X2_m, Y2_m, m, unblinded)

    # Coconut (3, 5) threshold issuance on coalition {1, 3, 5}
    coalition = [1, 3, 5]
    partials = []
    for aid in coalition:
        xk = poly_eval(fx, aid, r)
        yks = [poly_eval(fy, aid, r) for fy in fys]
        X2_k = ec2_mul(xk, P2)
        Y2_k = [ec2_mul(yk, P2) for yk in yks]
        ck = (xk + sum(yk * mi for yk, mi in zip(yks, m))) % r
        psig = (ec2_mul(u, P1), ec2_mul((u * ck) % r, P1))
        assert ps_verify(X2_k, Y2_k, m, psig)
        # Malicious partial rejected immediately by pairing check
        assert not ps_verify(X2_k, Y2_k, m, (psig[0], ec2_add(psig[1], P1)))
        partials.append(psig)

    lams = lagrange_zero(coalition, r)
    agg_s2 = None
    for lam, psig in zip(lams, partials):
        agg_s2 = ec2_add(agg_s2, ec2_mul(lam, psig[1]))
    agg_sig = (ec2_mul(u, P1), agg_s2)
    assert agg_sig == sig and ps_verify(X2_m, Y2_m, m, agg_sig)

    # Randomized 2-signature batch verification (accepts honest, rejects forged)
    m2 = [rng.randrange(1, r - 1) for _ in range(L)]
    comb2 = (x_master + sum(yi * mi for yi, mi in zip(y_master, m2))) % r
    u2 = rng.randrange(2, r - 1)
    sig2 = (ec2_mul(u2, P1), ec2_mul((u2 * comb2) % r, P1))
    rho = rng.randrange(2, r - 1)
    lhs = fp2_mul(tate_pairing(sig[0], vk_pt(X2_m, Y2_m, m)),
                  fp2_pow(tate_pairing(sig2[0], vk_pt(X2_m, Y2_m, m2)), rho))
    rhs = tate_pairing(ec2_add(sig[1], ec2_mul(rho, sig2[1])), P2)
    assert lhs == rhs
    rhs_bad = tate_pairing(ec2_add(sig[1], ec2_mul(rho, ec2_add(sig2[1], P1))), P2)
    assert lhs != rhs_bad
    return {"L": L, "threshold": "3-of-5", "ok": True}


def main():
    t0 = time.perf_counter()
    P1, P2, _ = certify_curve()
    z7 = check_zmod7()
    live = check_live_ps_coconut(P1, P2)
    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "curve_p": P_PAIR,
        "curve_r": R_PAIR,
        "zmod7": z7,
        "live_ps_coconut": live,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
