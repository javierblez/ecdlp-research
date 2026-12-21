#!/usr/bin/env python3
"""
Pure-Python stdlib Miller Tate-pairing verifier for BilinearAccumulator.lean
(Nguyen CT-RSA 2005 & Damgard-Triandopoulos 2008 Dynamic Bilinear Pairing Accumulators):
  1. Certified 17-bit Type-III pairing curve E/F_262147 : y^2 = x^3 + x (r = 65537, k = 2).
  2. Live Miller Tate-pairing verification of:
     - Nguyen membership witnesses for all elements x in S,
     - Constructive q-SDH extraction [(s + x)^-1]P1 from a simulated membership forgery on x not in S,
     - Trapdoor-free dynamic witness updates on element addition (W'_x = Acc(S) + [y-x]W_x)
       and element deletion (W'_x = [(y-x)^-1](W_x - Acc(S'))),
     - Damgard-Triandopoulos Bezout non-membership witnesses for x not in S,
     - Constructive q-SDH extraction Q_forge + [u]W_x == [(s + x)^-1]P1 from forged non-membership on x in S,
     - Batch subset-membership witnesses T subseteq S.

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


def poly_mul(a, b, r):
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        for j, cb in enumerate(b):
            out[i + j] = (out[i + j] + ca * cb) % r
    return out


def poly_eval(a, x, r):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % r
    return acc


def acc_poly(S, r):
    f = [1]
    for y in S:
        f = poly_mul(f, [y % r, 1], r)
    return f


def poly_div_x_plus_c(f, x, r):
    # Synthetic division by (X + x), i.e., root -x
    n = len(f) - 1
    q = [0] * n
    rem = f[-1] % r
    for i in range(n - 1, -1, -1):
        q[i] = rem
        rem = (f[i] - x * rem) % r
    return q, rem


def main():
    t0 = time.perf_counter()
    P1, P2, gt = certify_curve()
    r = R_PAIR
    rng = random.Random(2026122125)

    s = rng.randrange(100, r - 100)
    S = [11, 23, 37, 59, 83, 101]
    S2 = ec2_mul(s, P2)

    fS = acc_poly(S, r)
    AccS = ec2_mul(poly_eval(fS, s, r), P1)

    def mem_verify(Acc, x, W):
        return tate_pairing(W, ec2_add(S2, ec2_mul(x % r, P2))) == tate_pairing(Acc, P2)

    # 1. Membership witnesses for all x in S
    wits = {}
    for x in S:
        f_er = acc_poly([z for z in S if z != x], r)
        Wx = ec2_mul(poly_eval(f_er, s, r), P1)
        assert mem_verify(AccS, x, Wx)
        wits[x] = Wx

    # 2. Constructive q-SDH extraction from membership forgery on x_out not in S
    x_out = 149
    assert x_out not in S
    q_poly, rem = poly_div_x_plus_c(fS, x_out, r)
    assert rem != 0
    # Simulated forged witness W_forge = [accPoly(S)(s) / (s + x_out)] P1
    w_forge = (poly_eval(fS, s, r) * pow((s + x_out) % r, -1, r)) % r
    W_forge = ec2_mul(w_forge, P1)
    assert mem_verify(AccS, x_out, W_forge)
    qsdh_ext = ec2_mul(pow(rem, -1, r), ec2_sub(W_forge, ec2_mul(poly_eval(q_poly, s, r), P1)))
    assert qsdh_ext == ec2_mul(pow((s + x_out) % r, -1, r), P1)

    # 3. Trapdoor-free dynamic addition update (add y_new = 173)
    y_new = 173
    S_add = S + [y_new]
    Acc_add = ec2_mul(poly_eval(acc_poly(S_add, r), s, r), P1)
    add_updates_ok = 0
    for x in S:
        W_upd = ec2_add(AccS, ec2_mul((y_new - x) % r, wits[x]))
        assert mem_verify(Acc_add, x, W_upd)
        add_updates_ok += 1

    # 4. Trapdoor-free dynamic deletion update (delete y_del = 59)
    y_del = 59
    S_del = [z for z in S if z != y_del]
    Acc_del = ec2_mul(poly_eval(acc_poly(S_del, r), s, r), P1)
    del_updates_ok = 0
    for x in S_del:
        W_upd = ec2_mul(pow((y_del - x) % r, -1, r), ec2_sub(wits[x], Acc_del))
        assert mem_verify(Acc_del, x, W_upd)
        del_updates_ok += 1

    # 5. Damgard-Triandopoulos Bezout non-membership witness for x_out not in S
    u = pow(rem, -1, r)
    q_sc = (-u * poly_eval(q_poly, s, r)) % r
    Q_wit = ec2_mul(q_sc, P1)
    lhs_nm = fp2_mul(tate_pairing(Q_wit, ec2_add(S2, ec2_mul(x_out, P2))),
                     fp2_pow(tate_pairing(AccS, P2), u))
    assert lhs_nm == gt

    # 6. Constructive q-SDH extraction from forged non-membership witness on x_in in S
    x_in = 37
    u_f = 19
    q_sc_f = ((1 - u_f * poly_eval(fS, s, r)) * pow((s + x_in) % r, -1, r)) % r
    Q_forge = ec2_mul(q_sc_f, P1)
    lhs_f = fp2_mul(tate_pairing(Q_forge, ec2_add(S2, ec2_mul(x_in, P2))),
                    fp2_pow(tate_pairing(AccS, P2), u_f))
    assert lhs_f == gt
    qsdh_nm = ec2_add(Q_forge, ec2_mul(u_f, wits[x_in]))
    assert qsdh_nm == ec2_mul(pow((s + x_in) % r, -1, r), P1)

    # 7. Batch subset-membership witness for T = [23, 59, 101] subseteq S
    T = [23, 59, 101]
    S_minus_T = [z for z in S if z not in T]
    W_T = ec2_mul(poly_eval(acc_poly(S_minus_T, r), s, r), P1)
    P2_T = ec2_mul(poly_eval(acc_poly(T, r), s, r), P2)
    assert tate_pairing(W_T, P2_T) == tate_pairing(AccS, P2)

    out = {
        "all_checks_passed": True,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "curve_p": P_PAIR,
        "curve_r": R_PAIR,
        "members_verified": len(S),
        "add_updates_verified": add_updates_ok,
        "del_updates_verified": del_updates_ok,
        "qsdh_mem_extraction_ok": True,
        "nonmem_bezout_ok": True,
        "qsdh_nonmem_extraction_ok": True,
        "subset_batch_ok": True,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
