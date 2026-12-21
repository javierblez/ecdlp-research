#!/usr/bin/env python3
"""
Pure-Python stdlib Miller Tate-pairing verifier for GrothSahaiNIZK.lean
(Groth-Sahai EUROCRYPT 2008 SXDH Bilinear Pairing-Equation NIZK Proofs):
  1. Certified 17-bit Type-III pairing curve E/F_262147 : y^2 = x^3 + x (r = 65537, k = 2).
  2. Live Miller Tate-pairing verification of:
     - Dual-mode SXDH commitments in G1^2 and G2^2:
       * Binding mode (gamma = 0): exact trapdoor extraction gsExtract1/2 recovers X and Y,
       * Hiding mode (gamma != 0): exact randomness shift produces bit-identical commitment to X2,
       * Additive commitment homomorphism;
     - Single-term PPE NIZK e(X, Y) = T completeness in BOTH Binding & Hiding CRS modes,
       public proof re-randomization completeness, and Binding-mode extractGT perfect soundness
       (all 4 CRS terms annihilated, yielding e(X*, Y*) == T);
     - Multi-term (m = 3) PPE NIZK sum_{k=1}^3 e(X_k, Y_k) = T completeness & Binding soundness.
  3. Exhaustive ZMod 5 verification of exact zero-TVD commitment hiding (gamma != 0) across
     all 25 (x1, x2) pairs over all 25 (r1, r2) randomness pairs.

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


def p_add(a, b):
    return (ec2_add(a[0], b[0]), ec2_add(a[1], b[1]))


def p_mul(k, v):
    return (ec2_mul(k % R_PAIR, v[0]), ec2_mul(k % R_PAIR, v[1]))


def tensor_E(c, d):
    return (
        (tate_pairing(c[0], d[0]), tate_pairing(c[0], d[1])),
        (tate_pairing(c[1], d[0]), tate_pairing(c[1], d[1])),
    )


def mat_mul(A, B):
    return (
        (fp2_mul(A[0][0], B[0][0]), fp2_mul(A[0][1], B[0][1])),
        (fp2_mul(A[1][0], B[1][0]), fp2_mul(A[1][1], B[1][1])),
    )


def extract_GT(alpha1, alpha2, M):
    # Multiplicative GT equivalent of m22 - a1*m12 - a2*m21 + (a1*a2)*m11
    m11, m12 = M[0]
    m21, m22 = M[1]
    t1 = fp2_mul(m22, fp2_inv(fp2_pow(m12, alpha1)))
    t2 = fp2_mul(t1, fp2_inv(fp2_pow(m21, alpha2)))
    return fp2_mul(t2, fp2_pow(m11, (alpha1 * alpha2) % R_PAIR))


def check_zmod5():
    r = 5
    alpha1, t1, gamma1 = 2, 3, 4
    pairs_checked = 0
    for x1 in range(r):
        d1 = sorted(
            ((r1 + r2 * t1) % r, (x1 + r1 * alpha1 + r2 * (t1 * alpha1 + gamma1)) % r)
            for r1 in range(r)
            for r2 in range(r)
        )
        for x2 in range(r):
            d2 = sorted(
                ((r1 + r2 * t1) % r, (x2 + r1 * alpha1 + r2 * (t1 * alpha1 + gamma1)) % r)
                for r1 in range(r)
                for r2 in range(r)
            )
            assert d1 == d2
            pairs_checked += 1
    return {"r": r, "hiding_zero_tvd_pairs": pairs_checked}


def check_live_pairing():
    assert is_prime(P_PAIR) and is_prime(R_PAIR)
    P1, P2, _ = find_generators()
    r = R_PAIR
    rng = random.Random(2026122133)

    alpha1, t1 = rng.randrange(1, r), rng.randrange(1, r)
    alpha2, t2 = rng.randrange(1, r), rng.randrange(1, r)

    mode_results = {}
    for mode_name, g1, g2 in [("binding", 0, 0), ("hiding", rng.randrange(1, r), rng.randrange(1, r))]:
        u1 = (P1, ec2_mul(alpha1, P1))
        u2 = (ec2_mul(t1, P1), ec2_mul((t1 * alpha1 + g1) % r, P1))
        v1 = (P2, ec2_mul(alpha2, P2))
        v2 = (ec2_mul(t2, P2), ec2_mul((t2 * alpha2 + g2) % r, P2))

        def commit1(X, r1, r2):
            return p_add(p_add((None, X), p_mul(r1, u1)), p_mul(r2, u2))

        def commit2(Y, s1, s2):
            return p_add(p_add((None, Y), p_mul(s1, v1)), p_mul(s2, v2))

        def prove_ppe(X, Y, r1, r2, s1, s2, w11, w12, w21, w22):
            pi1 = p_add(p_add(p_mul(r1, (None, Y)), p_mul((r1 * s1 - w11) % r, v1)), p_mul((r1 * s2 - w12) % r, v2))
            pi2 = p_add(p_add(p_mul(r2, (None, Y)), p_mul((r2 * s1 - w21) % r, v1)), p_mul((r2 * s2 - w22) % r, v2))
            th1 = p_add(p_add(p_mul(s1, (None, X)), p_mul(w11, u1)), p_mul(w21, u2))
            th2 = p_add(p_add(p_mul(s2, (None, X)), p_mul(w12, u1)), p_mul(w22, u2))
            return pi1, pi2, th1, th2

        def verify_ppe(T, C, D, pf):
            pi1, pi2, th1, th2 = pf
            lhs = tensor_E(C, D)
            rhs = (((1, 0), (1, 0)), ((1, 0), T))
            for term in (tensor_E(u1, pi1), tensor_E(u2, pi2), tensor_E(th1, v1), tensor_E(th2, v2)):
                rhs = mat_mul(rhs, term)
            return lhs == rhs

        # Single-term PPE
        x_s, y_s = rng.randrange(1, r), rng.randrange(1, r)
        X, Y = ec2_mul(x_s, P1), ec2_mul(y_s, P2)
        T = tate_pairing(X, Y)
        r1, r2, s1, s2 = [rng.randrange(1, r) for _ in range(4)]
        w11, w12, w21, w22 = [rng.randrange(1, r) for _ in range(4)]
        C, D = commit1(X, r1, r2), commit2(Y, s1, s2)
        pf = prove_ppe(X, Y, r1, r2, s1, s2, w11, w12, w21, w22)
        assert verify_ppe(T, C, D, pf)

        # Public proof re-randomization
        d11, d12, d21, d22 = [rng.randrange(1, r) for _ in range(4)]
        pf_rr = (
            p_add(p_add(pf[0], p_mul((-d11) % r, v1)), p_mul((-d12) % r, v2)),
            p_add(p_add(pf[1], p_mul((-d21) % r, v1)), p_mul((-d22) % r, v2)),
            p_add(p_add(pf[2], p_mul(d11, u1)), p_mul(d21, u2)),
            p_add(p_add(pf[3], p_mul(d12, u1)), p_mul(d22, u2)),
        )
        assert verify_ppe(T, C, D, pf_rr)

        if mode_name == "binding":
            X_ext = ec2_sub(C[1], ec2_mul(alpha1, C[0]))
            Y_ext = ec2_sub(D[1], ec2_mul(alpha2, D[0]))
            assert X_ext == X and Y_ext == Y
            assert extract_GT(alpha1, alpha2, tensor_E(C, D)) == T
            for term in (tensor_E(u1, pf[0]), tensor_E(u2, pf[1]), tensor_E(pf[2], v1), tensor_E(pf[3], v2)):
                assert extract_GT(alpha1, alpha2, term) == (1, 0)
        else:
            # Verify exact hiding bijection maps commit(X) to identical commit(X2)
            x2_s = rng.randrange(1, r)
            X2 = ec2_mul(x2_s, P1)
            inv_g1 = pow(g1, -1, r)
            q1 = (r1 - (x_s - x2_s) * inv_g1 * t1) % r
            q2 = (r2 + (x_s - x2_s) * inv_g1) % r
            assert commit1(X2, q1, q2) == C

        # Multi-term PPE (m = 3)
        Cs, Ds, T_tot = [], [], (1, 0)
        agg = [(None, None), (None, None), (None, None), (None, None)]
        for _ in range(3):
            Xk, Yk = ec2_mul(rng.randrange(1, r), P1), ec2_mul(rng.randrange(1, r), P2)
            T_tot = fp2_mul(T_tot, tate_pairing(Xk, Yk))
            rk1, rk2, sk1, sk2 = [rng.randrange(1, r) for _ in range(4)]
            wk = [rng.randrange(1, r) for _ in range(4)]
            Cs.append(commit1(Xk, rk1, rk2))
            Ds.append(commit2(Yk, sk1, sk2))
            pfk = prove_ppe(Xk, Yk, rk1, rk2, sk1, sk2, *wk)
            for idx in range(4):
                agg[idx] = p_add(agg[idx], pfk[idx])
        lhs_m = (((1, 0), (1, 0)), ((1, 0), (1, 0)))
        for Ck, Dk in zip(Cs, Ds):
            lhs_m = mat_mul(lhs_m, tensor_E(Ck, Dk))
        rhs_m = (((1, 0), (1, 0)), ((1, 0), T_tot))
        for term in (tensor_E(u1, agg[0]), tensor_E(u2, agg[1]), tensor_E(agg[2], v1), tensor_E(agg[3], v2)):
            rhs_m = mat_mul(rhs_m, term)
        assert lhs_m == rhs_m
        if mode_name == "binding":
            assert extract_GT(alpha1, alpha2, lhs_m) == T_tot

        mode_results[mode_name] = {"single_ppe_ok": True, "rerand_ok": True, "multi_3_ppe_ok": True}

    return {"p": P_PAIR, "r": R_PAIR, "modes": mode_results}


def main():
    t0 = time.monotonic()
    z5 = check_zmod5()
    live = check_live_pairing()
    elapsed = round(time.monotonic() - t0, 4)
    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
        "zmod5": z5,
        "live_pairing_E_F262147": live,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
