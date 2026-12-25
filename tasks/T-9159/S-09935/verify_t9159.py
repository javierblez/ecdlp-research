#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9159:
End-to-end F_{p^12} BLS12 pairing bilinearity and HHT final-exponentiation.

Smallest prime-pair BLS12 seed u = 1 mod 3, |u| >= 4, p(u) and r(u)
prime, p = 3 mod 4: u=4 gives p=727, r=241 (order of E(Fp) is 3*r).

Tower: F_{p^2} = F_p[i]/(i^2+1) (p=3 mod 4), xi=(1,13) (non-square,
non-cube), F_{p^6}=F_{p^2}[v]/(v^3-xi), F_{p^12}=F_{p^6}[w]/(w^2-v).
E: y^2=x^3+7 over Fp with G1=(4,409) of exact order r=241.
Twist E'(F_{p^2}): y^2=x^3+7*xi, cofactor h2=2197, Qtw of order r.

Verifies HHT factored hard-part exponent
e_HHT = f^{(p^6-1)(p^2+1)*((u-1)^2(p+u)(p^2+u^2-1)+3)}
equals e_Tate^3 on 20/20 pairs, bilinearity/non-degeneracy on 25/25
pairs, and 10/10 MOV ECDLP BSGS transfers.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite small-field implementation only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9159
U = 4
MOD = 727
R_ORD = 241
B_CURVE = 7
G1 = (4, 409)
XI = (1, 13)
P_TW = ((0, 2), (722, 646))
Q_TW = ((65, 217), (619, 414))
H2 = 2197
D_FP2 = -1  # i^2 = -1 since p=3 mod 4

F2_ZERO = (0, 0)
F2_ONE = (1, 0)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def f2_add(a, b):
    return ((a[0] + b[0]) % MOD, (a[1] + b[1]) % MOD)


def f2_sub(a, b):
    return ((a[0] - b[0]) % MOD, (a[1] - b[1]) % MOD)


def f2_neg(a):
    return ((-a[0]) % MOD, (-a[1]) % MOD)


def f2_mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % MOD,
            (a[0] * b[1] + a[1] * b[0]) % MOD)


def f2_sqr(a):
    return f2_mul(a, a)


def f2_inv(a):
    den = (a[0] * a[0] + a[1] * a[1]) % MOD
    iv = pow(den, -1, MOD)
    return (a[0] * iv % MOD, (-a[1]) * iv % MOD)


def f2_pow(a, e):
    res = F2_ONE
    cur = a
    while e > 0:
        if e & 1:
            res = f2_mul(res, cur)
        cur = f2_sqr(cur)
        e >>= 1
    return res


F6_ZERO = (F2_ZERO, F2_ZERO, F2_ZERO)
F6_ONE = (F2_ONE, F2_ZERO, F2_ZERO)


def f6_add(a, b):
    return (f2_add(a[0], b[0]), f2_add(a[1], b[1]), f2_add(a[2], b[2]))


def f6_sub(a, b):
    return (f2_sub(a[0], b[0]), f2_sub(a[1], b[1]), f2_sub(a[2], b[2]))


def f6_neg(a):
    return (f2_neg(a[0]), f2_neg(a[1]), f2_neg(a[2]))


def f6_scalar(a, s):
    return (f2_mul(a[0], s), f2_mul(a[1], s), f2_mul(a[2], s))


def f6_mul(a, b):
    c0 = f2_add(f2_mul(a[0], b[0]),
                f2_mul(XI, f2_add(f2_mul(a[1], b[2]),
                                  f2_mul(a[2], b[1]))))
    c1 = f2_add(f2_add(f2_mul(a[0], b[1]), f2_mul(a[1], b[0])),
                f2_mul(XI, f2_mul(a[2], b[2])))
    c2 = f2_add(f2_add(f2_mul(a[0], b[2]), f2_mul(a[1], b[1])),
                f2_mul(a[2], b[0]))
    return (c0, c1, c2)


def f6_mul_v(a):
    return (f2_mul(XI, a[2]), a[0], a[1])


def f6_inv(a):
    a0, a1, a2 = a
    b0 = f2_sub(f2_sqr(a0), f2_mul(XI, f2_mul(a1, a2)))
    b1 = f2_sub(f2_mul(XI, f2_sqr(a2)), f2_mul(a0, a1))
    b2 = f2_sub(f2_sqr(a1), f2_mul(a0, a2))
    norm = f2_add(f2_mul(a0, b0),
                  f2_mul(XI, f2_add(f2_mul(a1, b2), f2_mul(a2, b1))))
    invn = f2_inv(norm)
    return (f2_mul(b0, invn), f2_mul(b1, invn), f2_mul(b2, invn))


def f6_pow(a, e):
    res = F6_ONE
    cur = a
    while e > 0:
        if e & 1:
            res = f6_mul(res, cur)
        cur = f6_mul(cur, cur)
        e >>= 1
    return res


F12_ZERO = (F6_ZERO, F6_ZERO)
F12_ONE = (F6_ONE, F6_ZERO)


def f12_add(a, b):
    return (f6_add(a[0], b[0]), f6_add(a[1], b[1]))


def f12_sub(a, b):
    return (f6_sub(a[0], b[0]), f6_sub(a[1], b[1]))


def f12_neg(a):
    return (f6_neg(a[0]), f6_neg(a[1]))


def f12_mul(a, b):
    A, B = a
    C, D = b
    ac = f6_mul(A, C)
    bd = f6_mul(B, D)
    real = f6_add(ac, f6_mul_v(bd))
    imag = f6_add(f6_mul(A, D), f6_mul(B, C))
    return (real, imag)


def f12_sqr(a):
    return f12_mul(a, a)


def f12_inv(a):
    A, B = a
    norm = f6_sub(f6_mul(A, A), f6_mul_v(f6_mul(B, B)))
    invn = f6_inv(norm)
    return (f6_mul(A, invn), f6_neg(f6_mul(B, invn)))


def f12_pow(a, e):
    res = F12_ONE
    cur = a
    while e > 0:
        if e & 1:
            res = f12_mul(res, cur)
        cur = f12_sqr(cur)
        e >>= 1
    return res


def f12_const(c):
    return (f6_scalar(F6_ONE, (c % MOD, 0)), F6_ZERO)


def ecp_neg(P):
    return None if P is None else (P[0], (-P[1]) % MOD)


def ecp_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % MOD == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % MOD, -1, MOD) % MOD
    else:
        lam = (y2 - y1) % MOD * pow((x2 - x1) % MOD, -1, MOD) % MOD
    x3 = (lam * lam - x1 - x2) % MOD
    y3 = (lam * (x1 - x3) - y1) % MOD
    return (x3, y3)


def ecp_mul(k, P):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ecp_add(R, Q)
        Q = ecp_add(Q, Q)
        k >>= 1
    return R


def ec2_on_curve(P, bcoef):
    if P is None:
        return True
    x, y = P
    return f2_sqr(y) == f2_add(f2_mul(x, f2_sqr(x)), bcoef)


def ec2_neg(P):
    return None if P is None else (P[0], f2_neg(P[1]))


def ec2_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if f2_add(y1, y2) == F2_ZERO:
            return None
        lam = f2_mul(f2_mul((3, 0), f2_sqr(x1)),
                     f2_inv(f2_mul((2, 0), y1)))
    else:
        lam = f2_mul(f2_sub(y2, y1), f2_inv(f2_sub(x2, x1)))
    x3 = f2_sub(f2_sub(f2_sqr(lam), x1), x2)
    y3 = f2_sub(f2_mul(lam, f2_sub(x1, x3)), y1)
    return (x3, y3)


def ec2_mul(k, P):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec2_add(R, Q)
        Q = ec2_add(Q, Q)
        k >>= 1
    return R


def ec12_on_curve(P):
    if P is None:
        return True
    x, y = P
    return f12_sqr(y) == f12_add(f12_mul(x, f12_sqr(x)), f12_const(B_CURVE))


def ec12_neg(P):
    return None if P is None else (P[0], f12_neg(P[1]))


def ec12_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if f12_add(y1, y2) == F12_ZERO:
            return None
        lam = f12_mul(f12_mul(f12_const(3), f12_sqr(x1)),
                      f12_inv(f12_mul(f12_const(2), y1)))
    else:
        lam = f12_mul(f12_sub(y2, y1), f12_inv(f12_sub(x2, x1)))
    x3 = f12_sub(f12_sub(f12_sqr(lam), x1), x2)
    y3 = f12_sub(f12_mul(lam, f12_sub(x1, x3)), y1)
    return (x3, y3)


def ec12_mul(k, P):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec12_add(R, Q)
        Q = ec12_add(Q, Q)
        k >>= 1
    return R


def untwist_to_fp12(Pt):
    if Pt is None:
        return None
    xp, yp = Pt
    xi_inv = f2_inv(XI)
    x_coeff = f2_mul(xp, xi_inv)
    y_coeff = f2_mul(yp, xi_inv)
    x_fp6 = (F2_ZERO, F2_ZERO, x_coeff)
    y_fp6 = (F2_ZERO, y_coeff, F2_ZERO)
    return ((x_fp6, F6_ZERO), (F6_ZERO, y_fp6))


def line_ratio(T, R, Q):
    xq, yq = Q
    if T is None or R is None:
        other = R if T is None else T
        if other is None:
            return F12_ONE
        return f12_sub(xq, f12_const(other[0]))
    xT, yT = T
    xR, yR = R
    if xT == xR:
        if (yT + yR) % MOD == 0:
            return f12_sub(xq, f12_const(xT))
        lam = (3 * xT * xT) * pow((2 * yT) % MOD, -1, MOD) % MOD
        S = ecp_add(T, R)
        num = f12_sub(
            f12_sub(yq, f12_const(yT)),
            f12_mul(f12_const(lam), f12_sub(xq, f12_const(xT))))
    else:
        lam = (yR - yT) % MOD * pow((xR - xT) % MOD, -1, MOD) % MOD
        S = ecp_add(T, R)
        num = f12_sub(
            f12_sub(yq, f12_const(yT)),
            f12_mul(f12_const(lam), f12_sub(xq, f12_const(xT))))
    if S is None:
        return num
    den = f12_sub(xq, f12_const(S[0]))
    return f12_mul(num, f12_inv(den))


def tate_miller(P, Q, n=R_ORD):
    T = P
    f = F12_ONE
    for i in range(n.bit_length() - 2, -1, -1):
        f = f12_mul(f12_sqr(f), line_ratio(T, T, Q))
        T = ecp_add(T, T)
        if (n >> i) & 1:
            f = f12_mul(f, line_ratio(T, P, Q))
            T = ecp_add(T, P)
    return f


FINAL_EXP = (MOD ** 12 - 1) // R_ORD
HHT_A = MOD ** 6 - 1
HHT_B = MOD ** 2 + 1
HHT_C = ((U - 1) ** 2) * (MOD + U) * (MOD ** 2 + U ** 2 - 1) + 3
HHT_EXP = HHT_A * HHT_B * HHT_C


def tate_pairing(P, Q):
    if P is None or Q is None:
        return F12_ONE
    return f12_pow(tate_miller(P, Q), FINAL_EXP)


def hht_pairing(P, Q):
    if P is None or Q is None:
        return F12_ONE
    f = tate_miller(P, Q)
    f = f12_pow(f, HHT_A)
    f = f12_pow(f, HHT_B)
    f = f12_pow(f, HHT_C)
    return f


def main():
    t0 = time.perf_counter()
    violations = 0
    # Seed/pairing parameter checks.
    r_seed = U ** 4 - U ** 2 + 1
    p_seed = ((U - 1) ** 2 // 3) * r_seed + U
    seed_ok = (U % 3 == 1 and abs(U) >= 4 and
               r_seed == R_ORD and p_seed == MOD and
               is_prime(MOD) and is_prime(R_ORD) and MOD % 4 == 3)
    if not seed_ok:
        violations += 1

    # Tower irreducibility checks.
    f2_order = MOD * MOD - 1
    xi_non_square = (f2_pow(XI, f2_order // 2) != F2_ONE)
    xi_non_cube = (f2_pow(XI, f2_order // 3) != F2_ONE)
    v_elem = (F2_ZERO, F2_ONE, F2_ZERO)
    v_non_square = (f6_pow(v_elem, (MOD ** 6 - 1) // 2) != F6_ONE)
    test_elem = ((F2_ONE, F2_ONE, F2_ZERO), (F2_ZERO, F2_ONE, F2_ONE))
    inv_ok = (f12_mul(test_elem, f12_inv(test_elem)) == F12_ONE)
    tower_ok = (xi_non_square and xi_non_cube and v_non_square and inv_ok)
    if not tower_ok:
        violations += 1

    # Curve/twist/order checks.
    g1_on = ((G1[1] * G1[1] - (G1[0] ** 3 + B_CURVE)) % MOD == 0)
    g1_order_ok = (ecp_mul(R_ORD, G1) is None and
                   ecp_mul(R_ORD - 1, G1) == ecp_neg(G1))
    b_tw = f2_mul((B_CURVE, 0), XI)
    twist_on = (ec2_on_curve(P_TW, b_tw) and ec2_on_curve(Q_TW, b_tw))
    qtw_order_ok = (ec2_mul(R_ORD, Q_TW) is None and Q_TW is not None and
                    ec2_mul(R_ORD - 1, Q_TW) == ec2_neg(Q_TW))
    qtw_clear_ok = (ec2_mul(H2, P_TW) == Q_TW)
    if not (g1_on and g1_order_ok and twist_on and qtw_order_ok and
            qtw_clear_ok):
        violations += 1
    G2 = untwist_to_fp12(Q_TW)
    g2_on = ec12_on_curve(G2)
    g2_order_ok = (G2 is not None and ec12_mul(R_ORD, G2) is None)
    if not (g2_on and g2_order_ok):
        violations += 1

    # HHT vs direct Tate^3 on 20 seeded pairs.
    rng = random.Random(SEED)
    hht_ok = 0
    for _ in range(20):
        a = rng.randrange(1, R_ORD)
        b = rng.randrange(1, R_ORD)
        P = ecp_mul(a, G1)
        Q = ec12_mul(b, G2)
        e_tate = tate_pairing(P, Q)
        e_hht = hht_pairing(P, Q)
        if e_hht == f12_pow(e_tate, 3) and f12_pow(e_hht, R_ORD) == F12_ONE:
            hht_ok += 1
        else:
            violations += 1

    # Non-degeneracy and bilinearity.
    e_base = tate_pairing(G1, G2)
    nondeg = (e_base != F12_ONE and f12_pow(e_base, R_ORD) == F12_ONE)
    bilin_ok = 0
    for _ in range(25):
        a = rng.randrange(1, R_ORD)
        b = rng.randrange(1, R_ORD)
        lhs = tate_pairing(ecp_mul(a, G1), ec12_mul(b, G2))
        rhs = f12_pow(e_base, a * b)
        if lhs == rhs:
            bilin_ok += 1
        else:
            violations += 1

    # MOV ECDLP transfers: BSGS in mu_r.
    m = math.isqrt(R_ORD) + 1
    baby = {}
    cur = F12_ONE
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = f12_mul(cur, e_base)
    step = f12_pow(e_base, (R_ORD - (m % R_ORD)) % R_ORD)
    mov_ok = 0
    for _ in range(10):
        k = rng.randrange(1, R_ORD)
        Q_pt = ecp_mul(k, G1)
        target = tate_pairing(Q_pt, G2)
        gamma = target
        rec = None
        for i in range(m + 1):
            if gamma in baby:
                cand = (i * m + baby[gamma]) % R_ORD
                if ecp_mul(cand, G1) == Q_pt:
                    rec = cand
                    break
            gamma = f12_mul(gamma, step)
        if rec == k and ecp_mul(rec, G1) == Q_pt:
            mov_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and seed_ok and tower_ok and g1_on and g1_order_ok
        and twist_on and qtw_order_ok and qtw_clear_ok
        and g2_on and g2_order_ok
        and HHT_EXP == 3 * FINAL_EXP
        and hht_ok == 20 and nondeg and bilin_ok == 25 and mov_ok == 10
    )
    out = {
        "task_id": "T-9159",
        "seed": SEED,
        "u": U,
        "p": MOD,
        "r": R_ORD,
        "g1": f"{G1[0]},{G1[1]}",
        "g1_on_curve_ok": g1_on,
        "g1_order_r_ok": g1_order_ok,
        "twist_point_on_curve_ok": twist_on,
        "qtw_order_r_ok": qtw_order_ok,
        "qtw_cofactor_clear_ok": qtw_clear_ok,
        "g2_untwist_on_curve_ok": g2_on,
        "g2_order_r_ok": g2_order_ok,
        "tower_ok": tower_ok,
        "hht_exponent_equals_3_tate_exp_ok": HHT_EXP == 3 * FINAL_EXP,
        "hht_pairs_checked": 20,
        "hht_pairs_ok": hht_ok,
        "nondegenerate_ok": nondeg,
        "bilinearity_checked": 25,
        "bilinearity_ok": bilin_ok,
        "mov_instances_checked": 10,
        "mov_instances_ok": mov_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9159 in {elapsed:.3f}s; u={U}, p={MOD}, r={R_ORD}, "
        f"tower={tower_ok}, hht={hht_ok}/20, nondeg={nondeg}, "
        f"bilin={bilin_ok}/25, mov={mov_ok}/10, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
