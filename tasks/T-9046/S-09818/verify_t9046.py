#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9046:
End-to-end KZG polynomial commitment verification using the reduced Tate
pairing on the F_{p^12} tower of the smallest prime-pair BN curve.

BN seed search: smallest |u| >= 2 with p(u)=36u^4+36u^3+24u^2+6u+1 and
r(u)=36u^4+36u^3+18u^2+6u+1 prime is u=-2, giving p=373, r=349.
Curve E/F_p: y^2 = x^3 + 6 (prime order r=349), G1=(1,58).

Tower over F_p:
  F_{p^2} = F_p[u]/(u^2 - 2), xi = u = (0,1)
  F_{p^6} = F_{p^2}[v]/(v^3 - xi)
  F_{p^12}= F_{p^6}[w]/(w^2 - v), so w^6 = xi.
Twist E'(F_{p^2}): y^2 = x^3 + 6*xi, cofactor h2=397; a point Q'
of exact order r maps to G2 in E(F_{p^12}) via (x'/w^2, y'/w^3).

Implements the reduced Tate pairing e(P,Q)=f_{r,P}(Q)^((p^12-1)/r)
using a Miller loop over E(F_p) lines evaluated at Q in F_{p^12}.
Generates SRS {tau^i G1, i=0..5} and {G2, tau G2}; commits to 20 seeded
random degree-5 polynomials over F_r; opens at a seeded point z; tests
20 honest evaluations and 20 forged evaluations y' != f(z).

Emits flat timing-free scalar ECDLP_RESULT_JSON; mean pairing time is
printed on stderr only.
Finite KZG/pairing verification only; no ECDLP/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9046
DEG = 5
N_TRIALS = 20
PAIRING_TIME = [0.0, 0.0]  # seconds, count

# F_p2 = F_p[u]/(u^2 - D_FP2); D_FP2=2 is a nonsquare for p=373.
D_FP2 = 2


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


def bn_p(u):
    return 36 * u ** 4 + 36 * u ** 3 + 24 * u ** 2 + 6 * u + 1


def bn_r(u):
    return 36 * u ** 4 + 36 * u ** 3 + 18 * u ** 2 + 6 * u + 1


def find_smallest_bn_seed():
    mag = 2
    while True:
        for u in (-mag, mag):
            p = bn_p(u)
            r = bn_r(u)
            if is_prime(p) and is_prime(r):
                return u, p, r
        mag += 1


U_SEED, MOD, R_ORD = find_smallest_bn_seed()
B_CURVE = 6
G1_AFF = (1, 58)
XI = (0, 1)

# ---------------------------------------------------------------------------
# F_{p^2} = F_p[u]/(u^2 - 2)
# ---------------------------------------------------------------------------
F2_ZERO = (0, 0)
F2_ONE = (1, 0)


def f2_add(a, b):
    return ((a[0] + b[0]) % MOD, (a[1] + b[1]) % MOD)


def f2_sub(a, b):
    return ((a[0] - b[0]) % MOD, (a[1] - b[1]) % MOD)


def f2_neg(a):
    return ((-a[0]) % MOD, (-a[1]) % MOD)


def f2_mul(a, b):
    return ((a[0] * b[0] + D_FP2 * a[1] * b[1]) % MOD,
            (a[0] * b[1] + a[1] * b[0]) % MOD)


def f2_sqr(a):
    return f2_mul(a, a)


def f2_inv(a):
    den = (a[0] * a[0] - D_FP2 * a[1] * a[1]) % MOD
    invd = pow(den, -1, MOD)
    return (a[0] * invd % MOD, (-a[1] * invd) % MOD)


def f2_pow(a, e):
    res = F2_ONE
    cur = a
    while e > 0:
        if e & 1:
            res = f2_mul(res, cur)
        cur = f2_sqr(cur)
        e >>= 1
    return res


def f2_conj(a):
    return (a[0], (-a[1]) % MOD)


# ---------------------------------------------------------------------------
# F_{p^6} = F_{p^2}[v]/(v^3 - XI)
# ---------------------------------------------------------------------------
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
    # v * (a0 + a1 v + a2 v^2) = XI*a2 + a0 v + a1 v^2
    return (f2_mul(XI, a[2]), a[0], a[1])


def f6_inv(a):
    a0, a1, a2 = a
    # Adjugate / norm formula for v^3 = XI
    b0 = f2_sub(f2_sqr(a0), f2_mul(XI, f2_mul(a1, a2)))
    b1 = f2_sub(f2_mul(XI, f2_sqr(a2)), f2_mul(a0, a1))
    b2 = f2_sub(f2_sqr(a1), f2_mul(a0, a2))
    # norm = a0*b0 + XI*(a1*b2 + a2*b1)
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


# ---------------------------------------------------------------------------
# F_{p^12} = F_{p^6}[w]/(w^2 - v): element (A, B) = A + B*w
# ---------------------------------------------------------------------------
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


def f12_from_fp2(a):
    return (f6_scalar(F6_ONE, a), F6_ZERO)


def f12_scalar_fp2_elem(a, z):
    # multiply Fp12 element a by Fp2 scalar z
    return (f6_scalar(a[0], z), f6_scalar(a[1], z))


# ---------------------------------------------------------------------------
# Point arithmetic on E: y^2 = x^3 + 6 over F_p (G1), twist over F_p^2, and E over F_p^12
# ---------------------------------------------------------------------------
def ecp_neg(P):
    if P is None:
        return None
    return (P[0], (-P[1]) % MOD)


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
        lam = (y2 - y1) * pow((x2 - x1) % MOD, -1, MOD) % MOD
    x3 = (lam * lam - x1 - x2) % MOD
    y3 = (lam * (x1 - x3) - y1) % MOD
    return (x3, y3)


def ecp_mul(k, P):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    m = k
    while m > 0:
        if m & 1:
            R = ecp_add(R, Q)
        Q = ecp_add(Q, Q)
        m >>= 1
    return R


def ec2_on_curve(P, bcoef):
    if P is None:
        return True
    x, y = P
    return f2_sqr(y) == f2_add(f2_mul(x, f2_sqr(x)), bcoef)


def ec2_neg(P):
    if P is None:
        return None
    return (P[0], f2_neg(P[1]))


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
    m = k
    while m > 0:
        if m & 1:
            R = ec2_add(R, Q)
        Q = ec2_add(Q, Q)
        m >>= 1
    return R


def ec12_on_curve(P):
    if P is None:
        return True
    x, y = P
    return f12_sqr(y) == f12_add(f12_mul(x, f12_sqr(x)), f12_const(B_CURVE))


def ec12_neg(P):
    if P is None:
        return None
    return (P[0], f12_neg(P[1]))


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
    m = k
    while m > 0:
        if m & 1:
            R = ec12_add(R, Q)
        Q = ec12_add(Q, Q)
        m >>= 1
    return R


def f12_point_from_fp(P):
    if P is None:
        return None
    return (f12_const(P[0]), f12_const(P[1]))


# ---------------------------------------------------------------------------
# Twist E'(F_{p^2}): y^2 = x^3 + 6*xi; untwist to E(F_{p^12})
# ---------------------------------------------------------------------------
XI_INV = f2_inv(XI)
B_TWIST = f2_mul((B_CURVE, 0), XI)  # 6*xi = (0,6)
TWIST_P0 = ((1, 0), (145, 319))
TWIST_COFACTOR = 397


def untwist_to_fp12(Pt):
    if Pt is None:
        return None
    xp, yp = Pt
    x_coeff = f2_mul(xp, XI_INV)  # x'/xi
    y_coeff = f2_mul(yp, XI_INV)  # y'/xi
    # x = x' * v^2 / xi ; y = y' * (v/xi) * w
    x_fp6 = (F2_ZERO, F2_ZERO, x_coeff)
    y_fp6 = (F2_ZERO, y_coeff, F2_ZERO)
    return ((x_fp6, F6_ZERO), (F6_ZERO, y_fp6))


# ---------------------------------------------------------------------------
# Reduced Tate pairing e(P,Q) = f_{r,P}(Q)^((p^12-1)/r)
# Miller lines from P,T in E(F_p) evaluated at Q in E(F_{p^12}).
# ---------------------------------------------------------------------------
def line_ratio(T, R, Q):
    """Return g_{T,R}(Q), where T,R in E(F_p) (or handling T+R=O/vertical)."""
    xq, yq = Q
    if T is None or R is None:
        # identity operand: line function ratio is trivial unless handled
        other = R if T is None else T
        if other is None:
            return F12_ONE
        return f12_sub(xq, f12_const(other[0]))
    xT, yT = T
    xR, yR = R
    if xT == xR:
        if (yT + yR) % MOD == 0:
            # T + R = O: line is vertical x - x_T; denominator v_O = 1
            return f12_sub(xq, f12_const(xT))
        # T == R (tangent)
        lam = (3 * xT * xT) * pow((2 * yT) % MOD, -1, MOD) % MOD
        S = ecp_add(T, R)
        num = f12_sub(
            f12_sub(yq, f12_const(yT)),
            f12_mul(f12_const(lam), f12_sub(xq, f12_const(xT))))
    else:
        lam = (yR - yT) * pow((xR - xT) % MOD, -1, MOD) % MOD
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


def tate_pairing(P, Q):
    """P affine E(F_p) or None, Q affine E(F_p^12); returns F_{p^12}."""
    ts = time.perf_counter()
    if P is None or Q is None:
        res = F12_ONE
    else:
        miller = tate_miller(P, Q)
        res = f12_pow(miller, FINAL_EXP)
    dt = time.perf_counter() - ts
    PAIRING_TIME[0] += dt
    PAIRING_TIME[1] += 1.0
    return res


# ---------------------------------------------------------------------------
# SRS / KZG helpers
# ---------------------------------------------------------------------------
def eval_poly(coeffs, x, mod=R_ORD):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % mod
    return acc


def quotient_poly(coeffs, z):
    """q(X) = (f(X)-f(z))/(X-z), degree <=4, low-to-high coefficients."""
    # synthetic division of f by X-z
    q = [0] * (len(coeffs) - 1)
    acc = coeffs[-1] % R_ORD
    q[-1] = acc
    for i in range(len(coeffs) - 2, 0, -1):
        acc = (coeffs[i] + z * acc) % R_ORD
        q[i - 1] = acc
    rem = (coeffs[0] + z * acc) % R_ORD
    return q, rem


def lincomb_ecp(coeffs, points):
    res = None
    for c, pt in zip(coeffs, points):
        if c % R_ORD:
            res = ecp_add(res, ecp_mul(c % R_ORD, pt))
    return res


def main():
    t0 = time.perf_counter()
    violations = 0
    PAIRING_TIME[0] = 0.0
    PAIRING_TIME[1] = 0.0

    # 1. Certify smallest prime-pair BN seed u=-2, p=373, r=349.
    seed_ok = (U_SEED == -2 and MOD == 373 and R_ORD == 349
               and is_prime(MOD) and is_prime(R_ORD))
    if not seed_ok:
        violations += 1

    # Tower irreducibility/setup checks.
    f2_order = MOD * MOD - 1
    xi_non_square = (f2_pow(XI, f2_order // 2) != F2_ONE)
    xi_non_cube = (f2_pow(XI, f2_order // 3) != F2_ONE)
    v_elem = (F2_ZERO, F2_ONE, F2_ZERO)
    v_non_square = (f6_pow(v_elem, (MOD ** 6 - 1) // 2) != F6_ONE)
    # Fp12 multiplication/inverse sanity
    test_elem = ((F2_ONE, F2_ONE, F2_ZERO), (F2_ZERO, F2_ONE, F2_ONE))
    inv_ok = (f12_mul(test_elem, f12_inv(test_elem)) == F12_ONE)
    tower_ok = (xi_non_square and xi_non_cube and v_non_square and inv_ok)
    if not tower_ok:
        violations += 1

    # Curve and G1 order certificates (strictly unreduced scalar loop).
    g1_on = ((G1_AFF[1] * G1_AFF[1] -
              (G1_AFF[0] ** 3 + B_CURVE)) % MOD == 0)
    g1_order_ok = (ecp_mul(R_ORD, G1_AFF) is None and
                   ecp_mul(R_ORD - 1, G1_AFF) == ecp_neg(G1_AFF))
    if not (g1_on and g1_order_ok):
        violations += 1

    # Twist point, cofactor clearing, untwist to G2 in E(F_p12).
    twist_ok = ec2_on_curve(TWIST_P0, B_TWIST)
    twist_rP_ok = (ec2_mul(R_ORD * TWIST_COFACTOR, TWIST_P0) is None)
    Qtw = ec2_mul(TWIST_COFACTOR, TWIST_P0)
    Qtw_order_ok = (Qtw is not None and ec2_mul(R_ORD, Qtw) is None)
    G2 = untwist_to_fp12(Qtw)
    G2_on = ec12_on_curve(G2)
    G2_order_ok = (G2 is not None and ec12_mul(R_ORD, G2) is None)
    if not (twist_ok and twist_rP_ok and Qtw_order_ok and G2_on and G2_order_ok):
        violations += 1

    # Pairing non-degeneracy/bilinearity sanity.
    e_g = tate_pairing(G1_AFF, G2)
    e_2g = tate_pairing(ecp_mul(2, G1_AFF), G2)
    pairing_ok = (e_g != F12_ONE and f12_pow(e_g, R_ORD) == F12_ONE
                  and e_2g == f12_sqr(e_g))
    if not pairing_ok:
        violations += 1

    # 2. SRS generation with seeded tau and 20 seeded degree-5 polynomials.
    rng = random.Random(SEED)
    tau = rng.randrange(1, R_ORD)
    srs_g1 = [G1_AFF]
    cur = G1_AFF
    for _ in range(DEG):
        cur = ecp_mul(tau, cur)
        srs_g1.append(cur)
    tau_g2 = ec12_mul(tau, G2)
    srs_g2 = (G2, tau_g2)
    srs_ok = (
        ecp_mul(pow(tau, i, R_ORD), G1_AFF) == srs_g1[i]
        for i in range(DEG + 1)
    )
    srs_ok = all(srs_ok) and ec12_mul(tau, G2) == tau_g2
    if not srs_ok:
        violations += 1

    honest_accept = 0
    forged_reject = 0
    honest_checks = 0
    forged_checks = 0
    pairing_count_start = int(PAIRING_TIME[1])
    for trial in range(N_TRIALS):
        coeffs = [rng.randrange(0, R_ORD) for _ in range(DEG + 1)]
        z = rng.randrange(0, R_ORD)
        y_true = eval_poly(coeffs, z)
        q_coeffs, rem = quotient_poly(coeffs, z)
        quotient_ok = (rem == y_true)
        # Commitment C and witness pi via SRS.
        C = lincomb_ecp(coeffs, srs_g1)
        pi = lincomb_ecp(q_coeffs, srs_g1)
        f_tau = eval_poly(coeffs, tau)
        q_tau = eval_poly(q_coeffs, tau)
        srs_commit_ok = (C == ecp_mul(f_tau, G1_AFF)
                         and pi == ecp_mul(q_tau, G1_AFF))
        if not (quotient_ok and srs_commit_ok):
            violations += 1

        z_g2 = ec12_mul(z, G2)
        rhs_g2 = ec12_add(tau_g2, ec12_neg(z_g2))
        lhs_c = ecp_add(C, ecp_neg(ecp_mul(y_true, G1_AFF)))

        # Honest opening check e(C - yG1, G2) = e(pi, tauG2 - zG2)
        lhs_pair = tate_pairing(lhs_c, G2)
        rhs_pair = tate_pairing(pi, rhs_g2)
        honest_checks += 1
        if lhs_pair == rhs_pair:
            honest_accept += 1
        else:
            violations += 1

        # Forged evaluation y' != f(z), keeping honest commitment and witness.
        delta = rng.randrange(1, R_ORD)
        y_forged = (y_true + delta) % R_ORD
        if y_forged == y_true:
            violations += 1
        else:
            lhs_forged_pt = ecp_add(C, ecp_neg(ecp_mul(y_forged, G1_AFF)))
            lhs_forged = tate_pairing(lhs_forged_pt, G2)
            rhs_forged = tate_pairing(pi, rhs_g2)
            forged_checks += 1
            if lhs_forged != rhs_forged:
                forged_reject += 1
            else:
                violations += 1

    trial_pairings_done = int(PAIRING_TIME[1]) - pairing_count_start
    total_pairings = int(PAIRING_TIME[1])
    mean_pairing_ms = (PAIRING_TIME[0] / PAIRING_TIME[1] * 1000.0
                       if PAIRING_TIME[1] else 0.0)
    all_honest_ok = (honest_accept == N_TRIALS)
    all_forged_ok = (forged_reject == N_TRIALS)
    setup_ok = (seed_ok and tower_ok and g1_on and g1_order_ok
                and twist_ok and twist_rP_ok and Qtw_order_ok
                and G2_on and G2_order_ok and pairing_ok and srs_ok)
    hypothesis_ok = (violations == 0 and setup_ok
                     and all_honest_ok and all_forged_ok)
    computation_ok = (
        violations == 0 and setup_ok and honest_checks == N_TRIALS
        and forged_checks == N_TRIALS
        and trial_pairings_done == 4 * N_TRIALS
    )

    out = {
        "task": "T-9046",
        "seed": SEED,
        "bn_u": U_SEED,
        "p": MOD,
        "r": R_ORD,
        "curve_b": B_CURVE,
        "degree": DEG,
        "n_trials": N_TRIALS,
        "seed_is_smallest_prime_pair_ok": seed_ok,
        "tower_ok": tower_ok,
        "g1_on_curve_ok": g1_on,
        "g1_order_r_ok": g1_order_ok,
        "twist_setup_ok": twist_ok and twist_rP_ok and Qtw_order_ok,
        "g2_on_curve_ok": G2_on,
        "g2_order_r_ok": G2_order_ok,
        "pairing_nondegenerate_and_bilinear_ok": pairing_ok,
        "srs_ok": srs_ok,
        "honest_trials": honest_checks,
        "honest_accept": honest_accept,
        "forged_trials": forged_checks,
        "forged_reject": forged_reject,
        "all_honest_20_of_20_ok": all_honest_ok,
        "all_forged_20_of_20_ok": all_forged_ok,
        "trial_pairings_evaluated": trial_pairings_done,
        "pairings_evaluated": total_pairings,
        "setup_ok": setup_ok,
        "no_general_or_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "computation_ok": computation_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| metric | value |",
        file=sys.stderr,
    )
    print("|---|---:|", file=sys.stderr)
    print(f"| BN seed u | {U_SEED} |", file=sys.stderr)
    print(f"| p, r (both prime) | {MOD}, {R_ORD} |", file=sys.stderr)
    print(f"| curve E: y^2 = x^3 + {B_CURVE} over F_p | G1={G1_AFF} |",
          file=sys.stderr)
    print(f"| tower F_p2/F_p6/F_p12 + twist | {tower_ok} |",
          file=sys.stderr)
    print(f"| G1 order r; G2 order r; pairing sanity | "
          f"{g1_order_ok}/{G2_order_ok}/{pairing_ok} |", file=sys.stderr)
    print(f"| honest openings accepted | {honest_accept}/{honest_checks} |",
          file=sys.stderr)
    print(f"| forged evaluations rejected | {forged_reject}/{forged_checks} |",
          file=sys.stderr)
    print(f"| trial pairings evaluated | {trial_pairings_done} |",
          file=sys.stderr)
    print(f"| total pairings evaluated | {total_pairings} |",
          file=sys.stderr)
    print(f"| mean pairing time (local) | {mean_pairing_ms:.3f} ms |",
          file=sys.stderr)
    print(
        f"Completed T-9046 in {elapsed:.3f}s; u={U_SEED}, p={MOD}, "
        f"r={R_ORD}, honest={honest_accept}/{honest_checks}, "
        f"forged_reject={forged_reject}/{forged_checks}, "
        f"trial_pairings={trial_pairings_done}, "
        f"total_pairings={total_pairings}, "
        f"mean_pairing_ms={mean_pairing_ms:.3f}, "
        f"verdict={out['hypothesis_verdict']}, "
        f"computation_ok={computation_ok}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if computation_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
