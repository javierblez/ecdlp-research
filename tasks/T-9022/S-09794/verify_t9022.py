#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9022:
BN254 G_2 sextic-twist cofactor h_2 = 2p - r and Frobenius endomorphism
psi(Q) = [p]Q verification & subgroup membership test.

Parameters from inline seed u = 4965661367192848881:
  p   = 36*u^4 + 36*u^3 + 24*u^2 + 6*u + 1   (254-bit prime, p = 3 mod 4, p = 1 mod 6)
  r   = 36*u^4 + 36*u^3 + 18*u^2 + 6*u + 1   (254-bit prime subgroup order)
  t   = p + 1 - r = 6*u^2 + 1
  h_2 = 2*p - r = r + 12*u^2                 (G_2 cofactor on sextic D-twist)

Tower & D-twist:
  F_{p^2} = F_p[i] / (i^2 + 1)
  xi      = 9 + i in F_{p^2}
  E'(F_{p^2}) : y^2 = x^3 + 3 / xi,   #E'(F_{p^2}) = r * h_2.

Untwist-Frobenius-twist endomorphism on D-twist E':
  Psi(x, y) = (x*w^2, y*w^3) with w^6 = xi
  psi(x, y) = Psi^{-1}(pi_p(Psi(x, y))) = (xi^{(p-1)/3} * x^p, xi^{(p-1)/2} * y^p).

Verifies on 50 seeded random points P in E'(F_{p^2}):
  (a) Q = [h_2]P is nontrivial on E' and satisfies strictly unreduced [r]Q = O
      and [r-1]Q = -Q (50/50);
  (b) psi(Q) == [p]Q (unreduced) and psi^2(Q) - [t]psi(Q) + [p]Q == O on 50/50 G_2 points;
  (c) psi(P) != [p]P rejects 50/50 non-G_2 points in E'(F_{p^2}) \\ G_2 (zero false positives).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table on stderr.
"""
import json
import math
import random
import sys
import time

SEED = 9022
N_POINTS = 50

U = 4965661367192848881
P = 36 * U**4 + 36 * U**3 + 24 * U**2 + 6 * U + 1
R = 36 * U**4 + 36 * U**3 + 18 * U**2 + 6 * U + 1
T_TRACE = P + 1 - R
H2 = 2 * P - R

EXPECTED_P = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
EXPECTED_R = 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001

FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)
XI = (9, 1)  # 9 + i


def is_probable_prime(n):
    if n < 2:
        return False
    small = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


# ---------------------------------------------------------------------------
# F_{p^2} = F_p[i] / (i^2 + 1) arithmetic
# ---------------------------------------------------------------------------
def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)


def fp2_conj(x):
    """Frobenius x -> x^p = a - b*i in F_{p^2} (since p = 3 mod 4)."""
    return (x[0], (-x[1]) % P)


def fp2_mul(x, y):
    a0, a1 = x
    b0, b1 = y
    v0 = a0 * b0
    v1 = a1 * b1
    return ((v0 - v1) % P, ((a0 + a1) * (b0 + b1) - v0 - v1) % P)


def fp2_sqr(x):
    a0, a1 = x
    return (((a0 + a1) * (a0 - a1)) % P, (2 * a0 * a1) % P)


def fp2_inv(x):
    a0, a1 = x
    den = (a0 * a0 + a1 * a1) % P
    inv_d = pow(den, -1, P)
    return ((a0 * inv_d) % P, (-a1 * inv_d) % P)


def fp2_pow(x, e):
    res = FP2_ONE
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sqr(base)
        e >>= 1
    return res


def fp2_sqrt(alpha):
    """Exact square root in F_{p^2} for p = 3 mod 4; returns None if non-square."""
    a, b = alpha
    if a == 0 and b == 0:
        return FP2_ZERO
    if b == 0:
        # Either a or -a is a square in F_p
        if pow(a, (P - 1) // 2, P) == 1:
            return (pow(a, (P + 1) // 4, P), 0)
        return (0, pow((-a) % P, (P + 1) // 4, P))
    norm = (a * a + b * b) % P
    if pow(norm, (P - 1) // 2, P) != 1:
        return None
    delta = pow(norm, (P + 1) // 4, P)
    inv2 = (P + 1) // 2
    x0_sq = ((a + delta) * inv2) % P
    if pow(x0_sq, (P - 1) // 2, P) != 1:
        x0_sq = ((a - delta) * inv2) % P
    x0 = pow(x0_sq, (P + 1) // 4, P)
    if x0 == 0:
        return None
    y0 = (b * pow((2 * x0) % P, -1, P)) % P
    root = (x0, y0)
    if fp2_sqr(root) != alpha:
        return None
    return root


# D-twist curve coefficient b' = 3 / xi in F_{p^2}
B_TWIST = fp2_mul((3, 0), fp2_inv(XI))

# Frobenius endomorphism constants on D-twist E':
#   psi(x, y) = (xi^{(p-1)/3} * x^p, xi^{(p-1)/2} * y^p)
PSI_X_COEFF = fp2_pow(XI, (P - 1) // 3)
PSI_Y_COEFF = fp2_pow(XI, (P - 1) // 2)


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic on E'(F_{p^2}) : y^2 = x^3 + B_TWIST (a = 0)
# ---------------------------------------------------------------------------
def e2_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    lhs = fp2_sqr(y)
    rhs = fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST)
    return lhs == rhs


def e2_neg_aff(pt):
    if pt is None:
        return None
    return (pt[0], fp2_neg(pt[1]))


def e2_jac_dbl(J):
    """EFD dbl-2009-l (a = 0) over F_{p^2}."""
    if J is None:
        return None
    X, Y, Z = J
    if Z == FP2_ZERO or Y == FP2_ZERO:
        return None
    A = fp2_sqr(X)
    B = fp2_sqr(Y)
    C = fp2_sqr(B)
    xb = fp2_add(X, B)
    t = fp2_sub(fp2_sub(fp2_sqr(xb), A), C)
    D = fp2_add(t, t)
    E = ((3 * A[0]) % P, (3 * A[1]) % P)
    F = fp2_sqr(E)
    X3 = fp2_sub(F, fp2_add(D, D))
    C8 = ((8 * C[0]) % P, (8 * C[1]) % P)
    Y3 = fp2_sub(fp2_mul(E, fp2_sub(D, X3)), C8)
    yz = fp2_mul(Y, Z)
    Z3 = fp2_add(yz, yz)
    if Z3 == FP2_ZERO:
        return None
    return (X3, Y3, Z3)


def e2_jac_madd(J, Q_aff):
    """EFD madd-2007-bl (Z2 = 1) over F_{p^2}."""
    if J is None:
        return None if Q_aff is None else (Q_aff[0], Q_aff[1], FP2_ONE)
    if Q_aff is None:
        return J
    X1, Y1, Z1 = J
    x2, y2 = Q_aff
    Z1Z1 = fp2_sqr(Z1)
    U2 = fp2_mul(x2, Z1Z1)
    S2 = fp2_mul(y2, fp2_mul(Z1, Z1Z1))
    H = fp2_sub(U2, X1)
    if H == FP2_ZERO:
        if S2 == Y1:
            return e2_jac_dbl(J)
        return None
    HH = fp2_sqr(H)
    I = ((4 * HH[0]) % P, (4 * HH[1]) % P)
    Jval = fp2_mul(H, I)
    dY = fp2_sub(S2, Y1)
    r = fp2_add(dY, dY)
    V = fp2_mul(X1, I)
    X3 = fp2_sub(fp2_sub(fp2_sqr(r), Jval), fp2_add(V, V))
    Y1J = fp2_mul(Y1, Jval)
    Y3 = fp2_sub(fp2_mul(r, fp2_sub(V, X3)), fp2_add(Y1J, Y1J))
    Z3 = fp2_sub(fp2_sub(fp2_sqr(fp2_add(Z1, H)), Z1Z1), HH)
    if Z3 == FP2_ZERO:
        return None
    return (X3, Y3, Z3)


def e2_to_aff(J):
    if J is None:
        return None
    X, Y, Z = J
    if Z == FP2_ZERO:
        return None
    zi = fp2_inv(Z)
    z2 = fp2_sqr(zi)
    z3 = fp2_mul(z2, zi)
    return (fp2_mul(X, z2), fp2_mul(Y, z3))


def e2_add_aff(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    return e2_to_aff(e2_jac_madd((P1[0], P1[1], FP2_ONE), P2))


def e2_mul_unreduced(k, P_aff):
    """Strictly unreduced MSB-first binary scalar multiplication (no k %= r)."""
    if k == 0 or P_aff is None:
        return None
    if k < 0:
        k = -k
        P_aff = e2_neg_aff(P_aff)
    res = None
    for i in range(k.bit_length() - 1, -1, -1):
        if res is not None:
            res = e2_jac_dbl(res)
        if (k >> i) & 1:
            res = e2_jac_madd(res, P_aff)
    return e2_to_aff(res)


def e2_psi(pt):
    """Untwist-Frobenius-twist endomorphism psi(x, y) = (xi^{(p-1)/3} x^p, xi^{(p-1)/2} y^p)."""
    if pt is None:
        return None
    x, y = pt
    return (fp2_mul(PSI_X_COEFF, fp2_conj(x)), fp2_mul(PSI_Y_COEFF, fp2_conj(y)))


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify BN254 parameters and D-twist setup
    p_ok = (P == EXPECTED_P and is_probable_prime(P) and P % 4 == 3 and P % 6 == 1)
    r_ok = (R == EXPECTED_R and is_probable_prime(R))
    t_formula_ok = (T_TRACE == 6 * U * U + 1)
    h2_formula_ok = (H2 == R + 12 * U * U and H2 == 2 * P - R)
    gcd_h2_r_ok = (math.gcd(H2, R) == 1)
    gcd_pr_h2_ok = (math.gcd(P * R, H2) == 1)
    xi_non_square = (fp2_pow(XI, (P * P - 1) // 2) == (P - 1, 0))
    xi_non_cube = (fp2_pow(XI, (P * P - 1) // 3) != FP2_ONE)
    setup_ok = (
        p_ok and r_ok and t_formula_ok and h2_formula_ok
        and gcd_h2_r_ok and gcd_pr_h2_ok and xi_non_square and xi_non_cube
    )
    if not setup_ok:
        violations += 1

    # 2. Sample 50 seeded random points P in E'(F_{p^2}) \ G_2
    rng = random.Random(SEED)
    random_pts = []
    while len(random_pts) < N_POINTS:
        x = (rng.randrange(P), rng.randrange(P))
        rhs = fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST)
        y = fp2_sqrt(rhs)
        if y is None:
            continue
        if rng.getrandbits(1):
            y = fp2_neg(y)
        pt = (x, y)
        if not e2_on_curve(pt):
            violations += 1
            continue
        random_pts.append(pt)

    # 3. Verify cofactor clearing, Frobenius identity on G_2, and non-G_2 rejection
    cofactor_cleared_ok = 0
    cofactor_nontrivial_ok = 0
    unreduced_rQ_O_ok = 0
    unreduced_rm1Q_neg_ok = 0
    psi_on_curve_ok = 0
    g2_psi_eq_pQ_ok = 0
    g2_char_poly_ok = 0
    non_g2_confirmed_not_r_torsion = 0
    non_g2_rejected_by_psi_test = 0
    non_g2_char_poly_ok = 0

    for idx, P_pt in enumerate(random_pts):
        # (a) Cofactor clearing Q = [h_2]P
        Q = e2_mul_unreduced(H2, P_pt)
        if Q is not None and e2_on_curve(Q):
            cofactor_nontrivial_ok += 1
        else:
            violations += 1
            continue

        rQ = e2_mul_unreduced(R, Q)
        rm1Q = e2_mul_unreduced(R - 1, Q)
        if rQ is None:
            unreduced_rQ_O_ok += 1
        else:
            violations += 1
        if rm1Q == e2_neg_aff(Q):
            unreduced_rm1Q_neg_ok += 1
        else:
            violations += 1
        if rQ is None and rm1Q == e2_neg_aff(Q):
            cofactor_cleared_ok += 1

        # (b) Frobenius endomorphism psi(Q) == [p]Q on G_2
        psi_Q = e2_psi(Q)
        if e2_on_curve(psi_Q):
            psi_on_curve_ok += 1
        else:
            violations += 1
        pQ = e2_mul_unreduced(P, Q)
        if psi_Q == pQ:
            g2_psi_eq_pQ_ok += 1
        else:
            violations += 1

        # Characteristic polynomial check psi^2(Q) - [t]psi(Q) + [p]Q == O
        psi2_Q = e2_psi(psi_Q)
        t_psi_Q = e2_mul_unreduced(T_TRACE, psi_Q)
        lhs_poly = e2_add_aff(e2_add_aff(psi2_Q, e2_neg_aff(t_psi_Q)), pQ)
        if lhs_poly is None:
            g2_char_poly_ok += 1
        else:
            violations += 1

        # (c) Fast G_2 membership test on random non-G_2 point P_pt in E'(F_{p^2}) \ G_2
        # Confirm P_pt is genuinely not in G_2 ([r]P_pt != O) and rejected by psi(P_pt) != [p]P_pt
        rP = e2_mul_unreduced(R, P_pt)
        if rP is not None:
            non_g2_confirmed_not_r_torsion += 1
        else:
            violations += 1
        psi_P = e2_psi(P_pt)
        pP = e2_mul_unreduced(P, P_pt)
        if psi_P != pP:
            non_g2_rejected_by_psi_test += 1
        else:
            violations += 1

        # Also verify characteristic polynomial psi^2(P) - [t]psi(P) + [p]P == O on 5 non-G_2 points
        if idx < 5:
            psi2_P = e2_psi(psi_P)
            t_psi_P = e2_mul_unreduced(T_TRACE, psi_P)
            if e2_add_aff(e2_add_aff(psi2_P, e2_neg_aff(t_psi_P)), pP) is None:
                non_g2_char_poly_ok += 1
            else:
                violations += 1

    all_ok = (
        violations == 0
        and setup_ok
        and cofactor_cleared_ok == N_POINTS
        and cofactor_nontrivial_ok == N_POINTS
        and unreduced_rQ_O_ok == N_POINTS
        and unreduced_rm1Q_neg_ok == N_POINTS
        and psi_on_curve_ok == N_POINTS
        and g2_psi_eq_pQ_ok == N_POINTS
        and g2_char_poly_ok == N_POINTS
        and non_g2_confirmed_not_r_torsion == N_POINTS
        and non_g2_rejected_by_psi_test == N_POINTS
        and non_g2_char_poly_ok == 5
    )

    out = {
        "task": "T-9022",
        "seed": SEED,
        "curve": "BN254 G2 D-twist",
        "u_str": str(U),
        "p_hex": hex(P),
        "r_hex": hex(R),
        "h2_hex": hex(H2),
        "t_str": str(T_TRACE),
        "p_prime_ok": p_ok,
        "r_prime_ok": r_ok,
        "t_formula_ok": t_formula_ok,
        "h2_formula_ok": h2_formula_ok,
        "gcd_h2_r_eq_1_ok": gcd_h2_r_ok,
        "gcd_pr_h2_eq_1_ok": gcd_pr_h2_ok,
        "xi_non_square_ok": xi_non_square,
        "xi_non_cube_ok": xi_non_cube,
        "setup_ok": setup_ok,
        "points_tested": N_POINTS,
        "cofactor_nontrivial_count": cofactor_nontrivial_ok,
        "cofactor_cleared_count": cofactor_cleared_ok,
        "unreduced_rQ_O_count": unreduced_rQ_O_ok,
        "unreduced_rm1Q_neg_count": unreduced_rm1Q_neg_ok,
        "psi_on_curve_count": psi_on_curve_ok,
        "g2_psi_eq_pQ_count": g2_psi_eq_pQ_ok,
        "g2_char_poly_count": g2_char_poly_ok,
        "non_g2_confirmed_count": non_g2_confirmed_not_r_torsion,
        "non_g2_rejected_by_psi_count": non_g2_rejected_by_psi_test,
        "non_g2_false_positives": N_POINTS - non_g2_rejected_by_psi_test,
        "non_g2_char_poly_spot_count": non_g2_char_poly_ok,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print("| Check | Observed | Target | Pass |", file=sys.stderr)
    print("|---|---:|---:|---|", file=sys.stderr)
    print(f"| BN254 p, r prime & h_2=2p-r=r+12u^2 | ok={setup_ok} | True | {setup_ok} |", file=sys.stderr)
    print(f"| Cofactor clearing Q=[h_2]P != O | {cofactor_nontrivial_ok}/{N_POINTS} | 50/50 | {cofactor_nontrivial_ok == N_POINTS} |", file=sys.stderr)
    print(f"| Unreduced [r]([h_2]P) = O & [r-1]Q = -Q | {cofactor_cleared_ok}/{N_POINTS} | 50/50 | {cofactor_cleared_ok == N_POINTS} |", file=sys.stderr)
    print(f"| Frobenius endomorphism psi(Q) = [p]Q on G_2 | {g2_psi_eq_pQ_ok}/{N_POINTS} | 50/50 | {g2_psi_eq_pQ_ok == N_POINTS} |", file=sys.stderr)
    print(f"| Char poly psi^2(Q)-[t]psi(Q)+[p]Q = O on G_2 | {g2_char_poly_ok}/{N_POINTS} | 50/50 | {g2_char_poly_ok == N_POINTS} |", file=sys.stderr)
    print(f"| Non-G_2 rejection via psi(P) != [p]P | {non_g2_rejected_by_psi_test}/{N_POINTS} (0 FP) | 50/50 | {non_g2_rejected_by_psi_test == N_POINTS} |", file=sys.stderr)
    print(
        f"Completed T-9022 in {elapsed:.3f}s; cleared={cofactor_cleared_ok}/{N_POINTS}, "
        f"psi_G2={g2_psi_eq_pQ_ok}/{N_POINTS}, non_G2_rejected={non_g2_rejected_by_psi_test}/{N_POINTS}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
