#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7815: Montgomery curves,
short Weierstrass isomorphism, x-only doubling, differential-addition
biquadratic laws, and full x-only Montgomery ladder over F_p (p in [5..29]) and Q.

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure arithmetic geometry;
no named cryptographic curve parameters and no ECDLP security claim.
"""
from fractions import Fraction
import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# --- Finite-field Montgomery & Short Weierstrass arithmetic ---

def fp_mont_add(P, Q, A, B, p):
    """Exact group law on M_{A,B}: v^2 = u^3 + (A/B) u^2 + (1/B^2) u over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    a2 = (A * pow(B, -1, p)) % p
    a4 = pow(B * B % p, -1, p)
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * a2 * u1 + a4) * pow((2 * v1) % p, -1, p)) % p
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % p, -1, p)) % p
    u3 = (lam * lam - a2 - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def fp_mont_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def fp_mont_mul(n, P, A, B, p):
    R = None
    Q = P
    k = n
    while k > 0:
        if k & 1:
            R = fp_mont_add(R, Q, A, B, p)
        Q = fp_mont_add(Q, Q, A, B, p)
        k >>= 1
    return R


def fp_sw_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def fp_proj_dbl(X, Z, A, p):
    X2 = (X * X) % p
    Z2 = (Z * Z) % p
    num = pow((X2 - Z2) % p, 2, p)
    den = (4 * X * Z * (X2 + A * X * Z + Z2)) % p
    return (num, den)


def fp_proj_add(X1, Z1, X2, Z2, Xd, Zd, p):
    num = (Zd * pow((X1 * X2 - Z1 * Z2) % p, 2, p)) % p
    den = (Xd * pow((X1 * Z2 - Z1 * X2) % p, 2, p)) % p
    return (num, den)


def fp_mont_ladder(n, xP, A, p):
    """Projective x-only Montgomery ladder computing (X : Z) of [n]P on y^2 = x^3 + A x^2 + x."""
    if n == 0:
        return (1, 0)
    R0 = (1, 0)
    R1 = (xP % p, 1)
    for bit in bin(n)[2:]:
        if bit == "0":
            R1 = fp_proj_add(R0[0], R0[1], R1[0], R1[1], xP, 1, p)
            R0 = fp_proj_dbl(R0[0], R0[1], A, p)
        else:
            R0 = fp_proj_add(R0[0], R0[1], R1[0], R1[1], xP, 1, p)
            R1 = fp_proj_dbl(R1[0], R1[1], A, p)
    return R0


# --- Characteristic 0 (Q) exact Fraction Montgomery arithmetic ---

def q_mont_add(P, Q, A):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + 2 * A * x1 + 1) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - A - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def q_mont_neg(P):
    return None if P is None else (P[0], -P[1])


def q_mont_mul(n, P, A):
    R = None
    Q = P
    k = n
    while k > 0:
        if k & 1:
            R = q_mont_add(R, Q, A)
        Q = q_mont_add(Q, Q, A)
        k >>= 1
    return R


def q_sw_add(P, Q, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def q_proj_dbl(X, Z, A):
    return ((X * X - Z * Z) ** 2, 4 * X * Z * (X * X + A * X * Z + Z * Z))


def q_proj_add(X1, Z1, X2, Z2, Xd, Zd):
    return (Zd * (X1 * X2 - Z1 * Z2) ** 2, Xd * (X1 * Z2 - Z1 * X2) ** 2)


def q_mont_ladder(n, xP, A):
    if n == 0:
        return (Fraction(1), Fraction(0))
    R0 = (Fraction(1), Fraction(0))
    R1 = (xP, Fraction(1))
    for bit in bin(n)[2:]:
        if bit == "0":
            R1 = q_proj_add(R0[0], R0[1], R1[0], R1[1], xP, Fraction(1))
            R0 = q_proj_dbl(R0[0], R0[1], A)
        else:
            R0 = q_proj_add(R0[0], R0[1], R1[0], R1[1], xP, Fraction(1))
            R1 = q_proj_dbl(R1[0], R1[1], A)
    return R0


def main() -> None:
    primes = [p for p in range(5, 30) if is_prime(p)]
    violations = 0

    fp_curves_checked = 0
    fp_disc_checks = 0
    fp_iso_pair_checks = 0
    fp_dbl_checks = 0
    fp_diff_add_pair_checks = 0
    fp_ladder_checks = 0

    for p in primes:
        inv3 = pow(3, -1, p)
        inv27 = pow(27, -1, p)
        # Deterministic selection of up to 4 admissible A (A^2 != 4) and 2 values of B (1 and a non-1 B)
        As = [A for A in range(p) if (A * A - 4) % p != 0][:4]
        Bs = [1, 2 % p if p > 2 else 1]

        for A in As:
            for B in Bs:
                fp_curves_checked += 1
                invB = pow(B, -1, p)
                invB2 = (invB * invB) % p
                invB3 = (invB2 * invB) % p
                invB6 = (invB3 * invB3) % p
                a = ((3 - A * A) * inv3 * invB2) % p
                b = ((2 * A * A * A - 9 * A) * inv27 * invB3) % p

                # Discriminant match
                disc_m = (16 * (A * A - 4) * invB6) % p
                disc_s = (-16 * (4 * a * a * a + 27 * b * b)) % p
                fp_disc_checks += 1
                if disc_m == 0 or disc_m != disc_s:
                    violations += 1

                # Enumerate all points on montCurveAB A B
                a2 = (A * invB) % p
                a4 = invB2
                pts = [None]
                for u in range(p):
                    rhs = (u * u * u + a2 * u * u + a4 * u) % p
                    for v in range(p):
                        if (v * v) % p == rhs:
                            pts.append((u, v))

                shift = (A * inv3 * invB) % p

                def phi(P):
                    return None if P is None else ((P[0] + shift) % p, P[1])

                # Check isomorphism on curve equation + sample pairs (all pairs for p <= 13, strided for larger)
                for P in pts:
                    Q = phi(P)
                    if Q is not None:
                        X, Y = Q
                        if (Y * Y - (X * X * X + a * X + b)) % p != 0:
                            violations += 1

                step = 1 if len(pts) <= 18 else 2
                sub_pts = pts[::step]
                for P in sub_pts:
                    for Q in sub_pts:
                        fp_iso_pair_checks += 1
                        if phi(fp_mont_add(P, Q, A, B, p)) != fp_sw_add(phi(P), phi(Q), a, p):
                            violations += 1

                # Doubling checks (including B-independence)
                for P in pts:
                    if P is None or P[1] == 0:
                        continue
                    u, v = P
                    x = (B * u) % p
                    P2 = fp_mont_add(P, P, A, B, p)
                    if P2 is None:
                        violations += 1
                        continue
                    lhs = (B * P2[0]) % p
                    den = (4 * x * (x * x + A * x + 1)) % p
                    rhs = (pow((x * x - 1) % p, 2, p) * pow(den, -1, p)) % p
                    fp_dbl_checks += 1
                    if lhs != rhs:
                        violations += 1

                # Differential addition & ladder checks on B = 1 (montCurve A)
                if B == 1:
                    aff_pts = [P for P in pts if P is not None]
                    for i in range(len(aff_pts)):
                        x1, y1 = aff_pts[i]
                        for j in range(i + 1, len(aff_pts)):
                            x2, y2 = aff_pts[j]
                            if x1 == x2:
                                continue
                            Psum = fp_mont_add(aff_pts[i], aff_pts[j], A, 1, p)
                            Pdif = fp_mont_add(aff_pts[i], fp_mont_neg(aff_pts[j], p), A, 1, p)
                            if Psum is None or Pdif is None:
                                violations += 1
                                continue
                            xp, xm = Psum[0], Pdif[0]
                            inv_d2 = pow((x1 - x2) % p, -2, p)
                            exp_sum = (2 * ((x1 * x2 + 1) * (x1 + x2) + 2 * A * x1 * x2) * inv_d2) % p
                            exp_prod = (pow((x1 * x2 - 1) % p, 2, p) * inv_d2) % p
                            fp_diff_add_pair_checks += 1
                            if (xp + xm) % p != exp_sum or (xp * xm) % p != exp_prod:
                                violations += 1

                    # Montgomery ladder checks for up to 3 base points, n = 1..15
                    base_pts = [P for P in aff_pts if P[0] != 0 and P[1] != 0][:3]
                    for P in base_pts:
                        for n in range(1, 16):
                            nP = fp_mont_mul(n, P, A, 1, p)
                            X, Z = fp_mont_ladder(n, P[0], A, p)
                            fp_ladder_checks += 1
                            if nP is None:
                                if Z != 0:
                                    violations += 1
                            else:
                                if Z == 0 or (X * pow(Z, -1, p)) % p != nP[0]:
                                    violations += 1

    # Characteristic 0 (Q) exact Fraction checks on synthetic Montgomery curves
    # Construct A from rational point (x0, y0) via A = (y0^2 - x0^3 - x0) / x0^2
    q_cases = [
        (Fraction(2), Fraction(4)),   # x0=2, y0=4 -> A = (16 - 8 - 2)/4 = 3/2, A^2 = 9/4 != 4
        (Fraction(3), Fraction(9)),   # x0=3, y0=9 -> A = (81 - 27 - 3)/9 = 17/3
        (Fraction(2), Fraction(6)),   # x0=2, y0=6 -> A = (36 - 8 - 2)/4 = 13/2
    ]
    q_curves_checked = 0
    q_iso_checks = 0
    q_dbl_checks = 0
    q_diff_add_checks = 0
    q_ladder_checks = 0

    for x0, y0 in q_cases:
        A = (y0 * y0 - x0 ** 3 - x0) / (x0 * x0)
        assert A * A != 4
        q_curves_checked += 1
        a = (3 - A * A) / 3
        b = (2 * A ** 3 - 9 * A) / 27
        P0 = (x0, y0)
        mults = [q_mont_mul(k, P0, A) for k in range(1, 9)]

        def qphi(P):
            return None if P is None else (P[0] + A / 3, P[1])

        # Isomorphism checks on k*P0 + m*P0 for k,m in 1..4
        for k in range(4):
            for m in range(4):
                q_iso_checks += 1
                if qphi(q_mont_add(mults[k], mults[m], A)) != q_sw_add(qphi(mults[k]), qphi(mults[m]), a):
                    violations += 1

        # Doubling checks
        for P in mults[:4]:
            if P is not None and P[1] != 0:
                P2 = q_mont_add(P, P, A)
                exp_x = (P[0] * P[0] - 1) ** 2 / (4 * P[0] * (P[0] * P[0] + A * P[0] + 1))
                q_dbl_checks += 1
                if P2 is None or P2[0] != exp_x:
                    violations += 1

        # Differential addition checks
        for i in range(4):
            for j in range(i + 1, 5):
                P1, P2 = mults[i], mults[j]
                if P1 is None or P2 is None or P1[0] == P2[0]:
                    continue
                Ps = q_mont_add(P1, P2, A)
                Pd = q_mont_add(P1, q_mont_neg(P2), A)
                x1, x2 = P1[0], P2[0]
                exp_sum = 2 * ((x1 * x2 + 1) * (x1 + x2) + 2 * A * x1 * x2) / (x1 - x2) ** 2
                exp_prod = (x1 * x2 - 1) ** 2 / (x1 - x2) ** 2
                q_diff_add_checks += 1
                if Ps is None or Pd is None or Ps[0] + Pd[0] != exp_sum or Ps[0] * Pd[0] != exp_prod:
                    violations += 1

        # Ladder checks for n = 1..8
        for n in range(1, 9):
            X, Z = q_mont_ladder(n, x0, A)
            nP = mults[n - 1]
            q_ladder_checks += 1
            if nP is None or Z == 0 or X / Z != nP[0]:
                violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "fp_primes_checked": len(primes),
        "fp_curves_checked": fp_curves_checked,
        "fp_disc_checks": fp_disc_checks,
        "fp_iso_pair_checks": fp_iso_pair_checks,
        "fp_dbl_checks": fp_dbl_checks,
        "fp_diff_add_pair_checks": fp_diff_add_pair_checks,
        "fp_ladder_checks": fp_ladder_checks,
        "q_curves_checked": q_curves_checked,
        "q_iso_checks": q_iso_checks,
        "q_dbl_checks": q_dbl_checks,
        "q_diff_add_checks": q_diff_add_checks,
        "q_ladder_checks": q_ladder_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7815 Montgomery curve verifier: F_p (p in [5..29]) and Q.")
    print(
        f"fp_curves={fp_curves_checked} iso_pairs={fp_iso_pair_checks} "
        f"dbl={fp_dbl_checks} diff_add={fp_diff_add_pair_checks} "
        f"ladder={fp_ladder_checks} q_curves={q_curves_checked} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
