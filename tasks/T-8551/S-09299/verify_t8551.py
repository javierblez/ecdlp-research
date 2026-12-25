#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8551 (ECDLP.R407J0.H3):
collinear distortion sum P + psi(P) + psi^2(P) = O and Frobenius
-1-eigenspace Q = 2*psi(P) + P on E_7 over F_{p^2}, for p in {1019, 2027}.

F_{p^2} = F_p[w]/(w^2 + w + 1), psi(x,y) = (w*x, y), Frobenius
pi(a + b*w) = (a - b) - b*w (since p = 2 mod 3 and w^p = w^2).
Checks all points P in E_7(F_p) (including O) for:
  - psi(P), psi^2(P) on E_7(F_{p^2});
  - P + psi(P) + psi^2(P) = O;
  - Q = 2*psi(P) + P satisfies pi(Q) = -Q;
and separately identifies all prime-order points P (order r prime dividing
p+1), verifying the same identities and checking Q not in E_7(F_p) for all
odd-prime-order points (with the unique 2-torsion point P=T documented as
the unavoidable exception Q=T in E_7(F_p)).
"""
import json


def fadd(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fsub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fneg(u, p):
    return ((-u[0]) % p, (-u[1]) % p)


def fmul(u, v, p):
    a, b = u
    c, d = v
    return ((a * c - b * d) % p, (a * d + b * c - b * d) % p)


def finv(u, p):
    a, b = u
    norm = (a * a - a * b + b * b) % p
    iv = pow(norm, -1, p)
    return ((a - b) * iv % p, (-b * iv) % p)


def frob(u, p):
    a, b = u
    return ((a - b) % p, (-b) % p)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if fadd(y1, y2, p) == (0, 0):
            return None
        num = fmul((3, 0), fmul(x1, x1, p), p)
        den = fmul((2, 0), y1, p)
        lam = fmul(num, finv(den, p), p)
    else:
        lam = fmul(fsub(y2, y1, p), finv(fsub(x2, x1, p), p), p)
    x3 = fsub(fsub(fmul(lam, lam, p), x1, p), x2, p)
    y3 = fsub(fmul(lam, fsub(x1, x3, p), p), y1, p)
    return x3, y3


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def is_fp_point(P):
    return P is None or (P[0][1] == 0 and P[1][1] == 0)


def factor_prime_divisors(n):
    fac = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac.append(d)
            n //= d
        d += 1
    if n > 1:
        fac.append(n)
    return sorted(set(fac))


def main():
    violations = 0
    total_points = 0
    total_sum_ok = 0
    total_frob_ok = 0
    total_psi_curve_ok = 0
    prime_order_tested = 0
    prime_order_sum_ok = 0
    prime_order_frob_ok = 0
    odd_prime_order_tested = 0
    odd_prime_order_q_outside_fp_ok = 0
    two_torsion_exception_count = 0
    out = {
        "task": "T-8551",
        "theorem": "ECDLP.R407J0.H3",
        "no_security_claim": True,
    }

    for p in (1019, 2027):
        # E_7: y^2 = x^3 + 7 over F_p; p = 3 mod 4 so sqrt via (p+1)/4.
        pts = [None]
        for x in range(p):
            rhs = (x * x * x + 7) % p
            if rhs == 0:
                pts.append(((x, 0), (0, 0)))
                continue
            if pow(rhs, (p - 1) // 2, p) != 1:
                continue
            y = pow(rhs, (p + 1) // 4, p)
            pts.append(((x, 0), (y, 0)))
            if y != 0:
                pts.append(((x, 0), ((-y) % p, 0)))
        order_ok = len(pts) == p + 1
        if not order_ok:
            violations += 1

        primes = factor_prime_divisors(p + 1)
        prime_order_pts = []
        for P in pts:
            if P is None:
                continue
            ordv = p + 1
            for q in primes:
                while ordv % q == 0 and ec_mul(ordv // q, P, p) is None:
                    ordv //= q
            if ordv in primes:
                prime_order_pts.append((P, ordv))

        w = (0, 1)
        w2 = fmul(w, w, p)
        sum_ok = 0
        frob_ok = 0
        psi_curve_ok = 0
        for P in pts:
            total_points += 1
            if P is None:
                psiP = None
                psi2P = None
                psi_curve_ok += 2  # psi(O) = psi^2(O) = O on curve
            else:
                x, y = P
                psiP = (fmul(w, x, p), y)
                psi2P = (fmul(w2, x, p), y)
                # both images lie on E_7 over F_{p^2}
                for R in (psiP, psi2P):
                    lhs = fmul(R[1], R[1], p)
                    xr = R[0]
                    rhs = fadd(fmul(fmul(xr, xr, p), xr, p), (7, 0), p)
                    if lhs == rhs:
                        psi_curve_ok += 1
                    else:
                        violations += 1
            S = ec_add(ec_add(P, psiP, p), psi2P, p)
            if S is None:
                sum_ok += 1
            else:
                violations += 1
            Q = ec_add(ec_add(psiP, psiP, p), P, p)
            if Q is None:
                piQ = None
                negQ = None
            else:
                piQ = (frob(Q[0], p), frob(Q[1], p))
                negQ = (Q[0], fneg(Q[1], p))
            if piQ == negQ:
                frob_ok += 1
            else:
                violations += 1

        total_sum_ok += sum_ok
        total_frob_ok += frob_ok
        total_psi_curve_ok += psi_curve_ok

        p_sum_ok = 0
        p_frob_ok = 0
        p_odd = 0
        p_odd_outside = 0
        p_two_exc = 0
        for P, r in prime_order_pts:
            prime_order_tested += 1
            x, y = P
            psiP = (fmul(w, x, p), y)
            psi2P = (fmul(w2, x, p), y)
            if ec_add(ec_add(P, psiP, p), psi2P, p) is None:
                p_sum_ok += 1
                prime_order_sum_ok += 1
            else:
                violations += 1
            Q = ec_add(ec_add(psiP, psiP, p), P, p)
            piQ = (frob(Q[0], p), frob(Q[1], p))
            negQ = (Q[0], fneg(Q[1], p))
            if piQ == negQ:
                p_frob_ok += 1
                prime_order_frob_ok += 1
            else:
                violations += 1
            if r == 2:
                if is_fp_point(Q):
                    p_two_exc += 1
                    two_torsion_exception_count += 1
            else:
                p_odd += 1
                odd_prime_order_tested += 1
                if not is_fp_point(Q):
                    p_odd_outside += 1
                    odd_prime_order_q_outside_fp_ok += 1
                else:
                    violations += 1

        prefix = f"p{p}"
        out[f"{prefix}_order_E"] = len(pts)
        out[f"{prefix}_order_p_plus_1_ok"] = order_ok
        out[f"{prefix}_points_tested"] = len(pts)
        out[f"{prefix}_psi_curve_images_ok"] = psi_curve_ok
        out[f"{prefix}_sum_P_psi_psi2_ok"] = sum_ok
        out[f"{prefix}_frobenius_eigenspace_ok"] = frob_ok
        out[f"{prefix}_prime_order_points"] = len(prime_order_pts)
        out[f"{prefix}_prime_order_sum_ok"] = p_sum_ok
        out[f"{prefix}_prime_order_frob_ok"] = p_frob_ok
        out[f"{prefix}_odd_prime_order_tested"] = p_odd
        out[f"{prefix}_odd_prime_order_Q_not_in_Fp_ok"] = p_odd_outside
        out[f"{prefix}_two_torsion_exceptions"] = p_two_exc

    out["total_points_tested"] = total_points
    out["total_sum_identical_ok"] = total_sum_ok
    out["total_frobenius_eigenspace_ok"] = total_frob_ok
    out["total_psi_curve_images_ok"] = total_psi_curve_ok
    out["prime_order_points_tested"] = prime_order_tested
    out["prime_order_sum_ok"] = prime_order_sum_ok
    out["prime_order_frobenius_ok"] = prime_order_frob_ok
    out["odd_prime_order_points_tested"] = odd_prime_order_tested
    out["odd_prime_order_Q_not_in_Fp_ok"] = odd_prime_order_q_outside_fp_ok
    out["two_torsion_exceptions"] = two_torsion_exception_count
    out["ok"] = (
        violations == 0
        and total_points >= 100
        and total_sum_ok == total_points
        and total_frob_ok == total_points
        and total_psi_curve_ok == 2 * total_points
        and prime_order_tested == 38
        and prime_order_sum_ok == prime_order_tested
        and prime_order_frob_ok == prime_order_tested
        and odd_prime_order_tested == 36
        and odd_prime_order_q_outside_fp_ok == odd_prime_order_tested
        and two_torsion_exception_count == 2
    )
    out["violations"] = violations
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8551 collinear distortion / Frobenius eigenspace verifier.")
    print(
        f"points={total_points}, sum={total_sum_ok}, frob={total_frob_ok}, "
        f"prime_order={prime_order_tested}, odd_Q_outside_Fp={odd_prime_order_q_outside_fp_ok}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
