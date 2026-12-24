#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7816: CM automorphism rings Z[i] on
j = 1728 (y^2 = x^3 + a*x) and Z[omega] on j = 0 (y^2 = x^3 + b), characteristic
equations, Gaussian/Eisenstein norm identities, and mod-4 / mod-3 point-count
congruences across synthetic curves over F_p (p in [5..43]).

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure arithmetic geometry;
no named cryptographic curves and no ECDLP security or complexity claim.
"""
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


def ec_add(P, Q, a, p):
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


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(n, P, a, p):
    if n < 0:
        return ec_mul(-n, ec_neg(P, p), a, p)
    R = None
    Q = P
    k = n
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enum_points(a, b, p):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def main() -> None:
    primes = [p for p in range(5, 44) if is_prime(p)]
    violations = 0

    p1mod4_count = 0
    j1728_curves_checked = 0
    j1728_hom_pairs = 0
    j1728_char_checks = 0
    j1728_norm_checks = 0
    j1728_mod4_checks = 0

    p1mod3_count = 0
    j0_curves_checked = 0
    j0_hom_pairs = 0
    j0_char_checks = 0
    j0_norm_checks = 0
    j0_mod3_checks = 0

    # Small (m, n) pairs for Gaussian & Eisenstein norm composition checks
    mn_pairs = [(1, 1), (2, 1), (2, -1), (3, -2), (-1, 2)]

    for p in primes:
        # Part 1 & 3: p = 1 mod 4 -> Z[i] on E_a: y^2 = x^3 + a*x
        if p % 4 == 1:
            p1mod4_count += 1
            i_val = next(x for x in range(1, p) if (x * x + 1) % p == 0)
            squares = {(y * y) % p for y in range(p)}
            # Test up to 4 nonzero a values, covering both (-a) square and (-a) nonsquare
            a_sq = [a for a in range(1, p) if (-a) % p in squares][:2]
            a_ns = [a for a in range(1, p) if (-a) % p not in squares][:2]
            for a in a_sq + a_ns:
                j1728_curves_checked += 1
                pts = enum_points(a, 0, p)

                def endoI(P):
                    return None if P is None else ((-P[0]) % p, (i_val * P[1]) % p)

                def gauss(m, n, P):
                    return ec_add(ec_mul(m, P, a, p), ec_mul(n, endoI(P), a, p), a, p)

                # Mod-4 and evenness congruence
                j1728_mod4_checks += 1
                if len(pts) % 2 != 0:
                    violations += 1
                if (-a) % p in squares:
                    if len(pts) % 4 != 0:
                        violations += 1
                else:
                    if (len(pts) - 2) % 4 != 0:
                        violations += 1

                # Fixed-point check & characteristic equation & iter^4
                for P in pts:
                    j1728_char_checks += 1
                    iP = endoI(P)
                    iiP = endoI(iP)
                    if iiP != ec_neg(P, p):
                        violations += 1
                    if ec_add(iiP, P, a, p) is not None:
                        violations += 1
                    if endoI(endoI(iiP)) != P:
                        violations += 1
                    expected_fix = (P is None) or (P == (0, 0))
                    if (iP == P) != expected_fix:
                        violations += 1

                # Homomorphism checks on strided sample (exhaustive for small p)
                step = 1 if len(pts) <= 20 else 3
                sub = pts[::step]
                for P in sub:
                    for Q in sub:
                        j1728_hom_pairs += 1
                        if endoI(ec_add(P, Q, a, p)) != ec_add(endoI(P), endoI(Q), a, p):
                            violations += 1

                # Gaussian norm identity: phi(m, -n)(phi(m, n)(P)) == (m^2 + n^2)*P
                for P in sub[:6]:
                    for m, n in mn_pairs:
                        j1728_norm_checks += 1
                        lhs = gauss(m, -n, gauss(m, n, P))
                        rhs = ec_mul(m * m + n * n, P, a, p)
                        if lhs != rhs:
                            violations += 1

        # Part 2 & 3: p = 1 mod 3 -> Z[omega] on E_b: y^2 = x^3 + b
        if p % 3 == 1:
            p1mod3_count += 1
            w_val = next(x for x in range(1, p) if (x * x + x + 1) % p == 0)
            squares = {(y * y) % p for y in range(p)}
            b_sq = [b for b in range(1, p) if b in squares][:2]
            b_ns = [b for b in range(1, p) if b not in squares][:2]
            for b in b_sq + b_ns:
                j0_curves_checked += 1
                pts = enum_points(0, b, p)

                def endoW(P):
                    return None if P is None else ((w_val * P[0]) % p, P[1])

                def eisen(m, n, P):
                    return ec_add(ec_mul(m, P, 0, p), ec_mul(n, endoW(P), 0, p), 0, p)

                # Mod-3 congruence: #E_b(F_p) == 1 + #{y : y^2 = b} (mod 3)
                y_roots = sum(1 for y in range(p) if (y * y) % p == b)
                j0_mod3_checks += 1
                if len(pts) % 3 != (1 + y_roots) % 3:
                    violations += 1

                # Characteristic equation, order-3, order-6, and fixed-point check
                for P in pts:
                    j0_char_checks += 1
                    wP = endoW(P)
                    wwP = endoW(wP)
                    if ec_add(ec_add(wwP, wP, 0, p), P, 0, p) is not None:
                        violations += 1
                    if endoW(wwP) != P:
                        violations += 1
                    # (-endoW)^6(P) == P
                    Q6 = P
                    for _ in range(6):
                        Q6 = ec_neg(endoW(Q6), p)
                    if Q6 != P:
                        violations += 1
                    expected_fix = (P is None) or (P[0] == 0)
                    if (wP == P) != expected_fix:
                        violations += 1

                # Homomorphism checks
                step = 1 if len(pts) <= 20 else 3
                sub = pts[::step]
                for P in sub:
                    for Q in sub:
                        j0_hom_pairs += 1
                        if endoW(ec_add(P, Q, 0, p)) != ec_add(endoW(P), endoW(Q), 0, p):
                            violations += 1

                # Eisenstein norm identity: psi(m-n, -n)(psi(m, n)(P)) == (m^2 - mn + n^2)*P
                for P in sub[:6]:
                    for m, n in mn_pairs:
                        j0_norm_checks += 1
                        lhs = eisen(m - n, -n, eisen(m, n, P))
                        rhs = ec_mul(m * m - m * n + n * n, P, 0, p)
                        if lhs != rhs:
                            violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_scanned": len(primes),
        "p1mod4_primes": p1mod4_count,
        "p1mod3_primes": p1mod3_count,
        "j1728_curves_checked": j1728_curves_checked,
        "j1728_hom_pairs": j1728_hom_pairs,
        "j1728_char_checks": j1728_char_checks,
        "j1728_norm_checks": j1728_norm_checks,
        "j1728_mod4_checks": j1728_mod4_checks,
        "j0_curves_checked": j0_curves_checked,
        "j0_hom_pairs": j0_hom_pairs,
        "j0_char_checks": j0_char_checks,
        "j0_norm_checks": j0_norm_checks,
        "j0_mod3_checks": j0_mod3_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7816 CM automorphism rings verifier: F_p (p in [5..43]).")
    print(
        f"j1728_curves={j1728_curves_checked} hom={j1728_hom_pairs} norm={j1728_norm_checks} | "
        f"j0_curves={j0_curves_checked} hom={j0_hom_pairs} norm={j0_norm_checks} | "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
