#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7848 (ECDLP.R986).

Verifies explicit F_p-rational degree-2 and degree-3 Velu isogenies between
distinct elliptic curves E1(F_p) -> E2(F_p):
1. Group homomorphism property phi(U + V) = phi(U) + phi(V) on prime-order <P>.
2. Dual isogeny composition phi_hat(phi(Q)) = [d]Q and phi(phi_hat(R)) = [d]R.
3. Prime-order dichotomy: trivial collapse when r | d (r in {2, 3}),
   injectivity with ker(phi) cap <P> = {O} and ord(phi(P)) = r when gcd(d, r) = 1.
4. Exact DLP transfer log_{phi(P)}(phi(Q)) = log_P(Q) across all Q in <P>.

Uses synthetic small prime fields only; no named curves; no wall-clock timing.
"""
import json
import math


def is_prime(n: int) -> bool:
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


def ec_add_a2(P, Q, a2: int, a4: int, a6: int, p: int):
    """Group law on y^2 = x^3 + a2*x^2 + a4*x + a6 over F_p."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_a2(k: int, P, a2: int, a4: int, a6: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_a2(R, Q, a2, a4, a6, p)
        Q = ec_add_a2(Q, Q, a2, a4, a6, p)
        k >>= 1
    return R


def on_curve_a2(P, a2: int, a4: int, a6: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a2 * x * x + a4 * x + a6)) % p == 0


def find_prime_order_point(a2: int, a4: int, a6: int, p: int, min_r: int):
    """Deterministically count E(F_p) and find a generator of a prime-order subgroup r >= min_r."""
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Find sqrt deterministically (Tonelli-Shanks or small p search)
            y = None
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                for cand in range(1, p):
                    if (cand * cand) % p == rhs:
                        y = cand
                        break
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    order = len(pts)
    # Factor order to pick largest prime factor >= min_r
    rem = order
    primes = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            primes.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        primes.append(rem)
    cand_primes = [r for r in sorted(primes, reverse=True) if r >= min_r]
    for r in cand_primes:
        cof = order // r
        for P in pts[1:]:
            G = ec_mul_a2(cof, P, a2, a4, a6, p)
            if G is not None and ec_mul_a2(r, G, a2, a4, a6, p) is None:
                return order, r, G
    return order, None, None


def velu_2_isogeny(P, a: int, b: int, p: int):
    """Degree-2 isogeny phi: y^2 = x^3 + a*x^2 + b*x -> y^2 = x^3 - 2a*x^2 + (a^2 - 4b)*x."""
    if P is None:
        return None
    x, y = P
    if x == 0:
        return None
    inv_x = pow(x, -1, p)
    X = (x + a + b * inv_x) % p
    Y = (y * (1 - b * inv_x * inv_x)) % p
    return (X, Y)


def velu_2_dual(Q, a: int, b: int, p: int):
    """Dual degree-2 isogeny phi_hat: y^2 = x^3 - 2a*x^2 + (a^2-4b)*x -> y^2 = x^3 + a*x^2 + b*x."""
    if Q is None:
        return None
    X, Y = Q
    if X == 0:
        return None
    inv_X = pow(X, -1, p)
    inv_4 = pow(4, -1, p)
    inv_8 = pow(8, -1, p)
    B2 = (a * a - 4 * b) % p
    x = ((X - 2 * a + B2 * inv_X) * inv_4) % p
    y = (Y * (1 - B2 * inv_X * inv_X) * inv_8) % p
    return (x, y)


def velu_3_isogeny_params(A: int, B: int, x0: int, y0: int, p: int):
    """Codomain (A', B') and Velu constants (v, u) for kernel {O, (x0,y0), (x0,-y0)}."""
    gx = (3 * x0 * x0 + A) % p
    v = (2 * gx) % p
    u = (4 * y0 * y0) % p
    w = (u + x0 * v) % p
    A2 = (A - 5 * v) % p
    B2 = (B - 7 * w) % p
    return A2, B2, v, u


def velu_3_eval(P, x0: int, v: int, u: int, p: int):
    if P is None:
        return None
    x, y = P
    if x == x0:
        return None
    inv_d = pow((x - x0) % p, -1, p)
    inv_d2 = (inv_d * inv_d) % p
    inv_d3 = (inv_d2 * inv_d) % p
    X = (x + v * inv_d + u * inv_d2) % p
    Y = (y * (1 - v * inv_d2 - 2 * u * inv_d3)) % p
    return (X, Y)


def main():
    violations = 0
    deg2_curves_checked = 0
    deg3_curves_checked = 0
    hom_pair_checks = 0
    dual_roundtrip_checks = 0
    dlog_transfer_checks = 0
    trivial_collapse_checks = 0

    # --- Part 1: Explicit degree-2 Velu isogenies + duals over F_p ---
    for p in [101, 107, 127, 131, 139]:
        found2 = False
        for a in range(1, 12):
            for b in range(1, 12):
                a2_2 = (-2 * a) % p
                a4_2 = (a * a - 4 * b) % p
                if b % p == 0 or a4_2 == 0:
                    continue
                order, r, P = find_prime_order_point(a, b, 0, p, min_r=11)
                if r is None or math.gcd(2, r) != 1:
                    continue
                deg2_curves_checked += 1
                found2 = True
                break
            if found2:
                break
        if not found2:
            violations += 1
            continue

        # Trivial collapse on order-2 subgroup <(0, 0)>
        T2 = (0, 0)
        if not on_curve_a2(T2, a, b, 0, p) or ec_mul_a2(2, T2, a, b, 0, p) is not None:
            violations += 1
        if velu_2_isogeny(T2, a, b, p) is not None:
            violations += 1
        trivial_collapse_checks += 1

        # Build <P> and <phi(P)>
        sub1 = [ec_mul_a2(k, P, a, b, 0, p) for k in range(r)]
        phiP = velu_2_isogeny(P, a, b, p)
        if phiP is None or not on_curve_a2(phiP, a2_2, a4_2, 0, p):
            violations += 1
        if ec_mul_a2(r, phiP, a2_2, a4_2, 0, p) is not None:
            violations += 1
        sub2 = [ec_mul_a2(k, phiP, a2_2, a4_2, 0, p) for k in range(r)]
        dlog_table2 = {pt: k for k, pt in enumerate(sub2)}
        if len(dlog_table2) != r:
            violations += 1

        # Check exact DLP transfer and dual round-trip for every k in [0..r-1]
        for k, Q in enumerate(sub1):
            phiQ = velu_2_isogeny(Q, a, b, p)
            if not on_curve_a2(phiQ, a2_2, a4_2, 0, p):
                violations += 1
            if dlog_table2.get(phiQ) != k:
                violations += 1
            dlog_transfer_checks += 1

            back = velu_2_dual(phiQ, a, b, p)
            expected_2Q = sub1[(2 * k) % r]
            if back != expected_2Q:
                violations += 1
            fwd_back = velu_2_isogeny(velu_2_dual(sub2[k], a, b, p), a, b, p)
            if fwd_back != sub2[(2 * k) % r]:
                violations += 1
            dual_roundtrip_checks += 2

        # Check group homomorphism phi(U + V) = phi(U) + phi(V) on sample pairs
        stride = max(1, r // 13)
        sample_idx = list(range(0, r, stride))
        for i in sample_idx:
            for j in sample_idx:
                lhs = velu_2_isogeny(ec_add_a2(sub1[i], sub1[j], a, b, 0, p), a, b, p)
                rhs = ec_add_a2(
                    velu_2_isogeny(sub1[i], a, b, p),
                    velu_2_isogeny(sub1[j], a, b, p),
                    a2_2, a4_2, 0, p,
                )
                if lhs != rhs:
                    violations += 1
                hom_pair_checks += 1

    # --- Part 2: Explicit degree-3 Velu isogenies over F_p ---
    # Deterministically find curves y^2 = x^3 + A*x + B with an F_p-rational 3-torsion point T=(x0,y0)
    # and a prime-order subgroup <P> with r >= 11, gcd(3, r) = 1.
    for p in [67, 73, 79, 97]:
        found = False
        for A in range(1, 20):
            for x0 in range(1, p):
                # 3*x0^4 + 6*A*x0^2 + 12*B*x0 - A^2 = 0 (mod p)
                num = (A * A - 3 * pow(x0, 4, p) - 6 * A * x0 * x0) % p
                B = (num * pow((12 * x0) % p, -1, p)) % p
                if (4 * A * A * A + 27 * B * B) % p == 0:
                    continue
                rhs0 = (x0 * x0 * x0 + A * x0 + B) % p
                if rhs0 == 0 or pow(rhs0, (p - 1) // 2, p) != 1:
                    continue
                y0 = next(y for y in range(1, p) if (y * y) % p == rhs0)
                T3 = (x0, y0)
                if ec_mul_a2(3, T3, 0, A, B, p) is not None:
                    continue
                order, r, P = find_prime_order_point(0, A, B, p, min_r=11)
                if r is None or math.gcd(3, r) != 1:
                    continue
                A2, B2, v, u = velu_3_isogeny_params(A, B, x0, y0, p)
                if (4 * A2 * A2 * A2 + 27 * B2 * B2) % p == 0:
                    continue
                deg3_curves_checked += 1

                # Trivial collapse on <T3>
                if velu_3_eval(T3, x0, v, u, p) is not None:
                    violations += 1
                if velu_3_eval((x0, (p - y0) % p), x0, v, u, p) is not None:
                    violations += 1
                trivial_collapse_checks += 1

                # Prime-order subgroup <P>
                sub1 = [ec_mul_a2(k, P, 0, A, B, p) for k in range(r)]
                phiP = velu_3_eval(P, x0, v, u, p)
                if phiP is None or not on_curve_a2(phiP, 0, A2, B2, p):
                    violations += 1
                if ec_mul_a2(r, phiP, 0, A2, B2, p) is not None:
                    violations += 1
                sub2 = [ec_mul_a2(k, phiP, 0, A2, B2, p) for k in range(r)]
                dlog_table2 = {pt: k for k, pt in enumerate(sub2)}
                if len(dlog_table2) != r:
                    violations += 1

                for k, Q in enumerate(sub1):
                    phiQ = velu_3_eval(Q, x0, v, u, p)
                    if not on_curve_a2(phiQ, 0, A2, B2, p):
                        violations += 1
                    if dlog_table2.get(phiQ) != k:
                        violations += 1
                    dlog_transfer_checks += 1

                stride = max(1, r // 11)
                sample_idx = list(range(0, r, stride))
                for i in sample_idx:
                    for j in sample_idx:
                        lhs = velu_3_eval(ec_add_a2(sub1[i], sub1[j], 0, A, B, p), x0, v, u, p)
                        rhs = ec_add_a2(
                            velu_3_eval(sub1[i], x0, v, u, p),
                            velu_3_eval(sub1[j], x0, v, u, p),
                            0, A2, B2, p,
                        )
                        if lhs != rhs:
                            violations += 1
                        hom_pair_checks += 1
                found = True
                break
            if found:
                break
        if not found:
            violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "deg2_curves_checked": deg2_curves_checked,
        "deg3_curves_checked": deg3_curves_checked,
        "hom_pair_checks": hom_pair_checks,
        "dual_roundtrip_checks": dual_roundtrip_checks,
        "dlog_transfer_checks": dlog_transfer_checks,
        "trivial_collapse_checks": trivial_collapse_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print(
        f"T-7848 isogeny DLP transfer verifier: deg2={deg2_curves_checked}, "
        f"deg3={deg3_curves_checked}, hom={hom_pair_checks}, "
        f"dual={dual_roundtrip_checks}, dlog={dlog_transfer_checks}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
