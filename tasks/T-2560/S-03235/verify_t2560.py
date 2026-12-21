#!/usr/bin/env python3
"""
T-2560 (R56.2) Independent Pure-Python Verifier:
Certifies 12 real 32..48-bit j = 0 elliptic curves E_b / F_p : y^2 = x^3 + b (p = 1 mod 3)
and independently verifies the Velu 3-isogeny psi_b : E_b -> E_{-27b}, dual rescale
E_{729b} ~= E_b, exact homomorphism psi_b(A+B) == psi_b(A) + psi_b(B), exact dual
composition psi_hat(psi(A)) == [3]A, and exact CM commutation psi_b(phi(A)) == phi(psi_b(A)).

Strictly Python stdlib only. Deterministic. No sub-sqrt(r) ECDLP claim.
"""

import json
import math
import random
import time


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for all 64-bit integers."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def sqrt_mod_p(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p, or None if non-residue."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_3(p: int):
    """Solve 4p = u^2 + 3*v^2 for prime p = 1 mod 3."""
    assert p % 3 == 1
    r0 = sqrt_mod_p(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    u = b
    rem = 4 * p - u * u
    assert rem % 3 == 0
    v2 = rem // 3
    v = math.isqrt(v2)
    assert v * v == v2 and u * u + 3 * v * v == 4 * p
    return u, v


def j0_twist_orders(p: int):
    """Return the six sextic twist group orders for y^2 = x^3 + b over F_p (p = 1 mod 3)."""
    u, v = cornacchia_3(p)
    t1 = u
    t2 = (u + 3 * v) // 2
    t3 = (u - 3 * v) // 2
    return [p + 1 - t1, p + 1 + t1, p + 1 - t2, p + 1 + t2, p + 1 - t3, p + 1 + t3]


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def vele_psi(P, b: int, p: int):
    """Velu 3-isogeny psi_b : E_b -> E_{-27b}, kernel {O, (0, +/-sqrt(b))}."""
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    X = ((x3 + 4 * b) * pow(x2, p - 2, p)) % p
    Y = (y * (x3 - 8 * b) * pow(x3, p - 2, p)) % p
    return (X, Y)


def dual_rescale(Q, p: int):
    """Dual rescale isomorphism E_{729b} -> E_b via (X/9, Y/27)."""
    if Q is None:
        return None
    X, Y = Q
    return ((X * pow(9, p - 2, p)) % p, (Y * pow(27, p - 2, p)) % p)


def vele_psi_hat(Q, b: int, p: int):
    """Dual 3-isogeny psi_hat_b = dual_rescale o psi_{-27b} : E_{-27b} -> E_b."""
    return dual_rescale(vele_psi(Q, (-27 * b) % p, p), p)


def find_cube_root_unity(p: int) -> int:
    """Find nontrivial beta in F_p with beta^3 = 1 mod p, beta != 1."""
    assert p % 3 == 1
    for g in range(2, 100):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1:
            assert pow(beta, 3, p) == 1
            assert (beta * beta + beta + 1) % p == 0
            return beta
    raise RuntimeError("No cube root of unity found")


def certify_j0_curve(p: int, want_cofactor: int):
    """
    Find a small b > 0 on prime p = 1 mod 3 such that #E_b(F_p) = cofactor * r
    with r prime, r = 1 mod 3, and return certified (p, b, cofactor, r, P, beta, lam).
    """
    orders = j0_twist_orders(p)
    cand_orders = [N for N in orders if N % want_cofactor == 0 and is_prime(N // want_cofactor) and (N // want_cofactor) % 3 == 1]
    if not cand_orders:
        return None
    for b in range(1, 200):
        # Find a random point on y^2 = x^3 + b
        pt = None
        for x in range(1, 500):
            y = sqrt_mod_p((pow(x, 3, p) + b) % p, p)
            if y is not None and y != 0:
                pt = (x, y)
                break
        if pt is None:
            continue
        # Match against candidate orders
        for N in cand_orders:
            r = N // want_cofactor
            if ec_mul(N, pt, p) is None:
                P = ec_mul(want_cofactor, pt, p)
                if P is not None and ec_mul(r, P, p) is None:
                    # Also verify a second independent point kills N so order is unambiguously N
                    pt2 = None
                    for x2 in range(pt[0] + 1, pt[0] + 500):
                        y2 = sqrt_mod_p((pow(x2, 3, p) + b) % p, p)
                        if y2 is not None and y2 != 0:
                            pt2 = (x2, y2)
                            break
                    if pt2 is not None and ec_mul(N, pt2, p) is None:
                        beta = find_cube_root_unity(p)
                        lam_cand = find_cube_root_unity(r)
                        phiP = ((beta * P[0]) % p, P[1])
                        if ec_mul(lam_cand, P, p) == phiP:
                            lam = lam_cand
                        else:
                            lam = (r - 1 - lam_cand) % r
                            assert ec_mul(lam, P, p) == phiP
                        assert (lam * lam + lam + 1) % r == 0
                        return (p, b, want_cofactor, r, P, beta, lam)
    return None


def find_certified_curves():
    """Find 12 certified j = 0 curves: 4 each at 32-bit, 40-bit, 48-bit (2 cofactor=1 + 2 cofactor=3 per tier)."""
    curves = []
    for bits in (32, 40, 48):
        start = (1 << bits) - 1
        # Search downward from 2^bits - 1 for pseudo-Mersenne primes p = 1 mod 3
        need = {1: 2, 3: 2}
        cand_p = start
        while need[1] > 0 or need[3] > 0:
            if cand_p % 3 == 1 and cand_p.bit_length() == bits and is_prime(cand_p):
                for cof in (1, 3):
                    if need[cof] > 0:
                        res = certify_j0_curve(cand_p, cof)
                        if res is not None:
                            curves.append(res)
                            need[cof] -= 1
                            break
            cand_p -= 2
    assert len(curves) == 12
    return curves


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    curves = find_certified_curves()
    assert len(curves) == 12

    bit_counts = {32: 0, 40: 0, 48: 0}
    cofactor1_curves = 0
    cofactor3_curves = 0
    kernel_3torsion_checks = 0
    off_curve_identity_checks = 0
    on_curve_checks = 0
    homomorphism_checks = 0
    dual_mul3_checks = 0
    dual_rescale_checks = 0
    cm_commute_forward_checks = 0
    cm_commute_dual_checks = 0
    cm_eigenvalue_preservation_checks = 0

    for (p, b, cof, r, P, beta, lam) in curves:
        bits = p.bit_length()
        assert bits in (32, 40, 48)
        bit_counts[bits] += 1
        if cof == 1:
            cofactor1_curves += 1
        else:
            cofactor3_curves += 1
            # For cofactor = 3, b must be a square mod p so vertical 3-torsion (0, +/-sqrt(b)) is F_p-rational!
            sb = sqrt_mod_p(b, p)
            assert sb is not None and (sb * sb) % p == b % p
            T = (0, sb)
            assert ec_mul(3, T, p) is None and T is not None
            assert vele_psi(T, b, p) is None
            kernel_3torsion_checks += 1

        # Verify exact algebraic off-curve identity on 5 random (x, y) not on E_b
        for _ in range(5):
            x = rng.randrange(1, p)
            y = rng.randrange(1, p)
            X, Y = vele_psi((x, y), b, p)
            lhs = (Y * Y - (pow(X, 3, p) - 27 * b)) % p
            rhs = ((y * y - (pow(x, 3, p) + b)) * pow(pow(x, 3, p) - 8 * b, 2, p) * pow(pow(x, 6, p), p - 2, p)) % p
            assert lhs == rhs
            off_curve_identity_checks += 1

        # Verify eigenvalue preservation on generator image psi(P)
        psiP = vele_psi(P, b, p)
        assert psiP is not None
        assert (psiP[1] * psiP[1] - (pow(psiP[0], 3, p) - 27 * b)) % p == 0
        assert ec_mul(r, psiP, p) is None
        phi_psiP = ((beta * psiP[0]) % p, psiP[1])
        assert ec_mul(lam, psiP, p) == phi_psiP
        cm_eigenvalue_preservation_checks += 1

        # 10 random point pairs per curve => 120 checks of every main property!
        for _ in range(10):
            ka = rng.randrange(1, r - 1)
            kb = rng.randrange(1, r - 1)
            while (ka + kb) % r == 0 or ka == kb:
                kb = rng.randrange(1, r - 1)
            A = ec_mul(ka, P, p)
            B = ec_mul(kb, P, p)
            AB = ec_add(A, B, p)

            # 1. Image lies on E_{-27b}
            psiA = vele_psi(A, b, p)
            psiB = vele_psi(B, b, p)
            psiAB = vele_psi(AB, b, p)
            assert psiA is not None and psiB is not None and psiAB is not None
            assert (psiA[1] * psiA[1] - (pow(psiA[0], 3, p) - 27 * b)) % p == 0
            on_curve_checks += 1

            # 2. Exact group homomorphism on E_{-27b}
            assert ec_add(psiA, psiB, p) == psiAB
            homomorphism_checks += 1

            # 3. Exact dual rescale E_{729b} ~= E_b and psi_hat(psi(A)) == [3]A
            psi2A = vele_psi(psiA, (-27 * b) % p, p)
            assert psi2A is not None
            assert (psi2A[1] * psi2A[1] - (pow(psi2A[0], 3, p) + 729 * b)) % p == 0
            A3_dual = dual_rescale(psi2A, p)
            assert (A3_dual[1] * A3_dual[1] - (pow(A3_dual[0], 3, p) + b)) % p == 0
            dual_rescale_checks += 1

            A3_ec = ec_mul(3, A, p)
            assert vele_psi_hat(psiA, b, p) == A3_ec
            assert A3_dual == A3_ec
            dual_mul3_checks += 1

            # 4. Exact CM commutation: psi(phi(A)) == phi(psi(A)) and psi_hat(phi(psi(A))) == phi(psi_hat(psi(A)))
            phiA = ((beta * A[0]) % p, A[1])
            phi_psiA = ((beta * psiA[0]) % p, psiA[1])
            assert vele_psi(phiA, b, p) == phi_psiA
            cm_commute_forward_checks += 1

            phi_A3 = ((beta * A3_ec[0]) % p, A3_ec[1])
            assert vele_psi_hat(phi_psiA, b, p) == phi_A3
            cm_commute_dual_checks += 1

    elapsed = round(time.perf_counter() - t0, 4)

    result = {
        "all_checks_passed": True,
        "curves_certified": len(curves),
        "curves_32bit": bit_counts[32],
        "curves_40bit": bit_counts[40],
        "curves_48bit": bit_counts[48],
        "cofactor1_curves": cofactor1_curves,
        "cofactor3_curves": cofactor3_curves,
        "kernel_3torsion_checks": kernel_3torsion_checks,
        "off_curve_identity_checks": off_curve_identity_checks,
        "on_curve_checks": on_curve_checks,
        "homomorphism_checks": homomorphism_checks,
        "dual_rescale_checks": dual_rescale_checks,
        "dual_mul3_checks": dual_mul3_checks,
        "cm_commute_forward_checks": cm_commute_forward_checks,
        "cm_commute_dual_checks": cm_commute_dual_checks,
        "cm_eigenvalue_preservation_checks": cm_eigenvalue_preservation_checks,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
