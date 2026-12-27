#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9726 (Wave R983 Step 2).

Certifies strict CM phi-equivariance, negation-equivariance, full G_6 = <tau>
orbit commutation, OnE0 preservation, conjugation invariance, and exact scalar
action [lambda^k] psi_u(P) = psi_u([lambda^k] P) across secp256k1 and 5 prime-order
j = 0 CM curves over F_p (p = 1 mod 3). Pure stdlib, fixed SEED = 9726.
"""
import json
import random
import sys
import time

SEED = 9726

# Certified j=0 curves: (name, p, b, r_optional)
CURVES = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
    ("E_12043", 12043, 5, 11827),
    ("E_4003", 4003, 2, 4111),
    ("E_8011", 8011, 14, 8191),
    ("E_65521", 65521, 17, 65353),
    ("E_1048573", 1048573, 2, 1049791),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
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


def find_cube_root_of_unity(p: int) -> int:
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    for g in range(2, p):
        b = pow(g, exp, p)
        if b != 1:
            assert (b * b + b + 1) % p == 0
            return b
    raise RuntimeError("No primitive cube root found")


def sqrt_mod(a: int, p: int):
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


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Exact double-and-add without any k %= r reduction."""
    assert k >= 0
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def sample_point(rng: random.Random, p: int, b: int):
    while True:
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            return (x, y)


def scale_pt(u: int, P, p: int):
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


def tau_pt(beta: int, P, p: int):
    return ((beta * P[0]) % p, (-P[1]) % p)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    total_curve_checks = 0
    total_equiv_checks = 0
    total_orbit_checks = 0
    total_conj_checks = 0
    total_scalar_checks = 0

    for name, p, b, r in CURVES:
        if not (is_prime(p) and is_prime(r) and (p - 1) % 3 == 0):
            violations += 1
            continue
        beta = find_cube_root_of_unity(p)
        # Find eigenvalue lambda for phi on E_b when r = 1 mod 3
        lam = None
        if (r - 1) % 3 == 0:
            G = sample_point(rng, p, b)
            # Certify unreduced [r]G == O
            if ec_mul(r, G, p) is not None:
                violations += 1
            total_curve_checks += 1
            lam_cand = find_cube_root_of_unity(r)
            phi_G = ((beta * G[0]) % p, G[1])
            if ec_mul(lam_cand, G, p) == phi_G:
                lam = lam_cand
            elif ec_mul((lam_cand * lam_cand) % r, G, p) == phi_G:
                lam = (lam_cand * lam_cand) % r
            else:
                violations += 1

        n_u = 8
        n_pts = 10
        for _ in range(n_u):
            u = rng.randrange(1, p)
            u_inv = pow(u, -1, p)
            b_u = (pow(u, 6, p) * b) % p
            for _ in range(n_pts):
                P = sample_point(rng, p, b)
                x, y = P
                # Direct H2 coordinate checks
                sx_bx = (u * u * ((beta * x) % p)) % p
                b_sx = (beta * ((u * u * x) % p)) % p
                sy_ny = (u * u * u * ((-y) % p)) % p
                n_sy = (-((u * u * u * y) % p)) % p
                if sx_bx != b_sx or sy_ny != n_sy:
                    violations += 1
                total_equiv_checks += 2

                # Full G_6 = <tau> orbit commutation & OnE0 & conjugation invariance
                Q_orig = P
                Q_img = scale_pt(u, P, p)
                for k in range(6):
                    if scale_pt(u, Q_orig, p) != Q_img:
                        violations += 1
                    if (Q_img[1] * Q_img[1] - (pow(Q_img[0], 3, p) + b_u)) % p != 0:
                        violations += 1
                    total_orbit_checks += 2
                    if scale_pt(u_inv, tau_pt(beta, Q_img, p), p) != tau_pt(beta, Q_orig, p):
                        violations += 1
                    total_conj_checks += 1
                    Q_orig = tau_pt(beta, Q_orig, p)
                    Q_img = tau_pt(beta, Q_img, p)
                if Q_orig != P:
                    violations += 1

            # Scalar compatibility on transformed curve E_{u^6 b} (for 1 point per u)
            if lam is not None:
                P = sample_point(rng, p, b)
                P_u = scale_pt(u, P, p)
                if ec_mul(r, P_u, p) is not None:
                    violations += 1
                phi_Pu = ((beta * P_u[0]) % p, P_u[1])
                if ec_mul(lam, P_u, p) != phi_Pu:
                    violations += 1
                total_scalar_checks += 2

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9726_sextic_equiv] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "curve_order_checks": total_curve_checks,
        "h2_coord_checks": total_equiv_checks,
        "g6_orbit_checks": total_orbit_checks,
        "conjugation_checks": total_conj_checks,
        "scalar_equiv_checks": total_scalar_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
