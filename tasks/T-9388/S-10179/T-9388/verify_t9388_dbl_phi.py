#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9388 (ECDLP.R969J0.H3):
Checks strict phi-equivariance, full G_6 = <phi, [-1]> equivariance, 8-step
iterated doubling [2^m] o phi = phi o [2^m], u = x^3 quotient descent, and
tangent-slope omega^2-scaling across 6 certified j=0 curves including secp256k1.
"""

import json
import sys
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        if a % n == 0:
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


def mod_sqrt(a: int, p: int):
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_cube_root_of_unity(p: int) -> int:
    e = (p - 1) // 3
    for g in range(2, p):
        w = pow(g, e, p)
        if w != 1:
            assert (w * w + w + 1) % p == 0
            return w
    raise RuntimeError("no cube root of unity")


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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    # Unreduced double-and-add (never k %= r)
    if k == 0 or P is None:
        return None
    if k < 0:
        P = (P[0], (-P[1]) % p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def dbl_rational(P, b: int, p: int):
    x, y = P
    x3 = pow(x, 3, p)
    den_x = (4 * (x3 + b)) % p
    den_y = (8 * y * (x3 + b)) % p
    dx = (x * (x3 - 8 * b) * pow(den_x, -1, p)) % p
    dy = ((x3 * x3 + 20 * b * x3 - 8 * b * b) * pow(den_y, -1, p)) % p
    return (dx, dy)


def count_order(p: int, b: int) -> int:
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_point(p: int, b: int):
    for x in range(1, p):
        y = mod_sqrt((x * x * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("no point")


def main():
    t0 = time.perf_counter()

    secp_p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    secp_r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    secp_G = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    secp_w = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    secp_lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

    small_specs = [
        ("F_1009_b2", 1009, 2),
        ("F_2029_b3", 2029, 3),
        ("F_4003_b5", 4003, 5),
        ("F_8191_b7", 8191, 7),
        ("F_16381_b11", 16381, 11),
    ]

    curves_tested = 0
    g6_checks = 0
    iter_dbl_checks = 0
    quotient_u_checks = 0
    slope_checks = 0
    secp_g6_checks = 0
    violations = 0

    for _, p, b in small_specs:
        assert is_prime(p) and p % 3 == 1
        w = find_cube_root_of_unity(p)
        order = count_order(p, b)
        P0 = find_point(p, b)
        assert on_curve(P0, b, p) and ec_mul(order, P0, p) is None
        curves_tested += 1

        for m in range(1, 51):
            P = ec_mul(m, P0, p)
            if P is None or P[1] == 0:
                continue
            x, y = P
            dP = dbl_rational(P, b, p)
            if dP != ec_add(P, P, p) or not on_curve(dP, b, p):
                violations += 1

            # Full G_6 equivariance (6 elements)
            for k in range(3):
                wk = pow(w, k, p)
                for s in (1, -1):
                    Pg = ((wk * x) % p, (s * y) % p)
                    if dbl_rational(Pg, b, p) != ((wk * dP[0]) % p, (s * dP[1]) % p):
                        violations += 1
                    g6_checks += 1

            # u = x^3 quotient descent formula
            u = pow(x, 3, p)
            u_next = (u * pow(u - 8 * b, 3, p) * pow((64 * pow(u + b, 3, p)) % p, -1, p)) % p
            if pow(dP[0], 3, p) != u_next:
                violations += 1
            quotient_u_checks += 1

            # Tangent-slope omega^2 scaling
            lam_P = (3 * x * x * pow(2 * y, -1, p)) % p
            lam_phiP = (3 * pow((w * x) % p, 2, p) * pow(2 * y, -1, p)) % p
            if lam_phiP != (w * w * lam_P) % p:
                violations += 1
            slope_checks += 1

        # 8-step iterated doubling [2^m](phi(P0)) == phi([2^m]P0)
        Q1 = P0
        Q2 = ((w * P0[0]) % p, P0[1])
        for depth in range(1, 9):
            if Q1[1] == 0 or Q2[1] == 0:
                break
            Q1 = dbl_rational(Q1, b, p)
            Q2 = dbl_rational(Q2, b, p)
            if Q2 != ((w * Q1[0]) % p, Q1[1]) or Q1 != ec_mul(1 << depth, P0, p):
                violations += 1
            iter_dbl_checks += 1

    # Flagship secp256k1
    assert is_prime(secp_p) and is_prime(secp_r)
    assert on_curve(secp_G, 7, secp_p) and ec_mul(secp_r, secp_G, secp_p) is None
    assert (secp_w * secp_w + secp_w + 1) % secp_p == 0
    assert ec_mul(secp_lam, secp_G, secp_p) == ((secp_w * secp_G[0]) % secp_p, secp_G[1])
    curves_tested += 1

    secp_scalars = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
                    1234567890123456789, 9876543210987654321,
                    0xDEADBEEFCAFEBABE123456789ABCDEF0, secp_lam, secp_r - 1]
    for sc in secp_scalars:
        P = ec_mul(sc, secp_G, secp_p)
        x, y = P
        dP = dbl_rational(P, 7, secp_p)
        if dP != ec_add(P, P, secp_p):
            violations += 1
        for k in range(3):
            wk = pow(secp_w, k, secp_p)
            for s in (1, -1):
                Pg = ((wk * x) % secp_p, (s * y) % secp_p)
                if dbl_rational(Pg, 7, secp_p) != ((wk * dP[0]) % secp_p, (s * dP[1]) % secp_p):
                    violations += 1
                g6_checks += 1
                secp_g6_checks += 1
        u = pow(x, 3, secp_p)
        u_next = (u * pow(u - 56, 3, secp_p) * pow((64 * pow(u + 7, 3, secp_p)) % secp_p, -1, secp_p)) % secp_p
        if pow(dP[0], 3, secp_p) != u_next:
            violations += 1
        quotient_u_checks += 1
        lam_P = (3 * x * x * pow(2 * y, -1, secp_p)) % secp_p
        lam_phiP = (3 * pow((secp_w * x) % secp_p, 2, secp_p) * pow(2 * y, -1, secp_p)) % secp_p
        if lam_phiP != (secp_w * secp_w * lam_P) % secp_p:
            violations += 1
        slope_checks += 1

    # 8-step iterated doubling on secp256k1
    Q1 = secp_G
    Q2 = ((secp_w * secp_G[0]) % secp_p, secp_G[1])
    for depth in range(1, 9):
        Q1 = dbl_rational(Q1, 7, secp_p)
        Q2 = dbl_rational(Q2, 7, secp_p)
        if Q2 != ((secp_w * Q1[0]) % secp_p, Q1[1]) or Q1 != ec_mul(1 << depth, secp_G, secp_p):
            violations += 1
        iter_dbl_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9388_dbl_phi.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9388",
        "curves_tested": curves_tested,
        "secp256k1_verified": True,
        "secp256k1_g6_checks": secp_g6_checks,
        "total_g6_checks": g6_checks,
        "iterated_dbl_checks": iter_dbl_checks,
        "quotient_u_checks": quotient_u_checks,
        "tangent_slope_checks": slope_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
