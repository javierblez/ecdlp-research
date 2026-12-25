#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9386 (ECDLP.R969J0.H1):
Checks exact equality between tangent-line doubling (lam^2 - 2x, lam(x - x3) - y),
closed-form x^3-rational formulas (dblX, dblY), and secp256k1 a=0 Jacobian
projective doubling, plus curve soundness and G_6 = <phi, [-1]> equivariance,
across 6 certified j=0 curves including secp256k1.
"""

import json
import sys
import time


def is_probable_prime(n: int) -> bool:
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
    denom_x = (4 * (x3 + b)) % p
    denom_y = (8 * y * (x3 + b)) % p
    dx = (x * (x3 - 8 * b) * pow(denom_x, -1, p)) % p
    dy = ((x3 * x3 + 20 * b * x3 - 8 * b * b) * pow(denom_y, -1, p)) % p
    return (dx, dy)


def dbl_jacobian(P, z: int, p: int):
    x, y = P
    X = (x * z * z) % p
    Y = (y * z * z * z) % p
    Z = z % p
    M = (3 * X * X) % p
    S = (4 * X * Y * Y) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * pow(Y, 4, p)) % p
    Z3 = (2 * Y * Z) % p
    iz2 = pow((Z3 * Z3) % p, -1, p)
    iz3 = pow((Z3 * Z3 * Z3) % p, -1, p)
    return ((X3 * iz2) % p, (Y3 * iz3) % p)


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

    small_specs = [
        ("F_1009_b2", 1009, 2),
        ("F_2029_b3", 2029, 3),
        ("F_4003_b5", 4003, 5),
        ("F_8191_b7", 8191, 7),
        ("F_16381_b11", 16381, 11),
    ]

    curves_tested = 0
    collapse_checks = 0
    jacobian_checks = 0
    phi_checks = 0
    secp_checks = 0
    violations = 0

    for _, p, b in small_specs:
        assert is_probable_prime(p) and p % 3 == 1
        w = find_cube_root_of_unity(p)
        order = count_order(p, b)
        P0 = find_point(p, b)
        assert on_curve(P0, b, p) and ec_mul(order, P0, p) is None
        curves_tested += 1

        for m in range(1, 61):
            P = ec_mul(m, P0, p)
            if P is None or P[1] == 0:
                continue
            tan_2P = ec_add(P, P, p)
            rat_2P = dbl_rational(P, b, p)
            jac_2P = dbl_jacobian(P, (m % (p - 1)) + 1, p)
            if tan_2P != rat_2P or not on_curve(rat_2P, b, p):
                violations += 1
            if jac_2P != rat_2P:
                violations += 1
            collapse_checks += 1
            jacobian_checks += 1

            # phi-equivariance & negation equivariance
            P_phi = ((w * P[0]) % p, P[1])
            rat_phi = dbl_rational(P_phi, b, p)
            if rat_phi != ((w * rat_2P[0]) % p, rat_2P[1]):
                violations += 1
            P_neg = (P[0], (-P[1]) % p)
            rat_neg = dbl_rational(P_neg, b, p)
            if rat_neg != (rat_2P[0], (-rat_2P[1]) % p):
                violations += 1
            phi_checks += 1

    # Flagship secp256k1
    assert is_probable_prime(secp_p) and is_probable_prime(secp_r)
    assert on_curve(secp_G, 7, secp_p) and ec_mul(secp_r, secp_G, secp_p) is None
    assert (secp_w * secp_w + secp_w + 1) % secp_p == 0
    curves_tested += 1

    secp_scalars = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
                    1234567890123456789, 9876543210987654321,
                    0xDEADBEEFCAFEBABE123456789ABCDEF0, secp_r - 2, secp_r - 1]
    for idx, sc in enumerate(secp_scalars, 1):
        P = ec_mul(sc, secp_G, secp_p)
        tan_2P = ec_add(P, P, secp_p)
        rat_2P = dbl_rational(P, 7, secp_p)
        jac_2P = dbl_jacobian(P, idx * 17 + 3, secp_p)
        if tan_2P != rat_2P or jac_2P != rat_2P or not on_curve(rat_2P, 7, secp_p):
            violations += 1
        P_phi = ((secp_w * P[0]) % secp_p, P[1])
        if dbl_rational(P_phi, 7, secp_p) != ((secp_w * rat_2P[0]) % secp_p, rat_2P[1]):
            violations += 1
        collapse_checks += 1
        jacobian_checks += 1
        phi_checks += 1
        secp_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9386_dbl_collapse.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9386",
        "curves_tested": curves_tested,
        "secp256k1_verified": True,
        "secp256k1_checks": secp_checks,
        "tangent_collapse_checks": collapse_checks,
        "jacobian_equivalence_checks": jacobian_checks,
        "phi_and_neg_checks": phi_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
