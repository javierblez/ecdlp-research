#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9354 (ECDLP.R968J0.H2):
phi-equivariance and full G_6 = <phi, [-1]> equivariance of the Velu 3-isogeny
iota_3 : E_b -> E_{-27b}, its dual dual3 : E_{-27b} -> E_b, and the cycle
dual3 o iota_3 = [3] across 6 certified j=0 CM curves including secp256k1.
"""

import json
import sys
import time


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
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
    assert p % 3 == 1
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


def velu3(P, b: int, p: int):
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    X = ((x3 + 4 * b) * pow(x2, -1, p)) % p
    Y = (y * (x3 - 8 * b) * pow(x3, -1, p)) % p
    return (X, Y)


def dual3(Q, b: int, p: int):
    if Q is None:
        return None
    X, Y = Q
    if X % p == 0:
        return None
    X2 = (X * X) % p
    X3 = (X2 * X) % p
    x = ((X3 - 108 * b) * pow((9 * X2) % p, -1, p)) % p
    y = (Y * (X3 + 216 * b) * pow((27 * X3) % p, -1, p)) % p
    return (x, y)


def count_order_bruteforce(p: int, b: int) -> int:
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_point(p: int, b: int, x_start: int = 1):
    for x in range(x_start, x_start + 10000):
        x_m = x % p
        if x_m == 0:
            continue
        rhs = (x_m * x_m * x_m + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            return (x_m, y)
    raise RuntimeError("no point found")


def main():
    t0 = time.perf_counter()

    # 5 small/medium certified j=0 curves with p = 1 mod 3 + secp256k1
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
    dual_phi_checks = 0
    cycle_checks = 0
    kernel_checks = 0
    violations = 0

    for name, p, b in small_specs:
        assert is_probable_prime(p) and p % 3 == 1
        w = find_cube_root_of_unity(p)
        order = count_order_bruteforce(p, b)
        P0 = find_point(p, b, 1)
        assert on_curve(P0, b, p)
        if ec_mul(order, P0, p) is not None:
            violations += 1
        curves_tested += 1

        # Check kernel invariance when b is a QR mod p
        sb = mod_sqrt(b, p)
        if sb is not None:
            for yk in (sb, (-sb) % p):
                K = (0, yk)
                if not on_curve(K, b, p):
                    violations += 1
                phiK = ((w * K[0]) % p, K[1])
                if phiK != K or velu3(K, b, p) is not None:
                    violations += 1
                if ec_mul(3, K, p) is not None:
                    violations += 1
                kernel_checks += 1

        # Test 50 deterministic multiples of P0 across all 6 elements of G_6
        for m in range(1, 51):
            P = ec_mul(m, P0, p)
            if P is None or P[0] == 0:
                continue
            x, y = P
            img = velu3(P, b, p)
            if not on_curve(img, (-27 * b) % p, p):
                violations += 1

            for k in range(3):
                wk = pow(w, k, p)
                for s in (1, -1):
                    Pg = ((wk * x) % p, (s * y) % p)
                    img_g = velu3(Pg, b, p)
                    exp_g = ((wk * img[0]) % p, (s * img[1]) % p)
                    if img_g != exp_g:
                        violations += 1
                    g6_checks += 1

            # Dual 3-isogeny phi-equivariance & cycle [3]P commutativity
            if img is not None and img[0] != 0:
                d_img = dual3(img, b, p)
                if d_img != ec_mul(3, P, p):
                    violations += 1
                img_phi = ((w * img[0]) % p, img[1])
                d_img_phi = dual3(img_phi, b, p)
                exp_d_phi = ((w * d_img[0]) % p, d_img[1])
                if d_img_phi != exp_d_phi:
                    violations += 1
                dual_phi_checks += 1

                P_phi = ((w * x) % p, y)
                lhs = dual3(velu3(P_phi, b, p), b, p)
                rhs = ((w * d_img[0]) % p, d_img[1])
                if lhs != rhs or lhs != ec_mul(3, P_phi, p):
                    violations += 1
                cycle_checks += 1

    # Flagship secp256k1 curve
    assert is_probable_prime(secp_p) and is_probable_prime(secp_r)
    assert (secp_w * secp_w + secp_w + 1) % secp_p == 0
    assert (secp_lam * secp_lam + secp_lam + 1) % secp_r == 0
    assert on_curve(secp_G, 7, secp_p)
    assert ec_mul(secp_r, secp_G, secp_p) is None
    assert ec_mul(secp_lam, secp_G, secp_p) == ((secp_w * secp_G[0]) % secp_p, secp_G[1])
    curves_tested += 1

    secp_scalars = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
                    1234567890123456789, 9876543210987654321,
                    0xDEADBEEFCAFEBABE123456789ABCDEF0,
                    secp_lam, secp_r - 1]
    secp_checks = 0
    for sc in secp_scalars:
        P = ec_mul(sc, secp_G, secp_p)
        x, y = P
        img = velu3(P, 7, secp_p)
        if not on_curve(img, (-27 * 7) % secp_p, secp_p):
            violations += 1
        for k in range(3):
            wk = pow(secp_w, k, secp_p)
            for s in (1, -1):
                Pg = ((wk * x) % secp_p, (s * y) % secp_p)
                if velu3(Pg, 7, secp_p) != ((wk * img[0]) % secp_p, (s * img[1]) % secp_p):
                    violations += 1
                g6_checks += 1
                secp_checks += 1
        d_img = dual3(img, 7, secp_p)
        if d_img != ec_mul(3, P, secp_p):
            violations += 1
        P_phi = ((secp_w * x) % secp_p, y)
        lhs = dual3(velu3(P_phi, 7, secp_p), 7, secp_p)
        rhs = ((secp_w * d_img[0]) % secp_p, d_img[1])
        if lhs != rhs or lhs != ec_mul(3, P_phi, secp_p):
            violations += 1
        dual_phi_checks += 1
        cycle_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9354_phi_equiv.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9354",
        "curves_tested": curves_tested,
        "secp256k1_verified": True,
        "secp256k1_g6_checks": secp_checks,
        "total_g6_equivariance_checks": g6_checks,
        "dual_phi_equivariance_checks": dual_phi_checks,
        "cycle_commutativity_checks": cycle_checks,
        "kernel_invariance_checks": kernel_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
