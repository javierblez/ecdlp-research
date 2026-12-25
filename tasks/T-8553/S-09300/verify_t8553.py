#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8553:
Order-3 endomorphism phi(x, y) = (beta*x, y) combined with Crandall/Solinas
modular reduction p = 2^k - c on secp256k1 and three smaller j = 0 pseudo-Mersenne curves.
"""

import json
import random


def crandall_fold(k: int, c: int, t: int) -> int:
    mask = (1 << k) - 1
    return (t & mask) + c * (t >> k)


def crandall_reduce(k: int, c: int, t: int) -> int:
    p = (1 << k) - c
    # Two Crandall folds + conditional subtraction canonicalization
    u = crandall_fold(k, c, crandall_fold(k, c, t))
    while u >= p:
        u -= p
    while u < 0:
        u += p
    return u


def phi_crandall(k: int, c: int, beta: int, P):
    if P is None:
        return None
    x, y = P
    return (crandall_reduce(k, c, beta * x), crandall_reduce(k, c, y))


def on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return 0 <= x < p and 0 <= y < p and (y * y - (x * x * x + b)) % p == 0


def ec_add(P, Q, k: int, c: int):
    p = (1 << k) - c
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = crandall_reduce(k, c, 3 * crandall_reduce(k, c, x1 * x1))
        lam = crandall_reduce(k, c, num * pow((2 * y1) % p, -1, p))
    else:
        lam = crandall_reduce(k, c, ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p))
    x3 = crandall_reduce(k, c, crandall_reduce(k, c, lam * lam) - x1 - x2)
    y3 = crandall_reduce(k, c, crandall_reduce(k, c, lam * ((x1 - x3) % p)) - y1)
    return (x3, y3)


def ec_mul_unreduced(s: int, P, k: int, c: int):
    R = None
    Q = P
    while s > 0:
        if s & 1:
            R = ec_add(R, Q, k, c)
        Q = ec_add(Q, Q, k, c)
        s >>= 1
    return R


def find_beta(p: int) -> int:
    exp = (p - 1) // 3
    g = 2
    while True:
        cand = pow(g, exp, p)
        if cand != 1 and (cand * cand + cand + 1) % p == 0:
            return cand
        g += 1


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # Certified j = 0 pseudo-Mersenne curves p = 2^k - c (p = 1 mod 3)
    # 1. secp256k1: k=256, c=2^32+977, b=7
    # 2. k=16, c=15 -> p = 65521 (prime, 1 mod 3), b=7
    # 3. k=20, c=3  -> p = 1048573 (check prime: 1048573 = 1 mod 3? 1048576-3 = 1 mod 3)
    # Let's include secp256k1 and two verified small pseudo-Mersenne primes p=2^16-15=65521, p=2^18-5=262139? (262144-5=262139=2 mod 3; 2^18-17=262127=2 mod 3; 2^19-1=524287=1 mod 3!)
    p_secp = (1 << 256) - ((1 << 32) + 977)
    n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    G_secp = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    curves = [
        ("secp256k1", 256, (1 << 32) + 977, 7, G_secp),
        ("pm16", 16, 15, 7, (1, 20096)),   # 1^3+7=8; sqrt(8) mod 65521 computed dynamically below
        ("pm19", 19, 1, 7, None),          # Mersenne prime 2^19 - 1 = 524287 = 1 mod 3
    ]

    total_pairs_checked = 0
    total_hom_passed = 0
    total_dbl_passed = 0
    total_order3_passed = 0
    total_bounds_passed = 0
    total_fold_congr_passed = 0

    # Certify secp256k1 unreduced [n]G = O
    if ec_mul_unreduced(n_secp, G_secp, 256, (1 << 32) + 977) is not None:
        violations += 1

    for name, k, c, b, G in curves:
        p = (1 << k) - c
        if p % 3 != 1:
            violations += 1
        beta = find_beta(p)
        if pow(beta, 3, p) != 1 or beta == 1:
            violations += 1

        if G is None or not on_curve(G, b, p):
            # Find deterministic generator point on y^2 = x^3 + b mod p
            G = None
            for x in range(1, 500):
                rhs = (pow(x, 3, p) + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    if p % 4 == 3:
                        y = pow(rhs, (p + 1) // 4, p)
                    else:
                        # Tonelli-Shanks
                        q, s = p - 1, 0
                        while q % 2 == 0:
                            q //= 2
                            s += 1
                        z = 2
                        while pow(z, (p - 1) // 2, p) != p - 1:
                            z += 1
                        m, cc, tt, rr = s, pow(z, q, p), pow(rhs, q, p), pow(rhs, (q + 1) // 2, p)
                        while tt != 1:
                            i, tmp = 1, (tt * tt) % p
                            while tmp != 1:
                                tmp = (tmp * tmp) % p
                                i += 1
                            bb = pow(cc, 1 << (m - i - 1), p)
                            m, cc, tt, rr = i, (bb * bb) % p, (tt * bb * bb) % p, (rr * bb) % p
                        y = rr
                    G = (x, y)
                    break
        if G is None or not on_curve(G, b, p):
            violations += 1
            continue

        # Generate 80 random points per curve
        pts = []
        for _ in range(80):
            sc = rng.randrange(1, 1 << min(k - 2, 40))
            pts.append(ec_mul_unreduced(sc, G, k, c))

        for i in range(80):
            P = pts[i]
            Q = pts[(i + 17) % 80]
            total_pairs_checked += 1

            # Check Crandall fold congruence and canonical bounds on beta * P.x
            raw = beta * P[0]
            f1 = crandall_fold(k, c, raw)
            f2 = crandall_fold(k, c, f1)
            red = crandall_reduce(k, c, raw)
            if (f1 - raw) % p == 0 and (f2 - raw) % p == 0 and red == raw % p:
                total_fold_congr_passed += 1
            else:
                violations += 1

            pP = phi_crandall(k, c, beta, P)
            pQ = phi_crandall(k, c, beta, Q)
            if (
                0 <= pP[0] < p
                and 0 <= pP[1] < p
                and on_curve(pP, b, p)
                and on_curve(pQ, b, p)
            ):
                total_bounds_passed += 1
            else:
                violations += 1

            # Order-3 periodicity
            p3P = phi_crandall(k, c, beta, phi_crandall(k, c, beta, pP))
            if p3P == P:
                total_order3_passed += 1
            else:
                violations += 1

            # Homomorphism phi(P + Q) == phi(P) + phi(Q)
            lhs = phi_crandall(k, c, beta, ec_add(P, Q, k, c))
            rhs = ec_add(pP, pQ, k, c)
            if lhs == rhs:
                total_hom_passed += 1
            else:
                violations += 1

            # Doubling homomorphism phi([2]P) == [2]phi(P)
            lhs_d = phi_crandall(k, c, beta, ec_add(P, P, k, c))
            rhs_d = ec_add(pP, pP, k, c)
            if lhs_d == rhs_d:
                total_dbl_passed += 1
            else:
                violations += 1

    result = {
        "task_id": "T-8553",
        "curves_tested": len(curves),
        "total_pairs_checked": total_pairs_checked,
        "total_fold_congr_passed": total_fold_congr_passed,
        "total_bounds_passed": total_bounds_passed,
        "total_order3_passed": total_order3_passed,
        "total_hom_passed": total_hom_passed,
        "total_dbl_passed": total_dbl_passed,
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
