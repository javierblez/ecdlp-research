#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9345 (ECDLP.R967J0.H1):
Semaev S3 symmetry, elementary-symmetric identity, weight-1 beta-equivariance,
and chord-and-tangent / doubling vanishing across 5 certified prime-order
pseudo-Mersenne j=0 CM curves (k=14..22) plus secp256k1."""

import json
import math
import random
import sys
import time

SEED = 9345

# secp256k1 parameters (certified standard j=0 curve y^2 = x^3 + 7)
SECP_P = (1 << 256) - (1 << 32) - 977
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_cube_root_unity(p: int) -> int:
    # For p = 1 mod 3, find primitive cube root beta with beta^2 + beta + 1 = 0 mod p
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError(f"No cube root of unity mod {p}")


def cornacchia_4p_3(p: int):
    # Solve 4p = L^2 + 3*S^2 for prime p = 1 (mod 3)
    sq = tonelli_shanks(-3 % p, p)
    if sq is None:
        raise RuntimeError(f"-3 not QR mod {p}")
    if sq % 2 == 0:
        sq = p - sq
    a, b = 2 * p, sq
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    s = math.isqrt(rem // 3)
    assert b * b + 3 * s * s == 4 * p
    return b, s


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
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    # Intentionally NO k %= r reduction so [r]G = O is genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, p)
        acc = ec_add(acc, acc, p)
        k >>= 1
    return res


def semaev_s3(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    t1 = ((x1 - x2) ** 2 * (x3 * x3)) % p
    t2 = (2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3) % p
    t3 = ((x1 * x2) ** 2) % p
    t4 = (4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3 - t4) % p


def find_certified_pm_j0_curve(k: int):
    base = 1 << k
    for c in range(1, 5000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        L, S = cornacchia_4p_3(p)
        cand_orders = sorted({
            p + 1 + L,
            p + 1 - L,
            p + 1 + (L + 3 * S) // 2,
            p + 1 - (L + 3 * S) // 2,
            p + 1 + (L - 3 * S) // 2,
            p + 1 - (L - 3 * S) // 2,
        })
        prime_orders = [r for r in cand_orders if is_prime(r) and r != p]
        if not prime_orders:
            continue
        for b in range(1, 64):
            # Find a point with x != 0, y != 0
            P = None
            for x in range(1, 200):
                rhs = (x * x * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            matched = [r for r in prime_orders if ec_mul(r, P, p) is None]
            if len(matched) == 1:
                r = matched[0]
                # Cross-check Hasse bound and prime order (r is prime and P != O)
                assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                assert ec_mul(r - 1, P, p) == ec_neg(P, p)
                beta = find_cube_root_unity(p)
                return {
                    "name": f"pm_k{k}",
                    "k": k,
                    "c": c,
                    "p": p,
                    "b": b,
                    "r": r,
                    "G": P,
                    "beta": beta,
                }
    raise RuntimeError(f"Failed to find certified PM j=0 curve for k={k}")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = [find_certified_pm_j0_curve(k) for k in (14, 16, 18, 20, 22)]
    # Add secp256k1 as 6th certified curve
    assert is_prime(SECP_P) and is_prime(SECP_R)
    assert (SECP_GY * SECP_GY - (SECP_GX ** 3 + 7)) % SECP_P == 0
    assert (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
    assert (SECP_LAM * SECP_LAM + SECP_LAM + 1) % SECP_R == 0
    secp_G = (SECP_GX, SECP_GY)
    assert ec_mul(SECP_R, secp_G, SECP_P) is None
    assert ec_mul(SECP_LAM, secp_G, SECP_P) == ((SECP_BETA * SECP_GX) % SECP_P, SECP_GY)
    curves.append({
        "name": "secp256k1",
        "k": 256,
        "c": (1 << 32) + 977,
        "p": SECP_P,
        "b": 7,
        "r": SECP_R,
        "G": secp_G,
        "beta": SECP_BETA,
    })

    violations = 0
    total_random_triples = 0
    total_perm_checks = 0
    total_equiv_checks = 0
    total_elem_checks = 0
    total_orbit_id_checks = 0
    total_curve_triples = 0
    total_doubling_checks = 0

    for cv in curves:
        p, b, r, G, beta = cv["p"], cv["b"], cv["r"], cv["G"], cv["beta"]
        beta2 = (beta * beta) % p
        if (beta2 + beta + 1) % p != 0:
            violations += 1
        # Verify unreduced [r]G = O
        if ec_mul(r, G, p) is not None:
            violations += 1

        # 1. 50 arbitrary triples in F_p^3: symmetry, elementary-symmetric, beta-equivariance, orbit sum & product
        for _ in range(50):
            x1 = rng.randrange(0, p)
            x2 = rng.randrange(0, p)
            x3 = rng.randrange(0, p)
            total_random_triples += 1

            v = semaev_s3(b, x1, x2, x3, p)
            perms = [
                (x2, x1, x3),
                (x1, x3, x2),
                (x3, x2, x1),
                (x2, x3, x1),
                (x3, x1, x2),
            ]
            for a1, a2, a3 in perms:
                total_perm_checks += 1
                if semaev_s3(b, a1, a2, a3, p) != v:
                    violations += 1

            # Elementary symmetric form: e2^2 - 4*e1*(e3 + b)
            e1 = (x1 + x2 + x3) % p
            e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
            e3 = (x1 * x2 * x3) % p
            v_elem = (e2 * e2 - 4 * e1 * (e3 + b)) % p
            total_elem_checks += 1
            if v_elem != v:
                violations += 1

            # Weight-1 beta and beta^2 equivariance
            v_b1 = semaev_s3(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, p)
            v_b2 = semaev_s3(b, (beta2 * x1) % p, (beta2 * x2) % p, (beta2 * x3) % p, p)
            total_equiv_checks += 2
            if v_b1 != (beta * v) % p:
                violations += 1
            if v_b2 != (beta2 * v) % p:
                violations += 1

            # Diagonal beta-orbit trace = 0 and product = v^3
            total_orbit_id_checks += 2
            if (v + v_b1 + v_b2) % p != 0:
                violations += 1
            if (v * v_b1 * v_b2) % p != pow(v, 3, p):
                violations += 1

        # 2. 50 real addition triples P1 + P2 + P3 = O (distinct points) + 50 doubling triples
        for _ in range(50):
            n1 = rng.randrange(1, r - 1)
            n2 = rng.randrange(1, r - 1)
            while n2 == n1 or (n1 + n2) % r == 0:
                n2 = rng.randrange(1, r - 1)
            n3 = (-n1 - n2) % r
            P1 = ec_mul(n1, G, p)
            P2 = ec_mul(n2, G, p)
            P3 = ec_mul(n3, G, p)
            assert ec_add(ec_add(P1, P2, p), P3, p) is None
            x1, x2, x3 = P1[0], P2[0], P3[0]
            total_curve_triples += 1
            if semaev_s3(b, x1, x2, x3, p) != 0:
                violations += 1
            if semaev_s3(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, p) != 0:
                violations += 1
            if semaev_s3(b, (beta2 * x1) % p, (beta2 * x2) % p, (beta2 * x3) % p, p) != 0:
                violations += 1

            # Doubling triple: P1 + P1 + (-2*P1) = O
            P2d = ec_mul((2 * n1) % r, G, p)
            total_doubling_checks += 1
            xd = P2d[0]
            if semaev_s3(b, x1, x1, xd, p) != 0:
                violations += 1
            diag = (-4 * (pow(x1, 3, p) + b) * xd + pow(x1, 4, p) - 8 * b * x1) % p
            if diag != 0:
                violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9345_s3.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "pm_k_values": "14,16,18,20,22,256",
        "random_triples_checked": total_random_triples,
        "perm_checks_passed": total_perm_checks,
        "elem_symm_checks_passed": total_elem_checks,
        "beta_equiv_checks_passed": total_equiv_checks,
        "orbit_id_checks_passed": total_orbit_id_checks,
        "curve_addition_triples_verified": total_curve_triples,
        "doubling_triples_verified": total_doubling_checks,
        "secp256k1_verified": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
