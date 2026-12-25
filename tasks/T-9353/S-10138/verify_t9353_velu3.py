#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9353 (ECDLP.R968J0.H1):
Velu 3-isogeny soundness E_b -> E_{-27b}, group homomorphism, phi-equivariance,
and exact dual composition dual3(velu3(P)) = [3]P across 5 certified prime-order
pseudo-Mersenne j=0 curves (k=14..22) plus secp256k1."""

import json
import math
import random
import sys
import time

SEED = 9353

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE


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
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError(f"No cube root mod {p}")


def cornacchia_4p_3(p: int):
    sq = tonelli_shanks(-3 % p, p)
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
    # Intentionally NO k %= r so [r]G = O is genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, p)
        acc = ec_add(acc, acc, p)
        k >>= 1
    return res


def velu3(P, b: int, p: int):
    if P is None:
        return None
    x, y = P
    if x == 0:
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
    if X == 0:
        return None
    X2 = (X * X) % p
    X3 = (X2 * X) % p
    x = ((X3 - 108 * b) * pow((9 * X2) % p, -1, p)) % p
    y = (Y * (X3 + 216 * b) * pow((27 * X3) % p, -1, p)) % p
    return (x, y)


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
                assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                assert ec_mul(r - 1, P, p) == ec_neg(P, p)
                return {
                    "name": f"pm_k{k}",
                    "k": k,
                    "p": p,
                    "b": b,
                    "r": r,
                    "G": P,
                    "beta": find_cube_root_unity(p),
                }
    raise RuntimeError(f"Failed for k={k}")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = [find_certified_pm_j0_curve(k) for k in (14, 16, 18, 20, 22)]
    secp_G = (SECP_GX, SECP_GY)
    assert is_prime(SECP_P) and is_prime(SECP_R)
    assert (SECP_GY * SECP_GY - (SECP_GX ** 3 + 7)) % SECP_P == 0
    assert (SECP_BETA * SECP_BETA + SECP_BETA + 1) % SECP_P == 0
    assert ec_mul(SECP_R, secp_G, SECP_P) is None
    curves.append({
        "name": "secp256k1",
        "k": 256,
        "p": SECP_P,
        "b": 7,
        "r": SECP_R,
        "G": secp_G,
        "beta": SECP_BETA,
    })

    violations = 0
    curve_soundness_checks = 0
    homomorphism_checks = 0
    phi_equiv_checks = 0
    dual_eq_3_checks = 0
    dlog_transfer_checks = 0

    for cv in curves:
        p, b, r, G, beta = cv["p"], cv["b"], cv["r"], cv["G"], cv["beta"]
        b_prime = (-27 * b) % p
        if ec_mul(r, G, p) is not None:
            violations += 1
        Gp = velu3(G, b, p)
        if Gp is None or (Gp[1] ** 2 - (Gp[0] ** 3 + b_prime)) % p != 0:
            violations += 1
        if ec_mul(r, Gp, p) is not None:
            violations += 1

        for _ in range(50):
            n1 = rng.randrange(1, r)
            n2 = rng.randrange(1, r)
            P1 = ec_mul(n1, G, p)
            P2 = ec_mul(n2, G, p)
            Q1 = velu3(P1, b, p)
            Q2 = velu3(P2, b, p)

            # 1. Soundness on E_{-27b}
            curve_soundness_checks += 1
            if Q1 is None or (Q1[1] ** 2 - (Q1[0] ** 3 + b_prime)) % p != 0:
                violations += 1

            # 2. Homomorphism velu3(P1 + P2) == velu3(P1) + velu3(P2)
            homomorphism_checks += 1
            if velu3(ec_add(P1, P2, p), b, p) != ec_add(Q1, Q2, p):
                violations += 1

            # 3. CM phi-equivariance: velu3(beta*x, y) == (beta*X, Y)
            phi_equiv_checks += 1
            phi_P1 = ((beta * P1[0]) % p, P1[1])
            phi_Q1 = ((beta * Q1[0]) % p, Q1[1])
            if velu3(phi_P1, b, p) != phi_Q1:
                violations += 1

            # 4. Exact dual composition: dual3(velu3(P1)) == [3]P1
            dual_eq_3_checks += 1
            P1_back = dual3(Q1, b, p)
            P1_triple = ec_mul(3, P1, p)
            if P1_back != P1_triple:
                violations += 1

            # 5. DLOG transfer: velu3([n1]G) == [n1]velu3(G)
            dlog_transfer_checks += 1
            if Q1 != ec_mul(n1, Gp, p):
                violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9353_velu3.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "curve_soundness_checks": curve_soundness_checks,
        "homomorphism_checks": homomorphism_checks,
        "phi_equiv_checks": phi_equiv_checks,
        "dual_comp_eq_3_checks": dual_eq_3_checks,
        "dlog_transfer_checks": dlog_transfer_checks,
        "secp256k1_verified": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
