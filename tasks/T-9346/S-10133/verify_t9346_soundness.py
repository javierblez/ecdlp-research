#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9346 (ECDLP.R967J0.H2):
Semaev S3 quadratic factorization, chord soundness & two-root completeness,
tangent doubling soundness, curve closure, and the degenerate equal-point
counterexample across 5 certified PM j=0 curves (k=14..22) plus secp256k1."""

import json
import math
import random
import sys
import time

SEED = 9346

SECP_P = (1 << 256) - (1 << 32) - 977
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8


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
    # Intentionally NO k %= r so [r]G = O is genuinely verified.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, p)
        acc = ec_add(acc, acc, p)
        k >>= 1
    return res


def semaev_s3_mod(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    t1 = ((x1 - x2) ** 2 * (x3 * x3)) % p
    t2 = (2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3) % p
    t3 = ((x1 * x2) ** 2) % p
    t4 = (4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3 - t4) % p


def semaev_s3_int(b: int, x1: int, x2: int, x3: int) -> int:
    return (
        (x1 - x2) ** 2 * x3 ** 2
        - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3
        + (x1 * x2) ** 2
        - 4 * b * (x1 + x2)
    )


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
                return {"name": f"pm_k{k}", "k": k, "p": p, "b": b, "r": r, "G": P}
    raise RuntimeError(f"Failed for k={k}")


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = [find_certified_pm_j0_curve(k) for k in (14, 16, 18, 20, 22)]
    secp_G = (SECP_GX, SECP_GY)
    assert is_prime(SECP_P) and is_prime(SECP_R)
    assert (SECP_GY * SECP_GY - (SECP_GX ** 3 + 7)) % SECP_P == 0
    assert ec_mul(SECP_R, secp_G, SECP_P) is None
    curves.append({"name": "secp256k1", "k": 256, "p": SECP_P, "b": 7, "r": SECP_R, "G": secp_G})

    violations = 0
    chord_checks = 0
    diff_checks = 0
    factorization_checks = 0
    completeness_nonroot_checks = 0
    tangent_checks = 0
    closure_checks = 0

    for cv in curves:
        p, b, r, G = cv["p"], cv["b"], cv["r"], cv["G"]
        if ec_mul(r, G, p) is not None:
            violations += 1

        # 50 chord pairs (distinct x) + 50 tangent doublings
        for _ in range(50):
            n1 = rng.randrange(1, r - 1)
            n2 = rng.randrange(1, r - 1)
            while n2 == n1 or (n1 + n2) % r == 0:
                n2 = rng.randrange(1, r - 1)
            P1 = ec_mul(n1, G, p)
            P2 = ec_mul(n2, G, p)
            x1, y1 = P1
            x2, y2 = P2
            assert x1 != x2

            # Chord sum P1 + P2
            Psum = ec_add(P1, P2, p)
            Pdiff = ec_add(P1, ec_neg(P2, p), p)
            xs, ys = Psum
            xd, yd = Pdiff

            # Curve closure checks
            closure_checks += 2
            if (ys * ys - (pow(xs, 3, p) + b)) % p != 0:
                violations += 1
            if (yd * yd - (pow(xd, 3, p) + b)) % p != 0:
                violations += 1

            # S3 vanishes at both x(P1+P2) and x(P1-P2)
            chord_checks += 1
            if semaev_s3_mod(b, x1, x2, xs, p) != 0:
                violations += 1
            diff_checks += 1
            if semaev_s3_mod(b, x1, x2, xd, p) != 0:
                violations += 1

            # Quadratic factorization & completeness check at a random x_rand
            x_rand = rng.randrange(0, p)
            D2 = pow(x1 - x2, 2, p)
            A = ((x1 + x2) * x1 * x2 + 2 * b) % p
            lhs = (D2 * semaev_s3_mod(b, x1, x2, x_rand, p)) % p
            f1 = (D2 * x_rand - (A - 2 * y1 * y2)) % p
            f2 = (D2 * x_rand - (A + 2 * y1 * y2)) % p
            rhs = (f1 * f2) % p
            factorization_checks += 1
            if lhs != rhs:
                violations += 1
            completeness_nonroot_checks += 1
            is_zero = semaev_s3_mod(b, x1, x2, x_rand, p) == 0
            if is_zero != (x_rand in (xs, xd)):
                violations += 1

            # Tangent doubling [2]P1
            P2x = ec_add(P1, P1, p)
            x2p, y2p = P2x
            tangent_checks += 1
            if semaev_s3_mod(b, x1, x1, x2p, p) != 0:
                violations += 1
            closure_checks += 1
            if (y2p * y2p - (pow(x2p, 3, p) + b)) % p != 0:
                violations += 1

    # Verify degenerate equal-point counterexample over Z/Q:
    # (b, x1, y1, x2, y2, lam, x3) = (3, 1, 2, 1, 2, 0, -2)
    b_ce, x1_ce, y1_ce, x2_ce, y2_ce, lam_ce, x3_ce = 3, 1, 2, 1, 2, 0, -2
    assert y1_ce ** 2 == x1_ce ** 3 + b_ce
    assert y2_ce ** 2 == x2_ce ** 3 + b_ce
    assert lam_ce * (x2_ce - x1_ce) == y2_ce - y1_ce
    assert x3_ce == lam_ce ** 2 - x1_ce - x2_ce
    s3_ce = semaev_s3_int(b_ce, x1_ce, x2_ce, x3_ce)
    if s3_ce != 9:
        violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9346_soundness.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "chord_sum_checks": chord_checks,
        "chord_diff_checks": diff_checks,
        "quadratic_factorization_checks": factorization_checks,
        "completeness_checks": completeness_nonroot_checks,
        "tangent_doubling_checks": tangent_checks,
        "curve_closure_checks": closure_checks,
        "degenerate_counterexample_s3": s3_ce,
        "secp256k1_verified": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
