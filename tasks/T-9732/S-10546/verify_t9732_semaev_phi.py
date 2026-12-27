#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9732 (Wave R984 Step 2).

Certifies strict CM phi-homogeneity S_3(b; beta*x1, beta*x2, beta*x3) = beta*S_3(b; x1, x2, x3),
phi^2 homogeneity, orbit trace zero, orbit norm cube, vanishing-set invariance, and universal
CM-orbit collinearity S_3(b; x, beta*x, beta^2*x) = 0 across secp256k1 and 5 certified
prime-order j = 0 CM curves over F_p (p = 1 mod 3). Pure stdlib, fixed SEED = 9732.
"""
import json
import random
import sys
import time

SEED = 9732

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


def find_cube_root_of_unity(p: int) -> int:
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    for g in range(2, p):
        b = pow(g, exp, p)
        if b != 1:
            assert (b * b + b + 1) % p == 0
            return b
    raise RuntimeError("No primitive cube root")


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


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
        y = sqrt_mod((pow(x, 3, p) + b) % p, p)
        if y is not None and y != 0:
            return (x, y)


def semaev_s3(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    t1 = ((x1 - x2) ** 2 * (x3 * x3)) % p
    t2 = (2 * (((x1 + x2) * x1 * x2 + 2 * b) % p) * x3) % p
    t3 = ((x1 * x2) ** 2) % p
    t4 = (4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3 - t4) % p


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    order_checks = 0
    phi_homog_checks = 0
    orbit_algebra_checks = 0
    vanishing_invar_checks = 0

    for name, p, b, r in CURVES:
        if not (is_prime(p) and is_prime(r) and (p - 1) % 3 == 0):
            violations += 1
            continue
        beta = find_cube_root_of_unity(p)
        beta2 = (beta * beta) % p

        G = sample_point(rng, p, b)
        if ec_mul(r, G, p) is not None:
            violations += 1
        order_checks += 1

        # Random triple homogeneity, phi^2, trace=0, norm=cube, and orbit-vanishing
        for _ in range(50):
            x1 = rng.randrange(0, p)
            x2 = rng.randrange(0, p)
            x3 = rng.randrange(0, p)
            s0 = semaev_s3(b, x1, x2, x3, p)
            s1 = semaev_s3(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, p)
            s2 = semaev_s3(b, (beta2 * x1) % p, (beta2 * x2) % p, (beta2 * x3) % p, p)
            if s1 != (beta * s0) % p or s2 != (beta2 * s0) % p:
                violations += 1
            phi_homog_checks += 2

            if (s0 + s1 + s2) % p != 0:
                violations += 1
            if (s0 * s1 * s2) % p != pow(s0, 3, p):
                violations += 1
            if semaev_s3(b, x1, (beta * x1) % p, (beta2 * x1) % p, p) != 0:
                violations += 1
            orbit_algebra_checks += 3

        # Collinear triples P + Q + R = O and their phi/phi^2 images all vanish
        for _ in range(30):
            P = sample_point(rng, p, b)
            Q = sample_point(rng, p, b)
            while Q[0] == P[0]:
                Q = sample_point(rng, p, b)
            S = ec_add(P, Q, p)
            x1, x2, x3 = P[0], Q[0], S[0]
            if semaev_s3(b, x1, x2, x3, p) != 0:
                violations += 1
            if semaev_s3(b, (beta * x1) % p, (beta * x2) % p, (beta * x3) % p, p) != 0:
                violations += 1
            if semaev_s3(b, (beta2 * x1) % p, (beta2 * x2) % p, (beta2 * x3) % p, p) != 0:
                violations += 1
            vanishing_invar_checks += 3

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9732_semaev_phi] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "curve_order_checks": order_checks,
        "phi_homog_checks": phi_homog_checks,
        "orbit_algebra_checks": orbit_algebra_checks,
        "vanishing_invar_checks": vanishing_invar_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
