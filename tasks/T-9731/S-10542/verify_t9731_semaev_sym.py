#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9731 (Wave R984 Step 1).

Certifies full S_3 symmetry (all 6 permutations), elementary-symmetric normal form
e2^2 - 4*e1*(e3+b), weight-8 sextic-scaling homogeneity, diagonal collapse to
-psi_3(x) = -(3*x^4 + 12*b*x), and vanishing on collinear affine triples
P + Q + R = O across secp256k1 and 5 certified prime-order j = 0 CM curves.
Pure stdlib, fixed SEED = 9731.
"""
import itertools
import json
import random
import sys
import time

SEED = 9731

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


def semaev_elem(b: int, x1: int, x2: int, x3: int, p: int) -> int:
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = (x1 * x2 * x3) % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    order_checks = 0
    s3_perm_checks = 0
    elem_scale_diag_checks = 0
    collinear_vanish_checks = 0

    for name, p, b, r in CURVES:
        if not (is_prime(p) and is_prime(r)):
            violations += 1
            continue
        G = sample_point(rng, p, b)
        if ec_mul(r, G, p) is not None:
            violations += 1
        order_checks += 1

        for _ in range(40):
            x1 = rng.randrange(0, p)
            x2 = rng.randrange(0, p)
            x3 = rng.randrange(0, p)
            u = rng.randrange(1, p)
            base = semaev_s3(b, x1, x2, x3, p)
            for a1, a2, a3 in itertools.permutations((x1, x2, x3)):
                if semaev_s3(b, a1, a2, a3, p) != base:
                    violations += 1
                s3_perm_checks += 1
            if semaev_elem(b, x1, x2, x3, p) != base:
                violations += 1
            u2 = (u * u) % p
            u6 = pow(u, 6, p)
            u8 = pow(u, 8, p)
            if semaev_s3((u6 * b) % p, (u2 * x1) % p, (u2 * x2) % p, (u2 * x3) % p, p) != (u8 * base) % p:
                violations += 1
            if semaev_s3(b, x1, x1, x1, p) != (-(3 * pow(x1, 4, p) + 12 * b * x1)) % p:
                violations += 1
            elem_scale_diag_checks += 3

        # Collinear triples P + Q + R = O on E_b => S_3 vanishes across all 6 permutations
        for _ in range(25):
            P = sample_point(rng, p, b)
            Q = sample_point(rng, p, b)
            while Q[0] == P[0]:
                Q = sample_point(rng, p, b)
            S = ec_add(P, Q, p)
            R = (S[0], (-S[1]) % p)
            if ec_add(ec_add(P, Q, p), R, p) is not None:
                violations += 1
            for a1, a2, a3 in itertools.permutations((P[0], Q[0], R[0])):
                if semaev_s3(b, a1, a2, a3, p) != 0:
                    violations += 1
                collinear_vanish_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9731_semaev_sym] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "curve_order_checks": order_checks,
        "s3_perm_checks": s3_perm_checks,
        "elem_scale_diag_checks": elem_scale_diag_checks,
        "collinear_vanish_checks": collinear_vanish_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
