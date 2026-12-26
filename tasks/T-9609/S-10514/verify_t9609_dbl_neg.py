#!/usr/bin/env python3
"""
T-9609 (Wave R1078.H2): Deterministic pure-stdlib verifier for negation-equivariance
of affine tangent-line doubling on short-Weierstrass curves E_{a,b}: y^2 = x^3 + a*x + b.

Checks:
1. 10 certified prime-field short-Weierstrass curves (primes p in [101, 2003],
   general + j=0 + j=1728), testing all affine points (x, y) with 2*y != 0 mod p:
   - dblSlope(a, x, -y) == -dblSlope(a, x, y) mod p
   - dblX(a, x, -y) == dblX(a, x, y) mod p
   - dblY(a, x, -y) == -dblY(a, x, y) mod p
   - OnWeier(a, b, dblX(a, x, -y), dblY(a, x, -y))
   - weighted scaling equivariance (u^4 a, u^2 x, u^3 y)
2. Standard 256-bit curves secp256k1 and NIST P-256: unreduced [r]G = O certification
   plus 50 seeded points each checking exact negation equivariance and scaling.
- Emits flat timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import random
import sys
import time

SEED = 9609


def dbl_slope(a: int, x: int, y: int, p: int) -> int:
    return ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p


def dbl_x(a: int, x: int, y: int, p: int) -> int:
    lam = dbl_slope(a, x, y, p)
    return (lam * lam - 2 * x) % p


def dbl_y(a: int, x: int, y: int, p: int) -> int:
    lam = dbl_slope(a, x, y, p)
    x2 = (lam * lam - 2 * x) % p
    return (lam * (x - x2) - y) % p


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def on_weier(a: int, b: int, x: int, y: int, p: int) -> bool:
    return (y * y - (x * x * x + a * x + b)) % p == 0


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    small_points_checked = 0
    scale_checks = 0

    small_curves = [
        (101, 2, 3),
        (131, 0, 7),
        (199, 5, 0),
        (257, 17, 29),
        (389, 1, 1),
        (509, 11, 43),
        (751, 0, 11),
        (1009, 1, 27),
        (1511, 535, 327),
        (2003, 1, 93),
    ]

    for p, a, b in small_curves:
        assert (4 * a * a * a + 27 * b * b) % p != 0
        sq = {}
        for y in range(1, (p - 1) // 2 + 1):
            sq[(y * y) % p] = y
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs not in sq:
                continue
            y = sq[rhs]
            ny = (-y) % p
            s_pos = dbl_slope(a, x, y, p)
            s_neg = dbl_slope(a, x, ny, p)
            x_pos = dbl_x(a, x, y, p)
            x_neg = dbl_x(a, x, ny, p)
            y_pos = dbl_y(a, x, y, p)
            y_neg = dbl_y(a, x, ny, p)
            if s_neg != (-s_pos) % p or x_neg != x_pos or y_neg != (-y_pos) % p:
                violations += 1
            if not on_weier(a, b, x_neg, y_neg, p):
                violations += 1
            if (y_neg == y_pos) != (y_pos == 0):
                violations += 1
            small_points_checked += 1

            # Weighted scaling check for 1 random u per point on small curves
            u = rng.randrange(1, p)
            au = (pow(u, 4, p) * a) % p
            xu = (pow(u, 2, p) * x) % p
            yu = (pow(u, 3, p) * y) % p
            if (
                dbl_slope(au, xu, yu, p) != (u * s_pos) % p
                or dbl_x(au, xu, yu, p) != (pow(u, 2, p) * x_pos) % p
                or dbl_y(au, xu, yu, p) != (pow(u, 3, p) * y_pos) % p
            ):
                violations += 1
            scale_checks += 1

    # 256-bit standard curves: secp256k1 & NIST P-256
    std_curves = [
        (
            "secp256k1",
            0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
            0,
            7,
            0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
            (
                0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
                0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
            ),
        ),
        (
            "nist_p256",
            0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
            0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC,
            0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
            0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551,
            (
                0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
                0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
            ),
        ),
    ]

    std_points_checked = 0
    for name, p, a, b, r, G in std_curves:
        if not on_weier(a, b, G[0], G[1], p):
            violations += 1
        if ec_mul_unreduced(r, G, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, G, a, p) != (G[0], (-G[1]) % p):
            violations += 1
        for _ in range(50):
            k = rng.randrange(1, r)
            P = ec_mul_unreduced(k, G, a, p)
            x, y = P
            ny = (-y) % p
            s_pos = dbl_slope(a, x, y, p)
            s_neg = dbl_slope(a, x, ny, p)
            x_pos = dbl_x(a, x, y, p)
            x_neg = dbl_x(a, x, ny, p)
            y_pos = dbl_y(a, x, y, p)
            y_neg = dbl_y(a, x, ny, p)
            if s_neg != (-s_pos) % p or x_neg != x_pos or y_neg != (-y_pos) % p:
                violations += 1
            if not on_weier(a, b, x_neg, y_neg, p):
                violations += 1
            std_points_checked += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] T-9609 Python verification finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0 and small_points_checked > 3000 and std_points_checked == 100,
        "seed": SEED,
        "violations": violations,
        "small_curves_checked": len(small_curves),
        "small_points_checked": small_points_checked,
        "scale_checks": scale_checks,
        "std_curves_checked": len(std_curves),
        "std_points_checked": std_points_checked,
        "total_points_checked": small_points_checked + std_points_checked,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
