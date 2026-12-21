#!/usr/bin/env python3
"""Pure-Python stdlib verifier for X25519AndEd448Birational (Library #104)."""
import json
import time


P25519 = (1 << 255) - 19
P448 = (1 << 448) - (1 << 224) - 1


def main():
    t0 = time.perf_counter()

    # 1. RFC 7748 prime identities
    assert P25519 % 8 == 5
    phi448 = 1 << 224
    assert P448 == phi448 * phi448 - phi448 - 1

    # 2. Curve25519 / Ed25519 exact parameters & RFC 7748 basepoint birational equivalence
    A = 486662
    B = (-486664) % P25519
    a_ed = ((A + 2) * pow(B, P25519 - 2, P25519)) % P25519
    d_ed = ((A - 2) * pow(B, P25519 - 2, P25519)) % P25519
    assert a_ed == P25519 - 1
    assert d_ed == ((-121665) * pow(121666, P25519 - 2, P25519)) % P25519

    # Official RFC 8032 Ed25519 basepoint: y = 4/5 mod P25519, x^2 = (y^2 - 1)/(d*y^2 + 1)
    y_base = (4 * pow(5, P25519 - 2, P25519)) % P25519
    x2 = ((y_base * y_base - 1) * pow((d_ed * y_base * y_base + 1) % P25519, P25519 - 2, P25519)) % P25519
    # Square root mod P25519 (p == 5 mod 8)
    sqrt_m1 = pow(2, (P25519 - 1) // 4, P25519)
    assert (sqrt_m1 * sqrt_m1) % P25519 == P25519 - 1
    x_cand = pow(x2, (P25519 + 3) // 8, P25519)
    if (x_cand * x_cand) % P25519 != x2:
        x_cand = (x_cand * sqrt_m1) % P25519
    assert (x_cand * x_cand) % P25519 == x2
    # Check Ed25519 curve equation
    assert (a_ed * x_cand * x_cand + y_base * y_base) % P25519 == (1 + d_ed * x_cand * x_cand * y_base * y_base) % P25519

    # Map Ed25519 basepoint -> Montgomery Curve25519 (must give u = 9!)
    inv_1my = pow((1 - y_base) % P25519, P25519 - 2, P25519)
    u = ((1 + y_base) * inv_1my) % P25519
    v = (u * pow(x_cand, P25519 - 2, P25519)) % P25519
    assert u == 9  # Official RFC 7748 X25519 generator u = 9!!
    assert (B * v * v) % P25519 == (pow(u, 3, P25519) + A * u * u + u) % P25519

    # Map back Montgomery (u, v) -> Ed25519 (x', y') and check exact round-trip!
    x_back = (u * pow(v, P25519 - 2, P25519)) % P25519
    y_back = ((u - 1) * pow((u + 1) % P25519, P25519 - 2, P25519)) % P25519
    assert (x_back, y_back) == (x_cand, y_base)

    # 3. Hamburg Goldilocks-448 Karatsuba 3-mul identity mod P448
    for i in range(10):
        a = (i * 12345678901234567 + 42) % phi448
        b = (i * 98765432109876543 + 17) % phi448
        c = (i * 55555555555555555 + 99) % phi448
        d = (i * 33333333333333333 + 13) % phi448
        lhs = ((a + b * phi448) * (c + d * phi448)) % P448
        ac = a * c
        bd = b * d
        mid = (a + b) * (c + d) - ac
        rhs = (ac + bd + mid * phi448) % P448
        assert lhs == rhs

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "ed25519_to_x25519_basepoint_u": u,
        "roundtrip_exact": True,
        "goldilocks448_karatsuba_10_ok": True,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
