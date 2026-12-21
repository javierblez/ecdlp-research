#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Anemoi (CRYPTO 2023) & Griffin (CRYPTO 2023) AO Permutations."""
import json
import math
import time

# Prime field F_101 (p - 1 = 100, gcd(3, 100) = 1 so alpha = 3 is invertible!)
P = 101
ALPHA = 3
ALPHA_INV = pow(ALPHA, -1, P - 1)  # 67: x -> x^67 is exact inverse of x -> x^3 in F_101!
assert (ALPHA * ALPHA_INV) % (P - 1) == 1


def E_fwd(z):
    return pow(z % P, ALPHA, P)


def E_inv(z):
    return pow(z % P, ALPHA_INV, P)


def main():
    t0 = time.perf_counter()

    # Verify E_fwd and E_inv are exact mutual inverses on ALL 101 elements of F_101
    for z in range(P):
        assert E_fwd(E_inv(z)) == z
        assert E_inv(E_fwd(z)) == z

    # 1. Anemoi Open/Closed Flystel CCZ Equivalence & Bijection over F_101
    beta, gamma, delta = 7, 13, 29

    def open_flystel(x, y):
        u = (x - beta * y * y - gamma) % P
        y2 = (y - E_inv(u)) % P
        x2 = (u + beta * y2 * y2 + delta) % P
        return (x2, y2)

    def open_flystel_inv(x2, y2):
        u = (x2 - beta * y2 * y2 - delta) % P
        y = (y2 + E_inv(u)) % P
        x = (u + beta * y * y + gamma) % P
        return (x, y)

    flystel_checks = 0
    for x in range(0, P, 5):
        for y in range(0, P, 5):
            x2, y2 = open_flystel(x, y)
            assert open_flystel_inv(x2, y2) == (x, y)
            # Low-degree Closed-Flystel SNARK constraints!
            e_diff = E_fwd(y - y2)
            assert x == (e_diff + beta * y * y + gamma) % P
            assert x2 == (e_diff + beta * y2 * y2 + delta) % P
            flystel_checks += 1

    # 2. Anemoi Unimodular 2x2 MDS Matrix Invertibility (det = 1)
    g = 7
    for x in range(10):
        for y in range(10):
            u = (x + g * y) % P
            v = (g * x + (g * g + 1) * y) % P
            rx = ((g * g + 1) * u - g * v) % P
            ry = (-g * u + v) % P
            assert (rx, ry) == (x, y)

    # 3. Griffin Horst Layer Bijection over F_101
    # Choose alpha_g = 2, beta_g = 3 => disc = 4 - 12 = -8 == 93 mod 101; check Legendre(93/101) == -1!
    alpha_g, beta_g = 2, 3
    disc = (alpha_g * alpha_g - 4 * beta_g) % P
    assert pow(disc, (P - 1) // 2, P) == P - 1  # confirmed non-square!
    for L in range(P):
        assert (L * L + alpha_g * L + beta_g) % P != 0

    g0, g1, g2 = 5, 11, 17
    griffin_checks = 0
    for i in range(30):
        x0, x1, x2 = (7 * i + 1) % P, (13 * i + 2) % P, (19 * i + 3) % P
        y0 = E_inv(x0)
        y1 = E_fwd(x1)
        L = (g0 * y0 + g1 * y1 + g2) % P
        q_val = (L * L + alpha_g * L + beta_g) % P
        y2 = (x2 * q_val) % P
        # Inverse recovery
        rx0 = E_fwd(y0)
        rx1 = E_inv(y1)
        rx2 = (y2 * pow(q_val, -1, P)) % P
        assert (rx0, rx1, rx2) == (x0, x1, x2)
        # Low-degree SNARK verification check
        assert E_fwd(y0) == x0 and y1 == E_fwd(x1) and y2 == (x2 * q_val) % P
        griffin_checks += 1

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "field_p": P,
        "anemoi_flystel_ccz_checks": flystel_checks,
        "griffin_horst_checks": griffin_checks,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
