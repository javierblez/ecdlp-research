#!/usr/bin/env python3
"""Pure-Python stdlib verifier for PolarAndOkamotoUchiyama (Library #95)."""
import json
import time


def polar_enc(u):
    n = len(u)
    if n == 1:
        return list(u)
    half = n // 2
    u1, u2 = u[:half], u[half:]
    return polar_enc([a ^ b for a, b in zip(u1, u2)]) + polar_enc(u2)


def main():
    t0 = time.perf_counter()

    # 1. Arikan Polar Codes G_2^{\otimes n} involution & linearity for n = 1..6 (up to N = 64)
    polar_checks = 0
    for n in range(1, 7):
        N = 1 << n
        u = [((i * 7 + n * 3) & 1) for i in range(N)]
        v = [((i * 11 + n * 5 + 1) & 1) for i in range(N)]
        assert polar_enc(polar_enc(u)) == u
        assert polar_enc([a ^ b for a, b in zip(u, v)]) == [a ^ b for a, b in zip(polar_enc(u), polar_enc(v))]
        polar_checks += 1

    # BEC Bhattacharyya polarization checks
    for num in range(1, 10):
        Z = num / 10.0
        Zp, Zm = Z * Z, 2 * Z - Z * Z
        assert abs((Zp + Zm) - 2 * Z) < 1e-12
        assert 0.0 <= Zp < Z < Zm <= 1.0
        assert abs((Zm - Zp) - 2 * Z * (1 - Z)) < 1e-12

    # 2. Okamoto-Uchiyama (EUROCRYPT 1998) p^2 * q homomorphic cryptosystem
    p, q = 101, 103
    p2 = p * p
    N = p2 * q
    # Find generator g with g^(p-1) != 1 mod p^2
    g = next(cand for cand in range(2, N) if pow(cand, p - 1, p2) != 1 and (cand % p != 0) and (cand % q != 0))
    h = pow(g, N, N)
    gp = pow(g, p - 1, p2)
    L = lambda x: (x - 1) // p
    Lg_inv = pow(L(gp) % p, p - 2, p)

    def enc(m, r):
        return (pow(g, m, N) * pow(h, r, N)) % N

    def dec(c):
        cp = pow(c % p2, p - 1, p2)
        return (L(cp) * Lg_inv) % p

    ou_checks = 0
    for m1 in [0, 1, 7, 42, 99]:
        for m2 in [0, 3, 19, 58]:
            c1 = enc(m1, 17 + m1)
            c2 = enc(m2, 31 + m2)
            assert dec(c1) == m1
            assert dec((c1 * c2) % N) == (m1 + m2) % p
            assert dec(pow(c1, 5, N)) == (5 * m1) % p
            ou_checks += 1

    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "polar_depths_verified": polar_checks,
        "ou_p": p,
        "ou_homomorphic_checks": ou_checks,
        "elapsed_s": elapsed,
    }))


if __name__ == "__main__":
    main()
