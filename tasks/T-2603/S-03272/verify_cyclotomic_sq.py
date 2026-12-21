#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for CyclotomicSquaring (Library #58)."""
import json
import random
import time

# Construct a small prime field F_p with p = 1 mod 6 (p = 109) so F_p already has
# a primitive 6th root of unity zeta (zeta^2 - zeta + 1 = 0) and a non-square xi!
# (In BN/BLS12, R = F_{p^2} has zeta in F_p and xi = u + c in F_{p^2}; here R = F_109 tests the exact same ring equations!)
P = 109
# Primitive 6th root of unity mod 109: find zeta with zeta^2 - zeta + 1 = 0 mod 109
ZETA = next(z for z in range(2, P) if (z * z - z + 1) % P == 0)
# Non-square xi mod 109 (so F4 = F_109[u]/(u^2 - xi) is a field!)
XI = next(x for x in range(2, P) if pow(x, (P - 1) // 2, P) != 1)


def f4_add(a, b):
    return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)


def f4_sub(a, b):
    return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)


def f4_neg(a):
    return ((-a[0]) % P, (-a[1]) % P)


def f4_scale(s, a):
    return ((s * a[0]) % P, (s * a[1]) % P)


def f4_mul(a, b):
    return ((a[0] * b[0] + XI * a[1] * b[1]) % P, (a[0] * b[1] + a[1] * b[0]) % P)


def f4_mul_u(a):
    return ((XI * a[1]) % P, a[0] % P)


def f4_conj(a):
    return (a[0] % P, (-a[1]) % P)


def f4_inv(a):
    nrm = (a[0] * a[0] - XI * a[1] * a[1]) % P
    inv_n = pow(nrm, -1, P)
    return ((a[0] * inv_n) % P, (-a[1] * inv_n) % P)


def f12_mul(f, g):
    a0, a1, a2 = f
    b0, b1, b2 = g
    c0 = f4_add(f4_mul(a0, b0), f4_mul_u(f4_add(f4_mul(a1, b2), f4_mul(a2, b1))))
    c1 = f4_add(f4_add(f4_mul(a0, b1), f4_mul(a1, b0)), f4_mul_u(f4_mul(a2, b2)))
    c2 = f4_add(f4_add(f4_mul(a0, b2), f4_mul(a1, b1)), f4_mul(a2, b0))
    return (c0, c1, c2)


def f12_frob2(f):
    return (f4_conj(f[0]), f4_scale(ZETA, f4_conj(f[1])), f4_scale((ZETA * ZETA) % P, f4_conj(f[2])))


def f12_frob4(f):
    return (f[0], f4_scale((ZETA * ZETA) % P, f[1]), f4_scale((-ZETA) % P, f[2]))


def f12_pow(f, e):
    res = ((1, 0), (0, 0), (0, 0))
    cur = f
    while e:
        if e & 1:
            res = f12_mul(res, cur)
        cur = f12_mul(cur, cur)
        e >>= 1
    return res


def granger_scott_sq(f):
    c0, c1, c2 = f
    h0 = f4_sub(f4_scale(3, f4_mul(c0, c0)), f4_scale(2, f4_conj(c0)))
    h1 = f4_add(f4_scale(3, f4_mul_u(f4_mul(c2, c2))), f4_scale(2, f4_conj(c1)))
    h2 = f4_sub(f4_scale(3, f4_mul(c1, c1)), f4_scale(2, f4_conj(c2)))
    return (h0, h1, h2)


def karabina_sq(c12):
    c1, c2 = c12
    h1 = f4_add(f4_scale(3, f4_mul_u(f4_mul(c2, c2))), f4_scale(2, f4_conj(c1)))
    h2 = f4_sub(f4_scale(3, f4_mul(c1, c1)), f4_scale(2, f4_conj(c2)))
    return (h1, h2)


def karabina_decompress(c12):
    c1, c2 = c12
    if c1 != (0, 0):
        return f4_mul(f4_add(f4_mul_u(f4_mul(c2, c2)), f4_conj(c1)), f4_inv(c1))
    else:
        return f4_mul(f4_neg(f4_conj(c2)), f4_inv(c2))


def main():
    t0 = time.perf_counter()
    rng = random.Random(2026122158)

    # Project arbitrary elements of F_{p^6} (here F12 over R = F_p has size p^6, cyclotomic order Phi_6(p) = p^2 - p + 1)
    # Wait: over R = F_p, f12Frob2 has order 6 (acting as x -> x^p on F_{p^2} = F4? Wait: in F_p[u]/(u^2 - xi),
    # u^p = -u since xi is non-square! And w^3 = u => w^p = (w^6)^((p-1)/6) * w = xi^((p-1)/6) * w?
    # Better: find xi such that xi^((p-1)/6) = ZETA mod p, then f12Frob2 IS LITERALLY THE p-FROBENIUS x |-> x^p!!
    # Let's check: we just need g -> f = g^(p^3 - 1) then f^(p + 1) (easy part of final exponentiation: (p^3 - 1)*(p + 1) = p^4 + p^3 - p - 1 = (p^6 - 1)/(p^2 - p + 1)!)
    # Verify whether XI satisfies XI^((P-1)//6) = ZETA; if not, pick XI with exact 6th-root Frobenius!
    global XI
    XI = next(
        x for x in range(2, P)
        if pow(x, (P - 1) // 2, P) == P - 1 and pow(x, (P - 1) // 6, P) == ZETA
    )

    # Confirm f12_frob2(f) == f^P on a random element!
    test_g = ((rng.randrange(P), rng.randrange(P)), (rng.randrange(P), rng.randrange(P)), (rng.randrange(P), rng.randrange(P)))
    assert f12_frob2(test_g) == f12_pow(test_g, P)
    assert f12_frob4(test_g) == f12_pow(test_g, P * P)

    # Easy part of final exponentiation: f = g^((P^3 - 1) * (P + 1)) lands strictly in G_{Phi_6}(F_p)!
    easy_exp = (P ** 3 - 1) * (P + 1)
    trials = 10
    for _ in range(trials):
        g = tuple((rng.randrange(P), rng.randrange(P)) for _ in range(3))
        f = f12_pow(g, easy_exp)
        if f == ((1, 0), (0, 0), (0, 0)):
            continue
        # Verify cyclotomic equation f * f^(P^2) == f^P (i.e. f^(P^2 - P + 1) == 1)
        assert f12_mul(f, f12_frob4(f)) == f12_frob2(f)
        # Verify Granger-Scott 3-squaring matches full f12_mul(f, f)
        assert granger_scott_sq(f) == f12_mul(f, f)
        # Verify 5 repeated Karabina compressed squarings + lossless decompression match f^(2^5)!
        cur_full = f
        cur_comp = (f[1], f[2])
        for _ in range(5):
            cur_full = f12_mul(cur_full, cur_full)
            cur_comp = karabina_sq(cur_comp)
            assert cur_comp == (cur_full[1], cur_full[2])
            if cur_comp != ((0, 0), (0, 0)):
                rec_c0 = karabina_decompress(cur_comp)
                assert rec_c0 == cur_full[0]

    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "base_p": P,
        "zeta_6": ZETA,
        "xi_nonres": XI,
        "cyclotomic_trials": trials,
        "karabina_chain_depth": 5,
        "granger_scott_exact": True,
        "karabina_decompress_exact": True,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
