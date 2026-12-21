#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Goldwasser-Micali QR-HE, Blum-Blum-Shub, & Solovay-Strassen."""
import json
import math
import time


def jacobi(a, n):
    a %= n
    res = 1
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


def main():
    t0 = time.perf_counter()

    # 1. Live Goldwasser-Micali QR XOR-Homomorphic Encryption on Blum integer N = p * q = 103 * 107 = 11021
    p, q = 103, 107  # both == 3 mod 4!
    N = p * q
    # Find pseudosquare z: non-square mod p AND non-square mod q (so Jacobi(z/N) == +1!)
    z = None
    for cand in range(2, N):
        if pow(cand, (p - 1) // 2, p) == p - 1 and pow(cand, (q - 1) // 2, q) == q - 1:
            assert jacobi(cand, N) == 1
            z = cand
            break
    assert z is not None

    def gm_enc(m, r):
        assert math.gcd(r, N) == 1
        return (z * r * r) % N if m else (r * r) % N

    def gm_dec(c):
        is_sq_p = pow(c, (p - 1) // 2, p) == 1
        is_sq_q = pow(c, (q - 1) // 2, q) == 1
        assert is_sq_p == is_sq_q
        return 0 if is_sq_p else 1

    gm_checks = 0
    for m1 in (0, 1):
        for m2 in (0, 1):
            for idx in range(5):
                r1 = 13 + 6 * idx
                r2 = 29 + 6 * idx
                while math.gcd(r1, N) != 1:
                    r1 += 1
                while math.gcd(r2, N) != 1:
                    r2 += 1
                c1 = gm_enc(m1, r1)
                c2 = gm_enc(m2, r2)
                assert gm_dec(c1) == m1 and gm_dec(c2) == m2
                assert gm_dec((c1 * c2) % N) == (m1 ^ m2)
                gm_checks += 1

    # 2. Live Blum-Blum-Shub t = 10-Step Forward & Single-Exponent Trapdoor Recovery on N = 103 * 107!
    kp, kq = (p - 3) // 4, (q - 3) // 4
    s0 = 17
    x0 = (s0 * s0) % N  # quadratic residue mod N
    t_steps = 10
    cur = x0
    for _ in range(t_steps):
        cur = (cur * cur) % N
    xt = cur
    # Trapdoor recovery mod p and mod q via (k + 1)^t!
    xp = pow(xt % p, pow(kp + 1, t_steps, p - 1), p)
    xq = pow(xt % q, pow(kq + 1, t_steps, q - 1), q)
    assert xp == x0 % p and xq == x0 % q
    # CRT combine back to x0 mod N
    inv_p_mod_q = pow(p, -1, q)
    x0_rec = (xp + p * (((xq - xp) * inv_p_mod_q) % q)) % N
    assert x0_rec == x0

    # 3. Solovay-Strassen Exact Euler-Liar Fraction <= 1/2 on Carmichael number 561 & composites!
    composites = [15, 21, 91, 341, 561]  # includes Carmichael number 561 = 3*11*17!
    max_liar_ratio = 0.0
    for n_comp in composites:
        units = [a for a in range(1, n_comp) if math.gcd(a, n_comp) == 1]
        liars = [a for a in units if pow(a, (n_comp - 1) // 2, n_comp) == (jacobi(a, n_comp) % n_comp)]
        ratio = len(liars) / len(units)
        assert ratio <= 0.5
        if ratio > max_liar_ratio:
            max_liar_ratio = ratio

    out = {
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
        "gm_xor_homomorphic_checks": gm_checks,
        "bbs_t_steps_trapdoor_recovered": t_steps,
        "solovay_strassen_composites_checked": len(composites),
        "solovay_strassen_max_liar_ratio": round(max_liar_ratio, 4),
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()
