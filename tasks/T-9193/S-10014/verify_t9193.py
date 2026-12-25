#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9193 (ECDLP.R418J0.H2):
  - Finds the first 5 integers w >= 1 with w = 2 (mod 3) such that both
    p(7w) = p_3(w)/3 and r(w) are prime (certified via deterministic Miller-Rabin).
  - For all 5 prime KSS18 parameters, verifies:
      * Exact CM norm 4*p - t^2 = 3*y^2 and cofactor p + 1 - t = c(w)*r(w)
      * Exact Frobenius-cube CM identity (t(w) - 1)^3 + lam(w) = (117649 w^6 + 3773 w^3 + 18) * r(w)
      * Exact congruence p(7w)^3 = -lam(w) (mod r(w)) and lam(w)^2 + lam(w) + 1 = 0 (mod r(w))
      * Exact divisibility r(w) | Phi_18(p(7w)) = p(7w)^6 - p(7w)^3 + 1
      * Exact multiplicative order ord_{r(w)}(p(7w)) = 18:
          p^18 = 1 (mod r) AND p^d != 1 (mod r) for all proper divisors d in {1, 2, 3, 6, 9}.
  - Constructs a concrete j=0 curve E: y^2 = x^3 + b over F_{p(7w)} for the smallest
    prime parameter and verifies unreduced [c(w)*r(w)]P = O and [r(w)]G = O with G != O,
    plus the exact j=0 CM endomorphism phi(G) = (beta*x_G, y_G) = [lam(w)]G (or [-lam-1]G).
"""

import json
import random
import sys
import time

SEED = 9193


def is_probable_prime(n: int) -> bool:
    """Deterministic Miller-Rabin for n < 3.3e24 + strong BPSW-like bases for larger n."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71):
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


def kss18_t(w: int) -> int:
    return 343 * w ** 4 + 16 * w + 1


def kss18_r(w: int) -> int:
    return 343 * w ** 6 + 37 * w ** 3 + 1


def kss18_lam(w: int) -> int:
    return 343 * w ** 3 + 18


def kss18_p3(w: int) -> int:
    return (
        823543 * w ** 8
        + 588245 * w ** 7
        + 117649 * w ** 6
        + 88837 * w ** 5
        + 64484 * w ** 4
        + 12691 * w ** 3
        + 2401 * w ** 2
        + 1763 * w
        + 343
    )


def kss18_y3(w: int) -> int:
    return 1715 * w ** 4 + 686 * w ** 3 + 94 * w + 37


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Unreduced double-and-add scalar multiplication (NO k %= r)."""
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Exact Z algebraic identity checks on 50 random integers
    z_identity_checks = 50
    for _ in range(z_identity_checks):
        w = rng.randint(-50, 50)
        t_val = kss18_t(w)
        r_val = kss18_r(w)
        lam_val = kss18_lam(w)
        p3_val = kss18_p3(w)
        y3_val = kss18_y3(w)
        if 4 * p3_val - 3 * t_val * t_val != y3_val * y3_val:
            violations += 1
        if p3_val - 3 * (t_val - 1) != 343 * (7 * w * w + 5 * w + 1) * r_val:
            violations += 1
        if lam_val * lam_val + lam_val + 1 != 343 * r_val:
            violations += 1
        if (t_val - 1) ** 3 + lam_val != (117649 * w ** 6 + 3773 * w ** 3 + 18) * r_val:
            violations += 1
        if (p3_val ** 6 - 27 * p3_val ** 3 + 729) % r_val != 0:
            violations += 1

    # 2. Find first 5 integers w >= 1 with w = 2 (mod 3) such that p(7w) and r(w) are prime
    prime_params = []
    w = 2
    while len(prime_params) < 5:
        p3_val = kss18_p3(w)
        assert p3_val % 3 == 0
        p_val = p3_val // 3
        r_val = kss18_r(w)
        if is_probable_prime(r_val) and is_probable_prime(p_val):
            prime_params.append((w, p_val, r_val))
        w += 3

    proper_divisors = (1, 2, 3, 6, 9)
    ord18_ok = 0
    frob_cube_ok = 0
    phi18_div_ok = 0
    cm_norm_ok = 0

    for (w, p_val, r_val) in prime_params:
        t_val = kss18_t(w)
        lam_val = kss18_lam(w)
        y3_val = kss18_y3(w)
        assert y3_val % 3 == 0
        y_val = y3_val // 3
        c_val = 343 * (7 * w * w + 5 * w + 1) // 3
        assert (343 * (7 * w * w + 5 * w + 1)) % 3 == 0

        # CM norm and cofactor
        if 4 * p_val - t_val * t_val == 3 * y_val * y_val and p_val + 1 - t_val == c_val * r_val:
            cm_norm_ok += 1
        else:
            violations += 1

        # Frobenius-cube congruence p^3 = -lam (mod r) and lam^2 + lam + 1 = 0 (mod r)
        p3_mod_r = pow(p_val, 3, r_val)
        neg_lam_mod_r = (-lam_val) % r_val
        lam_cyc_ok = (lam_val * lam_val + lam_val + 1) % r_val == 0
        if p3_mod_r == neg_lam_mod_r and lam_cyc_ok:
            frob_cube_ok += 1
        else:
            violations += 1

        # Phi_18(p) = p^6 - p^3 + 1 = 0 (mod r)
        phi18_mod_r = (pow(p_val, 6, r_val) - pow(p_val, 3, r_val) + 1) % r_val
        if phi18_mod_r == 0:
            phi18_div_ok += 1
        else:
            violations += 1

        # Exact multiplicative order ord_r(p) = 18
        p18_is_1 = pow(p_val, 18, r_val) == 1
        proper_not_1 = all(pow(p_val, d, r_val) != 1 for d in proper_divisors)
        if p18_is_1 and proper_not_1:
            ord18_ok += 1
        else:
            violations += 1

    # 3. Concrete j=0 curve y^2 = x^3 + b over F_{p(7w)} for smallest prime w
    w0, p0, r0 = prime_params[0]
    t0_val = kss18_t(w0)
    c0 = 343 * (7 * w0 * w0 + 5 * w0 + 1) // 3
    n0 = p0 + 1 - t0_val
    assert n0 == c0 * r0

    # Find b >= 1 such that E: y^2 = x^3 + b has order n0 = c0 * r0
    curve_b = None
    gen_G = None
    for b_cand in range(1, 50):
        # Find a point on y^2 = x^3 + b_cand
        P_sample = None
        for x_try in range(1, 200):
            rhs = (pow(x_try, 3, p0) + b_cand) % p0
            y_try = tonelli_shanks(rhs, p0)
            if y_try is not None and y_try != 0:
                P_sample = (x_try, y_try)
                break
        if P_sample is None:
            continue
        if ec_mul(n0, P_sample, p0) is None:
            G_cand = ec_mul(c0, P_sample, p0)
            if G_cand is not None and ec_mul(r0, G_cand, p0) is None:
                curve_b = b_cand
                gen_G = G_cand
                break

    curve_verified = (curve_b is not None and gen_G is not None)
    if not curve_verified:
        violations += 1

    # Check CM endomorphism phi(x, y) = (beta*x, y) on G matches [lam(w0)]G
    cm_endo_matched = False
    if curve_verified:
        # Find primitive cube root of unity beta in F_{p0}
        beta = None
        for g_try in range(2, 100):
            cand = pow(g_try, (p0 - 1) // 3, p0)
            if cand != 1 and (cand * cand + cand + 1) % p0 == 0:
                beta = cand
                break
        assert beta is not None
        beta2 = (beta * beta) % p0
        lam_G = ec_mul(kss18_lam(w0) % r0, gen_G, p0)
        phi1_G = ((beta * gen_G[0]) % p0, gen_G[1])
        phi2_G = ((beta2 * gen_G[0]) % p0, gen_G[1])
        cm_endo_matched = (lam_G == phi1_G or lam_G == phi2_G)
        if not cm_endo_matched:
            violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9193 elapsed_s={elapsed:.4f}\n")

    result = {
        "seed": SEED,
        "z_identity_checks": z_identity_checks,
        "prime_params_found": len(prime_params),
        "first_5_w": [x[0] for x in prime_params],
        "first_5_p_bits": [x[1].bit_length() for x in prime_params],
        "first_5_r_bits": [x[2].bit_length() for x in prime_params],
        "w0": w0,
        "p0_str": str(p0),
        "r0_str": str(r0),
        "cm_norm_checks": cm_norm_ok,
        "frob_cube_congruence_checks": frob_cube_ok,
        "phi18_divisibility_checks": phi18_div_ok,
        "exact_ord18_checks": ord18_ok,
        "concrete_curve_b": curve_b,
        "concrete_curve_verified": curve_verified,
        "concrete_cm_endo_matched": cm_endo_matched,
        "violations": violations,
        "all_checks_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
