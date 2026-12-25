#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9253 (ECDLP.R419J0.H1):
  - Checks BLS48 CM norm, cofactor, r(u) = 1 (mod 3), and 3 | p_3(3k+1) over Z.
  - Finds the first 5 integers u >= 4 with u = 1 (mod 3) such that both
    p(u) = p_3(u)/3 and r(u) = u^16 - u^8 + 1 are prime (trial division + 32-base MR).
  - For all 5 prime parameters, verifies 4p - t^2 = 3y^2, p + 1 - t = c(u)*r(u),
    r(u) = 1 (mod 3), and exact embedding degree ord_{r(u)}(p(u)) = 48.
  - Constructs a concrete j=0 curve E: y^2 = x^3 + b over F_{p(u_0)} for the smallest
    prime parameter u_0, verifying unreduced [c(u_0)*r(u_0)]P = O on 10 distinct points,
    prime-order-r_0 generator G = [c_0]P != O with [r_0]G = O (which uniquely pins
    #E(F_{p_0}) = c_0 * r_0 in the Hasse interval since r_0 > 4*sqrt(p_0)), and
    the exact non-cyclic structure E(F_{p_0}) ~= Z/k_0 x Z/(3*k_0*r_0) where k_0 = (u_0-1)/3.
"""

import json
import math
import random
import sys
import time

SEED = 9253


def sieve(n: int):
    isp = [True] * (n + 1)
    isp[0] = isp[1] = False
    for i in range(2, math.isqrt(n) + 1):
        if isp[i]:
            for j in range(i * i, n + 1, i):
                isp[j] = False
    return [i for i in range(2, n + 1) if isp[i]]


SMALL_PRIMES = sieve(500)
MR_BASES = tuple(SMALL_PRIMES[:32])


def mr_witness(n: int, d: int, s: int, a: int) -> bool:
    if a >= n:
        return True
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = (x * x) % n
        if x == n - 1:
            return True
    return False


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in SMALL_PRIMES:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Fast 1-base filter before full 32-base MR
    if not mr_witness(n, d, s, 2):
        return False
    for a in MR_BASES[1:]:
        if not mr_witness(n, d, s, a):
            return False
    return True


def bls48_r(u: int) -> int:
    u8 = u ** 8
    return u8 * u8 - u8 + 1


def bls48_t(u: int) -> int:
    return u + 1


def bls48_p3(u: int) -> int:
    return (u - 1) ** 2 * bls48_r(u) + 3 * u


def bls48_y3(u: int) -> int:
    return (u - 1) * (2 * u ** 8 - 1)


def mod_sqrt(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r if (r * r) % p == n else None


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


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Exact Z algebraic checks
    z_checks = 50
    for _ in range(z_checks):
        u = rng.randint(-100, 100)
        r_v = bls48_r(u)
        t_v = bls48_t(u)
        p3_v = bls48_p3(u)
        y3_v = bls48_y3(u)
        if 4 * p3_v - 3 * t_v * t_v != y3_v * y3_v:
            violations += 1
        if p3_v + 3 - 3 * t_v != (u - 1) ** 2 * r_v:
            violations += 1
        if r_v % 3 != 1:
            violations += 1
        u1 = 3 * u + 1
        if bls48_p3(u1) % 3 != 0:
            violations += 1

    # 2. Find first 5 integers u >= 4 with u = 1 (mod 3) where p(u) and r(u) are prime
    found = []
    u = 4
    u_checked = 0
    while len(found) < 5:
        u_checked += 1
        r_v = bls48_r(u)
        if is_probable_prime(r_v):
            p3_v = (u - 1) ** 2 * r_v + 3 * u
            assert p3_v % 3 == 0
            p_v = p3_v // 3
            if is_probable_prime(p_v):
                found.append((u, p_v, r_v))
        u += 3

    proper_divs_48 = (1, 2, 3, 4, 6, 8, 12, 16, 24)
    norm_all_ok = 0
    cofactor_all_ok = 0
    ord48_all_ok = 0

    for (uv, pv, rv) in found:
        tv = bls48_t(uv)
        y3v = bls48_y3(uv)
        assert y3v % 3 == 0
        yv = y3v // 3
        cv = ((uv - 1) ** 2) // 3
        assert ((uv - 1) ** 2) % 3 == 0
        if 4 * pv - tv * tv == 3 * yv * yv:
            norm_all_ok += 1
        else:
            violations += 1
        if pv + 1 - tv == cv * rv and rv % 3 == 1:
            cofactor_all_ok += 1
        else:
            violations += 1
        if pow(pv, 48, rv) == 1 and all(pow(pv, d, rv) != 1 for d in proper_divs_48):
            ord48_all_ok += 1
        else:
            violations += 1

    # 3. Concrete j=0 curve y^2 = x^3 + b over F_{p(u0)} for smallest prime u0
    u0, p0, r0 = found[0]
    t0_val = bls48_t(u0)
    k0 = (u0 - 1) // 3
    c0 = 3 * k0 * k0
    N0 = c0 * r0
    assert N0 == p0 + 1 - t0_val

    curve_b = None
    sample_pts = []
    for b_cand in range(1, 50):
        pts_b = []
        for x_cand in range(1, 200):
            rhs = (pow(x_cand, 3, p0) + b_cand) % p0
            y_cand = mod_sqrt(rhs, p0)
            if y_cand is not None and y_cand != 0:
                pts_b.append((x_cand, y_cand))
                if len(pts_b) >= 10:
                    break
        if len(pts_b) < 10:
            continue
        if ec_mul(N0, pts_b[0], p0) is None:
            G_test = ec_mul(c0, pts_b[0], p0)
            if G_test is not None and ec_mul(r0, G_test, p0) is None:
                curve_b = b_cand
                sample_pts = pts_b
                break

    if curve_b is None:
        violations += 1

    # Verify [c0*r0]P = O and exponent [3*k0*r0]P = O on all 10 points (since k0 | y(u0) => E[k0] subset E(F_p0))
    ann_10_ok = 0
    exp_10_ok = 0
    g_order_r_ok = False
    exact_exp_pt_found = False
    exp_N0 = 3 * k0 * r0  # N0 // k0
    for P in sample_pts:
        if (P[1] * P[1] - (pow(P[0], 3, p0) + curve_b)) % p0 != 0:
            violations += 1
        if ec_mul(N0, P, p0) is None:
            ann_10_ok += 1
        else:
            violations += 1
        if ec_mul(exp_N0, P, p0) is None:
            exp_10_ok += 1
        else:
            violations += 1
        G = ec_mul(c0, P, p0)
        if G is not None and ec_mul(r0, G, p0) is None:
            g_order_r_ok = True
        if not exact_exp_pt_found:
            # Check exact order exp_N0 = 3 * 823 * r0 (k0 = 823 is prime!)
            if (
                ec_mul(exp_N0 // 3, P, p0) is not None
                and ec_mul(exp_N0 // k0, P, p0) is not None
                and ec_mul(exp_N0 // r0, P, p0) is not None
            ):
                exact_exp_pt_found = True

    hasse_bound = math.isqrt(4 * p0)
    # Since r0 > 2*hasse_bound, the unique multiple of r0 in [p0+1-hasse_bound, p0+1+hasse_bound] is N0 = c0*r0!
    low_m = (p0 + 1 - hasse_bound + r0 - 1) // r0
    high_m = (p0 + 1 + hasse_bound) // r0
    hasse_unique_ok = (low_m == high_m == c0 and r0 > 2 * hasse_bound)

    if not (ann_10_ok == 10 and exp_10_ok == 10 and g_order_r_ok and exact_exp_pt_found and hasse_unique_ok):
        violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9253 elapsed_s={elapsed:.4f}\n")

    result = {
        "seed": SEED,
        "z_identity_checks": z_checks,
        "u_candidates_checked": u_checked,
        "prime_params_found": len(found),
        "first_5_u": [x[0] for x in found],
        "first_5_p_bits": [x[1].bit_length() for x in found],
        "first_5_r_bits": [x[2].bit_length() for x in found],
        "u0": u0,
        "k0": k0,
        "p0_str": str(p0),
        "r0_str": str(r0),
        "c0": c0,
        "N0_str": str(N0),
        "norm_checks_all5": norm_all_ok,
        "cofactor_checks_all5": cofactor_all_ok,
        "ord48_checks_all5": ord48_all_ok,
        "concrete_curve_b": curve_b,
        "concrete_10pt_N0_ann_ok": ann_10_ok,
        "concrete_10pt_exponent_ann_ok": exp_10_ok,
        "concrete_g_order_r_ok": g_order_r_ok,
        "concrete_exact_exponent_pt_found": exact_exp_pt_found,
        "hasse_unique_curve_order_ok": hasse_unique_ok,
        "violations": violations,
        "all_checks_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
