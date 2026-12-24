#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8311 (ECDLP.R399J0.H3):
BLS9 cyclotomic Phi_9(p_9) divisibility and minimal odd embedding degree k = 9.

Across the first 5 concrete positive BLS9 prime curves (u = 54, 295, 473, 477, 687):
  1. Certifies p_9(u) and r_9(u) prime (20-base Miller-Rabin);
  2. Verifies r_9 | Phi_9(p_9) = p_9^6 + p_9^3 + 1, exact factorization
     p_9^9 - 1 == (p_9^3 - 1) * Phi_9(p_9), and p_9^9 == 1 mod r_9;
  3. Verifies exact minimality of embedding degree k = 9:
       - r_9 does not divide p_9^d - 1 for proper divisors d in {1, 3}
         (and in fact p_9^d != 1 mod r_9 for all 1 <= d < 9);
       - Explicit Bezout identity r_9 - (x^3 + 2)*(9*u^3 + 9*u^2 + 3*u) == 1
         and gcd(r_9, p_9^3 - 1) == 1;
  4. Verifies cubic-twist readiness 3 | (p_9 - 1) and 9 | (p_9^3 - 1);
  5. Certifies a concrete j = 0 curve E_b: y^2 = x^3 + b over F_{p_9} with
     a prime-order generator G satisfying genuinely unreduced [r_9]G = O and
     [r_9 - 1]G = -G.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math

TARGET_CURVES = 5


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def bls9_params(u: int):
    x = 3 * u + 1
    r = 243 * u**6 + 486 * u**5 + 405 * u**4 + 189 * u**3 + 54 * u**2 + 9 * u + 1
    h1 = 9 * u * u
    p = h1 * r + x
    return x, r, h1, p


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


def ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add (NO k %= r)."""
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def find_bls9_curve(p: int, r: int, h1: int):
    order = h1 * r
    for b in range(1, 100):
        for x in range(1, 50):
            rhs = (x * x * x + b) % p
            y = tonelli_shanks(rhs, p)
            if y is None or y == 0:
                continue
            pt = (x, y)
            if ec_mul_unreduced(order, pt, p) is None:
                G = ec_mul_unreduced(h1, pt, p)
                if G is not None:
                    return b, G
            else:
                break
    return None, None


def main():
    violations = 0
    curves = []
    u = 1
    while len(curves) < TARGET_CURVES:
        x, r, h1, p = bls9_params(u)
        if is_probable_prime(r) and is_probable_prime(p):
            curves.append((u, x, r, h1, p))
        u += 1

    phi9_ok = 0
    factor_ok = 0
    min_k9_ok = 0
    bezout_ok = 0
    twist_ok = 0
    ec_gen_ok = 0

    out = {
        "task_id": "T-8311",
        "theorem": "ECDLP.R399J0.H3",
        "curves_tested": len(curves),
    }

    for idx, (u_val, x, r, h1, p) in enumerate(curves):
        phi9_mod_r = (pow(p, 6, r) + pow(p, 3, r) + 1) % r
        div_phi9 = (phi9_mod_r == 0)
        # Exact factorization over Z
        fac_eq = (p**9 - 1 == (p**3 - 1) * (p**6 + p**3 + 1))
        p9_eq_1 = (pow(p, 9, r) == 1)
        d1_ne_1 = (p % r != 1)
        d3_ne_1 = (pow(p, 3, r) != 1)
        all_lt9_ne_1 = all(pow(p, d, r) != 1 for d in range(1, 9))
        bez = (r - (x**3 + 2) * (9 * u_val**3 + 9 * u_val**2 + 3 * u_val) == 1)
        gcd_p3m1 = (math.gcd(r, p**3 - 1) == 1)
        twist_ready = ((p - 1) % 3 == 0 and (p**3 - 1) % 9 == 0)

        if div_phi9:
            phi9_ok += 1
        else:
            violations += 1
        if fac_eq and p9_eq_1:
            factor_ok += 1
        else:
            violations += 1
        if d1_ne_1 and d3_ne_1 and all_lt9_ne_1 and p9_eq_1:
            min_k9_ok += 1
        else:
            violations += 1
        if bez and gcd_p3m1:
            bezout_ok += 1
        else:
            violations += 1
        if twist_ready:
            twist_ok += 1
        else:
            violations += 1

        b, G = find_bls9_curve(p, r, h1)
        gen_ok = False
        if b is not None and G is not None:
            on_c = ((G[1] * G[1] - (G[0] ** 3 + b)) % p == 0)
            rG_O = (ec_mul_unreduced(r, G, p) is None)
            rm1G_negG = (ec_mul_unreduced(r - 1, G, p) == (G[0], (-G[1]) % p))
            gen_ok = on_c and rG_O and rm1G_negG
        if gen_ok:
            ec_gen_ok += 1
        else:
            violations += 1

        pfx = f"curve{idx}_"
        out[pfx + "u"] = u_val
        out[pfx + "b"] = b if b is not None else -1
        out[pfx + "p_bits"] = p.bit_length()
        out[pfx + "r_bits"] = r.bit_length()
        out[pfx + "phi9_div_ok"] = div_phi9
        out[pfx + "not_dvd_d1_d3_ok"] = d1_ne_1 and d3_ne_1
        out[pfx + "exact_order_9_ok"] = all_lt9_ne_1 and p9_eq_1
        out[pfx + "unreduced_rG_O_ok"] = gen_ok

    out["phi9_divisibility_ok"] = phi9_ok
    out["factorization_ok"] = factor_ok
    out["minimal_k9_ok"] = min_k9_ok
    out["bezout_coprime_p3m1_ok"] = bezout_ok
    out["cubic_twist_ready_ok"] = twist_ok
    out["ec_generator_ok"] = ec_gen_ok
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and phi9_ok == TARGET_CURVES
        and factor_ok == TARGET_CURVES
        and min_k9_ok == TARGET_CURVES
        and bezout_ok == TARGET_CURVES
        and twist_ok == TARGET_CURVES
        and ec_gen_ok == TARGET_CURVES
    )
    seeds_str = ",".join(str(c[0]) for c in curves)
    print(
        f"T-8311 BLS9 minimal k=9 verifier (u={seeds_str}): "
        f"Phi9={phi9_ok}/{TARGET_CURVES}, min_k9={min_k9_ok}/{TARGET_CURVES}, "
        f"curves={ec_gen_ok}/{TARGET_CURVES}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
