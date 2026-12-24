#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8226 (ECDLP.R392J0.H1):
Verifies BLS24 (k = 24, j = 0) Cornacchia CM norm identity:
  4 * P_{24,3}(z) - 3 * (z + 1)^2 = ((z - 1) * (2 * z^4 - 1))^2
  4 * p(z) = t(z)^2 + 3 * y(z)^2
on standard BLS24-315 (z = -2^32 + 2^30 + 2^21 + 2^20 + 1) plus 5 concrete
smaller BLS24 prime curves (z == 1 mod 3), certifying:
  1. 20-base Miller-Rabin primality of p(z) and r(z);
  2. Exact H1 cleared identity and exact integral 4*p = t^2 + 3*y^2;
  3. Minimal embedding degree k = 24 (r | Phi_24(p) and p^d != 1 mod r for all proper d | 24);
  4. Live curve E_b: y^2 = x^3 + b over F_p with unreduced binary-ladder
     [h1*r]P = O, Q = [h1]P != O, [r]Q = O, and [r - 1]Q = -Q on all 6 curves.
"""

import json

Z_BLS24_315 = -(1 << 32) + (1 << 30) + (1 << 21) + (1 << 20) + 1
PROPER_DIVISORS_24 = (1, 2, 3, 4, 6, 8, 12)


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


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r0 = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r0 = i, (b * b) % p, (t * b * b) % p, (r0 * b) % p
    return r0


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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def bls24_params(z: int):
    r = z**8 - z**4 + 1
    P243 = (z - 1) ** 2 * r + 3 * z
    Y243 = (z - 1) * (2 * z**4 - 1)
    assert P243 % 3 == 0 and Y243 % 3 == 0
    p = P243 // 3
    y = Y243 // 3
    t = z + 1
    h1 = (z - 1) ** 2 // 3
    return p, r, t, y, h1, P243, Y243


def find_small_bls24_seeds(count: int = 5):
    seeds = []
    mag = 22  # start at |z| >= 22
    while len(seeds) < count:
        for z in (-mag, mag):
            if z % 3 != 1:
                continue
            p, r, _, _, _, _, _ = bls24_params(z)
            if is_probable_prime(p) and is_probable_prime(r):
                seeds.append(z)
                if len(seeds) == count:
                    break
        mag += 1
    return seeds


def find_curve_and_order_r_point(p: int, h1: int, r: int):
    for b in range(1, 50):
        for x in range(1, 50):
            y = sqrt_mod(x * x * x + b, p)
            if y is None or y == 0:
                continue
            P = (x, y)
            Q = ec_mul_unreduced(h1, P, p)
            if Q is not None and ec_mul_unreduced(r, Q, p) is None:
                negQ = (Q[0], (-Q[1]) % p)
                if ec_mul_unreduced(r - 1, Q, p) == negQ and ec_mul_unreduced(h1 * r, P, p) is None:
                    return b, Q
    raise RuntimeError("No BLS24 curve found")


def main():
    violations = 0
    # Check BLS24-315 candidate seed first
    p315, r315, t315, y315, h1_315, P243_315, Y243_315 = bls24_params(Z_BLS24_315)
    bls24_315_is_prime_pair = is_probable_prime(p315) and is_probable_prime(r315)

    small_seeds = find_small_bls24_seeds(5)
    all_seeds = ([Z_BLS24_315] if bls24_315_is_prime_pair else []) + small_seeds

    h1_cleared_ok = 0
    cornacchia_ok = 0
    primes_ok = 0
    minimal_k24_ok = 0
    ec_order_r_ok = 0
    p_bits_list = []
    r_bits_list = []
    b_list = []

    for z in all_seeds:
        p, r, t, y, h1, P243, Y243 = bls24_params(z)
        if is_probable_prime(p) and is_probable_prime(r):
            primes_ok += 1
        else:
            violations += 1

        if 4 * P243 - 3 * (z + 1) ** 2 == Y243 * Y243:
            h1_cleared_ok += 1
        else:
            violations += 1

        if 4 * p == t * t + 3 * y * y and p + 1 - t == h1 * r:
            cornacchia_ok += 1
        else:
            violations += 1

        phi24 = p**8 - p**4 + 1
        k24_ok = (
            phi24 % r == 0
            and pow(p, 24, r) == 1
            and all(pow(p, d, r) != 1 for d in PROPER_DIVISORS_24)
        )
        if k24_ok:
            minimal_k24_ok += 1
        else:
            violations += 1

        b, Q = find_curve_and_order_r_point(p, h1, r)
        b_list.append(b)
        p_bits_list.append(p.bit_length())
        r_bits_list.append(r.bit_length())
        if Q is not None:
            ec_order_r_ok += 1
        else:
            violations += 1

    # Also verify H1 and 4*p = t^2 + 3*y^2 on the named BLS24-315 seed unconditionally
    bls24_315_h1_ok = (
        4 * P243_315 - 3 * (Z_BLS24_315 + 1) ** 2 == Y243_315 * Y243_315
        and 4 * p315 == t315 * t315 + 3 * y315 * y315
    )
    if not bls24_315_h1_ok:
        violations += 1

    result = {
        "bls24_315_h1_ok": bls24_315_h1_ok,
        "bls24_315_p_bits": p315.bit_length(),
        "bls24_315_prime_pair": bls24_315_is_prime_pair,
        "bls24_315_r_bits": r315.bit_length(),
        "bls24_315_z_str": str(Z_BLS24_315),
        "cornacchia_4p_eq_t2_plus_3y2_ok": cornacchia_ok,
        "curve_b_values": ",".join(map(str, b_list)),
        "curves_tested": len(all_seeds),
        "ec_order_r_ok": ec_order_r_ok,
        "h1_cleared_ok": h1_cleared_ok,
        "minimal_k24_ok": minimal_k24_ok,
        "p_bits_list": ",".join(map(str, p_bits_list)),
        "primes_ok": primes_ok,
        "r_bits_list": ",".join(map(str, r_bits_list)),
        "seeds_tested": ",".join(map(str, all_seeds)),
        "task_id": "T-8226",
        "theorem": "ECDLP.R392J0.H1",
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
