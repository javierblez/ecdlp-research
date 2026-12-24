#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8218 (ECDLP.R391J0.H3):
Verifies the BN Vercauteren Optimal Ate short-vector identity and divisibility
  (6*u + 2) + 6*u^2 - (6*u^2)^2 + (6*u^2)^3 = (6*u^2 - 6*u + 2) * r(u)
  r(u) | ((6*u + 2) + p(u) - p(u)^2 + p(u)^3)
on BN254 (u = 4965661367192848881) plus 5 smaller concrete BN prime curves:
  1. 20-base Miller-Rabin primality of p(u) and r(u);
  2. Exact H3 identity and divisibility r | M where M = (6*u + 2) + p - p^2 + p^3;
  3. Vercauteren pairing non-degeneracy: r^2 does NOT divide M (so M/r != 0 mod r);
  4. Minimal embedding degree k = 12 (r | Phi_12(p) and p^d != 1 mod r for all proper d | 12);
  5. Concrete curve E_b: y^2 = x^3 + b over F_p with unreduced binary-ladder
     [r]G = O and [r - 1]G = -G on all 6 BN prime curves;
  6. Exact quarter-exponent Miller-loop sandwich (6*u)^4 < 36*r < (6*u + 2)^4 for u >= 1.
"""

import json

U_BN254 = 4965661367192848881
PROPER_DIVISORS_12 = (1, 2, 3, 4, 6)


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


def find_bn_curve_and_generator(p: int, r: int):
    """Find smallest b >= 1 and point G on y^2 = x^3 + b with exact prime order r."""
    for b in range(1, 50):
        for x in range(1, 50):
            y = sqrt_mod(x * x * x + b, p)
            if y is None or y == 0:
                continue
            G = (x, y)
            if ec_mul_unreduced(r, G, p) is None:
                negG = (x, (-y) % p)
                if ec_mul_unreduced(r - 1, G, p) == negG:
                    return b, G
    raise RuntimeError("No BN curve found")


def find_small_bn_seeds(count: int = 5):
    """Deterministically find the first `count` smaller BN seeds u >= 10 with prime p(u), r(u)."""
    seeds = []
    u = 10
    while len(seeds) < count:
        p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
        r = 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1
        if is_probable_prime(p) and is_probable_prime(r):
            seeds.append(u)
        u += 1
    return seeds


def main():
    violations = 0
    small_seeds = find_small_bn_seeds(5)
    all_seeds = [U_BN254] + small_seeds

    primes_ok = 0
    h3_lattice_ok = 0
    h3_divisibility_ok = 0
    nondegenerate_ok = 0
    minimal_k12_ok = 0
    sandwich_ok = 0
    unreduced_ec_ok = 0
    p_bits_list = []
    r_bits_list = []
    b_list = []

    for u in all_seeds:
        p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
        r = 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1
        s = 6 * u * u

        if is_probable_prime(p) and is_probable_prime(r):
            primes_ok += 1
        else:
            violations += 1

        # 1. Exact H3 Vercauteren lattice identity
        lhs_lat = (6 * u + 2) + s - s**2 + s**3
        rhs_lat = (6 * u * u - 6 * u + 2) * r
        if lhs_lat == rhs_lat:
            h3_lattice_ok += 1
        else:
            violations += 1

        # 2. Exact divisibility r | ((6*u + 2) + p - p^2 + p^3)
        M_opt = (6 * u + 2) + p - p**2 + p**3
        if M_opt % r == 0:
            h3_divisibility_ok += 1
        else:
            violations += 1

        # 3. Non-degeneracy: r^2 does NOT divide M_opt
        if M_opt % (r * r) != 0:
            nondegenerate_ok += 1
        else:
            violations += 1

        # 4. Minimal embedding degree k = 12
        phi12_ok = ((p**4 - p**2 + 1) % r == 0)
        k12_min = (
            phi12_ok
            and pow(p, 12, r) == 1
            and all(pow(p, d, r) != 1 for d in PROPER_DIVISORS_12)
        )
        if k12_min:
            minimal_k12_ok += 1
        else:
            violations += 1

        # 5. Quarter-exponent Miller-loop sandwich (6*u)^4 < 36*r < (6*u + 2)^4
        if (6 * u) ** 4 < 36 * r < (6 * u + 2) ** 4:
            sandwich_ok += 1
        else:
            violations += 1

        # 6. Live elliptic curve verification: unreduced [r]G = O and [r-1]G = -G
        b, G = find_bn_curve_and_generator(p, r)
        b_list.append(b)
        p_bits_list.append(p.bit_length())
        r_bits_list.append(r.bit_length())
        if G is not None:
            unreduced_ec_ok += 1
        else:
            violations += 1

    result = {
        "bn254_u_str": str(U_BN254),
        "curve_b_values": ",".join(map(str, b_list)),
        "curves_tested": len(all_seeds),
        "h3_divisibility_ok": h3_divisibility_ok,
        "h3_lattice_identity_ok": h3_lattice_ok,
        "minimal_k12_ok": minimal_k12_ok,
        "nondegenerate_r2_not_div_ok": nondegenerate_ok,
        "p_bits_list": ",".join(map(str, p_bits_list)),
        "primes_ok": primes_ok,
        "quarter_sandwich_ok": sandwich_ok,
        "r_bits_list": ",".join(map(str, r_bits_list)),
        "small_bn_seeds": ",".join(map(str, small_seeds)),
        "task_id": "T-8218",
        "theorem": "ECDLP.R391J0.H3",
        "unreduced_ec_order_r_ok": unreduced_ec_ok,
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
