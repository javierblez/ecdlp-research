#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8227 (ECDLP.R392J0.H2):
Verifies BLS24 G_1 cofactor factorization h_1(z) = (z - 1)^2 / 3 and
z == 1 (mod 3) integrality on concrete BLS24-315:
  z = -2^32 + 2^30 + 2^21 + 2^20 + 1 = -3218079743
  r = R_24(z) = z^8 - z^4 + 1 (253-bit prime)
  p = P_{24,3}(z) / 3 (315-bit prime)
  h_1 = (z - 1)^2 / 3, t = z + 1, #E_1(F_p) = p + 1 - t = h_1 * r
  E_1 : y^2 = x^3 + 1 over F_p
Verifies:
  1. Exact H2 identity, mod-3 integrality (z % 3 == 1, 3 | P243, 3 | Y243, 3 | h1),
     and Bezout coprimality gcd(h1, r) == 1;
  2. 20-base Miller-Rabin primality of p and r;
  3. Explicit order-r subgroup point Q = [h1]P != O with unreduced [r]Q = O and [r-1]Q = -Q;
  4. 25 distinct deterministic points P_0..P_24 on E_1(F_p):
       - unreduced [h1*r]P_i = O and [h1*r - 1]P_i = -P_i;
       - cofactor-cleared [h1]P_i lies in E_1[r] (unreduced [r]([h1]P_i) = O).
"""

import hashlib
import json
import math

Z = -(1 << 32) + (1 << 30) + (1 << 21) + (1 << 20) + 1
CURVE_B = 1
NUM_POINTS = 25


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


def on_curve(pt, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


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


def main():
    violations = 0
    r = Z**8 - Z**4 + 1
    P243 = (Z - 1) ** 2 * r + 3 * Z
    Y243 = (Z - 1) * (2 * Z**4 - 1)
    p = P243 // 3
    y_cm = Y243 // 3
    h1 = (Z - 1) ** 2 // 3
    t = Z + 1
    order_E = h1 * r

    h2_identity = (P243 + 3 - 3 * (Z + 1) == (Z - 1) ** 2 * r)
    mod3_ok = (Z % 3 == 1 and P243 % 3 == 0 and Y243 % 3 == 0 and h1 % 3 == 0)
    bezout_ok = (r - (Z - 1) * (Z**7 + Z**6 + Z**5 + Z**4) == 1 and math.gcd(h1, r) == 1)
    order_rel_ok = (p + 1 - t == order_E and 4 * p - t * t == 3 * y_cm * y_cm)
    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)

    if not (h2_identity and mod3_ok and bezout_ok and order_rel_ok and p_prime and r_prime):
        violations += 1

    # Certify 25 distinct deterministic points on E_1 : y^2 = x^3 + 1
    pts_seen = set()
    h1r_annihilates_ok = 0
    cofactor_clear_ok = 0
    nontrivial_order_r_count = 0
    ctr = 0
    while len(pts_seen) < NUM_POINTS:
        dig = hashlib.sha256(f"T-8227:pt:{ctr}".encode("ascii")).digest()
        ctr += 1
        x = int.from_bytes(dig[:32], "big") % p
        yv = sqrt_mod((x * x * x + CURVE_B) % p, p)
        if yv is None or yv == 0:
            continue
        if dig[0] & 1:
            yv = (-yv) % p
        pt = (x, yv)
        if pt in pts_seen:
            continue
        assert on_curve(pt, CURVE_B, p)
        pts_seen.add(pt)

        neg_pt = (x, (-yv) % p)
        if (
            ec_mul_unreduced(order_E, pt, p) is None
            and ec_mul_unreduced(order_E - 1, pt, p) == neg_pt
        ):
            h1r_annihilates_ok += 1
        else:
            violations += 1

        Q = ec_mul_unreduced(h1, pt, p)
        if Q is None:
            cofactor_clear_ok += 1
        else:
            negQ = (Q[0], (-Q[1]) % p)
            if ec_mul_unreduced(r, Q, p) is None and ec_mul_unreduced(r - 1, Q, p) == negQ:
                cofactor_clear_ok += 1
                nontrivial_order_r_count += 1
            else:
                violations += 1

    if nontrivial_order_r_count == 0:
        violations += 1

    result = {
        "bezout_coprime_ok": bezout_ok,
        "cofactor_clear_ok": cofactor_clear_ok,
        "curve": "BLS24-315",
        "curve_b": CURVE_B,
        "h1_bits": h1.bit_length(),
        "h1r_annihilates_ok": h1r_annihilates_ok,
        "h2_identity_ok": h2_identity,
        "mod3_integrality_ok": mod3_ok,
        "nontrivial_order_r_points": nontrivial_order_r_count,
        "order_relation_ok": order_rel_ok,
        "p_bits": p.bit_length(),
        "p_probable_prime": p_prime,
        "points_tested": NUM_POINTS,
        "r_bits": r.bit_length(),
        "r_probable_prime": r_prime,
        "seed_z_str": str(Z),
        "task_id": "T-8227",
        "theorem": "ECDLP.R392J0.H2",
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
