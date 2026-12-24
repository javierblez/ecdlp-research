#!/usr/bin/env python3
r"""
Standalone pure-stdlib verifier for T-8216 (ECDLP.R391J0.H1):
Verifies j = 0 F_{p^2} trace-discriminant doubling 4*p^2 - t_2^2 = 3*y_2^2
(with t_2 = t^2 - 2*p, y_2 = t*y) on BN254, BLS12-381, and secp256k1, including:
  1. Exact Cornacchia relation 4*p - t^2 = 3*y^2 and H1 doubling 4*p^2 - t_2^2 = 3*y_2^2;
  2. Exact F_{p^2} order factorization p^2 + 1 - t_2 = (p + 1 - t)*(p + 1 + t);
  3. Exact sextic-twist Cornacchia relations for (t_2 +- 3*y_2)/2 (including G_2 order
     divisibility by r on BN254 and BLS12-381);
  4. Base-field certification: 20-base Miller-Rabin primality of p and r, plus unreduced
     binary-ladder verification [r]Q = O and [r-1]Q = -Q on each E(F_p);
  5. Live F_{p^2} elliptic-curve verification: constructs an explicit non-base-field
     point P in E(F_{p^2}) \ E(F_p) on each curve and verifies unreduced [#E(F_{p^2})]P = O.
"""

import json
import math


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


# --- Base field F_p elliptic curve y^2 = x^3 + b ---
def fp_add(P1, P2, p: int):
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


def fp_mul_unreduced(k: int, pt, p: int):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = fp_add(acc, cur, p)
        cur = fp_add(cur, cur, p)
        k >>= 1
    return acc


# --- Quadratic extension F_{p^2} = F_p[u] / (u^2 + 1) (valid for all p == 3 mod 4) ---
def fp2_add(a, b, p: int):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p: int):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_mul(a, b, p: int):
    return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_inv(a, p: int):
    norm = (a[0] * a[0] + a[1] * a[1]) % p
    inv_norm = pow(norm, -1, p)
    return ((a[0] * inv_norm) % p, (-a[1] * inv_norm) % p)


def fp2_sqrt(a, p: int):
    """Square root in F_{p^2} = F_p[i]/(i^2 + 1) for p == 3 mod 4."""
    assert p % 4 == 3
    if a == (0, 0):
        return (0, 0)
    # Using norm N(a) = a0^2 + a1^2 in F_p:
    a0, a1 = a
    norm = (a0 * a0 + a1 * a1) % p
    if pow(norm, (p - 1) // 2, p) != 1:
        return None
    s_norm = pow(norm, (p + 1) // 4, p)
    inv2 = (p + 1) // 2
    for delta in (((a0 + s_norm) * inv2) % p, ((a0 - s_norm) * inv2) % p):
        if delta == 0:
            y0 = 0
            # y1^2 = -a0
            neg_a0 = (-a0) % p
            if pow(neg_a0, (p - 1) // 2, p) == 1:
                y1 = pow(neg_a0, (p + 1) // 4, p)
                cand = (y0, y1)
                if fp2_mul(cand, cand, p) == a:
                    return cand
        elif pow(delta, (p - 1) // 2, p) == 1:
            y0 = pow(delta, (p + 1) // 4, p)
            y1 = (a1 * pow((2 * y0) % p, -1, p)) % p
            cand = (y0, y1)
            if fp2_mul(cand, cand, p) == a:
                return cand
    return None


def fp2_ec_add(P1, P2, p: int):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        x1_sq = fp2_mul(x1, x1, p)
        num = ((3 * x1_sq[0]) % p, (3 * x1_sq[1]) % p)
        den = ((2 * y1[0]) % p, (2 * y1[1]) % p)
        lam = fp2_mul(num, fp2_inv(den, p), p)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p), p)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p), y1, p)
    return (x3, y3)


def fp2_ec_mul_unreduced(k: int, pt, p: int):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = fp2_ec_add(acc, cur, p)
        cur = fp2_ec_add(cur, cur, p)
        k >>= 1
    return acc


def find_fp2_nonbase_point(b: int, p: int):
    """Find a deterministic point (x, y) in E(F_{p^2}) with x not in F_p."""
    b_fp2 = (b % p, 0)
    for c0 in range(1, 200):
        x = (c0, 1)
        x2 = fp2_mul(x, x, p)
        rhs = fp2_add(fp2_mul(x2, x, p), b_fp2, p)
        y = fp2_sqrt(rhs, p)
        if y is not None and y != (0, 0):
            assert fp2_mul(y, y, p) == rhs
            return (x, y)
    raise RuntimeError("Failed to find F_{p^2} point")


def find_fp_order_r_point(b: int, p: int, h1: int, r: int):
    assert p % 4 == 3
    for x in range(1, 200):
        rhs = (x * x * x + b) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            P = (x, y)
            Q = fp_mul_unreduced(h1, P, p)
            if Q is not None and fp_mul_unreduced(r, Q, p) is None:
                return Q
    raise RuntimeError("Failed to find order-r point")


def build_curves():
    # 1. BN254 (alt_bn128)
    u_bn = 4965661367192848881
    p_bn = 36 * u_bn**4 + 36 * u_bn**3 + 24 * u_bn**2 + 6 * u_bn + 1
    t_bn = 6 * u_bn**2 + 1
    r_bn = p_bn + 1 - t_bn
    y_bn = 6 * u_bn**2 + 4 * u_bn + 1
    h1_bn = 1

    # 2. BLS12-381
    u_bls = -0xD201000000010000
    r_bls = u_bls**4 - u_bls**2 + 1
    assert ((u_bls - 1) ** 2 * r_bls) % 3 == 0
    p_bls = ((u_bls - 1) ** 2 * r_bls) // 3 + u_bls
    t_bls = u_bls + 1
    assert ((u_bls - 1) * (2 * u_bls**2 - 1)) % 3 == 0
    y_bls = ((u_bls - 1) * (2 * u_bls**2 - 1)) // 3
    h1_bls = (u_bls - 1) ** 2 // 3

    # 3. secp256k1
    p_secp = (1 << 256) - (1 << 32) - 977
    r_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    t_secp = p_secp + 1 - r_secp
    disc_secp = 4 * p_secp - t_secp * t_secp
    assert disc_secp % 3 == 0
    y_secp = math.isqrt(disc_secp // 3)
    h1_secp = 1

    return [
        ("bn254", p_bn, r_bn, t_bn, y_bn, h1_bn, 3, True),
        ("bls12_381", p_bls, r_bls, t_bls, y_bls, h1_bls, 4, True),
        ("secp256k1", p_secp, r_secp, t_secp, y_secp, h1_secp, 7, False),
    ]


def main():
    violations = 0
    curves = build_curves()
    result = {
        "curves_tested": len(curves),
        "task_id": "T-8216",
        "theorem": "ECDLP.R391J0.H1",
    }

    h1_ok = 0
    cornacchia_ok = 0
    order_fact_ok = 0
    sextic_ok = 0
    fp_order_r_ok = 0
    fp2_order_annihilated_ok = 0

    for name, p, r, t, y, h1, b, has_g2_sextic in curves:
        p_prime = is_probable_prime(p)
        r_prime = is_probable_prime(r)
        p_mod4_3 = (p % 4 == 3)
        c1 = (4 * p - t * t == 3 * y * y)
        t2 = t * t - 2 * p
        y2 = t * y
        c_h1 = (4 * p * p - t2 * t2 == 3 * y2 * y2)
        hasse_fp2 = (t2 * t2 <= 4 * p * p)

        n_fp = p + 1 - t
        n_twist = p + 1 + t
        n_fp2 = p * p + 1 - t2
        fact_ok = (n_fp == h1 * r) and (n_fp2 == n_fp * n_twist)

        sex1 = (16 * p * p - (t2 + 3 * y2) ** 2 == 3 * (t2 - y2) ** 2)
        sex2 = (16 * p * p - (t2 - 3 * y2) ** 2 == 3 * (t2 + y2) ** 2)
        # Check exact integer sextic twist traces over F_{p^2}
        t2_plus = (t2 + 3 * y2) // 2
        t2_minus = (t2 - 3 * y2) // 2
        g2_divisible_by_r = (
            ((p * p + 1 - t2_plus) % r == 0)
            or ((p * p + 1 - t2_minus) % r == 0)
            or ((p * p + 1 + t2_plus) % r == 0)
            or ((p * p + 1 + t2_minus) % r == 0)
        )

        # Base-field unreduced [r]Q = O and [r-1]Q = -Q
        Q = find_fp_order_r_point(b, p, h1, r)
        negQ = (Q[0], (-Q[1]) % p)
        q_ok = (fp_mul_unreduced(r, Q, p) is None) and (fp_mul_unreduced(r - 1, Q, p) == negQ)

        # Live F_{p^2} non-base-field point annihilation: [#E(F_{p^2})]P = O
        P2 = find_fp2_nonbase_point(b, p)
        negP2 = (P2[0], ((-P2[1][0]) % p, (-P2[1][1]) % p))
        p2_ok = (
            fp2_ec_mul_unreduced(n_fp2, P2, p) is None
            and fp2_ec_mul_unreduced(n_fp2 - 1, P2, p) == negP2
        )

        if c1:
            cornacchia_ok += 1
        else:
            violations += 1
        if c_h1 and hasse_fp2:
            h1_ok += 1
        else:
            violations += 1
        if fact_ok:
            order_fact_ok += 1
        else:
            violations += 1
        if sex1 and sex2 and (not has_g2_sextic or g2_divisible_by_r):
            sextic_ok += 1
        else:
            violations += 1
        if p_prime and r_prime and p_mod4_3 and q_ok:
            fp_order_r_ok += 1
        else:
            violations += 1
        if p2_ok:
            fp2_order_annihilated_ok += 1
        else:
            violations += 1

        result[f"{name}_p_bits"] = p.bit_length()
        result[f"{name}_r_bits"] = r.bit_length()
        result[f"{name}_cornacchia_ok"] = c1
        result[f"{name}_h1_doubling_ok"] = c_h1
        result[f"{name}_fp2_order_fact_ok"] = fact_ok
        result[f"{name}_sextic_g2_r_divides"] = g2_divisible_by_r
        result[f"{name}_fp_unreduced_rQ_ok"] = q_ok
        result[f"{name}_fp2_unreduced_order_ok"] = p2_ok

    result["cornacchia_ok"] = cornacchia_ok
    result["h1_doubling_ok"] = h1_ok
    result["order_fact_ok"] = order_fact_ok
    result["sextic_twist_cornacchia_ok"] = sextic_ok
    result["fp_order_r_ok"] = fp_order_r_ok
    result["fp2_order_annihilated_ok"] = fp2_order_annihilated_ok
    result["violations"] = violations

    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
