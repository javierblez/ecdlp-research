#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8217 (ECDLP.R391J0.H2):
Verifies the BN254 (alt_bn128, u = 4965661367192848881) G_2 sextic-twist trace
collapse t' = 36*u^4 + 1 and exact cofactor h_2(u) = 2*p(u) - r(u):
  1. Exact H2 polynomial identities at u = 4965661367192848881;
  2. 20-base Miller-Rabin primality of p(u) and r(u), plus gcd(r, h_2) = 1;
  3. Base-field G_1 verification on E(F_p): y^2 = x^3 + 3 (unreduced [r]G_1 = O);
  4. Live F_{p^2} = F_p[i]/(i^2 + 1) verification on the official BN254 G_2
     sextic twist E'(F_{p^2}): y^2 = x^3 + 3/(9 + i):
       - 20 deterministic points Q_j in E'(F_{p^2}): unreduced [h_2*r]Q_j = O
         and [h_2*r - 1]Q_j = -Q_j;
       - cofactor-cleared R_j = [h_2]Q_j: R_j != O, unreduced [r]R_j = O,
         and [r - 1]R_j = -R_j (certifying exact prime-order-r G_2 subgroup);
       - exact verification of the official EIP-197 BN254 G_2 generator.
"""

import json
import math

U_BN254 = 4965661367192848881
NUM_TWIST_POINTS = 20

# Official EIP-197 BN254 G_2 generator on E'(F_{p^2}): y^2 = x^3 + 3/(9 + i)
EIP197_G2_X = (
    10857046999023057135944570762232829481370756359578518086990519993285655852781,
    11559732032986387107991004021392285783925812861821192530917403151452391805634,
)
EIP197_G2_Y = (
    8495653923123431417604973247489272438418190587263600148770280649306958101930,
    4082367875863433681332203403145435568316851327593401208105741076214120093531,
)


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


# --- F_{p^2} = F_p[i] / (i^2 + 1) ---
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
    assert p % 4 == 3
    if a == (0, 0):
        return (0, 0)
    a0, a1 = a
    norm = (a0 * a0 + a1 * a1) % p
    if pow(norm, (p - 1) // 2, p) != 1:
        return None
    s_norm = pow(norm, (p + 1) // 4, p)
    inv2 = (p + 1) // 2
    for delta in (((a0 + s_norm) * inv2) % p, ((a0 - s_norm) * inv2) % p):
        if delta == 0:
            neg_a0 = (-a0) % p
            if pow(neg_a0, (p - 1) // 2, p) == 1:
                y1 = pow(neg_a0, (p + 1) // 4, p)
                cand = (0, y1)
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


def fp2_on_curve(pt, b_twist, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    x3 = fp2_mul(fp2_mul(x, x, p), x, p)
    return fp2_mul(y, y, p) == fp2_add(x3, b_twist, p)


def fp2_neg(pt, p: int):
    if pt is None:
        return None
    x, y = pt
    return (x, ((-y[0]) % p, (-y[1]) % p))


def main():
    violations = 0
    u = U_BN254
    p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
    t = 6 * u**2 + 1
    r = 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1
    y = 6 * u**2 + 4 * u + 1
    t2 = t * t - 2 * p
    t_prime = 36 * u**4 + 1
    y_prime = 36 * u**4 + 48 * u**3 + 24 * u**2 + 8 * u + 1
    h2 = 36 * u**4 + 36 * u**3 + 30 * u**2 + 6 * u + 1
    order_g2 = h2 * r

    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    h2_cornacchia = (4 * p - t * t == 3 * y * y)
    h2_trace_collapse = (t2 + 3 * t * y == 2 * t_prime)
    h2_order_factor = (p * p + 1 - t_prime == r * h2)
    h2_cofactor_eq = (h2 == 2 * p - r) and (h2 == p + t - 1)
    h2_twist_cornacchia = (4 * p * p - t_prime * t_prime == 3 * y_prime * y_prime)
    h2_coprime_r = (math.gcd(r, h2) == 1) and (h2 - r == 12 * u * u)

    if not (
        p_prime
        and r_prime
        and h2_cornacchia
        and h2_trace_collapse
        and h2_order_factor
        and h2_cofactor_eq
        and h2_twist_cornacchia
        and h2_coprime_r
    ):
        violations += 1

    # Base-field G_1 check: G_1 = (1, 2) on y^2 = x^3 + 3
    G1 = (1, 2)
    g1_ok = (
        (G1[1] ** 2 - (G1[0] ** 3 + 3)) % p == 0
        and fp_mul_unreduced(r, G1, p) is None
        and fp_mul_unreduced(r - 1, G1, p) == (1, p - 2)
    )
    if not g1_ok:
        violations += 1

    # Official BN254 G_2 sextic twist E'(F_{p^2}): y^2 = x^3 + 3/(9 + i)
    b_twist = fp2_mul((3, 0), fp2_inv((9, 1), p), p)
    G2_eip = (EIP197_G2_X, EIP197_G2_Y)
    eip197_g2_ok = (
        fp2_on_curve(G2_eip, b_twist, p)
        and fp2_ec_mul_unreduced(r, G2_eip, p) is None
        and fp2_ec_mul_unreduced(r - 1, G2_eip, p) == fp2_neg(G2_eip, p)
    )
    if not eip197_g2_ok:
        violations += 1

    # 20 deterministic points Q_j on E'(F_{p^2}) verifying [h_2*r]Q_j = O and [r]([h_2]Q_j) = O
    twist_h2r_ok = 0
    twist_cofactor_clear_ok = 0
    found = 0
    c0 = 1
    while found < NUM_TWIST_POINTS:
        x = (c0, c0 + 2)
        c0 += 1
        x3 = fp2_mul(fp2_mul(x, x, p), x, p)
        rhs = fp2_add(x3, b_twist, p)
        yv = fp2_sqrt(rhs, p)
        if yv is None or yv == (0, 0):
            continue
        Q = (x, yv)
        assert fp2_on_curve(Q, b_twist, p)
        found += 1

        if (
            fp2_ec_mul_unreduced(order_g2, Q, p) is None
            and fp2_ec_mul_unreduced(order_g2 - 1, Q, p) == fp2_neg(Q, p)
        ):
            twist_h2r_ok += 1
        else:
            violations += 1

        R_pt = fp2_ec_mul_unreduced(h2, Q, p)
        if (
            R_pt is not None
            and fp2_ec_mul_unreduced(r, R_pt, p) is None
            and fp2_ec_mul_unreduced(r - 1, R_pt, p) == fp2_neg(R_pt, p)
        ):
            twist_cofactor_clear_ok += 1
        else:
            violations += 1

    result = {
        "bn254_u_str": str(u),
        "curve": "BN254",
        "eip197_g2_generator_ok": eip197_g2_ok,
        "g1_basepoint_ok": g1_ok,
        "h2_bits": h2.bit_length(),
        "h2_cofactor_eq_2p_sub_r": h2_cofactor_eq,
        "h2_coprime_r": h2_coprime_r,
        "h2_cornacchia_ok": h2_cornacchia,
        "h2_order_factor_ok": h2_order_factor,
        "h2_trace_collapse_ok": h2_trace_collapse,
        "h2_twist_cornacchia_ok": h2_twist_cornacchia,
        "p_bits": p.bit_length(),
        "p_probable_prime": p_prime,
        "r_bits": r.bit_length(),
        "r_probable_prime": r_prime,
        "task_id": "T-8217",
        "theorem": "ECDLP.R391J0.H2",
        "twist_cofactor_clear_ok": twist_cofactor_clear_ok,
        "twist_h2r_annihilates_ok": twist_h2r_ok,
        "twist_points_tested": NUM_TWIST_POINTS,
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
