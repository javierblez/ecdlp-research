#!/usr/bin/env python3
"""
T-8515 Verifier: Barreto-Naehrig (BN) Pairing-Friendly Family (k = 12, j = 0)
Polynomial Identities, Exact Embedding Degree k = 12, G_1 Primality, and
Sextic-Twist G_2 Cofactor h_2(u) = 2*p(u) - r(u) (pure Python stdlib).

Covers:
  - All prime BN pairs (p(u), r(u)) for u in [-200, 200] (23 curves >= 15)
  - Exact BN254 / alt_bn128 seed u = 4965661367192848881 (b = 3)
Total: 24 certified BN curves.
"""

import json
import math

BN254_U = 4965661367192848881
U_MIN = -200
U_MAX = 200


def bn_params(u):
    p = 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1
    t = 6 * u**2 + 1
    r = 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1
    y_cm = 6 * u**2 + 4 * u + 1
    h2 = 36 * u**4 + 36 * u**3 + 30 * u**2 + 6 * u + 1
    return p, t, r, y_cm, h2


def is_prime(n):
    """Deterministic Miller-Rabin for <2^64 and 20-base strong MR for 254-bit BN254."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
        if a % n == 0:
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


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


# -------- Base-field E_b(F_p): y^2 = x^3 + b --------

def fp_on_curve(pt, b, p):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def fp_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def fp_add(p1, p2, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def fp_mul_unreduced(k, pt, p):
    if k == 0 or pt is None:
        return None
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = fp_add(res, cur, p)
        cur = fp_add(cur, cur, p)
        k >>= 1
    return res


def brute_count_fp(b, p):
    cnt = 1  # O
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_g1_curve(p, r, preferred_b=None):
    """Find minimal b >= 2 (or preferred_b first) with |E_b(F_p)| = r and generator G1."""
    candidates = ([preferred_b] if preferred_b is not None else []) + [
        b for b in range(2, 100) if b != preferred_b
    ]
    for b in candidates:
        if b % p == 0:
            continue
        # Find 2 distinct affine points to eliminate accidental small-order coincidence
        pts = []
        for x in range(1, min(p, 200)):
            y = sqrt_mod((pow(x, 3, p) + b) % p, p)
            if y is not None and y != 0:
                pts.append((x, y))
                if len(pts) >= 2:
                    break
        if not pts:
            continue
        G1 = pts[0]
        if fp_mul_unreduced(r, G1, p) is None and fp_mul_unreduced(r - 1, G1, p) == fp_neg(G1, p):
            if len(pts) < 2 or fp_mul_unreduced(r, pts[1], p) is None:
                return b, G1
    return None, None


# -------- Quadratic extension F_{p^2} = F_p[i] / (i^2 - eta) --------

def find_non_square_fp(p):
    if p % 4 == 3:
        return p - 1  # -1 is a non-square mod p
    for a in range(2, p):
        if pow(a, (p - 1) // 2, p) == p - 1:
            return a
    raise RuntimeError("no non-square found")


def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_neg(u, p):
    return ((-u[0]) % p, (-u[1]) % p)


def fp2_mul(u, v, eta, p):
    return (
        (u[0] * v[0] + eta * u[1] * v[1]) % p,
        (u[0] * v[1] + u[1] * v[0]) % p,
    )


def fp2_sq(u, eta, p):
    return fp2_mul(u, u, eta, p)


def fp2_inv(u, eta, p):
    denom = (u[0] * u[0] - eta * u[1] * u[1]) % p
    inv_d = pow(denom, -1, p)
    return ((u[0] * inv_d) % p, ((-u[1]) * inv_d) % p)


def fp2_pow(u, e, eta, p):
    res = (1, 0)
    cur = u
    while e > 0:
        if e & 1:
            res = fp2_mul(res, cur, eta, p)
        cur = fp2_sq(cur, eta, p)
        e >>= 1
    return res


def fp2_sqrt(u, eta, p):
    """Exact square root in F_{p^2} using norm reduction to F_p."""
    a, b = u
    if a == 0 and b == 0:
        return (0, 0)
    if b == 0:
        r = sqrt_mod(a, p)
        if r is not None:
            return (r, 0)
        # a is non-square => a / eta is square in F_p
        r2 = sqrt_mod((a * pow(eta, -1, p)) % p, p)
        if r2 is not None:
            return (0, r2)
        return None
    norm = (a * a - eta * b * b) % p
    delta = sqrt_mod(norm, p)
    if delta is None:
        return None
    inv2 = (p + 1) // 2
    for cand_x2 in (((a + delta) * inv2) % p, ((a - delta) * inv2) % p):
        x = sqrt_mod(cand_x2, p)
        if x is not None and x != 0:
            y = (b * pow((2 * x) % p, -1, p)) % p
            if fp2_sq((x, y), eta, p) == u:
                return (x, y)
    return None


def fp2_on_curve(pt, b_twist, eta, p):
    if pt is None:
        return True
    x, y = pt
    y2 = fp2_sq(y, eta, p)
    x3 = fp2_mul(fp2_sq(x, eta, p), x, eta, p)
    return y2 == fp2_add(x3, b_twist, p)


def fp2_pt_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], fp2_neg(pt[1], p))


def fp2_pt_add(p1, p2, eta, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if fp2_add(y1, y2, p) == (0, 0):
            return None
        num = fp2_mul((3 % p, 0), fp2_sq(x1, eta, p), eta, p)
        den = fp2_add(y1, y1, p)
        lam = fp2_mul(num, fp2_inv(den, eta, p), eta, p)
    else:
        num = fp2_sub(y2, y1, p)
        den = fp2_sub(x2, x1, p)
        lam = fp2_mul(num, fp2_inv(den, eta, p), eta, p)
    x3 = fp2_sub(fp2_sub(fp2_sq(lam, eta, p), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), eta, p), y1, p)
    return (x3, y3)


def fp2_mul_unreduced(k, pt, eta, p):
    if k == 0 or pt is None:
        return None
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = fp2_pt_add(res, cur, eta, p)
        cur = fp2_pt_add(cur, cur, eta, p)
        k >>= 1
    return res


def find_sextic_nonresidue_fp2(eta, p):
    """Find xi in F_{p^2}^* that is neither a square nor a cube."""
    e2 = (p * p - 1) // 2
    e3 = (p * p - 1) // 3
    for a in range(1, min(p, 500)):
        xi = (a, 1)
        if fp2_pow(xi, e2, eta, p) != (1, 0) and fp2_pow(xi, e3, eta, p) != (1, 0):
            return xi
    raise RuntimeError("no sextic nonresidue found")


def find_g2_twist_and_certify(p, b, r, h2):
    """
    Construct the sextic twist E'(F_{p^2}) of order r * h2 (D-type b/xi or M-type b*xi),
    certify unreduced [r * h2]Q == O, and extract a prime-order G2 = [h2]Q of exact order r.
    """
    eta = find_non_square_fp(p)
    xi = find_sextic_nonresidue_fp2(eta, p)
    b_fp2 = (b % p, 0)
    b_d = fp2_mul(b_fp2, fp2_inv(xi, eta, p), eta, p)
    b_m = fp2_mul(b_fp2, xi, eta, p)
    order_tw = r * h2

    for ttype, b_tw in (("D", b_d), ("M", b_m)):
        # Find deterministic points Q on E'(F_{p^2})
        for x0 in range(1, min(p, 200)):
            x = (x0, 1 % p)
            x3 = fp2_mul(fp2_sq(x, eta, p), x, eta, p)
            rhs = fp2_add(x3, b_tw, p)
            y = fp2_sqrt(rhs, eta, p)
            if y is None or y == (0, 0):
                continue
            Q = (x, y)
            if fp2_mul_unreduced(order_tw, Q, eta, p) is not None:
                break  # Wrong twist type
            G2 = fp2_mul_unreduced(h2, Q, eta, p)
            if G2 is not None:
                rG2 = fp2_mul_unreduced(r, G2, eta, p)
                rm1G2 = fp2_mul_unreduced(r - 1, G2, eta, p)
                if rG2 is None and rm1G2 == fp2_pt_neg(G2, p):
                    return True, ttype, eta, b_tw, Q, G2
    return False, None, eta, None, None, None


def brute_count_fp2(b_tw, eta, p):
    """Exact brute-force count of |E'(F_{p^2})| for small primes p."""
    cnt = 1  # O
    e2 = (p * p - 1) // 2
    for x0 in range(p):
        for x1 in range(p):
            x = (x0, x1)
            x3 = fp2_mul(fp2_sq(x, eta, p), x, eta, p)
            rhs = fp2_add(x3, b_tw, p)
            if rhs == (0, 0):
                cnt += 1
            elif fp2_pow(rhs, e2, eta, p) == (1, 0):
                cnt += 2
    return cnt


def main():
    violations = 0

    # Collect all prime BN pairs in [-200, 200] + exact BN254
    seeds = []
    for u in range(U_MIN, U_MAX + 1):
        if u == 0:
            continue
        p, t, r, y_cm, h2 = bn_params(u)
        if p > 10 and is_prime(p) and is_prime(r):
            seeds.append(u)
    seeds_small_sorted = sorted(seeds, key=lambda u: bn_params(u)[0])
    all_seeds = seeds_small_sorted + [BN254_U]

    total_seeds = len(all_seeds)
    trace_eq_ok = 0
    cornacchia_ok = 0
    phi12_ok = 0
    k12_minimal_ok = 0
    h2_formula_ok = 0
    g1_cert_ok = 0
    g2_cert_ok = 0
    brute_g1_count = 0
    brute_g1_ok = 0
    brute_g2_count = 0
    brute_g2_ok = 0

    out = {
        "task": "T-8515",
        "search_range": f"[{U_MIN},{U_MAX}]",
        "range_prime_pairs": len(seeds),
        "total_curves_incl_bn254": total_seeds,
        "bn254_u": str(BN254_U),
    }

    for u in all_seeds:
        p, t, r, y_cm, h2 = bn_params(u)

        # (a) Trace & Cornacchia norm identities
        if p + 1 - t == r:
            trace_eq_ok += 1
        else:
            violations += 1

        if 4 * p - t * t == 3 * y_cm * y_cm:
            cornacchia_ok += 1
        else:
            violations += 1

        if h2 == 2 * p - r:
            h2_formula_ok += 1
        else:
            violations += 1

        # (b) Exact embedding degree k = 12: Phi_12(p) == 0 mod r and p^d != 1 mod r for 1 <= d < 12
        phi12_mod = (pow(p, 4, r) - pow(p, 2, r) + 1) % r
        if phi12_mod == 0:
            phi12_ok += 1
        else:
            violations += 1

        minimal = all(pow(p, d, r) != 1 for d in range(1, 12)) and (pow(p, 12, r) == 1)
        if minimal:
            k12_minimal_ok += 1
        else:
            violations += 1

        # (c) G_1 prime-order curve E_b(F_p)
        pref_b = 3 if u == BN254_U else None
        b, G1 = find_g1_curve(p, r, preferred_b=pref_b)
        if b is not None and fp_on_curve(G1, b, p):
            g1_cert_ok += 1
        else:
            violations += 1
            continue

        # Direct brute-force point count on all small BN curves with p < 100,000
        if p < 100000:
            brute_g1_count += 1
            exact_n = brute_count_fp(b, p)
            if exact_n == r:
                brute_g1_ok += 1
            else:
                violations += 1

        # (d) Sextic-twist G_2 over F_{p^2}: order r * h_2
        tw_ok, ttype, eta, b_tw, Q_tw, G2 = find_g2_twist_and_certify(p, b, r, h2)
        if tw_ok:
            g2_cert_ok += 1
        else:
            violations += 1

        # Direct brute-force |E'(F_{p^2})| on tiny BN curves (p <= 120)
        if tw_ok and p <= 120:
            brute_g2_count += 1
            exact_n2 = brute_count_fp2(b_tw, eta, p)
            if exact_n2 == r * h2:
                brute_g2_ok += 1
            else:
                violations += 1

        # Record explicit summary fields for the 5 smallest curves + BN254
        if u in seeds_small_sorted[:5]:
            tag = f"u_{'m' if u < 0 else 'p'}{abs(u)}"
            out[f"{tag}_p"] = p
            out[f"{tag}_r"] = r
            out[f"{tag}_h2"] = h2
            out[f"{tag}_b"] = b
            out[f"{tag}_twist_type"] = ttype
        elif u == BN254_U:
            out["bn254_p_bits"] = p.bit_length()
            out["bn254_r_bits"] = r.bit_length()
            out["bn254_b"] = b
            out["bn254_twist_type"] = ttype
            out["bn254_g1_ok"] = (b == 3 and fp_on_curve(G1, b, p))
            out["bn254_g2_ok"] = tw_ok

    out["small_5_seeds"] = ",".join(str(u) for u in seeds_small_sorted[:5])
    out["trace_eq_ok"] = trace_eq_ok
    out["cornacchia_ok"] = cornacchia_ok
    out["h2_formula_ok"] = h2_formula_ok
    out["phi12_ok"] = phi12_ok
    out["k12_minimal_ok"] = k12_minimal_ok
    out["g1_cert_ok"] = g1_cert_ok
    out["g2_cert_ok"] = g2_cert_ok
    out["brute_g1_count"] = brute_g1_count
    out["brute_g1_ok"] = brute_g1_ok
    out["brute_g2_count"] = brute_g2_count
    out["brute_g2_ok"] = brute_g2_ok
    out["violations"] = violations
    out["hypothesis_supported"] = (
        violations == 0
        and len(seeds) >= 15
        and trace_eq_ok == total_seeds
        and cornacchia_ok == total_seeds
        and phi12_ok == total_seeds
        and k12_minimal_ok == total_seeds
        and g1_cert_ok == total_seeds
        and g2_cert_ok == total_seeds
        and brute_g1_count >= 5
        and brute_g1_ok == brute_g1_count
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
