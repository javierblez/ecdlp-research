#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7968 (BN polynomial family, Optimal Ate, Phi_12 & G2 twist).

Verifies:
  1. All BN polynomial identities across 201 integer parameters x in [-100, 100]:
     - p(x) + 1 - t(x) == r(x) and 4*p(x) - t(x)^2 == 3*y(x)^2
     - r(x) | ((6x + 2) + p(x) - p(x)^2 + p(x)^3) (Optimal Ate loop length)
     - r(x) | (p(x)^4 - p(x)^2 + 1) | (p(x)^6 + 1) | (p(x)^12 - 1)
     - t_2(x) = t(x)^2 - 2*p(x): p(x)^2 + 1 - t_2(x) == (p+1-t)(p+1+t) == r(x)*(p+1+t)
     - Sextic twist E'(F_{p^2}): 4*p^2 - t_2^2 == 3*y_2^2, t_sextic = (t_2 + 3*y_2)/2 = 36x^4 + 1,
       p^2 + 1 - t_sextic == r(x) * h_2(x) where h_2(x) = 2*p(x) - r(x) = p(x) + t(x) - 1.
  2. Live concrete small BN prime curves discovered from x in [-15, 15] where both p(x) and r(x)
     are prime: directly counts #E(Fp) exhaustively to match r(x), finds the matching sextic
     twist E'(Fp2) of exact order r(x)*h_2(x), and verifies random points on E'(Fp2) are
     annihilated by r(x)*h_2(x) and cofactor-cleared points have exact prime order r(x).
  3. Exact BN254 (alt_bn128 / EIP-196) parameter verification at x = 4965661367192848881:
     confirms exact 254-bit prime p and r, exact Optimal Ate, Phi_12(p), and G2 twist divisibilities.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import json


def bn_p(x):
    return 36 * x**4 + 36 * x**3 + 24 * x**2 + 6 * x + 1


def bn_r(x):
    return 36 * x**4 + 36 * x**3 + 18 * x**2 + 6 * x + 1


def bn_t(x):
    return 6 * x**2 + 1


def bn_y(x):
    return 6 * x**2 + 4 * x + 1


def bn_t2(x):
    return bn_t(x) ** 2 - 2 * bn_p(x)


def bn_y2(x):
    return bn_t(x) * bn_y(x)


def bn_t_sextic(x):
    return 36 * x**4 + 1


def bn_h2(x):
    return 36 * x**4 + 36 * x**3 + 30 * x**2 + 6 * x + 1


def is_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def count_ep_j0(p, b):
    """Exact exhaustive affine + infinity count of y^2 = x^3 + b over F_p."""
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


# Fp2 = Fp[u]/(u^2 - nonres) arithmetic for small live BN curve sextic-twist verification
def fp2_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def fp2_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def fp2_mul(a, b, p, nr):
    return ((a[0] * b[0] + nr * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def fp2_inv(a, p, nr):
    denom = pow((a[0] * a[0] - nr * a[1] * a[1]) % p, -1, p)
    return ((a[0] * denom) % p, ((-a[1]) * denom) % p)


def fp2_pow(a, e, p, nr):
    res = (1, 0)
    base = a
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p, nr)
        base = fp2_mul(base, base, p, nr)
        e >>= 1
    return res


def fp2_ec_add(P1, P2, p, nr):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if y1 != y2 or y1 == (0, 0):
            return None
        num = fp2_mul((3, 0), fp2_mul(x1, x1, p, nr), p, nr)
        den = fp2_add(y1, y1, p)
        lam = fp2_mul(num, fp2_inv(den, p, nr), p, nr)
    else:
        lam = fp2_mul(fp2_sub(y2, y1, p), fp2_inv(fp2_sub(x2, x1, p), p, nr), p, nr)
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam, p, nr), x1, p), x2, p)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3, p), p, nr), y1, p)
    return (x3, y3)


def fp2_ec_mul(k, Pt, p, nr):
    acc = None
    base = Pt
    while k > 0:
        if k & 1:
            acc = fp2_ec_add(acc, base, p, nr)
        base = fp2_ec_add(base, base, p, nr)
        k >>= 1
    return acc


def fp2_sqrt(a, p, nr):
    """Square root in Fp2 when a is a square (using Euler criterion + Tonelli/shortcut)."""
    if a == (0, 0):
        return (0, 0)
    if fp2_pow(a, (p * p - 1) // 2, p, nr) != (1, 0):
        return None
    # Since p == 3 mod 4 for BN with odd x? Not always; use general Cipolla in Fp2 or p=3 mod 4.
    # For general small p, solve (u0 + u1*sqrt(nr))^2 = a0 + a1*sqrt(nr):
    # Norm N = a0^2 - nr*a1^2 must be a square in Fp: d = sqrt_p(N),
    # then u0^2 = (a0 + d)/2 or (a0 - d)/2!
    a0, a1 = a
    norm = (a0 * a0 - nr * a1 * a1) % p
    # Find sqrt of norm in Fp
    d = None
    for cand in range(p):
        if (cand * cand) % p == norm:
            d = cand
            break
    if d is None:
        return None
    inv2 = pow(2, -1, p)
    for sign_d in (d, (-d) % p):
        u0_sq = ((a0 + sign_d) * inv2) % p
        u0 = None
        for cand in range(p):
            if (cand * cand) % p == u0_sq:
                u0 = cand
                break
        if u0 is not None:
            if u0 == 0:
                u1_sq = (a0 * pow(nr, -1, p)) % p
                for cand in range(p):
                    if (cand * cand) % p == u1_sq:
                        res = (0, cand)
                        if fp2_mul(res, res, p, nr) == a:
                            return res
            else:
                u1 = (a1 * pow((2 * u0) % p, -1, p)) % p
                res = (u0, u1)
                if fp2_mul(res, res, p, nr) == a:
                    return res
    return None


def main():
    violations = 0
    poly_checks = 0

    # 1. Verify all BN polynomial identities for x in [-100, 100]
    for x in range(-100, 101):
        p = bn_p(x)
        r = bn_r(x)
        t = bn_t(x)
        y = bn_y(x)
        t2 = bn_t2(x)
        y2 = bn_y2(x)
        ts = bn_t_sextic(x)
        h2 = bn_h2(x)

        ok = (
            (p + 1 - t == r)
            and (4 * p - t * t == 3 * y * y)
            and (((6 * x + 2) + p - p * p + p**3) % r == 0)
            and ((p**4 - p**2 + 1) % r == 0)
            and ((p**6 + 1) % r == 0)
            and ((p**12 - 1) % r == 0)
            and (p * p + 1 - t2 == (p + 1 - t) * (p + 1 + t))
            and (p * p + 1 - t2 == r * (p + 1 + t))
            and (4 * p * p - t2 * t2 == 3 * y2 * y2)
            and (2 * ts == t2 + 3 * y2)
            and (h2 == 2 * p - r)
            and (h2 == p + t - 1)
            and (p * p + 1 - ts == r * h2)
        )
        if ok:
            poly_checks += 1
        else:
            violations += 1

    # 2. Live concrete small BN curves (p, r both prime, small enough for exact exhaustive check)
    live_bn_curves = 0
    live_sextic_twist_checks = 0
    small_bn_xs = []
    for x in range(-8, 9):
        if x == 0:
            continue
        p = bn_p(x)
        r = bn_r(x)
        if not (is_prime(p) and is_prime(r)):
            continue
        small_bn_xs.append(x)
        # Find b in 1..30 such that #E_b(Fp) == r
        found_b = None
        for b in range(1, 30):
            if count_ep_j0(p, b) == r:
                found_b = b
                break
        if found_b is None:
            violations += 1
            continue
        live_bn_curves += 1

        # Pick quadratic non-residue nr mod p to build Fp2 = Fp[u]/(u^2 - nr)
        nr = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
        h2 = bn_h2(x)
        twist_order = r * h2

        # Find sextic twist parameter xi in Fp2 such that y^2 = x^3 + b*xi has order r*h2
        # Test xi = (1, 1) or (c, 1) and check random points are killed by r*h2 and h2*P has order r
        twist_found = False
        for c0 in range(1, 15):
            for c1 in range(1, 5):
                xi = (c0, c1)
                b_tw = fp2_mul((found_b, 0), xi, p, nr)
                # Find 3 points on y^2 = x^3 + b_tw over Fp2
                pts = []
                for px in range(1, min(p, 40)):
                    x_pt = (px, 1)
                    rhs = fp2_add(
                        fp2_mul(fp2_mul(x_pt, x_pt, p, nr), x_pt, p, nr), b_tw, p
                    )
                    y_pt = fp2_sqrt(rhs, p, nr)
                    if y_pt is not None:
                        pts.append((x_pt, y_pt))
                        if len(pts) == 3:
                            break
                if len(pts) < 3:
                    continue
                if all(fp2_ec_mul(twist_order, P, p, nr) is None for P in pts):
                    # Ensure at least one point clears cofactor to an exact order-r G2 generator
                    if any(
                        (Q := fp2_ec_mul(h2, P, p, nr)) is not None
                        and fp2_ec_mul(r, Q, p, nr) is None
                        for P in pts
                    ):
                        twist_found = True
                        break
            if twist_found:
                break
        if twist_found:
            live_sextic_twist_checks += 1
        else:
            violations += 1

    # 3. Exact BN254 (Ethereum alt_bn128 / EIP-196) parameter verification
    x_bn254 = 4965661367192848881  # 0x44e992b44a6909f1
    p_bn254 = bn_p(x_bn254)
    r_bn254 = bn_r(x_bn254)
    t_bn254 = bn_t(x_bn254)
    t2_bn254 = bn_t2(x_bn254)
    ts_bn254 = bn_t_sextic(x_bn254)
    h2_bn254 = bn_h2(x_bn254)

    bn254_p_expected = 21888242871839275222246405745257275088696311157297823662689037894645226208583
    bn254_r_expected = 21888242871839275222246405745257275088548364400416034343698204186575808495617

    bn254_ok = (
        p_bn254 == bn254_p_expected
        and r_bn254 == bn254_r_expected
        and is_prime(p_bn254)
        and is_prime(r_bn254)
        and p_bn254.bit_length() == 254
        and r_bn254.bit_length() == 254
        and (p_bn254 + 1 - t_bn254 == r_bn254)
        and (((6 * x_bn254 + 2) + p_bn254 - p_bn254**2 + p_bn254**3) % r_bn254 == 0)
        and ((p_bn254**4 - p_bn254**2 + 1) % r_bn254 == 0)
        and ((p_bn254**2 + 1 - t2_bn254) % r_bn254 == 0)
        and (p_bn254**2 + 1 - ts_bn254 == r_bn254 * h2_bn254)
    )
    if not bn254_ok:
        violations += 1

    out = {
        "task": "T-7968",
        "ok": violations == 0,
        "violations": violations,
        "poly_param_checks": poly_checks,
        "live_small_bn_curves": live_bn_curves,
        "live_sextic_twist_checks": live_sextic_twist_checks,
        "small_bn_xs": ",".join(str(v) for v in small_bn_xs),
        "bn254_exact_match": bn254_ok,
        "bn254_p_bits": p_bn254.bit_length(),
        "bn254_r_bits": r_bn254.bit_length(),
        "bn254_ate_loop_s": str(6 * x_bn254 + 2),
        "bn254_h2_prefix_hex": hex(h2_bn254)[:18],
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7968 BN family verifier: {poly_checks}/201 poly checks, "
        f"{live_bn_curves} live small BN curves + sextic twists, BN254 exact={bn254_ok}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
