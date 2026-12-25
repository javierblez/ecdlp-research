#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9348 (D-07):
3-isogeny / conductor-3 suborder Z[3*omega] vs maximal order Z[omega] GLV
kernel lattice Lagrange-reduced bases and Babai-rounded L_inf decomposition
norms across 10 certified prime-order ordinary j=0 curves with p in [2^18, 2^22]."""

import json
import math
import random
import sys
import time

SEED = 9348
N_CURVES = 10
N_SCALARS = 1000


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_3(p: int):
    sq = tonelli_shanks(-3 % p, p)
    if sq % 2 == 0:
        sq = p - sq
    a, b = 2 * p, sq
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    s = math.isqrt(rem // 3)
    assert b * b + 3 * s * s == 4 * p
    return b, s


def find_cube_root_unity(p: int) -> int:
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError(f"No cube root mod {p}")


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
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    # Intentionally NO k %= r so [r]G = O is genuinely tested.
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, p)
        acc = ec_add(acc, acc, p)
        k >>= 1
    return res


def lagrange_reduce_2d(v1, v2):
    """Exact 2D Gauss-Lagrange lattice basis reduction over Z^2."""
    u = list(v1)
    v = list(v2)
    while True:
        nu = u[0] * u[0] + u[1] * u[1]
        nv = v[0] * v[0] + v[1] * v[1]
        if nv < nu:
            u, v = v, u
            nu, nv = nv, nu
        dot = u[0] * v[0] + u[1] * v[1]
        # Nearest integer round(dot / nu)
        if dot >= 0:
            q = (2 * dot + nu) // (2 * nu)
        else:
            q = -((-2 * dot + nu) // (2 * nu))
        if q == 0:
            return (u[0], u[1]), (v[0], v[1])
        v = [v[0] - q * u[0], v[1] - q * u[1]]


def nearest_int_div(num: int, den: int) -> int:
    """Exact round-to-nearest integer of num / den with den > 0."""
    assert den > 0
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def babai_decompose(k: int, v1, v2):
    """Exact Babai rounding of (k, 0) onto lattice spanned by (v1, v2):
    (k, 0) = b1 * v1 + b2 * v2 with b1 = (k * v2_y)/det, b2 = (-k * v1_y)/det."""
    det = v1[0] * v2[1] - v1[1] * v2[0]
    if det < 0:
        v2 = (-v2[0], -v2[1])
        det = -det
    # Solve c1*v1 + c2*v2 ~= (k, 0)
    c1 = nearest_int_div(k * v2[1], det)
    c2 = nearest_int_div(-k * v1[1], det)
    k1 = k - c1 * v1[0] - c2 * v2[0]
    k2 = -c1 * v1[1] - c2 * v2[1]
    return k1, k2


def find_10_certified_j0_curves():
    """Sample 10 distinct certified prime-order j=0 curves across p in [2^18, 2^22]
    with p = 1 (mod 3) and b in {1, 2, 3, 5, 7}."""
    curves = []
    # Spread start points cleanly across [2^18, 2^22] so all bit sizes 18..22 are represented
    lo, hi = 1 << 18, 1 << 22
    step = (hi - lo) // (N_CURVES + 1)
    used_p = set()
    for idx in range(N_CURVES):
        p = (lo + (idx + 1) * step) | 1
        while True:
            if p not in used_p and p % 3 == 1 and is_prime(p):
                L, S = cornacchia_4p_3(p)
                cand_orders = sorted({
                    p + 1 + L,
                    p + 1 - L,
                    p + 1 + (L + 3 * S) // 2,
                    p + 1 - (L + 3 * S) // 2,
                    p + 1 + (L - 3 * S) // 2,
                    p + 1 - (L - 3 * S) // 2,
                })
                prime_orders = [r for r in cand_orders if is_prime(r) and r != p and r % 6 == 1]
                found_curve = None
                for b in (1, 2, 3, 5, 7):
                    P = None
                    for x in range(1, 200):
                        y = tonelli_shanks((x * x * x + b) % p, p)
                        if y is not None and y != 0:
                            P = (x, y)
                            break
                    if P is None:
                        continue
                    matched = [r for r in prime_orders if ec_mul(r, P, p) is None]
                    if len(matched) == 1:
                        r = matched[0]
                        assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                        assert ec_mul(r - 1, P, p) == ec_neg(P, p)
                        omega = find_cube_root_unity(p)
                        lam0 = find_cube_root_unity(r)
                        phi_P = ((omega * P[0]) % p, P[1])
                        lam = lam0 if ec_mul(lam0, P, p) == phi_P else (r - 1 - lam0) % r
                        assert ec_mul(lam, P, p) == phi_P
                        found_curve = {
                            "p": p,
                            "b": b,
                            "r": r,
                            "G": P,
                            "omega": omega,
                            "lam": lam,
                        }
                        break
                if found_curve is not None:
                    used_p.add(p)
                    curves.append(found_curve)
                    break
            p += 2
    return curves


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = find_10_certified_j0_curves()
    violations = 0

    l1_v1_ratios = []
    l1_v2_ratios = []
    l3_w1_ratios = []
    l3_w2_ratios = []
    l1_mean_linf = []
    l1_max_linf = []
    l3_mean_linf = []
    l3_max_linf = []
    ratio_mean_list = []
    ratio_max_list = []
    ec_checks = 0

    for cv in curves:
        p, r, G, omega, lam = cv["p"], cv["r"], cv["G"], cv["omega"], cv["lam"]
        lam3 = (3 * lam) % r
        sqrt_r = math.sqrt(r)

        # Kernel lattice L_1 = {(a, c) : a + c*lam = 0 mod r}
        v1, v2 = lagrange_reduce_2d((r, 0), ((-lam) % r, 1))
        # Verify exact determinant r and lattice membership
        if abs(v1[0] * v2[1] - v1[1] * v2[0]) != r:
            violations += 1
        if (v1[0] + v1[1] * lam) % r != 0 or (v2[0] + v2[1] * lam) % r != 0:
            violations += 1

        # Kernel lattice L_3 = {(a, c) : a + 3*c*lam = 0 mod r}
        w1, w2 = lagrange_reduce_2d((r, 0), ((-lam3) % r, 1))
        if abs(w1[0] * w2[1] - w1[1] * w2[0]) != r:
            violations += 1
        if (w1[0] + w1[1] * lam3) % r != 0 or (w2[0] + w2[1] * lam3) % r != 0:
            violations += 1

        # Verify Lagrange reduction conditions |u| <= |v| and 2|u.v| <= |u|^2
        for a_vec, b_vec in ((v1, v2), (w1, w2)):
            na = a_vec[0] ** 2 + a_vec[1] ** 2
            nb = b_vec[0] ** 2 + b_vec[1] ** 2
            dot = abs(a_vec[0] * b_vec[0] + a_vec[1] * b_vec[1])
            if na > nb or 2 * dot > na:
                violations += 1

        l1_v1_ratios.append(math.hypot(*v1) / sqrt_r)
        l1_v2_ratios.append(math.hypot(*v2) / sqrt_r)
        l3_w1_ratios.append(math.hypot(*w1) / sqrt_r)
        l3_w2_ratios.append(math.hypot(*w2) / sqrt_r)

        phi_G = ((omega * G[0]) % p, G[1])
        phi3_G = ec_mul(3, phi_G, p)

        norm1_list = []
        norm3_list = []
        for idx in range(N_SCALARS):
            k = rng.randrange(1, r)
            k1, k2 = babai_decompose(k, v1, v2)
            if (k1 + k2 * lam - k) % r != 0:
                violations += 1
            norm1_list.append(max(abs(k1), abs(k2)) / sqrt_r)

            m1, m2 = babai_decompose(k, w1, w2)
            if (m1 + m2 * lam3 - k) % r != 0:
                violations += 1
            norm3_list.append(max(abs(m1), abs(m2)) / sqrt_r)

            # Spot-check actual elliptic curve point equation on 10 scalars per curve (100 total)
            if idx < 10:
                Q = ec_mul(k, G, p)
                Q1 = ec_add(ec_mul(k1, G, p), ec_mul(k2, phi_G, p), p)
                Q3 = ec_add(ec_mul(m1, G, p), ec_mul(m2, phi3_G, p), p)
                ec_checks += 2
                if Q1 != Q or Q3 != Q:
                    violations += 1

        mean1 = sum(norm1_list) / N_SCALARS
        max1 = max(norm1_list)
        mean3 = sum(norm3_list) / N_SCALARS
        max3 = max(norm3_list)
        l1_mean_linf.append(mean1)
        l1_max_linf.append(max1)
        l3_mean_linf.append(mean3)
        l3_max_linf.append(max3)
        ratio_mean_list.append(mean3 / mean1)
        ratio_max_list.append(max3 / max1)

        print(
            f"[p={p} b={cv['b']} r={r}] |v1|/sr={l1_v1_ratios[-1]:.3f} |v2|/sr={l1_v2_ratios[-1]:.3f} "
            f"|w1|/sr={l3_w1_ratios[-1]:.3f} |w2|/sr={l3_w2_ratios[-1]:.3f} | "
            f"mean1={mean1:.4f} mean3={mean3:.4f} (ratio={mean3/mean1:.4f}) "
            f"max1={max1:.4f} max3={max3:.4f} (ratio={max3/max1:.4f})",
            file=sys.stderr,
        )

    agg_mean1 = sum(l1_mean_linf) / len(l1_mean_linf)
    agg_max1 = sum(l1_max_linf) / len(l1_max_linf)
    agg_mean3 = sum(l3_mean_linf) / len(l3_mean_linf)
    agg_max3 = sum(l3_max_linf) / len(l3_max_linf)
    agg_ratio_mean = sum(ratio_mean_list) / len(ratio_mean_list)
    agg_ratio_max = sum(ratio_max_list) / len(ratio_max_list)
    sqrt3 = math.sqrt(3.0)

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9348_glv3.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "scalars_per_curve": N_SCALARS,
        "total_scalars_tested": len(curves) * N_SCALARS,
        "ec_point_checks_passed": ec_checks,
        "mean_l1_v1_l2_over_sqrt_r": round(sum(l1_v1_ratios) / len(l1_v1_ratios), 4),
        "mean_l1_v2_l2_over_sqrt_r": round(sum(l1_v2_ratios) / len(l1_v2_ratios), 4),
        "mean_l3_w1_l2_over_sqrt_r": round(sum(l3_w1_ratios) / len(l3_w1_ratios), 4),
        "mean_l3_w2_l2_over_sqrt_r": round(sum(l3_w2_ratios) / len(l3_w2_ratios), 4),
        "mean_l1_babai_linf_over_sqrt_r": round(agg_mean1, 4),
        "mean_l1_max_linf_over_sqrt_r": round(agg_max1, 4),
        "mean_l3_babai_linf_over_sqrt_r": round(agg_mean3, 4),
        "mean_l3_max_linf_over_sqrt_r": round(agg_max3, 4),
        "ratio_l3_over_l1_mean_linf": round(agg_ratio_mean, 4),
        "ratio_l3_over_l1_max_linf": round(agg_ratio_max, 4),
        "min_curve_ratio_mean_linf": round(min(ratio_mean_list), 4),
        "max_curve_ratio_mean_linf": round(max(ratio_mean_list), 4),
        "sqrt3_threshold": round(sqrt3, 4),
        "exceeds_sqrt3_on_mean": agg_ratio_mean >= sqrt3,
        "exceeds_sqrt3_on_max": agg_ratio_max >= sqrt3,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
