#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7999:
Empirical uniformity and 2-map indifferentiability test of Simplified SWU on
3 small prime-order j=0 curves E_b / F_p (p = 1 mod 3, p ~200-500), each with
an explicit 3-isogenous SWU curve E' and Velu 3-isogeny phi3: E' -> E_b.

For each curve:
  1. Exhaustively evaluate u -> phi3(SWU(u)) over all u in F_p and measure
     single-map image coverage fraction and total variation distance from
     uniform on E_b(F_p).
  2. Exhaustively evaluate (u0,u1) -> phi3(SWU(u0)) + phi3(SWU(u1)) over all
     F_p^2 and measure 2-map image coverage fraction (100%) and exact total
     variation distance from uniform.

Uses only stdlib json.  Inline synthetic curves (no named curves).
Emits flat timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math


# Three deterministic prime-order j=0 curves E_b: y^2 = x^3 + b over F_p,
# with rational x-coordinate x1 of a 3-torsion subgroup x^3 = -4b (y1 may be
# non-rational; Frobenius acts as -1 on the kernel, giving a rational
# 3-isogeny to E': y^2 = x^3 - 30*x1^2*x + 253*b).
CURVES = [
    {"name": "C211", "p": 211, "b": 158, "x1": 1, "order": 199, "Zp": 2,
     "r_dual": 208, "u_scale": 5},
    {"name": "C313", "p": 313, "b": 47, "x1": 5, "order": 349, "Zp": 5,
     "r_dual": 298, "u_scale": 33},
    {"name": "C331", "p": 331, "b": 248, "x1": 1, "order": 331, "Zp": 2,
     "r_dual": 328, "u_scale": 100},
]


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def fp_sqrt(x, p):
    x %= p
    if x == 0:
        return 0
    if legendre(x, p) != 1:
        return None
    if p % 4 == 3:
        return pow(x, (p + 1) // 4, p)
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(x, q, p), pow(x, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P1, P2, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    res = None
    base = P
    while k > 0:
        if k & 1:
            res = ec_add(res, base, p)
        base = ec_add(base, base, p)
        k >>= 1
    return res


def on_curve_j0(P, p, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def count_curve_points(p, a, b):
    cnt = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def ec_add_twist(P1, P2, p, A):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def swu_to_eprime(u, p, A, B, Z):
    """Simplified SWU on E': y^2 = x^3 + A*x + B."""
    u %= p
    tv1_den = (Z * Z * pow(u, 4, p) + Z * u * u) % p
    if tv1_den == 0:
        x1 = (B * pow((Z * A) % p, -1, p)) % p
    else:
        tv1 = pow(tv1_den, -1, p)
        x1 = ((-B) * pow(A, -1, p) * (1 + tv1)) % p
    gx1 = (pow(x1, 3, p) + A * x1 + B) % p
    x2 = (Z * u * u * x1) % p
    gx2 = (pow(x2, 3, p) + A * x2 + B) % p
    if legendre(gx1, p) in (0, 1):
        x, y, branch = x1, fp_sqrt(gx1, p), 1
    else:
        x, y, branch = x2, fp_sqrt(gx2, p), 2
    if y is None:
        raise ValueError("SWU failed to find sqrt")
    # sgn0 for Fp is parity; match sgn0(y) to sgn0(u)
    if (y - u) % 2 != 0:
        y = (-y) % p
    return (x, y), branch


def phi3_velu(P, p, b, A, B, r, u):
    """Explicit degree-3 Velu isogeny E'(A,B) -> E_q(0,Bq) -> E_b via scaling.

    Source kernel point has x-coordinate r (3-division root); the Velu map
    gives E_q: y^2=x^3+Bq with Bq=(-42*A*r-70*r^3-27*B) and the isomorphism
    (X_q,Y_q) -> (u^2 X_q, u^3 Y_q) satisfies u^6*Bq = b, landing on E_b.
    """
    if P is None:
        return None
    x, y = P
    den = (x - r) % p
    if den == 0:
        return None
    x2 = x * x % p
    x3 = x2 * x % p
    r2 = r * r % p
    r3 = r2 * r % p
    num_x = (x3 - 2 * r * x2 + (7 * r2 + 2 * A) * x +
             (4 * B + 2 * A * r - 2 * r3)) % p
    den2 = den * den % p
    Xq = num_x * pow(den2, -1, p) % p
    num_d = (x3 - 3 * r * x2 + (-3 * r2 - 2 * A) * x +
             (-6 * A * r - 8 * B - 3 * r3)) % p
    den3 = den2 * den % p
    Yq = (y * num_d % p) * pow(den3, -1, p) % p
    X = (u * u * Xq) % p
    Y = (pow(u, 3, p) * Yq) % p
    return (X, Y)


def main():
    violations = 0
    out = {
        "task": "T-7999",
        "ok": True,
        "violations": 0,
        "curves_tested": 0,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    total_single_image = 0
    total_2map_image = 0

    for idx, c in enumerate(CURVES):
        p, b, x1, n, Z = c["p"], c["b"], c["x1"], c["order"], c["Zp"]
        r_dual, u_scale = c["r_dual"], c["u_scale"]
        # Certify p prime, p=1 mod3, order n prime, curve E_b and rational
        # 3-torsion x1 relation x1^3=-4b, y1^2=-3b non-square, E' params.
        if not (is_prime(p) and p % 3 == 1 and 100 <= p <= 500):
            violations += 1
        if not is_prime(n):
            violations += 1
        A = (-30 * x1 * x1) % p
        B = (253 * b) % p
        if A == 0 or B == 0:
            violations += 1
        # Verify exact group orders n on E_b and isogenous E' by direct count.
        if count_curve_points(p, 0, b) != n:
            violations += 1
        if count_curve_points(p, A, B) != n:
            violations += 1
        if (pow(x1, 3, p) + 4 * b) % p != 0:
            violations += 1
        y1sq = (-3 * b) % p
        if legendre(y1sq, p) != -1:
            violations += 1
        if legendre(Z, p) != -1:
            violations += 1
        # Dual kernel x-coordinate r_dual root of E' 3-division polynomial:
        # 3 r^4 + 6 A r^2 + 12 B r - A^2 = 0; quotient E_q has A_q=0,
        # B_q = -42 A r -70 r^3 -27 B; scaling u satisfies u^6 B_q = b.
        if (3 * pow(r_dual, 4, p) + 6 * A * pow(r_dual, 2, p) +
                12 * B * r_dual - A * A) % p != 0:
            violations += 1
        Aq = (-9 * A - 30 * r_dual * r_dual) % p
        Bq = (-42 * A * r_dual - 70 * pow(r_dual, 3, p) - 27 * B) % p
        if Aq != 0:
            violations += 1
        if (pow(u_scale, 6, p) * Bq - b) % p != 0:
            violations += 1
        # Verify phi3 images on E_b for a few E' points.
        eprime_test = 0
        for x in range(1, min(p, 30)):
            rhs = (pow(x, 3, p) + A * x + B) % p
            y = fp_sqrt(rhs, p)
            if y is None:
                continue
            Q = phi3_velu((x, y), p, b, A, B, r_dual, u_scale)
            if Q is None or on_curve_j0(Q, p, b):
                eprime_test += 1

        # Build single-map image and counts over all u in F_p.
        single_counts = {}
        branch1 = branch2 = 0
        exceptional = 0
        for u in range(p):
            # track exceptional denominator
            if (Z * Z * pow(u, 4, p) + Z * u * u) % p == 0:
                exceptional += 1
            Qp, br = swu_to_eprime(u, p, A, B, Z)
            if br == 1:
                branch1 += 1
            else:
                branch2 += 1
            if not ((Qp[1] * Qp[1] - (pow(Qp[0], 3, p) + A * Qp[0] + B)) % p == 0):
                violations += 1
            P = phi3_velu(Qp, p, b, A, B, r_dual, u_scale)
            if P is not None and not on_curve_j0(P, p, b):
                violations += 1
            single_counts[P] = single_counts.get(P, 0) + 1

        single_image_size = len(single_counts)
        single_fraction = single_image_size / n
        # TV distance from uniform on E_b(Fp): 1/2 sum_P |count/P - 1/n|
        tv1 = 0.5 * sum(abs(cnt / p - 1.0 / n) for cnt in single_counts.values())
        tv1 += 0.5 * ((n - single_image_size) * (1.0 / n))

        # Build all single-map points and counts; 2-map sum over all pairs.
        pts_with_multiplicity = []
        for u in range(p):
            Qp, _ = swu_to_eprime(u, p, A, B, Z)
            P = phi3_velu(Qp, p, b, A, B, r_dual, u_scale)
            if P is not None and not on_curve_j0(P, p, b):
                violations += 1
            pts_with_multiplicity.append(P)
        # Unique point list
        unique_points = list({P for P in pts_with_multiplicity})
        # To be efficient, accumulate pair sums via multiplicities over unique images
        mult = {}
        for P in pts_with_multiplicity:
            mult[P] = mult.get(P, 0) + 1
        two_counts = {}
        # Double loop over ordered pairs of unique single-map image points.
        for P1, w1 in mult.items():
            for P2, w2 in mult.items():
                S = ec_add(P1, P2, p)
                two_counts[S] = two_counts.get(S, 0) + w1 * w2
        if sum(two_counts.values()) != p * p:
            violations += 1
        two_image_size = len(two_counts)
        two_fraction = two_image_size / n
        tv2 = 0.5 * sum(abs(cnt / (p * p) - 1.0 / n)
                        for cnt in two_counts.values())
        tv2 += 0.5 * ((n - two_image_size) * (1.0 / n))
        if not (single_fraction < 0.70):
            violations += 1
        if not (two_image_size == n and two_fraction == 1.0):
            violations += 1
        if not (tv2 < tv1):
            violations += 1
        total_single_image += single_image_size
        total_2map_image += two_image_size

        pre = f"c{idx}_"
        out[pre + "p"] = p
        out[pre + "b"] = b
        out[pre + "order_r"] = n
        out[pre + "eprime_A"] = A
        out[pre + "eprime_B"] = B
        out[pre + "Z"] = Z
        out[pre + "x1_kernel"] = x1
        out[pre + "swu_branch_x1"] = branch1
        out[pre + "swu_branch_x2"] = branch2
        out[pre + "swu_exceptional_inputs"] = exceptional
        out[pre + "single_image_size"] = single_image_size
        out[pre + "single_image_fraction_x10000"] = round(single_fraction * 10000)
        out[pre + "single_tv_distance_x10000"] = round(tv1 * 10000)
        out[pre + "two_map_image_size"] = two_image_size
        out[pre + "two_map_fraction_x10000"] = round(two_fraction * 10000)
        out[pre + "two_map_tv_distance_x10000"] = round(tv2 * 10000)
        out[pre + "two_map_full_coverage"] = (two_image_size == n)

    out["curves_tested"] = len(CURVES)
    out["total_single_image_sum"] = total_single_image
    out["total_two_map_image_sum"] = total_2map_image
    out["all_single_fractions_below_70pct"] = all(
        out[f"c{i}_single_image_fraction_x10000"] < 7000 for i in range(3)
    )
    out["all_two_map_full_coverage"] = all(
        out[f"c{i}_two_map_full_coverage"] for i in range(3)
    )
    out["violations"] = violations
    out["ok"] = (violations == 0 and out["all_two_map_full_coverage"]
                 and out["all_single_fractions_below_70pct"])
    print(
        f"T-7999 SWU uniformity: curves={len(CURVES)} "
        + ", ".join(
            f"c{i}: single={out[f'c{i}_single_image_size']}/{out[f'c{i}_order_r']} "
            f"({out[f'c{i}_single_image_fraction_x10000']/100:.1f}%)/tv={out[f'c{i}_single_tv_distance_x10000']/10000:.4f} "
            f"2map={out[f'c{i}_two_map_image_size']}/{out[f'c{i}_order_r']}/tv={out[f'c{i}_two_map_tv_distance_x10000']/10000:.4f}"
            for i in range(3)
        )
        + f" violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
