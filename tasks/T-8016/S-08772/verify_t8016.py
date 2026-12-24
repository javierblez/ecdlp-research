#!/usr/bin/env python3
"""Self-contained pure-stdlib verifier for T-8016 (J0-4Torsion.3).

Audits the exact 2-power cofactor structure (2 | #E_b and 4 | #E_b),
cubic-residue 2-torsion classification (0 vs 3 rational 2-torsion points),
exact Velu 2-isogeny E_b -> E' (j = 54000, same group order), and exact
(Z/2Z)^2 vs cyclic Z/4Z (full (Z/4Z)^2) 4-torsion subgroup structure across
all 6 sextic twists of 40 inline primes:
  - 20 deterministic primes with p == 1 (mod 12) -> 120 twists
  - 20 deterministic primes with p == 7 (mod 12) -> 120 twists
(240 curves total).

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import json
import time

# 20 deterministic primes with p == 1 (mod 12)
PRIMES_1_MOD_12 = (
    13, 37, 61, 73, 97, 109, 157, 181, 193, 229,
    241, 277, 313, 337, 349, 373, 397, 409, 421, 433,
)

# 20 deterministic primes with p == 7 (mod 12)
PRIMES_7_MOD_12 = (
    19, 31, 43, 67, 79, 103, 127, 139, 151, 163,
    199, 211, 223, 271, 283, 307, 331, 367, 379, 439,
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def prim_root(p: int) -> int:
    facs = []
    n = p - 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
    raise RuntimeError("No primitive root")


def fp_sqrt(x: int, p: int):
    x %= p
    if x == 0:
        return 0
    if legendre(x, p) != 1:
        return None
    if p % 4 == 3:
        return pow(x, (p + 1) // 4, p)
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


def ec_add_j0(p1, p2, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def count_points_general(p: int, a2: int, a4: int, a6: int) -> int:
    """Exact #E(F_p) for y^2 = x^3 + a2*x^2 + a4*x + a6."""
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def velu_2isog_map(pt, x0: int, p: int):
    """Exact Velu 2-isogeny E_b -> E': Y^2 = X^3 - 6*x0*X^2 - 3*x0^2*X."""
    if pt is None:
        return None
    x, y = pt
    u = (x - x0) % p
    if u == 0:
        return None
    inv_u = pow(u, -1, p)
    inv_u2 = (inv_u * inv_u) % p
    X = (u + 3 * x0 + 3 * x0 * x0 * inv_u) % p
    Y = (y * (1 - 3 * x0 * x0 * inv_u2)) % p
    return (X, Y)


def on_velu_target(pt, x0: int, p: int) -> bool:
    if pt is None:
        return True
    X, Y = pt
    rhs = (X * X * X - 6 * x0 * X * X - 3 * x0 * x0 * X) % p
    return (Y * Y - rhs) % p == 0


def audit_prime_family(primes: tuple, expected_mod12: int):
    violations = 0
    twists_total = 0
    odd_order_twists = 0
    even_order_twists = 0
    div4_twists = 0
    v2_eq_1_twists = 0
    pure_z2_sq_twists = 0      # E[4] == E[2] ~= (Z/2Z)^2 (0 elements of order 4)
    cyclic_z4_twists = 0       # E[4] contains cyclic Z/4Z (specifically (Z/4Z)^2, 12 elements of order 4)
    total_order2_pts = 0
    total_order4_pts = 0
    cubic_residue_matches = 0
    velu_2isog_checks = 0
    velu_2isog_ok = 0

    for p in primes:
        if not (is_prime(p) and p % 12 == expected_mod12):
            violations += 1
        g = prim_root(p)
        for k in range(6):
            b = pow(g, k, p)
            twists_total += 1
            order = count_points_general(p, 0, 0, b)

            # Cubic residue test for -b (equivalently b since (-1)^3 = -1)
            neg_b_is_cube = (pow((-b) % p, (p - 1) // 3, p) == 1)

            # Exhaustively find all affine 2-torsion and exact order-4 points in E_b(F_p)
            ord2_pts = []
            ord4_pts = []
            sample_pts = []
            for x in range(p):
                rhs = (x * x * x + b) % p
                if rhs == 0:
                    ord2_pts.append((x, 0))
                elif legendre(rhs, p) == 1:
                    y = fp_sqrt(rhs, p)
                    for ys in (y, (-y) % p):
                        pt = (x, ys)
                        if len(sample_pts) < 8:
                            sample_pts.append(pt)
                        p2 = ec_add_j0(pt, pt, p)
                        if p2 is not None and ec_add_j0(p2, p2, p) is None:
                            ord4_pts.append(pt)

            n2 = len(ord2_pts)
            n4 = len(ord4_pts)
            total_order2_pts += n2
            total_order4_pts += n4

            # Check cubic-residue classification of even-order twists:
            # neg_b_is_cube <=> n2 == 3 <=> 2 | order <=> 4 | order
            is_even = (order % 2 == 0)
            is_div4 = (order % 4 == 0)
            if neg_b_is_cube == (n2 == 3) == is_even == is_div4 and (n2 in (0, 3)):
                cubic_residue_matches += 1
            else:
                violations += 1

            if is_even and not is_div4:
                v2_eq_1_twists += 1
                violations += 1

            if not is_even:
                odd_order_twists += 1
                if n2 != 0 or n4 != 0:
                    violations += 1
            else:
                even_order_twists += 1
                if is_div4:
                    div4_twists += 1
                # Verify exact Velu 2-isogeny from E_b to E': Y^2 = X^3 - 6*x0*X^2 - 3*x0^2*X
                x0 = ord2_pts[0][0]
                a2_iso = (-6 * x0) % p
                a4_iso = (-3 * x0 * x0) % p
                order_iso = count_points_general(p, a2_iso, a4_iso, 0)
                # Verify j(E') = c4^3 / Delta == 54000 mod p
                c4 = (720 * x0 * x0) % p
                delta = (6912 * pow(x0, 6, p)) % p
                j_iso = (pow(c4, 3, p) * pow(delta, -1, p)) % p
                velu_2isog_checks += 1
                pts_ok = all(on_velu_target(velu_2isog_map(pt, x0, p), x0, p) for pt in sample_pts)
                if order_iso == order and j_iso == (54000 % p) and pts_ok:
                    velu_2isog_ok += 1
                else:
                    violations += 1

                # Classify E_b(F_p)[4]: pure (Z/2Z)^2 vs contains cyclic Z/4Z ((Z/4Z)^2)
                if n4 == 0:
                    pure_z2_sq_twists += 1
                elif n4 == 12:
                    # Also verify every order-4 point has x-coord a root of P_4(b, x) = 0
                    for (rx, _ry) in ord4_pts:
                        if (pow(rx, 6, p) + 20 * b * pow(rx, 3, p) - 8 * b * b) % p != 0:
                            violations += 1
                    cyclic_z4_twists += 1
                else:
                    violations += 1

    return {
        "violations": violations,
        "twists_total": twists_total,
        "odd_order_twists": odd_order_twists,
        "even_order_twists": even_order_twists,
        "div4_twists": div4_twists,
        "v2_eq_1_twists": v2_eq_1_twists,
        "pure_z2_sq_twists": pure_z2_sq_twists,
        "cyclic_z4_twists": cyclic_z4_twists,
        "total_order2_pts": total_order2_pts,
        "total_order4_pts": total_order4_pts,
        "cubic_residue_matches": cubic_residue_matches,
        "velu_2isog_checks": velu_2isog_checks,
        "velu_2isog_ok": velu_2isog_ok,
    }


def main():
    t0 = time.monotonic()
    s1 = audit_prime_family(PRIMES_1_MOD_12, 1)
    s7 = audit_prime_family(PRIMES_7_MOD_12, 7)

    violations = s1["violations"] + s7["violations"]
    if s7["cyclic_z4_twists"] != 0 or s7["total_order4_pts"] != 0:
        violations += 1

    elapsed = time.monotonic() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"p == 7 (mod 12) [120 twists]: odd={s7['odd_order_twists']}, "
        f"pure_(Z/2Z)^2={s7['pure_z2_sq_twists']}, cyclic_Z/4Z={s7['cyclic_z4_twists']} "
        f"(order4_pts={s7['total_order4_pts']}), 2-isog={s7['velu_2isog_ok']}/{s7['velu_2isog_checks']}"
    )
    print(
        f"p == 1 (mod 12) [120 twists]: odd={s1['odd_order_twists']}, "
        f"pure_(Z/2Z)^2={s1['pure_z2_sq_twists']}, cyclic_Z/4Z_(Z/4Z)^2={s1['cyclic_z4_twists']} "
        f"(order4_pts={s1['total_order4_pts']}), 2-isog={s1['velu_2isog_ok']}/{s1['velu_2isog_checks']}"
    )

    out = {
        "task": "T-8016",
        "ok": violations == 0,
        "violations": violations,
        "primes_1_mod_12_count": len(PRIMES_1_MOD_12),
        "primes_7_mod_12_count": len(PRIMES_7_MOD_12),
        "total_primes_audited": len(PRIMES_1_MOD_12) + len(PRIMES_7_MOD_12),
        "total_twists_audited": s1["twists_total"] + s7["twists_total"],
        "p7_twists_audited": s7["twists_total"],
        "p7_odd_order_twists": s7["odd_order_twists"],
        "p7_even_order_twists": s7["even_order_twists"],
        "p7_div4_twists": s7["div4_twists"],
        "p7_v2_eq_1_twists": s7["v2_eq_1_twists"],
        "p7_pure_z2_squared_twists": s7["pure_z2_sq_twists"],
        "p7_cyclic_z4_twists": s7["cyclic_z4_twists"],
        "p7_order2_points_total": s7["total_order2_pts"],
        "p7_cyclic_order4_points_total": s7["total_order4_pts"],
        "p7_cubic_residue_classification_matches": s7["cubic_residue_matches"],
        "p7_velu_2isog_verified": s7["velu_2isog_ok"],
        "p1_twists_audited": s1["twists_total"],
        "p1_odd_order_twists": s1["odd_order_twists"],
        "p1_even_order_twists": s1["even_order_twists"],
        "p1_div4_twists": s1["div4_twists"],
        "p1_v2_eq_1_twists": s1["v2_eq_1_twists"],
        "p1_pure_z2_squared_twists": s1["pure_z2_sq_twists"],
        "p1_cyclic_z4_twists": s1["cyclic_z4_twists"],
        "p1_order2_points_total": s1["total_order2_pts"],
        "p1_cyclic_order4_points_total": s1["total_order4_pts"],
        "p1_cubic_residue_classification_matches": s1["cubic_residue_matches"],
        "p1_velu_2isog_verified": s1["velu_2isog_ok"],
        "total_odd_order_twists": s1["odd_order_twists"] + s7["odd_order_twists"],
        "total_pure_z2_squared_twists": s1["pure_z2_sq_twists"] + s7["pure_z2_sq_twists"],
        "total_cyclic_z4_twists": s1["cyclic_z4_twists"] + s7["cyclic_z4_twists"],
        "total_velu_2isog_verified": s1["velu_2isog_ok"] + s7["velu_2isog_ok"],
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
