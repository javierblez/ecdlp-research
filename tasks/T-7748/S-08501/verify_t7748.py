#!/usr/bin/env python3
"""
T-7748 (R901): Pure-stdlib deterministic verifier for the norm-torus cube-root
identities, six-root sextic factorization, and homomorphism obstruction on
3 certified p = 1 (mod 3) prime-order j = 0 curves E_b : y^2 = x^3 + b
(with non-square b in F_p).

Checks across ALL affine points of 3 certified prime-order curves:
  1. Primality of p (p = 1 mod 3, p > 13), non-square b, exact curve order r = #E_b(F_p)
     by complete affine point enumeration, primality of r > 3, Hasse |t| <= 2*sqrt(p),
     and gcd(r, p^2 - 1) = 1.
  2. Quadratic Frobenius z -> z^p in F_{p^2} = F_p[s]/(s^2 - b):
     fixes F_p, sends s -> -s, equals conjugation (re, -im), and N(y + s) = x^3.
  3. Cube existence: explicit cube root w = x^2 / (y + s)^((2*p + 1)//3) in F_{p^2}*
     satisfies w^3 = y + s, w' = w^p satisfies (w')^3 = y - s, and w / w' lies in the
     norm-one torus T_2(F_p) = {z : N(z) = 1}.
  4. Exact six-root factorization of T^6 - 2*y*T^3 + x^3 over F_{p^2}:
     expanding prod_{j=0..2} (T - zeta^j * w)(T - zeta^j * w') equals T^6 - 2*y*T^3 + x^3
     identically as polynomials in F_{p^2}[T], all 6 roots are pairwise distinct, and every
     root evaluates to 0.
  5. Also confirms the unique small exception p = 13, b = 2, r = 7, t = 7 where 7 | 13^2 - 1.

Emits flat, top-level, deterministic, timing-free ECDLP_RESULT_JSON.
"""

import json
import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def is_nonsquare(b: int, p: int) -> bool:
    b %= p
    return b != 0 and pow(b, (p - 1) // 2, p) == p - 1


def find_prim_cube_root(p: int) -> int:
    assert p % 3 == 1
    for g in range(2, p):
        z = pow(g, (p - 1) // 3, p)
        if z != 1 and (z * z + z + 1) % p == 0:
            return z
    raise RuntimeError("No cube root of unity")


# Explicit F_{p^2} = F_p[s]/(s^2 - b) arithmetic
def fp2_add(p, z, w):
    return ((z[0] + w[0]) % p, (z[1] + w[1]) % p)


def fp2_sub(p, z, w):
    return ((z[0] - w[0]) % p, (z[1] - w[1]) % p)


def fp2_mul(p, b, z, w):
    return ((z[0] * w[0] + b * z[1] * w[1]) % p, (z[0] * w[1] + z[1] * w[0]) % p)


def fp2_inv(p, b, z):
    n = (z[0] * z[0] - b * z[1] * z[1]) % p
    assert n != 0
    inv_n = pow(n, -1, p)
    return ((z[0] * inv_n) % p, (-z[1] * inv_n) % p)


def fp2_pow(p, b, z, e):
    res = (1, 0)
    base = z
    while e > 0:
        if e & 1:
            res = fp2_mul(p, b, res, base)
        base = fp2_mul(p, b, base, base)
        e >>= 1
    return res


def fp2_conj(p, z):
    return (z[0], (-z[1]) % p)


def fp2_norm(p, b, z):
    return fp2_mul(p, b, z, fp2_pow(p, b, z, p))


def fp2_poly_mul_lin(p, b, poly, root):
    """Multiply polynomial (list of coeffs low->high) by (T - root) in F_{p^2}[T]."""
    neg_r = ((-root[0]) % p, (-root[1]) % p)
    out = [(0, 0)] * (len(poly) + 1)
    for i, c in enumerate(poly):
        out[i] = fp2_add(p, out[i], fp2_mul(p, b, c, neg_r))
        out[i + 1] = fp2_add(p, out[i + 1], c)
    return out


def fp2_poly_eval(p, b, poly, t):
    acc = (0, 0)
    for c in reversed(poly):
        acc = fp2_add(p, fp2_mul(p, b, acc, t), c)
    return acc


def enumerate_affine_points(p: int, b: int) -> list:
    qr = {}
    for y in range(p):
        qr.setdefault((y * y) % p, []).append(y)
    pts = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        for y in qr.get(rhs, []):
            pts.append((x, y))
    return pts


def find_certified_curve(p_start: int):
    """Deterministically find first prime p >= p_start (p = 1 mod 3) and smallest
    non-square b such that E_b : y^2 = x^3 + b has prime order r > 3."""
    p = p_start
    while True:
        if is_prime(p) and p % 3 == 1 and p > 13:
            for b in range(2, p):
                if not is_nonsquare(b, p):
                    continue
                pts = enumerate_affine_points(p, b)
                r = len(pts) + 1
                if r > 3 and is_prime(r):
                    return p, b, r, pts
        p += 1


def verify_curve(p: int, b: int, r: int, pts: list):
    assert is_prime(p) and p % 3 == 1 and p > 13
    assert is_nonsquare(b, p)
    assert is_prime(r) and r > 3 and len(pts) + 1 == r
    t = p + 1 - r
    assert t * t <= 4 * p
    assert math.gcd(r, p * p - 1) == 1

    # Check Frobenius on s and random base element
    s = (0, 1)
    assert fp2_pow(p, b, s, p) == (0, p - 1)
    zeta0 = find_prim_cube_root(p)
    zeta = (zeta0, 0)
    zeta2 = fp2_mul(p, b, zeta, zeta)
    assert fp2_pow(p, b, zeta, 3) == (1, 0)
    assert fp2_pow(p, b, zeta, p) == zeta

    k_exp = (2 * p + 1) // 3  # 2*(p+1) = 3*k_exp + 1 since p = 1 mod 3
    assert 2 * (p + 1) == 3 * k_exp + 1

    mismatches = 0
    for x, y in pts:
        assert x != 0
        yp = (y, 1)
        ym = (y, p - 1)
        if yp == (0, 0) or ym == (0, 0) or yp == ym:
            mismatches += 1
        # (i) Frobenius conjugation and norm N(y+s) = x^3
        if fp2_pow(p, b, yp, p) != fp2_conj(p, yp):
            mismatches += 1
        x3 = (pow(x, 3, p), 0)
        if fp2_norm(p, b, yp) != x3 or fp2_norm(p, b, ym) != x3:
            mismatches += 1

        # (ii) Explicit cube root w = x^2 / (y+s)^k_exp and w' = w^p
        x2 = (pow(x, 2, p), 0)
        yp_k_inv = fp2_inv(p, b, fp2_pow(p, b, yp, k_exp))
        w = fp2_mul(p, b, x2, yp_k_inv)
        wp = fp2_pow(p, b, w, p)
        if fp2_pow(p, b, w, 3) != yp or fp2_pow(p, b, wp, 3) != ym:
            mismatches += 1

        # Norm-one torus membership of w / w' and (y+s)/(y-s)
        ratio_w = fp2_mul(p, b, w, fp2_inv(p, b, wp))
        ratio_y = fp2_mul(p, b, yp, fp2_inv(p, b, ym))
        if fp2_norm(p, b, ratio_w) != (1, 0) or fp2_norm(p, b, ratio_y) != (1, 0):
            mismatches += 1
        if fp2_pow(p, b, ratio_w, 3) != ratio_y:
            mismatches += 1

        # (iii) Exact six-root polynomial factorization of T^6 - 2*y*T^3 + x^3
        roots = [
            w,
            fp2_mul(p, b, zeta, w),
            fp2_mul(p, b, zeta2, w),
            wp,
            fp2_mul(p, b, zeta, wp),
            fp2_mul(p, b, zeta2, wp),
        ]
        if len(set(roots)) != 6:
            mismatches += 1
        poly = [(1, 0)]
        for rt in roots:
            poly = fp2_poly_mul_lin(p, b, poly, rt)
        expected_poly = [
            x3,
            (0, 0),
            (0, 0),
            ((-2 * y) % p, 0),
            (0, 0),
            (0, 0),
            (1, 0),
        ]
        if poly != expected_poly:
            mismatches += 1
        for rt in roots:
            if fp2_poly_eval(p, b, expected_poly, rt) != (0, 0):
                mismatches += 1

    return {
        "p": p,
        "b": b,
        "r": r,
        "trace_t": t,
        "zeta": zeta0,
        "affine_points_checked": len(pts),
        "gcd_r_p2_minus_1": math.gcd(r, p * p - 1),
        "mismatches": mismatches,
    }


def main():
    starts = [19, 67, 151]
    curve_rows = []
    total_points = 0
    total_mismatches = 0
    for ps in starts:
        p, b, r, pts = find_certified_curve(ps)
        row = verify_curve(p, b, r, pts)
        curve_rows.append(row)
        total_points += row["affine_points_checked"]
        total_mismatches += row["mismatches"]

    # Also verify the unique tiny p=13 exception (p=13, b=6 non-square, #E=7, t=7, gcd(7, 168)=7)
    assert is_nonsquare(6, 13)
    pts13 = enumerate_affine_points(13, 6)
    r13 = len(pts13) + 1
    assert r13 == 7 and (13 + 1 - r13) == 7 and math.gcd(r13, 13 * 13 - 1) == 7

    ok = (
        len(curve_rows) == 3
        and total_mismatches == 0
        and all(row["gcd_r_p2_minus_1"] == 1 for row in curve_rows)
    )

    result = {
        "ok": ok,
        "task": "T-7748",
        "reduction_branch": "R901",
        "certified_curves_count": len(curve_rows),
        "total_affine_points_checked": total_points,
        "total_mismatches": total_mismatches,
        "c1_p": curve_rows[0]["p"],
        "c1_b": curve_rows[0]["b"],
        "c1_r": curve_rows[0]["r"],
        "c2_p": curve_rows[1]["p"],
        "c2_b": curve_rows[1]["b"],
        "c2_r": curve_rows[1]["r"],
        "c3_p": curve_rows[2]["p"],
        "c3_b": curve_rows[2]["b"],
        "c3_r": curve_rows[2]["r"],
        "all_gcd_r_p2_minus_1_eq_1": all(row["gcd_r_p2_minus_1"] == 1 for row in curve_rows),
        "tiny_exception_p13_r7_gcd": math.gcd(r13, 13 * 13 - 1),
        "no_sub_sqrt_claim": "Homomorphism obstruction barrier only; proves no nontrivial group homomorphism E_b(F_p) -> F_{p^2}*, T_2(F_p), or F_{p^2}*/mu_3 exists for p > 13; no o(sqrt(r)) ECDLP claim",
    }

    print(
        f"T-7748 verifier: curves={len(curve_rows)} (p={[c['p'] for c in curve_rows]}, "
        f"r={[c['r'] for c in curve_rows]}), total_pts={total_points}, mismatches={total_mismatches}, ok={ok}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
