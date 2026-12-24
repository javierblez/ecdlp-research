#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8259:
Tests the falsifiable hypothesis over F_1009 on E: y^2 = x^3 + 7 (a = 0, b = 7):
  Part 1: 4x4 Sylvester resultant f_4(x1, x2, x3, x4) = Res_z(f_3(x1,x2,z), f_3(x3,x4,z))
          interpolated from 17 evaluation points along the stated slice (t, t+1, t+2, t+3)
          AND along generic non-parallel slices (t, 2t+1, 3t+2, 5t+3) and (t, 3t+1, 7t+2, 11t+3)
          to diagnose the exact degree drop caused by constant differences x1-x2 = -1, x3-x4 = -1.
  Part 2: Exact polynomial expansion of S(x1) = prod_{k=0}^2 f_3(beta^k * x1, x2, z) across
          20 seeded generic (x2, z) pairs for BOTH the literal stated value beta = 336
          (where 336^2 + 336 + 1 = 225 != 0 mod 1009) and the true primitive cube roots of
          unity beta in {374, 634} (where beta^2 + beta + 1 = 0 mod 1009).
  Part 3: Independent sanity check verifying f_4(x(P1), x(P2), x(P3), x(P4)) = 0 on 25
          group-law 4-tuples P1 + P2 + P3 + P4 = O on E(F_1009).

Emits flat, timing-free ECDLP_RESULT_JSON. No general o(sqrt(r)) claim.
"""

import json
import random

P = 1009
A = 0
B = 7
BETA_LITERAL = 336


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def f3_coeffs_in_z(x1: int, x2: int):
    """Return coefficients (c2, c1, c0) of f_3(x1, x2, z) = c2*z^2 + c1*z + c0 mod P."""
    c2 = pow((x1 - x2) % P, 2, P)
    c1 = (-2 * (((x1 + x2) * (x1 * x2 + A) + 2 * B) % P)) % P
    c0 = (pow((x1 * x2 - A) % P, 2, P) - 4 * B * (x1 + x2)) % P
    return c2, c1, c0


def det4_mod(M) -> int:
    """Exact 4x4 determinant modulo P via Gaussian elimination (no floating point)."""
    mat = [[v % P for v in row] for row in M]
    det = 1
    for col in range(4):
        pivot = None
        for r in range(col, 4):
            if mat[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return 0
        if pivot != col:
            mat[col], mat[pivot] = mat[pivot], mat[col]
            det = (-det) % P
        pv = mat[col][col]
        det = (det * pv) % P
        inv_pv = pow(pv, -1, P)
        for r in range(col + 1, 4):
            if mat[r][col] != 0:
                factor = (mat[r][col] * inv_pv) % P
                for c in range(col, 4):
                    mat[r][c] = (mat[r][c] - factor * mat[col][c]) % P
    return det


def f4_sylvester(x1: int, x2: int, x3: int, x4: int) -> int:
    """Exact 4x4 Sylvester resultant Res_z(f_3(x1,x2,z), f_3(x3,x4,z)) mod P."""
    a2, a1, a0 = f3_coeffs_in_z(x1, x2)
    b2, b1, b0 = f3_coeffs_in_z(x3, x4)
    syl = [
        [a2, a1, a0, 0],
        [0, a2, a1, a0],
        [b2, b1, b0, 0],
        [0, b2, b1, b0],
    ]
    d = det4_mod(syl)
    # Cross-check with closed-form 2x2 resultant identity:
    # Res(a2 z^2 + a1 z + a0, b2 z^2 + b1 z + b0) = (a2 b0 - a0 b2)^2 - (a2 b1 - a1 b2)(a1 b0 - a0 b1)
    d_closed = (
        pow((a2 * b0 - a0 * b2) % P, 2, P)
        - ((a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1))
    ) % P
    assert d == d_closed, "Sylvester determinant mismatch"
    return d


def poly_mul(p1, p2):
    """Exact polynomial multiplication over F_P (coefficients low-to-high)."""
    out = [0] * (len(p1) + len(p2) - 1)
    for i, a in enumerate(p1):
        if a == 0:
            continue
        for j, b in enumerate(p2):
            out[i + j] = (out[i + j] + a * b) % P
    return out


def poly_add(p1, p2):
    n = max(len(p1), len(p2))
    out = [0] * n
    for i in range(n):
        v1 = p1[i] if i < len(p1) else 0
        v2 = p2[i] if i < len(p2) else 0
        out[i] = (v1 + v2) % P
    return out


def poly_eval(coeffs, x: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % P
    return acc


def poly_degree(coeffs) -> int:
    for d in range(len(coeffs) - 1, -1, -1):
        if coeffs[d] % P != 0:
            return d
    return -1


def lagrange_interpolate(xs, ys):
    """Exact Lagrange interpolation over F_P returning low-to-high coefficients."""
    n = len(xs)
    res = [0] * n
    for i in range(n):
        basis = [1]
        denom = 1
        xi = xs[i]
        for j in range(n):
            if i == j:
                continue
            xj = xs[j]
            basis = poly_mul(basis, [(-xj) % P, 1])
            denom = (denom * (xi - xj)) % P
        scale = (ys[i] * pow(denom, -1, P)) % P
        scaled = [(c * scale) % P for c in basis]
        res = poly_add(res, scaled)
    return res


def interpolate_slice(slice_fn, num_pts: int = 17):
    xs = list(range(num_pts))
    ys = [f4_sylvester(*slice_fn(t)) for t in xs]
    coeffs = lagrange_interpolate(xs, ys)
    # Cross-check interpolated polynomial at 10 extra unseen points t = 100..109
    extra_ok = all(
        poly_eval(coeffs, t) == f4_sylvester(*slice_fn(t))
        for t in range(100, 110)
    )
    deg = poly_degree(coeffs)
    return coeffs, deg, extra_ok


def f3_poly_in_x1(scale: int, x2: int, z: int):
    """Return low-to-high coefficients of f_3(scale * x1, x2, z) as a quadratic in x1."""
    # f_3(X, x2, z) = (X - x2)^2 z^2 - 2((X + x2)(X x2 + A) + 2 B) z + ((X x2 - A)^2 - 4 B (X + x2))
    # Since f_3 is S_3-symmetric, f_3(X, x2, z) = f_3(x2, z, X) = c2*X^2 + c1*X + c0!
    c2, c1, c0 = f3_coeffs_in_z(x2, z)
    return [c0, (c1 * scale) % P, (c2 * scale * scale) % P]


def test_cm_symmetrization(beta_val: int, pairs):
    """Expand S(x1) = prod_{k=0}^2 f_3(beta^k * x1, x2, z) for each (x2, z) in pairs."""
    b0 = 1
    b1 = beta_val % P
    b2 = (beta_val * beta_val) % P
    non_mult3_nonzero_total = 0
    pairs_zero_non_mult3 = 0
    max_deg = -1
    for x2, z in pairs:
        p0 = f3_poly_in_x1(b0, x2, z)
        p1 = f3_poly_in_x1(b1, x2, z)
        p2 = f3_poly_in_x1(b2, x2, z)
        prod = poly_mul(poly_mul(p0, p1), p2)
        # Verify prod matches direct pointwise evaluation at 7 points x1 = 0..6
        for x1 in range(7):
            lhs = poly_eval(prod, x1)
            rhs = 1
            for sc in (b0, b1, b2):
                a2, a1, a0 = f3_coeffs_in_z((sc * x1) % P, x2)
                val = (a2 * z * z + a1 * z + a0) % P
                rhs = (rhs * val) % P
            assert lhs == rhs
        deg = poly_degree(prod)
        if deg > max_deg:
            max_deg = deg
        bad = sum(1 for d, c in enumerate(prod) if (d % 3 != 0) and (c % P != 0))
        non_mult3_nonzero_total += bad
        if bad == 0:
            pairs_zero_non_mult3 += 1
    return pairs_zero_non_mult3, non_mult3_nonzero_total, max_deg


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def main():
    assert is_prime(P) and P % 3 == 1
    assert (4 * A ** 3 + 27 * B ** 2) % P != 0

    # Check beta = 336 vs true primitive cube roots of unity mod 1009
    beta_literal_poly_val = (BETA_LITERAL ** 2 + BETA_LITERAL + 1) % P
    true_betas = [b for b in range(2, P) if (b * b + b + 1) % P == 0]
    assert true_betas == [374, 634]

    # Part 1: f_4 univariate slice interpolation (17 points)
    # (a) Stated parallel-shift slice (t, t+1, t+2, t+3)
    coeffs_lit, deg_lit, extra_lit_ok = interpolate_slice(
        lambda t: (t, t + 1, t + 2, t + 3), num_pts=17
    )
    # (b) Generic non-parallel slices with non-constant differences x1-x2, x3-x4
    coeffs_gen1, deg_gen1, extra_gen1_ok = interpolate_slice(
        lambda t: (t, 2 * t + 1, 3 * t + 2, 5 * t + 3), num_pts=17
    )
    coeffs_gen2, deg_gen2, extra_gen2_ok = interpolate_slice(
        lambda t: (t, 3 * t + 1, 7 * t + 2, 11 * t + 3), num_pts=17
    )
    # Also check a parallel-pair slice (t, t+1, 2t+2, 2t+3) -> one pair constant diff, one pair linear
    _, deg_half_deg, extra_half_ok = interpolate_slice(
        lambda t: (t, t + 1, 2 * t + 2, 2 * t + 3), num_pts=17
    )

    # Part 2: CM-symmetrized S(x1) = prod_{k=0}^2 f_3(beta^k * x1, x2, z) on 20 seeded pairs
    rng = random.Random(20268259)
    pairs = []
    while len(pairs) < 20:
        x2 = rng.randrange(1, P)
        z = rng.randrange(1, P)
        if x2 != z:
            pairs.append((x2, z))

    lit_zero_pairs, lit_bad_coeffs, lit_max_deg = test_cm_symmetrization(BETA_LITERAL, pairs)
    b374_zero_pairs, b374_bad_coeffs, b374_max_deg = test_cm_symmetrization(374, pairs)
    b634_zero_pairs, b634_bad_coeffs, b634_max_deg = test_cm_symmetrization(634, pairs)

    # Part 3: Group-law sanity check: f_4(x(P1), x(P2), x(P3), x(P4)) = 0 for P1+P2+P3+P4 = O
    pts = []
    for x in range(P):
        y = tonelli_shanks((x * x * x + B) % P, P)
        if y is not None and y != 0:
            pts.append((x, y))
    f4_group_law_ok = 0
    for _ in range(25):
        while True:
            P1, P2, P3 = rng.sample(pts, 3)
            P4 = ec_neg(ec_add(ec_add(P1, P2), P3))
            if P4 is not None and len({P1[0], P2[0], P3[0], P4[0]}) == 4:
                break
        if f4_sylvester(P1[0], P2[0], P3[0], P4[0]) == 0:
            f4_group_law_ok += 1

    # Literal hypothesis check:
    # (1) deg(f_4(t, t+1, t+2, t+3)) == 12 AND
    # (2) beta = 336 satisfies beta^2 + beta + 1 == 0 mod 1009 and gives 0 non-mult-3 coeffs
    literal_slice_is_12 = (deg_lit == 12)
    literal_beta_valid = (beta_literal_poly_val == 0) and (lit_bad_coeffs == 0)
    corrected_generic_is_12 = (deg_gen1 == 12 and deg_gen2 == 12)
    corrected_cm_compresses = (b374_bad_coeffs == 0 and b634_bad_coeffs == 0 and b374_zero_pairs == 20 and b634_zero_pairs == 20)

    out = {
        "p": P,
        "b": B,
        "beta_literal": BETA_LITERAL,
        "beta_literal_cyclotomic_mod_p": beta_literal_poly_val,
        "true_beta_1": 374,
        "true_beta_2": 634,
        "literal_slice_deg": deg_lit,
        "literal_slice_lead_coeff": coeffs_lit[deg_lit],
        "literal_slice_deg12_coeff": coeffs_lit[12],
        "literal_slice_extra_pts_ok": extra_lit_ok,
        "generic_slice1_deg": deg_gen1,
        "generic_slice1_lead_coeff": coeffs_gen1[deg_gen1],
        "generic_slice1_extra_pts_ok": extra_gen1_ok,
        "generic_slice2_deg": deg_gen2,
        "generic_slice2_lead_coeff": coeffs_gen2[deg_gen2],
        "generic_slice2_extra_pts_ok": extra_gen2_ok,
        "half_degenerate_slice_deg": deg_half_deg,
        "half_degenerate_extra_pts_ok": extra_half_ok,
        "cm_pairs_tested": len(pairs),
        "cm_beta336_clean_pairs": lit_zero_pairs,
        "cm_beta336_bad_coeffs": lit_bad_coeffs,
        "cm_beta374_clean_pairs": b374_zero_pairs,
        "cm_beta374_bad_coeffs": b374_bad_coeffs,
        "cm_beta374_max_deg": b374_max_deg,
        "cm_beta634_clean_pairs": b634_zero_pairs,
        "cm_beta634_bad_coeffs": b634_bad_coeffs,
        "cm_beta634_max_deg": b634_max_deg,
        "f4_group_law_vanishing_ok": f4_group_law_ok,
        "literal_slice_is_12": literal_slice_is_12,
        "literal_beta_valid": literal_beta_valid,
        "literal_hypothesis_supported": bool(literal_slice_is_12 and literal_beta_valid),
        "corrected_generic_is_12": corrected_generic_is_12,
        "corrected_cm_compresses": corrected_cm_compresses,
        "ok": bool(
            extra_lit_ok
            and extra_gen1_ok
            and extra_gen2_ok
            and extra_half_ok
            and f4_group_law_ok == 25
            and corrected_generic_is_12
            and corrected_cm_compresses
            and (not literal_slice_is_12)
            and (not literal_beta_valid)
        ),
    }

    print(f"p={P}: beta=336 -> 336^2+336+1 mod p = {beta_literal_poly_val} (true cube roots: {true_betas})")
    print(f"f4(t, t+1, t+2, t+3) exact degree = {deg_lit} (deg12 coeff = {coeffs_lit[12]}, lead coeff = {coeffs_lit[deg_lit]})")
    print(f"f4(t, 2t+1, 3t+2, 5t+3) exact degree = {deg_gen1} (lead coeff = {coeffs_gen1[deg_gen1]})")
    print(f"f4(t, 3t+1, 7t+2, 11t+3) exact degree = {deg_gen2} (lead coeff = {coeffs_gen2[deg_gen2]})")
    print(f"f4(t, t+1, 2t+2, 2t+3) exact degree = {deg_half_deg}")
    print(f"CM S(x1) beta=336: {lit_zero_pairs}/20 clean, {lit_bad_coeffs} nonzero non-mult-3 coeffs")
    print(f"CM S(x1) beta=374: {b374_zero_pairs}/20 clean, {b374_bad_coeffs} nonzero non-mult-3 coeffs, deg={b374_max_deg}")
    print(f"CM S(x1) beta=634: {b634_zero_pairs}/20 clean, {b634_bad_coeffs} nonzero non-mult-3 coeffs, deg={b634_max_deg}")
    print(f"f4 group-law vanishing check: {f4_group_law_ok}/25")
    assert out["ok"], "Verification check failed"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
