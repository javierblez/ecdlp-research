#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8604 (ECDLP.R377.H2):
Unified Jacobi intersection doubling, negation -(s,c,d) = (-s,c,d),
and full group order [N]P = O across p in {1009, 2029} (k = 5).
"""

import json
import sys
import time


def tonelli_shanks_sqrts(a: int, p: int) -> list[int]:
    """Return sorted square roots of a mod odd prime p."""
    a %= p
    if a == 0:
        return [0]
    if pow(a, (p - 1) // 2, p) != 1:
        return []
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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
    return sorted([r, p - r])


def norm_proj(P: tuple[int, int, int, int], p: int) -> tuple[int, int, int, int]:
    """Canonical projective representative in P^3(F_p): Z=1 if Z!=0, else first nonzero coord = 1."""
    S, C, D, Z = P[0] % p, P[1] % p, P[2] % p, P[3] % p
    if Z != 0:
        inv = pow(Z, p - 2, p)
        return ((S * inv) % p, (C * inv) % p, (D * inv) % p, 1)
    for x in (S, C, D):
        if x != 0:
            inv = pow(x, p - 2, p)
            return ((S * inv) % p, (C * inv) % p, (D * inv) % p, 0)
    raise ValueError("Zero projective tuple (0:0:0:0)")


def on_jacobi_proj(P: tuple[int, int, int, int], k: int, p: int) -> bool:
    S, C, D, Z = P
    if (S % p, C % p, D % p, Z % p) == (0, 0, 0, 0):
        return False
    eq1 = (S * S + C * C - Z * Z) % p == 0
    eq2 = (k * S * S + D * D - Z * Z) % p == 0
    return eq1 and eq2


def jacobi_add_formula_A(
    P1: tuple[int, int, int, int], P2: tuple[int, int, int, int], k: int, p: int
) -> tuple[int, int, int, int]:
    """Primary unified projective addition law on J_k (denom Z1^2 Z2^2 - k S1^2 S2^2)."""
    S1, C1, D1, Z1 = P1
    S2, C2, D2, Z2 = P2
    S3 = (S1 * C2 * D2 * Z1 + S2 * C1 * D1 * Z2) % p
    C3 = (C1 * C2 * Z1 * Z2 - S1 * D1 * S2 * D2) % p
    D3 = (D1 * D2 * Z1 * Z2 - k * S1 * C1 * S2 * C2) % p
    Z3 = (Z1 * Z1 * Z2 * Z2 - k * S1 * S1 * S2 * S2) % p
    return (S3, C3, D3, Z3)


def jacobi_add_formula_B(
    P1: tuple[int, int, int, int], P2: tuple[int, int, int, int], k: int, p: int
) -> tuple[int, int, int, int]:
    """Dual unified projective addition law on J_k (denom C1 C2 Z1 Z2 + S1 D1 S2 D2),
    handling exceptional Z=0 / S=0 infinity pairs where Formula A vanishes identically."""
    S1, C1, D1, Z1 = P1
    S2, C2, D2, Z2 = P2
    S3 = (S1 * C1 * D2 * Z2 + S2 * C2 * D1 * Z1) % p
    C3 = (Z1 * Z1 * Z2 * Z2 - S1 * S1 * Z2 * Z2 - S2 * S2 * Z1 * Z1 + k * S1 * S1 * S2 * S2) % p
    D3 = (C1 * D1 * C2 * D2 + (1 - k) * S1 * Z1 * S2 * Z2) % p
    Z3 = (C1 * C2 * Z1 * Z2 + S1 * D1 * S2 * D2) % p
    return (S3, C3, D3, Z3)


def jacobi_add_formula_C(
    P1: tuple[int, int, int, int], P2: tuple[int, int, int, int], k: int, p: int
) -> tuple[int, int, int, int]:
    """Second dual projective addition law on J_k (denom D1 D2 Z1 Z2 + k S1 C1 S2 C2)."""
    S1, C1, D1, Z1 = P1
    S2, C2, D2, Z2 = P2
    S3 = (S1 * D1 * C2 * Z2 + S2 * D2 * C1 * Z1) % p
    C3 = (C1 * D1 * C2 * D2 + (k - 1) * S1 * Z1 * S2 * Z2) % p
    D3 = (Z1 * Z1 * Z2 * Z2 - k * S1 * S1 * Z2 * Z2 - k * S2 * S2 * Z1 * Z1 + k * S1 * S1 * S2 * S2) % p
    Z3 = (D1 * D2 * Z1 * Z2 + k * S1 * C1 * S2 * C2) % p
    return (S3, C3, D3, Z3)


def jacobi_add_complete(
    P1: tuple[int, int, int, int], P2: tuple[int, int, int, int], k: int, p: int
) -> tuple[int, int, int, int]:
    """Complete projective addition across all points of J_k(F_p) including Z=0 points at infinity."""
    R = jacobi_add_formula_A(P1, P2, k, p)
    if R != (0, 0, 0, 0):
        return norm_proj(R, p)
    R = jacobi_add_formula_B(P1, P2, k, p)
    if R != (0, 0, 0, 0):
        return norm_proj(R, p)
    R = jacobi_add_formula_C(P1, P2, k, p)
    if R != (0, 0, 0, 0):
        return norm_proj(R, p)
    raise RuntimeError(f"All three Jacobi addition charts vanished for {P1} + {P2} mod {p}")


def jacobi_dbl_specialized(
    P: tuple[int, int, int, int], k: int, p: int
) -> tuple[int, int, int, int]:
    """Specialized ECDLP.R377.H2 doubling formulas on affine/projective J_k."""
    S, C, D, Z = P
    S2 = (2 * S * C * D * Z) % p
    Z2_sq = (Z * Z) % p
    Z4 = (Z2_sq * Z2_sq) % p
    S2_sq = (S * S) % p
    S4 = (S2_sq * S2_sq) % p
    C2 = (Z4 - 2 * S2_sq * Z2_sq + k * S4) % p
    D2 = (Z4 - 2 * k * S2_sq * Z2_sq + k * S4) % p
    Z2 = (Z4 - k * S4) % p
    return (S2, C2, D2, Z2)


def jacobi_neg(P: tuple[int, int, int, int], p: int) -> tuple[int, int, int, int]:
    S, C, D, Z = P
    return norm_proj(((-S) % p, C % p, D % p, Z % p), p)


def jacobi_scalar_mul_unreduced(
    n: int, P: tuple[int, int, int, int], k: int, p: int
) -> tuple[int, int, int, int]:
    """Unreduced binary double-and-add scalar multiplication (never reduces n mod order)."""
    assert n >= 0
    O = (0, 1, 1, 1)
    if n == 0:
        return O
    acc = O
    base = norm_proj(P, p)
    for bit in bin(n)[2:]:
        acc = jacobi_add_complete(acc, acc, k, p)
        if bit == "1":
            acc = jacobi_add_complete(acc, base, k, p)
    return acc


def enumerate_jacobi_points(k: int, p: int) -> tuple[list[tuple[int, int, int, int]], list[tuple[int, int, int, int]]]:
    """Enumerate all canonical affine (Z=1) and infinity (Z=0) points on J_k(F_p)."""
    aff: list[tuple[int, int, int, int]] = []
    for s in range(p):
        cs = tonelli_shanks_sqrts(1 - s * s, p)
        if not cs:
            continue
        ds = tonelli_shanks_sqrts(1 - k * s * s, p)
        if not ds:
            continue
        for c in cs:
            for d in ds:
                aff.append((s, c, d, 1))
    inf: list[tuple[int, int, int, int]] = []
    cs0 = tonelli_shanks_sqrts(-1, p)
    ds0 = tonelli_shanks_sqrts(-k, p)
    for c in cs0:
        for d in ds0:
            inf.append((1, c, d, 0))
    return aff, inf


def count_legendre_order(k: int, p: int) -> int:
    """Independently count |E_k(F_p)| for the birationally equivalent Legendre curve y^2 = x(x-1)(x-k)."""
    total = 1  # point at infinity on Weierstrass/Legendre curve
    for x in range(p):
        rhs = (x * (x - 1) * (x - k)) % p
        total += len(tonelli_shanks_sqrts(rhs, p))
    return total


def verify_prime(p: int, k: int) -> dict[str, int]:
    O = (0, 1, 1, 1)
    aff, inf = enumerate_jacobi_points(k, p)
    all_pts = aff + inf
    N = len(all_pts)
    N_leg = count_legendre_order(k, p)
    assert N == N_leg, f"Order mismatch for p={p}: |J_k|={N} != |E_k|={N_leg}"
    assert len(set(all_pts)) == N

    # Verify every enumerated point lies on J_k
    curve_ok = 0
    for P in all_pts:
        assert on_jacobi_proj(P, k, p)
        curve_ok += 1

    # Exhaustively check affine doubling specialization, negation cancellation,
    # curve preservation, identity action, and exact unreduced [N]P = O & [N-1]P = -P
    dbl_raw_match = 0
    dbl_curve_ok = 0
    neg_raw_match = 0
    neg_proj_O = 0
    neg_on_curve = 0
    id_ok = 0
    order_N_ok = 0
    order_Nm1_ok = 0
    z2_zero_aff = 0
    two_torsion_count = 0

    for P in aff:
        s, c, d, z = P
        assert z == 1
        negP = ((-s) % p, c, d, 1)
        assert on_jacobi_proj(negP, k, p)
        neg_on_curve += 1

        # Identity check: P + O = P and O + P = P (raw Formula A)
        assert jacobi_add_formula_A(P, O, k, p) == P
        assert jacobi_add_formula_A(O, P, k, p) == P
        id_ok += 1

        # Doubling: raw Formula A (P + P) == specialized H2 formulas (S2, C2, D2, Z2)
        raw_pp = jacobi_add_formula_A(P, P, k, p)
        spec_dbl = jacobi_dbl_specialized(P, k, p)
        assert raw_pp == spec_dbl, f"Doubling mismatch at {P}: {raw_pp} != {spec_dbl}"
        dbl_raw_match += 1

        # Curve preservation of doubled projective coordinates
        assert on_jacobi_proj(spec_dbl, k, p)
        dbl_curve_ok += 1

        # Exact affine closed form check: S2=2scd, C2=1-2s^2+k s^4, D2=1-2ks^2+k s^4, Z2=1-k s^4
        s2 = (s * s) % p
        s4 = (s2 * s2) % p
        S2_exp = (2 * s * c * d) % p
        C2_exp = (1 - 2 * s2 + k * s4) % p
        D2_exp = (1 - 2 * k * s2 + k * s4) % p
        Z2_exp = (1 - k * s4) % p
        assert spec_dbl == (S2_exp, C2_exp, D2_exp, Z2_exp)
        if Z2_exp == 0:
            z2_zero_aff += 1

        # Negation cancellation: (s, c, d) + (-s, c, d) == (0, Z2, Z2, Z2)
        raw_neg = jacobi_add_formula_A(P, negP, k, p)
        assert raw_neg == (0, Z2_exp, Z2_exp, Z2_exp)
        neg_raw_match += 1
        if Z2_exp != 0:
            assert norm_proj(raw_neg, p) == O
            neg_proj_O += 1

        # Check 2-torsion
        if norm_proj(spec_dbl, p) == O:
            two_torsion_count += 1

        # Unreduced scalar multiplication [N]P = O and [N - 1]P = -P
        assert jacobi_scalar_mul_unreduced(N, P, k, p) == O
        order_N_ok += 1
        assert jacobi_scalar_mul_unreduced(N - 1, P, k, p) == jacobi_neg(P, p)
        order_Nm1_ok += 1

    # Also verify every point at infinity (Z=0): doubling, negation, [N]P = O, [N-1]P = -P,
    # and consistency of Formula A/B/C on all inf x (inf U sample) pairs
    inf_dbl_ok = 0
    inf_neg_ok = 0
    inf_order_N_ok = 0
    inf_order_Nm1_ok = 0
    for P in inf:
        # Doubling via complete law matches specialized projective doubling
        spec_dbl = jacobi_dbl_specialized(P, k, p)
        raw_pp = jacobi_add_formula_A(P, P, k, p)
        assert raw_pp == spec_dbl
        assert on_jacobi_proj(spec_dbl, k, p)
        assert norm_proj(spec_dbl, p) == jacobi_add_complete(P, P, k, p)
        if norm_proj(spec_dbl, p) == O:
            two_torsion_count += 1
        inf_dbl_ok += 1

        # Negation P + (-P) = O via complete law and Formula A
        negP = jacobi_neg(P, p)
        assert on_jacobi_proj(negP, k, p)
        assert jacobi_add_complete(P, negP, k, p) == O
        inf_neg_ok += 1

        # Unreduced [N]P = O and [N-1]P = -P
        assert jacobi_scalar_mul_unreduced(N, P, k, p) == O
        inf_order_N_ok += 1
        assert jacobi_scalar_mul_unreduced(N - 1, P, k, p) == negP
        inf_order_Nm1_ok += 1

    # Cross-check chart agreement (Formula A == Formula B == Formula C whenever both nonzero)
    # on a deterministic subset of pairs including all infinity points and 2-torsion points
    sample = all_pts[:20] + inf
    chart_checks = 0
    for P1 in sample:
        for P2 in sample:
            rA = jacobi_add_formula_A(P1, P2, k, p)
            rB = jacobi_add_formula_B(P1, P2, k, p)
            rC = jacobi_add_formula_C(P1, P2, k, p)
            nz = [norm_proj(r, p) for r in (rA, rB, rC) if r != (0, 0, 0, 0)]
            assert len(nz) >= 1
            for pt in nz:
                assert on_jacobi_proj(pt, k, p)
                assert pt == nz[0]
            # Verify commutativity on complete addition
            assert jacobi_add_complete(P1, P2, k, p) == jacobi_add_complete(P2, P1, k, p)
            chart_checks += 1

    # Check exact 2-torsion count is 4 (full rational E[2](F_p) since 0, 1, k are rational)
    assert two_torsion_count == 4

    tag = f"p{p}"
    return {
        f"{tag}_p": p,
        f"{tag}_k": k,
        f"{tag}_affine_points": len(aff),
        f"{tag}_infinity_points": len(inf),
        f"{tag}_group_order_N": N,
        f"{tag}_legendre_order": N_leg,
        f"{tag}_curve_points_verified": curve_ok,
        f"{tag}_aff_dbl_raw_match": dbl_raw_match,
        f"{tag}_aff_dbl_curve_ok": dbl_curve_ok,
        f"{tag}_aff_neg_raw_match": neg_raw_match,
        f"{tag}_aff_neg_proj_O": neg_proj_O,
        f"{tag}_aff_neg_on_curve": neg_on_curve,
        f"{tag}_aff_identity_ok": id_ok,
        f"{tag}_aff_z2_zero_count": z2_zero_aff,
        f"{tag}_aff_order_N_ok": order_N_ok,
        f"{tag}_aff_order_Nm1_ok": order_Nm1_ok,
        f"{tag}_inf_dbl_ok": inf_dbl_ok,
        f"{tag}_inf_neg_ok": inf_neg_ok,
        f"{tag}_inf_order_N_ok": inf_order_N_ok,
        f"{tag}_inf_order_Nm1_ok": inf_order_Nm1_ok,
        f"{tag}_two_torsion_count": two_torsion_count,
        f"{tag}_chart_consistency_pairs": chart_checks,
    }


def main() -> None:
    t0 = time.perf_counter()
    k = 5
    res: dict[str, int] = {
        "k_param": k,
        "primes_tested": 2,
    }
    total_points = 0
    total_order_checks = 0
    for p in (1009, 2029):
        sub = verify_prime(p, k)
        res.update(sub)
        total_points += sub[f"p{p}_group_order_N"]
        total_order_checks += sub[f"p{p}_aff_order_N_ok"] + sub[f"p{p}_inf_order_N_ok"]

    res["total_points_verified"] = total_points
    res["total_unreduced_order_N_checks"] = total_order_checks
    res["violations"] = 0

    elapsed = time.perf_counter() - t0
    print(
        f"Verified J_5(F_p) across p in {{1009, 2029}}: "
        f"{total_points} projective points, {total_order_checks} unreduced [N]P=O checks, "
        f"0 violations in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
