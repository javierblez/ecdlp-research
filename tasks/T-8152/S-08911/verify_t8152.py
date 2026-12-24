#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8152 (ECDLP.R354.H1):
Ed25519 4-torsion coset action and curve invariance for Ristretto255.

Verifies:
1. Exact Ed25519 parameters (p = 2^255 - 19, d = -121665 / 121666 mod p,
   i = 2^((p - 1) / 4) mod p with i^2 = -1 mod p, base point B, prime order l).
2. Unreduced binary scalar multiplication [l]B = O and [l - 1]B = -B (no k % l shortcut).
3. Explicit 4-torsion subgroup E[4] = {(0, 1), (i, 0), (0, -1), (-i, 0)} on Ed25519,
   cyclic order 4, and full 4x4 group table.
4. 50 deterministic Ed25519 points (25 prime-order subgroup points + 25 full-curve
   points decompressed from deterministic y-coordinates) under all 4 coset shifts:
   - curve equation invariance modulo p for all 4 coset shifts (200/200 points),
   - exact agreement with full twisted Edwards addition P + T_j (200/200),
   - exact coset cardinality 4 (pairwise distinctness on 50/50 orbits),
   - 4-cycle closure tau^4(P) = P and tau^2(P) = (-x, -y) on 50/50 orbits,
   - Ristretto255 coset-equality predicate (x1*y2 - y1*x2)*(y1*y2 - x1*x2) = 0 mod p
     across all 50 * 16 = 800 intra-orbit pairs.
"""

import hashlib
import json

P = (1 << 255) - 19
D = (-121665 * pow(121666, P - 2, P)) % P
L = (1 << 252) + 27742317777372353535851937790883648493
SQRT_M1 = pow(2, (P - 1) // 4, P)


def is_on_ed25519(pt):
    x, y = pt
    lhs = (y * y - x * x) % P
    rhs = (1 + D * x * x % P * y * y) % P
    return lhs == rhs


def ed_neg(pt):
    x, y = pt
    return ((-x) % P, y % P)


def ed_add(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    x1x2 = (x1 * x2) % P
    y1y2 = (y1 * y2) % P
    t = (D * x1x2 % P * y1y2) % P
    num_x = (x1 * y2 + y1 * x2) % P
    num_y = (y1y2 + x1x2) % P
    den_x = (1 + t) % P
    den_y = (1 - t) % P
    assert den_x != 0 and den_y != 0
    return (
        (num_x * pow(den_x, P - 2, P)) % P,
        (num_y * pow(den_y, P - 2, P)) % P,
    )


def ed_add_ext(p1, p2):
    """Extended twisted Edwards coordinates (X:Y:Z:T) for fast unreduced scalar mult."""
    X1, Y1, Z1, T1 = p1
    X2, Y2, Z2, T2 = p2
    A = ((Y1 - X1) * (Y2 - X2)) % P
    B = ((Y1 + X1) * (Y2 + X2)) % P
    C = (2 * D * T1 % P * T2) % P
    D_ = (2 * Z1 * Z2) % P
    E = (B - A) % P
    F = (D_ - C) % P
    G = (D_ + C) % P
    H = (B + A) % P
    X3 = (E * F) % P
    Y3 = (G * H) % P
    T3 = (E * H) % P
    Z3 = (F * G) % P
    return (X3, Y3, Z3, T3)


def to_ext(pt):
    x, y = pt
    return (x % P, y % P, 1, (x * y) % P)


def from_ext(pt):
    X, Y, Z, _ = pt
    invZ = pow(Z, P - 2, P)
    return ((X * invZ) % P, (Y * invZ) % P)


def ed_smul_unreduced(k, pt):
    """Unreduced binary scalar multiplication (never reduces k mod L)."""
    assert k >= 0
    acc = (0, 1, 1, 0)
    addend = to_ext(pt)
    n = k
    while n > 0:
        if n & 1:
            acc = ed_add_ext(acc, addend)
        addend = ed_add_ext(addend, addend)
        n >>= 1
    return from_ext(acc)


def sqrt_mod_p(u):
    """Square root modulo p = 2^255 - 19 (p == 5 mod 8), or None if non-square."""
    u %= P
    if u == 0:
        return 0
    r = pow(u, (P + 3) // 8, P)
    if (r * r - u) % P == 0:
        return r
    r = (r * SQRT_M1) % P
    if (r * r - u) % P == 0:
        return r
    return None


def recover_x_from_y(y, sign_bit):
    y %= P
    y2 = (y * y) % P
    u = (y2 - 1) % P
    v = (D * y2 + 1) % P
    if v == 0:
        return None
    x2 = (u * pow(v, P - 2, P)) % P
    x = sqrt_mod_p(x2)
    if x is None:
        return None
    if (x & 1) != (sign_bit & 1):
        x = (-x) % P
    return x


def tau(pt):
    x, y = pt
    return ((SQRT_M1 * y) % P, (SQRT_M1 * x) % P)


def ristretto_eq(p1, p2):
    x1, y1 = p1
    x2, y2 = p2
    lhs = (x1 * y2 - y1 * x2) % P
    rhs = (y1 * y2 - x1 * x2) % P
    return (lhs * rhs) % P == 0


def main():
    # 1. Verify field & curve constants
    assert P % 8 == 5
    assert (SQRT_M1 * SQRT_M1 + 1) % P == 0
    assert (121666 * D + 121665) % P == 0

    # Standard RFC 8032 Ed25519 base point B (By = 4/5 mod p, even Bx)
    By = (4 * pow(5, P - 2, P)) % P
    Bx = recover_x_from_y(By, 0)
    assert Bx is not None
    B = (Bx, By)
    O = (0, 1)
    assert is_on_ed25519(O)
    assert is_on_ed25519(B)

    # Unreduced order verification: [L]B == O and [L - 1]B == -B
    lB = ed_smul_unreduced(L, B)
    lm1B = ed_smul_unreduced(L - 1, B)
    assert lB == O, f"Expected [L]B = O, got {lB}"
    assert lm1B == ed_neg(B), f"Expected [L-1]B = -B, got {lm1B}"

    # 2. Verify explicit 4-torsion subgroup E[4]
    T = [
        (0, 1),
        (SQRT_M1, 0),
        (0, P - 1),
        ((P - SQRT_M1) % P, 0),
    ]
    assert len(set(T)) == 4
    for t_pt in T:
        assert is_on_ed25519(t_pt)
    assert ed_smul_unreduced(2, T[1]) == T[2]
    assert ed_smul_unreduced(3, T[1]) == T[3]
    assert ed_smul_unreduced(4, T[1]) == O
    torsion_table_ok = 0
    for a in range(4):
        for b in range(4):
            assert ed_add(T[a], T[b]) == T[(a + b) % 4]
            torsion_table_ok += 1

    # 3. Generate 50 deterministic Ed25519 points:
    #    - 25 prime-order subgroup points [s_k]B
    #    - 25 full-curve points via deterministic y-coordinate decompression
    points = []
    for k in range(25):
        digest = hashlib.sha256(f"T-8152-subgroup-{k}".encode()).digest()
        s = (int.from_bytes(digest, "big") % (L - 1)) + 1
        pt = ed_smul_unreduced(s, B)
        assert is_on_ed25519(pt)
        points.append(("subgroup", pt))

    full_curve_found = 0
    ctr = 0
    while full_curve_found < 25:
        digest = hashlib.sha256(f"T-8152-fullcurve-{ctr}".encode()).digest()
        ctr += 1
        y = int.from_bytes(digest, "big") % P
        sign_bit = digest[0] & 1
        x = recover_x_from_y(y, sign_bit)
        if x is None:
            continue
        pt = (x, y)
        assert is_on_ed25519(pt)
        points.append(("full_curve", pt))
        full_curve_found += 1

    assert len(points) == 50

    # 4. Verify all 50 orbits under the 4-torsion coset action
    orbits_verified = 0
    shifts_on_curve = 0
    shifts_match_ed_add = 0
    orbits_size4_free = 0
    tau_period4_ok = 0
    intra_orbit_eq_ok = 0
    inter_orbit_eq_false_positives = 0

    all_orbits = []
    for _, pt in points:
        x, y = pt
        q0 = (x, y)
        q1 = ((SQRT_M1 * y) % P, (SQRT_M1 * x) % P)
        q2 = ((-x) % P, (-y) % P)
        q3 = (((-SQRT_M1) * y) % P, ((-SQRT_M1) * x) % P)
        orbit = [q0, q1, q2, q3]

        # Curve invariance & agreement with twisted Edwards addition P + T_j
        for j, qj in enumerate(orbit):
            assert is_on_ed25519(qj), f"Shift {j} off curve"
            shifts_on_curve += 1
            assert ed_add(pt, T[j]) == qj, f"Shift {j} != P + T[{j}]"
            shifts_match_ed_add += 1

        # Exact cardinality 4 (freeness)
        assert len(set(orbit)) == 4
        orbits_size4_free += 1

        # Iterative tau cycle checks
        t1 = tau(pt)
        t2 = tau(t1)
        t3 = tau(t2)
        t4 = tau(t3)
        assert t1 == q1 and t2 == q2 and t3 == q3 and t4 == q0
        tau_period4_ok += 1

        # Ristretto255 coset-equality predicate across all 16 intra-orbit pairs
        for p1 in orbit:
            for p2 in orbit:
                assert ristretto_eq(p1, p2)
                intra_orbit_eq_ok += 1

        all_orbits.append(orbit)
        orbits_verified += 1

    # Check consecutive distinct orbits are separated by Ristretto255 equality predicate
    distinct_pairs_checked = 0
    for idx in range(len(all_orbits) - 1):
        p_a = all_orbits[idx][0]
        p_b = all_orbits[idx + 1][0]
        if p_b not in all_orbits[idx]:
            distinct_pairs_checked += 1
            if ristretto_eq(p_a, p_b):
                inter_orbit_eq_false_positives += 1

    assert inter_orbit_eq_false_positives == 0

    result = {
        "task_id": "T-8152",
        "theorem": "ECDLP.R354.H1",
        "curve": "Ed25519",
        "p_hex": hex(P),
        "d_hex": hex(D),
        "sqrt_m1_hex": hex(SQRT_M1),
        "p_mod_8": P % 8,
        "i_sq_plus_1_mod_p": (SQRT_M1 * SQRT_M1 + 1) % P,
        "basepoint_on_curve": is_on_ed25519(B),
        "unreduced_lB_eq_O": lB == O,
        "unreduced_lm1B_eq_negB": lm1B == ed_neg(B),
        "torsion_subgroup_size": len(set(T)),
        "torsion_group_table_entries_ok": torsion_table_ok,
        "points_tested": len(points),
        "subgroup_points_tested": 25,
        "full_curve_points_tested": 25,
        "orbits_verified": orbits_verified,
        "shifts_on_curve_ok": shifts_on_curve,
        "shifts_match_ed_add_ok": shifts_match_ed_add,
        "orbits_exact_size_4": orbits_size4_free,
        "tau_period_4_ok": tau_period4_ok,
        "intra_orbit_ristretto_eq_ok": intra_orbit_eq_ok,
        "distinct_orbit_pairs_checked": distinct_pairs_checked,
        "inter_orbit_eq_false_positives": inter_orbit_eq_false_positives,
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
