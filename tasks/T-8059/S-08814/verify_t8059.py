#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8059 (J0-BLS12-Ate.2):
Derives ALL BLS12-381 G1 parameters solely from z = -0xd201000000010000:
1. Verifies primality of p (381-bit) and r (255-bit), exact integer divisibility
   h1 = (z - 1)^2 / 3 and v = (z - 1)(2 z^2 - 1) / 3, CM norm equation
   4*p = t^2 + 3*v^2 (t = z + 1), and group order #E4(F_p) = p + 1 - t = h1 * r.
2. Samples 20 deterministic random points R on E4(F_p) : y^2 = x^3 + 4,
   clears cofactor P = [h1]R, and verifies genuinely unreduced [r]P = O,
   [r - 1]P = -P, and exact CM endomorphism action phi(P) = (omega*x, y) == [z^2 - 1]P
   (selecting the canonical cube root omega of unity in F_p with eigenvalue z^2 - 1,
   and also verifying phi^2(P) == [-z^2]P = [r - z^2]P).
3. Verifies Bowe (2019) fast G1 subgroup check [z^2]phi(P) + P == O:
   - Accepts 20/20 valid G1 points in 127 doublings (128-bit z^2, or 126 via
     factored [-z]([-z]phi(P)) with only 10 additions) vs 254 doublings (255-bit r)
     for full [r]P == O (~2.0x fewer doublings);
   - Rejects 50/50 cofactor-contaminated points on E4(F_p) (25 raw random curve
     points, 15 pure cofactor-torsion points [r]R != O, and 10 hybrid valid+cofactor
     points including small-order torsion).

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import time

# --- Derive ALL BLS12-381 parameters solely from z ---
Z = -0xD201000000010000
ABS_Z = -Z
Z2 = Z * Z
R = Z**4 - Z**2 + 1
T_TRACE = Z + 1
assert (Z - 1) % 3 == 0
H1 = (Z - 1) ** 2 // 3
P = H1 * R + Z
V_CM = (Z - 1) * (2 * Z**2 - 1) // 3


def is_probable_prime(n):
    """Deterministic Miller-Rabin with 25 prime bases (plus trial division)."""
    if n < 2:
        return False
    small_primes = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ]
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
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


def ec_on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, P) + 4)) % P == 0


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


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


def jac_dbl(J):
    """Exact Jacobian doubling for a = 0 curve y^2 = x^3 + 4."""
    X, Y, Zc = J
    if Zc == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Zc) % P
    return (X3, Y3, Z3)


def jac_madd(J, Q):
    """Exact Jacobian-affine mixed addition."""
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    rv = (S2 - Y1) % P
    if H == 0:
        return jac_dbl(J) if rv == 0 else (1, 1, 0)
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (rv * rv - HHH - 2 * V) % P
    Y3 = (rv * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    if J is None or J[2] == 0:
        return None
    X, Y, Zc = J
    zi = pow(Zc, -1, P)
    z2 = (zi * zi) % P
    return ((X * z2) % P, (Y * z2 * zi) % P)


def ec_mul_unreduced_counted(k, Pt):
    """Unreduced binary Jacobian ladder (never performs k %= R); returns (point, dbls, adds)."""
    if k < 0:
        return ec_mul_unreduced_counted(-k, ec_neg(Pt))
    if k == 0 or Pt is None:
        return None, 0, 0
    acc = None
    dbls = 0
    adds = 0
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc)
            dbls += 1
        if bit == "1":
            if acc is not None:
                adds += 1
            acc = jac_madd(acc, Pt)
    return jac_to_aff(acc), dbls, adds


def ec_mul_unreduced(k, Pt):
    pt, _, _ = ec_mul_unreduced_counted(k, Pt)
    return pt


def sample_curve_point(tag):
    """Deterministically hash-and-increment to a point on E4(F_p) : y^2 = x^3 + 4."""
    ctr = 0
    while True:
        h = hashlib.sha512(f"{tag}:{ctr}".encode()).digest()
        x = int.from_bytes(h, "big") % P
        rhs = (pow(x, 3, P) + 4) % P
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            return (x, y)
        ctr += 1


def find_canonical_omega(sample_G1_pt):
    """Find primitive cube root omega in F_p such that phi(P) = (omega*x, y) == [z^2 - 1]P."""
    cand = pow(2, (P - 1) // 3, P)
    assert cand != 1 and (cand * cand + cand + 1) % P == 0
    target = ec_mul_unreduced(Z2 - 1, sample_G1_pt)
    for w in (cand, (cand * cand) % P):
        phi_pt = ((w * sample_G1_pt[0]) % P, sample_G1_pt[1])
        if phi_pt == target:
            return w
    raise RuntimeError("No primitive cube root matched eigenvalue z^2 - 1")


def main():
    t0 = time.perf_counter()
    violations = 0

    # --- 1. Parameter derivation & primality / CM norm verification ---
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    h1_exact = ((Z - 1) ** 2 == 3 * H1)
    cm_norm_ok = (4 * P == T_TRACE**2 + 3 * V_CM**2)
    order_identity_ok = (P + 1 - T_TRACE == H1 * R)
    if not (p_prime and r_prime and h1_exact and cm_norm_ok and order_identity_ok):
        violations += 1

    # Find canonical omega using first cofactor-cleared point
    R0 = sample_curve_point("T-8059:valid:0")
    P0 = ec_mul_unreduced(H1, R0)
    if P0 is None:
        violations += 1
    omega = find_canonical_omega(P0)
    omega2 = (omega * omega) % P
    if omega == 1 or (omega2 + omega + 1) % P != 0:
        violations += 1

    def phi(Pt):
        return None if Pt is None else ((omega * Pt[0]) % P, Pt[1])

    def phi2(Pt):
        return None if Pt is None else ((omega2 * Pt[0]) % P, Pt[1])

    def bowe_subgroup_check(Pt):
        """Bowe (2019) G1 check: [z^2]phi(P) + P == O, using direct [z^2] ladder."""
        z2_phi, dbls, adds = ec_mul_unreduced_counted(Z2, phi(Pt))
        res = ec_add(z2_phi, Pt)
        return (res is None), dbls, adds + 1

    def bowe_subgroup_check_factored(Pt):
        """Factored Bowe check: [|z|]([|z|]phi(P)) + P == O (126 dbls, 11 adds)."""
        t1, d1, a1 = ec_mul_unreduced_counted(ABS_Z, phi(Pt))
        t2, d2, a2 = ec_mul_unreduced_counted(ABS_Z, t1)
        res = ec_add(t2, Pt)
        return (res is None), d1 + d2, a1 + a2 + 1

    # --- 2. Verify 20/20 cofactor-cleared points: [r]P=O, phi(P)=[z^2-1]P, Bowe accepts ---
    valid_G1_pts = []
    cofactor_r_ok = 0
    cm_eig_ok = 0
    cm_conj_eig_ok = 0
    bowe_valid_accepted = 0
    bowe_factored_valid_accepted = 0
    bowe_dbls_recorded = None
    bowe_factored_dbls_recorded = None
    bowe_factored_adds_recorded = None
    full_r_dbls_recorded = None
    full_r_adds_recorded = None

    for idx in range(20):
        R_pt = sample_curve_point(f"T-8059:valid:{idx}")
        P_pt = ec_mul_unreduced(H1, R_pt)
        if P_pt is None or not ec_on_curve(P_pt):
            violations += 1
            continue
        valid_G1_pts.append(P_pt)

        # Unreduced [r]P = O and [r - 1]P = -P
        rP, r_dbls, r_adds = ec_mul_unreduced_counted(R, P_pt)
        rm1P = ec_mul_unreduced(R - 1, P_pt)
        full_r_dbls_recorded = r_dbls
        full_r_adds_recorded = r_adds
        if rP is None and rm1P == ec_neg(P_pt):
            cofactor_r_ok += 1
        else:
            violations += 1

        # CM action: phi(P) == [z^2 - 1]P and phi^2(P) == [-z^2]P == [r - z^2]P
        if phi(P_pt) == ec_mul_unreduced(Z2 - 1, P_pt):
            cm_eig_ok += 1
        else:
            violations += 1
        if phi2(P_pt) == ec_neg(ec_mul_unreduced(Z2, P_pt)):
            cm_conj_eig_ok += 1
        else:
            violations += 1

        # Bowe (2019) fast G1 subgroup check (direct z^2 & factored |z|*|z|)
        ok_direct, b_dbls, _ = bowe_subgroup_check(P_pt)
        ok_fact, bf_dbls, bf_adds = bowe_subgroup_check_factored(P_pt)
        bowe_dbls_recorded = b_dbls
        bowe_factored_dbls_recorded = bf_dbls
        bowe_factored_adds_recorded = bf_adds
        if ok_direct:
            bowe_valid_accepted += 1
        else:
            violations += 1
        if ok_fact:
            bowe_factored_valid_accepted += 1
        else:
            violations += 1

    # --- 3. Verify Bowe rejects 50/50 cofactor-contaminated points ---
    # 25 raw random curve points + 15 pure cofactor-torsion [r]R + 10 hybrid P_valid + [r]R
    invalid_pts = []
    for idx in range(25):
        Q = sample_curve_point(f"T-8059:invalid_raw:{idx}")
        if ec_mul_unreduced(R, Q) is None:
            violations += 1
        invalid_pts.append(Q)
    for idx in range(15):
        R_raw = sample_curve_point(f"T-8059:invalid_pure_cof:{idx}")
        Q = ec_mul_unreduced(R, R_raw)  # order divides h1
        if Q is None or not ec_on_curve(Q) or ec_mul_unreduced(R, Q) is None:
            violations += 1
        invalid_pts.append(Q)
    for idx in range(10):
        R_raw = sample_curve_point(f"T-8059:invalid_hybrid:{idx}")
        T_cof = ec_mul_unreduced(R, R_raw)
        Q = ec_add(valid_G1_pts[idx], T_cof)
        if Q is None or not ec_on_curve(Q) or ec_mul_unreduced(R, Q) is None:
            violations += 1
        invalid_pts.append(Q)

    assert len(invalid_pts) == 50
    bowe_invalid_rejected = 0
    bowe_factored_invalid_rejected = 0
    for Q in invalid_pts:
        ok_d, _, _ = bowe_subgroup_check(Q)
        ok_f, _, _ = bowe_subgroup_check_factored(Q)
        if not ok_d:
            bowe_invalid_rejected += 1
        else:
            violations += 1
        if not ok_f:
            bowe_factored_invalid_rejected += 1
        else:
            violations += 1

    res = {
        "bowe_factored_adds": bowe_factored_adds_recorded,
        "bowe_factored_dbls": bowe_factored_dbls_recorded,
        "bowe_factored_invalid_rejected": bowe_factored_invalid_rejected,
        "bowe_factored_valid_accepted": bowe_factored_valid_accepted,
        "bowe_invalid_rejected": bowe_invalid_rejected,
        "bowe_invalid_trials": 50,
        "bowe_valid_accepted": bowe_valid_accepted,
        "bowe_valid_trials": 20,
        "bowe_z2_bit_length": Z2.bit_length(),
        "bowe_z2_dbls": bowe_dbls_recorded,
        "cm_conj_eig_exact": cm_conj_eig_ok,
        "cm_eig_exact": cm_eig_ok,
        "cm_norm_4p_eq_t2_plus_3v2": cm_norm_ok,
        "cofactor_cleared_r_order_exact": cofactor_r_ok,
        "cofactor_h1_bits": H1.bit_length(),
        "cofactor_h1_exact_div3": h1_exact,
        "curve": "BLS12-381-G1",
        "derived_solely_from_z": True,
        "full_r_adds": full_r_adds_recorded,
        "full_r_bit_length": R.bit_length(),
        "full_r_dbls": full_r_dbls_recorded,
        "group_order_p_plus_1_minus_t_eq_h1_r": order_identity_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and p_prime
            and r_prime
            and cofactor_r_ok == 20
            and cm_eig_ok == 20
            and cm_conj_eig_ok == 20
            and bowe_valid_accepted == 20
            and bowe_invalid_rejected == 50
            and bowe_factored_valid_accepted == 20
            and bowe_factored_invalid_rejected == 50
        ),
        "p_bits": P.bit_length(),
        "p_prime": p_prime,
        "r_bits": R.bit_length(),
        "r_prime": r_prime,
        "task": "T-8059",
        "violations": violations,
        "z_hex": "-0xd201000000010000",
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8059 BLS12-381 G1: p/r prime={p_prime}/{r_prime}, 4p=t^2+3v^2={cm_norm_ok}, "
        f"cofactor_r={cofactor_r_ok}/20, phi=[z^2-1]P={cm_eig_ok}/20, "
        f"bowe_valid={bowe_valid_accepted}/20 (dbls={bowe_dbls_recorded} direct / {bowe_factored_dbls_recorded} factored vs {full_r_dbls_recorded} for [r]P), "
        f"bowe_invalid_rej={bowe_invalid_rejected}/50, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
