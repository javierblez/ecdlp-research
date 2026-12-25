#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8846:
Exact 2D L_inf CVP refinement around Babai nearest-plane rounding on the
secp256k1 half-EEA GLV lattice ker((x, y) -> x + lam * y mod n).

Certifies exact secp256k1 parameters (p, n, beta, lam, standard G),
lam^2 + lam + 1 == 0 (mod n), beta^2 + beta + 1 == 0 (mod p), unreduced
[n]G = O and [n - 1]G = -G, phi(G) == [lam]G, and half-EEA basis (v1, v2)
with |det(v1, v2)| == n.

Across 10,000 deterministic uniform random scalars k in [1, n - 1], compares:
  (a) exact integer Babai nearest-plane rounding (k1_np, k2_np),
  (b) exact 2D L_inf CVP minimizing max(|k1|, |k2|) over (da, db) in {-2..2}^2
      around Babai nearest-plane, confirming 0 further improvements in {-3..3}^2.

Verifies k == k1 + k2*lam (mod n) on 10,000/10,000 scalars for both methods,
runs 30 direct unreduced Jacobian EC spot checks [k]G == [k1]G + [k2]phi(G)
(20 random + 10 top-improved), computes exact analytical ceilings (Babai NP
0.631286*sqrt(n) vs L_inf Voronoi deep hole (a+b)/(2*sqrt(n)) = 0.540606*sqrt(n)),
and emits flat timing-free scalar ECDLP_RESULT_JSON.

Finite lattice-rounding experiment only; no general ECDLP complexity or
cryptographic security claim.
"""
import json
import math
import random
import sys
import time

SEED = 8846
NUM_SCALARS = 10000
EC_SPOT_RANDOM = 20
EC_SPOT_TOP_IMP = 10

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
LIM127 = 1 << 127
LIM128 = 1 << 128


def is_probable_prime(n):
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for b in bases:
        if n == b:
            return True
        if n % b == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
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


def jac_double(Pt):
    X1, Y1, Z1 = Pt
    if Z1 == 0 or Y1 == 0:
        return (0, 1, 0)
    Y1_sq = (Y1 * Y1) % P
    S = (4 * X1 * Y1_sq) % P
    M = (3 * X1 * X1) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y1_sq * Y1_sq) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(Pt1, Pt2):
    X1, Y1, Z1 = Pt1
    X2, Y2, Z2 = Pt2
    if Z1 == 0:
        return Pt2
    if Z2 == 0:
        return Pt1
    Z1_sq = (Z1 * Z1) % P
    Z2_sq = (Z2 * Z2) % P
    U1 = (X1 * Z2_sq) % P
    U2 = (X2 * Z1_sq) % P
    S1 = (Y1 * Z2_sq % P) * Z2 % P
    S2 = (Y2 * Z1_sq % P) * Z1 % P
    if U1 == U2:
        if S1 != S2:
            return (0, 1, 0)
        return jac_double(Pt1)
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    H2 = (H * H) % P
    H3 = (H2 * H) % P
    U1H2 = (U1 * H2) % P
    X3 = (R * R - H3 - 2 * U1H2) % P
    Y3 = (R * (U1H2 - X3) - S1 * H3) % P
    Z3 = (H * Z1 % P) * Z2 % P
    return (X3, Y3, Z3)


def jac_to_affine(Pt):
    X, Y, Z = Pt
    if Z == 0:
        return None
    zinv = pow(Z, -1, P)
    z2 = (zinv * zinv) % P
    z3 = (z2 * zinv) % P
    return ((X * z2) % P, (Y * z3) % P)


def ec_mul_unreduced(k, Pt):
    """Unreduced binary double-and-add in Jacobian coords (never k %= N)."""
    if Pt is None or k == 0:
        return None
    x, y = Pt
    if k < 0:
        y = (-y) % P
        k = -k
    res = (0, 1, 0)
    cur = (x, y, 1)
    n = k
    while n > 0:
        if n & 1:
            res = jac_add(res, cur)
        cur = jac_double(cur)
        n >>= 1
    return jac_to_affine(res)


def ec_add_affine(A, B):
    if A is None:
        return B
    if B is None:
        return A
    return jac_to_affine(jac_add((A[0], A[1], 1), (B[0], B[1], 1)))


def phi_map(Pt):
    if Pt is None:
        return None
    return ((BETA * Pt[0]) % P, Pt[1])


def on_curve(Pt):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x % P * x + 7)) % P == 0


def round_div(num, den):
    """Exact nearest-integer rounding of num / den (half away from zero)."""
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def half_eea_glv_basis(n, lam):
    """Compute standard GLV half-EEA short basis (v1, v2) of ker(x + lam*y = 0 mod n)."""
    r0, r1 = n, lam
    t0, t1 = 0, 1
    sn = math.isqrt(n)
    while r1 >= sn:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    q_next = r0 // r1
    r2 = r0 - q_next * r1
    t2 = t0 - q_next * t1
    v1 = (r1, -t1)
    cand1 = (r0, -t0)
    cand2 = (r2, -t2)
    if cand1[0] * cand1[0] + cand1[1] * cand1[1] <= cand2[0] * cand2[0] + cand2[1] * cand2[1]:
        v2 = cand1
    else:
        v2 = cand2
    return v1, v2


def percentile_sorted(arr, q):
    """Linear-interpolated percentile at q in [0, 1] on a sorted list."""
    idx = q * (len(arr) - 1)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return arr[lo]
    frac = idx - lo
    return arr[lo] * (1.0 - frac) + arr[hi] * frac


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify secp256k1 & endomorphism
    p_prime_ok = is_probable_prime(P)
    n_prime_ok = is_probable_prime(N)
    lam_ok = ((LAM * LAM + LAM + 1) % N == 0) and (LAM != 1)
    beta_ok = ((BETA * BETA + BETA + 1) % P == 0) and (BETA != 1)
    g_on_ok = on_curve(G)
    rG = ec_mul_unreduced(N, G)
    rm1G = ec_mul_unreduced(N - 1, G)
    unreduced_order_ok = (rG is None) and (rm1G == (GX, (-GY) % P))
    phiG = phi_map(G)
    lamG = ec_mul_unreduced(LAM, G)
    phi_eq_lamG_ok = on_curve(phiG) and (phiG == lamG)

    # 2. Half-EEA GLV basis & exact analytical ceilings
    v1, v2 = half_eea_glv_basis(N, LAM)
    v1x, v1y = v1
    v2x, v2y = v2
    det = v1x * v2y - v1y * v2x
    det_eq_n_ok = (abs(det) == N)
    v1_ker_ok = ((v1x + v1y * LAM) % N == 0)
    v2_ker_ok = ((v2x + v2y * LAM) % N == 0)

    if not all([
        p_prime_ok, n_prime_ok, lam_ok, beta_ok,
        g_on_ok, unreduced_order_ok, phi_eq_lamG_ok,
        det_eq_n_ok, v1_ker_ok, v2_ker_ok,
    ]):
        violations += 1

    sn = math.sqrt(N)
    v1_norm2 = v1x * v1x + v1y * v1y
    dot12 = v1x * v2x + v1y * v2y
    mu = dot12 / v1_norm2
    v2s_x = v2x - mu * v1x
    v2s_y = v2y - mu * v1y
    np_ceil_ratio = max(
        0.5 * (abs(v1x) + abs(v2s_x)),
        0.5 * (abs(v1y) + abs(v2s_y)),
    ) / sn

    # Exact Eisenstein symmetry v1 = (a, -b), v2 = (a + b, a) with a^2 + a*b + b^2 = N
    a_val = v1x
    b_val = -v1y
    eisenstein_basis_ok = (
        a_val > 0
        and b_val > a_val
        and v2x == a_val + b_val
        and v2y == a_val
        and a_val * a_val + a_val * b_val + b_val * b_val == N
    )
    if not eisenstein_basis_ok:
        violations += 1

    # Exact L_inf Voronoi deep hole w* = ((a+b)/2, (a-b)/2) has covering radius (a+b)/2
    cvp_ceil_ratio = 0.5 * (a_val + b_val) / sn
    analytical_max_reduction_pct = (np_ceil_ratio - cvp_ceil_ratio) / np_ceil_ratio * 100.0

    # Precompute shift offsets for {-1..1}^2, {-2..2}^2, {-3..3}^2
    shifts_1 = [(da, db, da * v1x + db * v2x, da * v1y + db * v2y)
                for da in range(-1, 2) for db in range(-1, 2)
                if not (da == 0 and db == 0)]
    shifts_2_ring = [(da, db, da * v1x + db * v2x, da * v1y + db * v2y)
                     for da in range(-2, 3) for db in range(-2, 3)
                     if max(abs(da), abs(db)) == 2]
    shifts_3_ring = [(da, db, da * v1x + db * v2x, da * v1y + db * v2y)
                     for da in range(-3, 4) for db in range(-3, 4)
                     if max(abs(da), abs(db)) == 3]

    # 3. Run 10,000 deterministic uniform random scalars k in [1, N - 1]
    rng = random.Random(SEED)
    np_ratios = []
    cvp_ratios = []
    np_cong_ok = 0
    cvp_cong_ok = 0
    improved_cnt = 0
    improved_by_ring1 = 0
    improved_by_ring2 = 0
    improved_by_ring3 = 0
    bits128_np = 0
    bits128_cvp = 0
    bits129_np = 0
    bits129_cvp = 0
    random_spot_samples = []
    top_imp_samples = []

    for idx in range(NUM_SCALARS):
        k = rng.randrange(1, N)

        # (a) Exact integer Babai nearest-plane rounding on ordered basis (v1, v2)
        b2 = round_div(-k * v1y, det)
        rx = k - b2 * v2x
        ry = -b2 * v2y
        b1 = round_div(rx * v1x + ry * v1y, v1_norm2)
        k1_np = rx - b1 * v1x
        k2_np = ry - b1 * v1y
        m_np = max(abs(k1_np), abs(k2_np))

        if (k1_np + k2_np * LAM - k) % N == 0:
            np_cong_ok += 1
        else:
            violations += 1

        # (b) Exact 2D L_inf CVP over {-2..2}^2 around Babai nearest-plane
        best_m = m_np
        best_k1 = k1_np
        best_k2 = k2_np
        for _, _, dx, dy in shifts_1:
            x = k1_np - dx
            y = k2_np - dy
            m = abs(x) if abs(x) >= abs(y) else abs(y)
            if m < best_m:
                best_m = m
                best_k1 = x
                best_k2 = y
        m_after_r1 = best_m
        if m_after_r1 < m_np:
            improved_by_ring1 += 1

        for _, _, dx, dy in shifts_2_ring:
            x = k1_np - dx
            y = k2_np - dy
            m = abs(x) if abs(x) >= abs(y) else abs(y)
            if m < best_m:
                best_m = m
                best_k1 = x
                best_k2 = y
        if best_m < m_after_r1:
            improved_by_ring2 += 1

        # Confirm optimality against {-3..3}^2 ring
        for _, _, dx, dy in shifts_3_ring:
            x = k1_np - dx
            y = k2_np - dy
            m = abs(x) if abs(x) >= abs(y) else abs(y)
            if m < best_m:
                improved_by_ring3 += 1
                violations += 1
                break

        if (best_k1 + best_k2 * LAM - k) % N == 0:
            cvp_cong_ok += 1
        else:
            violations += 1

        if best_m < m_np:
            improved_cnt += 1
            gain = (m_np - best_m) / sn
            if len(top_imp_samples) < EC_SPOT_TOP_IMP:
                top_imp_samples.append((gain, k, k1_np, k2_np, best_k1, best_k2))
                top_imp_samples.sort(key=lambda z: z[0])
            elif gain > top_imp_samples[0][0]:
                top_imp_samples[0] = (gain, k, k1_np, k2_np, best_k1, best_k2)
                top_imp_samples.sort(key=lambda z: z[0])

        if m_np >= LIM127:
            bits128_np += 1
        if best_m >= LIM127:
            bits128_cvp += 1
        if m_np >= LIM128:
            bits129_np += 1
        if best_m >= LIM128:
            bits129_cvp += 1

        if idx < EC_SPOT_RANDOM:
            random_spot_samples.append((k, k1_np, k2_np, best_k1, best_k2))

        np_ratios.append(m_np / sn)
        cvp_ratios.append(best_m / sn)

    # 4. Direct EC spot checks [k]G == [k1]G + [k2]phi(G) (20 random + 10 top-improved)
    ec_spot_total = 0
    ec_spot_np_ok = 0
    ec_spot_cvp_ok = 0
    all_spots = list(random_spot_samples) + [
        (k, k1_np, k2_np, k1_c, k2_c) for _, k, k1_np, k2_np, k1_c, k2_c in top_imp_samples
    ]
    for k, k1_np, k2_np, k1_c, k2_c in all_spots:
        ec_spot_total += 1
        kG = ec_mul_unreduced(k, G)
        rhs_np = ec_add_affine(ec_mul_unreduced(k1_np, G), ec_mul_unreduced(k2_np, phiG))
        rhs_cvp = ec_add_affine(ec_mul_unreduced(k1_c, G), ec_mul_unreduced(k2_c, phiG))
        if kG == rhs_np:
            ec_spot_np_ok += 1
        else:
            violations += 1
        if kG == rhs_cvp:
            ec_spot_cvp_ok += 1
        else:
            violations += 1

    # 5. Summary statistics & hypothesis verdict
    np_ratios.sort()
    cvp_ratios.sort()
    np_mean = sum(np_ratios) / NUM_SCALARS
    cvp_mean = sum(cvp_ratios) / NUM_SCALARS
    np_p99 = percentile_sorted(np_ratios, 0.99)
    cvp_p99 = percentile_sorted(cvp_ratios, 0.99)
    np_max = np_ratios[-1]
    cvp_max = cvp_ratios[-1]

    imp_frac = improved_cnt / NUM_SCALARS
    bits128_np_frac = bits128_np / NUM_SCALARS
    bits128_cvp_frac = bits128_cvp / NUM_SCALARS
    bits128_rel_reduction_pct = (
        (bits128_np - bits128_cvp) / bits128_np * 100.0 if bits128_np else 0.0
    )
    max_red_vs_np_ceil_pct = (np_ceil_ratio - cvp_max) / np_ceil_ratio * 100.0
    max_red_vs_np_emp_pct = (np_max - cvp_max) / np_max * 100.0

    # Three hypothesis clauses
    clause1_imp_in_5_12_ok = (0.05 <= imp_frac <= 0.12)
    clause2_p99_lt_0550_ok = (cvp_p99 < 0.550)
    clause3_max_red_gt_12pct_ok = (max_red_vs_np_ceil_pct > 12.0)
    hypothesis_supported = (
        clause1_imp_in_5_12_ok
        and clause2_p99_lt_0550_ok
        and clause3_max_red_gt_12pct_ok
        and improved_by_ring3 == 0
        and violations == 0
    )

    print(
        "| method | mean/sqrt(n) | p99/sqrt(n) | max/sqrt(n) | analytical ceil | >=2^127 rate | >=2^128 |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| Babai nearest-plane | {np_mean:.6f} | {np_p99:.6f} | {np_max:.6f} | "
        f"{np_ceil_ratio:.6f} | {bits128_np_frac*100:.2f}% | {bits129_np} |",
        file=sys.stderr,
    )
    print(
        f"| Exact 2D L_inf CVP | {cvp_mean:.6f} | {cvp_p99:.6f} | {cvp_max:.6f} | "
        f"{cvp_ceil_ratio:.6f} | {bits128_cvp_frac*100:.2f}% | {bits129_cvp} |",
        file=sys.stderr,
    )

    out = {
        "task": "T-8846",
        "seed": SEED,
        "num_scalars": NUM_SCALARS,
        "p_probable_prime_ok": p_prime_ok,
        "n_probable_prime_ok": n_prime_ok,
        "lam_cube_root_ok": lam_ok,
        "beta_cube_root_ok": beta_ok,
        "g_on_curve_ok": g_on_ok,
        "unreduced_nG_O_ok": unreduced_order_ok,
        "phi_G_eq_lam_G_ok": phi_eq_lamG_ok,
        "half_eea_det_eq_n_ok": det_eq_n_ok,
        "half_eea_kernel_ok": v1_ker_ok and v2_ker_ok,
        "eisenstein_basis_symmetry_ok": eisenstein_basis_ok,
        "v1_x_str": str(v1x),
        "v1_y_str": str(v1y),
        "v2_x_str": str(v2x),
        "v2_y_str": str(v2y),
        "np_congruence_ok": np_cong_ok,
        "cvp_congruence_ok": cvp_cong_ok,
        "ec_spot_checks_total": ec_spot_total,
        "ec_spot_checks_np_ok": ec_spot_np_ok,
        "ec_spot_checks_cvp_ok": ec_spot_cvp_ok,
        "cvp_improved_count": improved_cnt,
        "cvp_improved_fraction": round(imp_frac, 6),
        "cvp_improved_ring1_count": improved_by_ring1,
        "cvp_improved_ring2_count": improved_by_ring2,
        "cvp_improved_ring3_count": improved_by_ring3,
        "cvp_ring3_optimality_ok": improved_by_ring3 == 0,
        "np_mean_ratio": round(np_mean, 6),
        "np_p99_ratio": round(np_p99, 6),
        "np_max_ratio": round(np_max, 6),
        "np_analytical_ceiling": round(np_ceil_ratio, 6),
        "cvp_mean_ratio": round(cvp_mean, 6),
        "cvp_p99_ratio": round(cvp_p99, 6),
        "cvp_max_ratio": round(cvp_max, 6),
        "cvp_analytical_ceiling": round(cvp_ceil_ratio, 6),
        "analytical_max_reduction_pct": round(analytical_max_reduction_pct, 4),
        "max_reduction_vs_np_ceil_pct": round(max_red_vs_np_ceil_pct, 4),
        "max_reduction_vs_np_emp_pct": round(max_red_vs_np_emp_pct, 4),
        "np_128bit_count": bits128_np,
        "np_128bit_fraction": round(bits128_np_frac, 6),
        "cvp_128bit_count": bits128_cvp,
        "cvp_128bit_fraction": round(bits128_cvp_frac, 6),
        "bits128_relative_reduction_pct": round(bits128_rel_reduction_pct, 4),
        "np_129bit_count": bits129_np,
        "cvp_129bit_count": bits129_cvp,
        "clause1_imp_in_5_12_ok": clause1_imp_in_5_12_ok,
        "clause2_p99_lt_0550_ok": clause2_p99_lt_0550_ok,
        "clause3_max_red_gt_12pct_ok": clause3_max_red_gt_12pct_ok,
        "hypothesis_verdict": "verified" if hypothesis_supported else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": violations == 0 and ec_spot_np_ok == ec_spot_total and ec_spot_cvp_ok == ec_spot_total,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8846 verification in {elapsed:.3f}s; "
        f"improved={improved_cnt}/{NUM_SCALARS} ({imp_frac*100:.2f}%), "
        f"ring3_better={improved_by_ring3}, cvp_p99={cvp_p99:.6f}, "
        f"max_red_vs_ceil={max_red_vs_np_ceil_pct:.2f}%, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
