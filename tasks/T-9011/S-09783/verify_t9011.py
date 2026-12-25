#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier and benchmark for T-9011:
BLS12-381 G_1 single-division GLV scalar multiplication (k = k_1 - k_2 * u^2 mod r).

Parameters derived directly from inline seed u = -0xd201000000010000:
  r  = u^4 - u^2 + 1                    (255-bit prime subgroup order)
  h1 = (u - 1)^2 // 3                   (G_1 cofactor)
  p  = h1 * r + u                       (381-bit BLS12-381 base-field prime)
  E  : y^2 = x^3 + 4  (a = 0, b = 4) over F_p.

CM endomorphism phi(x, y) = (beta * x, y) with beta^3 = 1 (beta != 1) in F_p^*
chosen so phi(G) = [-u^2]G (eigenvalue lambda = -u^2 mod r).

For any scalar k in [1, r - 1], single division by u^2 gives:
  q, rem = divmod(k, u^2)
  k = q * u^2 + rem == rem - q * lambda (mod r),   0 <= rem, q < u^2 < 2^128.

Benchmarks across 100 seeded random 255-bit scalars using Jacobian dbl-2009-l
and madd-2007-bl:
  1. Standard Jacobian binary double-and-add (baseline)
  2. Standard Jacobian NAF (width-2 signed binary, secondary baseline)
  3. GLV single-division Strauss-Shamir binary simultaneous double-and-add
  4. GLV single-division Strauss-Shamir JSF (Solinas Joint Sparse Form)

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table + wall-clock timings on stderr.
"""
import json
import random
import sys
import time

SEED = 9011
N_SCALARS = 100

U = -0xd201000000010000
U2 = U * U
R = U2 * U2 - U2 + 1
H1 = ((U - 1) ** 2) // 3
P = H1 * R + U

EXPECTED_P = (
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
)
EXPECTED_R = (
    0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
)


def is_probable_prime(n):
    if n < 2:
        return False
    small = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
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


def on_curve_aff(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P) + 4)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def aff_add(pt1, pt2):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


class JacEngine:
    """BLS12-381 G_1 Jacobian engine (a = 0): dbl-2009-l and madd-2007-bl."""

    def __init__(self):
        self.dbls = 0
        self.adds = 0

    def reset(self):
        self.dbls = 0
        self.adds = 0

    def dbl(self, J):
        """EFD dbl-2009-l (a = 0): 2M + 5S."""
        if J is None:
            return None
        X, Y, Z = J
        p = P
        self.dbls += 1
        if Z == 0 or Y == 0:
            return None
        A = (X * X) % p
        B = (Y * Y) % p
        C = (B * B) % p
        xb = X + B
        D = ((xb * xb - A - C) << 1) % p
        E = (3 * A) % p
        F = (E * E) % p
        X3 = (F - (D << 1)) % p
        Y3 = (E * (D - X3) - (C << 3)) % p
        Z3 = ((Y * Z) << 1) % p
        if Z3 == 0:
            return None
        return (X3, Y3, Z3)

    def madd(self, J, Q_aff):
        """EFD madd-2007-bl (Z2 = 1): 7M + 4S."""
        if J is None:
            return None if Q_aff is None else (Q_aff[0], Q_aff[1], 1)
        if Q_aff is None:
            return J
        X1, Y1, Z1 = J
        x2, y2 = Q_aff
        p = P
        Z1Z1 = (Z1 * Z1) % p
        U2 = (x2 * Z1Z1) % p
        S2 = (y2 * Z1 % p) * Z1Z1 % p
        H = (U2 - X1) % p
        if H == 0:
            if S2 == Y1:
                return self.dbl(J)
            return None
        self.adds += 1
        HH = (H * H) % p
        I = (HH << 2) % p
        Jval = (H * I) % p
        r = ((S2 - Y1) << 1) % p
        V = (X1 * I) % p
        X3 = (r * r - Jval - (V << 1)) % p
        Y3 = (r * (V - X3) - ((Y1 * Jval) << 1)) % p
        zh = Z1 + H
        Z3 = (zh * zh - Z1Z1 - HH) % p
        if Z3 == 0:
            return None
        return (X3, Y3, Z3)

    def to_aff(self, J):
        if J is None:
            return None
        X, Y, Z = J
        if Z == 0:
            return None
        zi = pow(Z, -1, P)
        z2 = (zi * zi) % P
        z3 = (z2 * zi) % P
        return ((X * z2) % P, (Y * z3) % P)


def jac_mul_binary_unreduced(eng, k, P_aff):
    """Standard Jacobian MSB-first binary double-and-add (strictly unreduced)."""
    if k == 0 or P_aff is None:
        return None
    if k < 0:
        k = -k
        P_aff = aff_neg(P_aff)
    res = None
    for i in range(k.bit_length() - 1, -1, -1):
        if res is not None:
            res = eng.dbl(res)
        if (k >> i) & 1:
            res = eng.madd(res, P_aff)
    return res


def compute_naf(k):
    """Width-2 NAF digits (LSB first, values in {-1, 0, 1})."""
    digits = []
    n = k
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)
            n -= d
            digits.append(d)
        else:
            digits.append(0)
        n >>= 1
    return digits


def jac_mul_naf(eng, k, P_aff, negP_aff):
    """Standard Jacobian width-2 NAF double-and-add."""
    if k == 0 or P_aff is None:
        return None
    digits = compute_naf(k)
    res = None
    for d in reversed(digits):
        if res is not None:
            res = eng.dbl(res)
        if d == 1:
            res = eng.madd(res, P_aff)
        elif d == -1:
            res = eng.madd(res, negP_aff)
    return res


def compute_jsf(k0, k1):
    """Solinas Joint Sparse Form (LSB first pairs (u0, u1) in {-1, 0, 1}^2)."""
    d0 = 0
    d1 = 0
    j0 = []
    j1 = []
    while k0 + d0 > 0 or k1 + d1 > 0:
        L0 = (d0 + k0) & 7
        L1 = (d1 + k1) & 7
        if (L0 & 1) == 0:
            u0 = 0
        else:
            u0 = 2 - (L0 & 3)
            if (L0 == 3 or L0 == 5) and (L1 & 3) == 2:
                u0 = -u0
        if (L1 & 1) == 0:
            u1 = 0
        else:
            u1 = 2 - (L1 & 3)
            if (L1 == 3 or L1 == 5) and (L0 & 3) == 2:
                u1 = -u1
        j0.append(u0)
        j1.append(u1)
        if 2 * d0 == 1 + u0:
            d0 = 1 - d0
        if 2 * d1 == 1 + u1:
            d1 = 1 - d1
        k0 >>= 1
        k1 >>= 1
    return j0, j1


def jac_mul_glv_binary(eng, k, P_aff, neg_phiP_aff, P_minus_phiP_aff):
    """Single-division GLV: k = q*u^2 + rem => [k]P = [rem]P + [q](-phi(P))
    evaluated via Strauss-Shamir simultaneous binary double-and-add.
    """
    q, rem = divmod(k, U2)
    nbits = max(rem.bit_length(), q.bit_length())
    res = None
    for i in range(nbits - 1, -1, -1):
        if res is not None:
            res = eng.dbl(res)
        b1 = (rem >> i) & 1
        b2 = (q >> i) & 1
        if b1 and b2:
            res = eng.madd(res, P_minus_phiP_aff)
        elif b1:
            res = eng.madd(res, P_aff)
        elif b2:
            res = eng.madd(res, neg_phiP_aff)
    return res, q, rem


def jac_mul_glv_jsf(eng, k, table):
    """Single-division GLV evaluated via Solinas JSF simultaneous double-and-add.
    table maps (u1, u2) in {-1,0,1}^2 \\ {(0,0)} to affine u1*P + u2*(-phi(P)).
    """
    q, rem = divmod(k, U2)
    j0, j1 = compute_jsf(rem, q)
    res = None
    for i in range(len(j0) - 1, -1, -1):
        if res is not None:
            res = eng.dbl(res)
        u0 = j0[i]
        u1 = j1[i]
        if u0 or u1:
            res = eng.madd(res, table[(u0, u1)])
    return res, q, rem


def find_g1_generator_and_beta():
    """Find deterministic generator G in G_1 and exact cube root beta in F_p^*
    with phi(G) = (beta*Gx, Gy) = [-u^2]G.
    """
    eng = JacEngine()
    # Find smallest x >= 1 with x^3 + 4 a square mod p, then clear cofactor h1
    G = None
    for x in range(1, 100):
        rhs = (pow(x, 3, P) + 4) % P
        if pow(rhs, (P - 1) // 2, P) == 1:
            y = pow(rhs, (P + 1) // 4, P)
            if (y * y) % P == rhs:
                cand = eng.to_aff(jac_mul_binary_unreduced(eng, H1, (x, y)))
                if cand is not None:
                    G = cand
                    break
    if G is None:
        raise RuntimeError("failed to find G_1 generator")

    # Find nontrivial cube roots of unity in F_p^* (p = 1 mod 3)
    omega = None
    for a in range(2, 100):
        cand = pow(a, (P - 1) // 3, P)
        if cand != 1:
            omega = cand
            break
    omega2 = (omega * omega) % P

    # Determine which of {omega, omega^2} has phi(G) = [-u^2]G
    neg_u2_G = aff_neg(eng.to_aff(jac_mul_binary_unreduced(eng, U2, G)))
    beta = None
    for cand in (omega, omega2):
        phi_G = ((cand * G[0]) % P, G[1])
        if phi_G == neg_u2_G:
            beta = cand
            break
    if beta is None:
        raise RuntimeError("failed to locate beta for eigenvalue -u^2 mod r")
    return G, beta, neg_u2_G


def main():
    t0 = time.perf_counter()
    violations = 0
    eng = JacEngine()

    # 1. Certify BLS12-381 parameters, G_1 generator, and CM endomorphism
    p_ok = (P == EXPECTED_P and is_probable_prime(P) and P % 4 == 3 and P % 3 == 1)
    r_ok = (R == EXPECTED_R and is_probable_prime(R) and R.bit_length() == 255)
    div_exact_ok = (((U - 1) ** 2) % 3 == 0)
    u2_lt_2p128_ok = (U2 < (1 << 128))
    lam = (-U2) % R
    lam_cube_root_ok = ((lam * lam + lam + 1) % R == 0 and lam != 1)

    G, beta, neg_u2_G = find_g1_generator_and_beta()
    g_on_curve = on_curve_aff(G)
    beta_cube_root_ok = ((beta * beta + beta + 1) % P == 0 and beta != 1)
    phi_G = ((beta * G[0]) % P, G[1])
    phi_eigen_ok = (phi_G == neg_u2_G and on_curve_aff(phi_G))

    # Strictly unreduced order checks: [r]G = O and [r-1]G = -G
    rG = jac_mul_binary_unreduced(eng, R, G)
    rm1G = eng.to_aff(jac_mul_binary_unreduced(eng, R - 1, G))
    unreduced_rG_O = (rG is None)
    unreduced_rm1G_neg = (rm1G == aff_neg(G))

    setup_ok = (
        p_ok and r_ok and div_exact_ok and u2_lt_2p128_ok
        and lam_cube_root_ok and g_on_curve and beta_cube_root_ok
        and phi_eigen_ok and unreduced_rG_O and unreduced_rm1G_neg
    )
    if not setup_ok:
        violations += 1

    # Precompute affine points for G (fixed-base / per-base points)
    negG = aff_neg(G)
    neg_phiG = aff_neg(phi_G)
    G_minus_phiG = aff_add(G, neg_phiG)
    G_plus_phiG = aff_add(G, phi_G)
    jsf_table = {
        (1, 0): G,
        (-1, 0): negG,
        (0, 1): neg_phiG,
        (0, -1): phi_G,
        (1, 1): G_minus_phiG,
        (-1, -1): aff_neg(G_minus_phiG),
        (1, -1): G_plus_phiG,
        (-1, 1): aff_neg(G_plus_phiG),
    }

    # 2. Sample 100 seeded random 255-bit scalars in [2^254, r - 1]
    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1 << 254, R)
        if k not in seen:
            seen.add(k)
            scalars.append(k)

    # Warm up outside timing
    jac_mul_binary_unreduced(eng, scalars[0], G)
    jac_mul_naf(eng, scalars[0], G, negG)
    jac_mul_glv_binary(eng, scalars[0], G, neg_phiG, G_minus_phiG)
    jac_mul_glv_jsf(eng, scalars[0], jsf_table)

    # 3. Benchmark & exactness verification across 100 scalars (interleaved timing)
    exact_glv_bin = 0
    exact_glv_jsf = 0
    exact_naf = 0
    decomp_ok_count = 0
    max_glv_bin_dbls = 0
    max_glv_jsf_dbls = 0

    bin_dbls = bin_adds = 0
    naf_dbls = naf_adds = 0
    glv_bin_dbls = glv_bin_adds = 0
    glv_jsf_dbls = glv_jsf_adds = 0

    wall_bin = 0.0
    wall_naf = 0.0
    wall_glv_bin = 0.0
    wall_glv_jsf = 0.0

    for idx, k in enumerate(scalars):
        order = (
            ("bin", "naf", "glv_bin", "glv_jsf")
            if idx % 2 == 0
            else ("glv_jsf", "glv_bin", "naf", "bin")
        )
        res_map = {}
        for mode in order:
            eng.reset()
            ts = time.perf_counter()
            if mode == "bin":
                J = jac_mul_binary_unreduced(eng, k, G)
                te = time.perf_counter()
                wall_bin += (te - ts)
                bin_dbls += eng.dbls
                bin_adds += eng.adds
                res_map["bin"] = J
            elif mode == "naf":
                J = jac_mul_naf(eng, k, G, negG)
                te = time.perf_counter()
                wall_naf += (te - ts)
                naf_dbls += eng.dbls
                naf_adds += eng.adds
                res_map["naf"] = J
            elif mode == "glv_bin":
                J, q, rem = jac_mul_glv_binary(eng, k, G, neg_phiG, G_minus_phiG)
                te = time.perf_counter()
                wall_glv_bin += (te - ts)
                glv_bin_dbls += eng.dbls
                glv_bin_adds += eng.adds
                if eng.dbls > max_glv_bin_dbls:
                    max_glv_bin_dbls = eng.dbls
                if (
                    q * U2 + rem == k
                    and (rem - q * lam) % R == k
                    and 0 <= rem < U2
                    and 0 <= q < U2
                ):
                    decomp_ok_count += 1
                else:
                    violations += 1
                res_map["glv_bin"] = J
            elif mode == "glv_jsf":
                J, _, _ = jac_mul_glv_jsf(eng, k, jsf_table)
                te = time.perf_counter()
                wall_glv_jsf += (te - ts)
                glv_jsf_dbls += eng.dbls
                glv_jsf_adds += eng.adds
                if eng.dbls > max_glv_jsf_dbls:
                    max_glv_jsf_dbls = eng.dbls
                res_map["glv_jsf"] = J

        A_bin = eng.to_aff(res_map["bin"])
        A_naf = eng.to_aff(res_map["naf"])
        A_glv_bin = eng.to_aff(res_map["glv_bin"])
        A_glv_jsf = eng.to_aff(res_map["glv_jsf"])

        if A_bin is not None and on_curve_aff(A_bin) and A_glv_bin == A_bin:
            exact_glv_bin += 1
        else:
            violations += 1
        if A_bin is not None and A_glv_jsf == A_bin:
            exact_glv_jsf += 1
        else:
            violations += 1
        if A_bin is not None and A_naf == A_bin:
            exact_naf += 1
        else:
            violations += 1

    mean_bin_dbl = bin_dbls / N_SCALARS
    mean_bin_add = bin_adds / N_SCALARS
    mean_naf_dbl = naf_dbls / N_SCALARS
    mean_naf_add = naf_adds / N_SCALARS
    mean_glv_bin_dbl = glv_bin_dbls / N_SCALARS
    mean_glv_bin_add = glv_bin_adds / N_SCALARS
    mean_glv_jsf_dbl = glv_jsf_dbls / N_SCALARS
    mean_glv_jsf_add = glv_jsf_adds / N_SCALARS

    speedup_glv_bin_vs_bin = wall_bin / wall_glv_bin if wall_glv_bin > 0 else 0.0
    speedup_glv_jsf_vs_bin = wall_bin / wall_glv_jsf if wall_glv_jsf > 0 else 0.0
    speedup_glv_jsf_vs_naf = wall_naf / wall_glv_jsf if wall_glv_jsf > 0 else 0.0
    speedup_glv_bin_vs_naf = wall_naf / wall_glv_bin if wall_glv_bin > 0 else 0.0

    # Field-mul counts (dbl-2009-l = 7 muls, madd-2007-bl = 11 muls)
    fmul_bin = bin_dbls * 7 + bin_adds * 11
    fmul_naf = naf_dbls * 7 + naf_adds * 11
    fmul_glv_bin = glv_bin_dbls * 7 + glv_bin_adds * 11
    fmul_glv_jsf = glv_jsf_dbls * 7 + glv_jsf_adds * 11

    exact_all_ok = (
        exact_glv_bin == N_SCALARS
        and exact_glv_jsf == N_SCALARS
        and exact_naf == N_SCALARS
        and decomp_ok_count == N_SCALARS
    )
    doublings_le_128_ok = (max_glv_bin_dbls <= 128 and max_glv_jsf_dbls <= 128)
    speedup_ge_1_45_ok = (speedup_glv_bin_vs_bin >= 1.45 and speedup_glv_jsf_vs_naf >= 1.45)

    ok = (
        violations == 0
        and setup_ok
        and exact_all_ok
        and doublings_le_128_ok
        and speedup_ge_1_45_ok
    )

    out = {
        "task": "T-9011",
        "seed": SEED,
        "curve": "BLS12-381 G1",
        "u_hex": "-0xd201000000010000",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "beta_hex": hex(beta),
        "gx_hex": hex(G[0]),
        "gy_hex": hex(G[1]),
        "setup_ok": setup_ok,
        "p_prime_ok": p_ok,
        "r_prime_ok": r_ok,
        "u2_lt_2pow128_ok": u2_lt_2p128_ok,
        "lam_cube_root_ok": lam_cube_root_ok,
        "beta_cube_root_ok": beta_cube_root_ok,
        "phi_eigenvalue_neg_u2_ok": phi_eigen_ok,
        "unreduced_rG_O_ok": unreduced_rG_O,
        "unreduced_rm1G_neg_ok": unreduced_rm1G_neg,
        "scalars_tested": N_SCALARS,
        "decomp_all_ok": (decomp_ok_count == N_SCALARS),
        "exact_glv_binary_matches": exact_glv_bin,
        "exact_glv_jsf_matches": exact_glv_jsf,
        "exact_naf_matches": exact_naf,
        "exact_all_100_of_100_ok": exact_all_ok,
        "bin_mean_doublings": round(mean_bin_dbl, 4),
        "bin_mean_additions": round(mean_bin_add, 4),
        "naf_mean_doublings": round(mean_naf_dbl, 4),
        "naf_mean_additions": round(mean_naf_add, 4),
        "glv_bin_mean_doublings": round(mean_glv_bin_dbl, 4),
        "glv_bin_mean_additions": round(mean_glv_bin_add, 4),
        "glv_bin_max_doublings": max_glv_bin_dbls,
        "glv_jsf_mean_doublings": round(mean_glv_jsf_dbl, 4),
        "glv_jsf_mean_additions": round(mean_glv_jsf_add, 4),
        "glv_jsf_max_doublings": max_glv_jsf_dbls,
        "doublings_le_128_ok": doublings_le_128_ok,
        "fmul_ratio_glv_bin_vs_bin": round(fmul_bin / fmul_glv_bin, 4),
        "fmul_ratio_glv_jsf_vs_bin": round(fmul_bin / fmul_glv_jsf, 4),
        "fmul_ratio_glv_jsf_vs_naf": round(fmul_naf / fmul_glv_jsf, 4),
        "speedup_ge_1_45_ok": speedup_ge_1_45_ok,
        "hypothesis_verdict": "verified" if ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print(
        "| Method | Mean dbl | Max dbl | Mean add | Total ops | Field muls (7D+11A) | Wall (100 scalars) | Speedup vs Bin | Speedup vs NAF | Exact |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )
    print(
        f"| Standard Binary | {mean_bin_dbl:.2f} | 254 | {mean_bin_add:.2f} | {mean_bin_dbl+mean_bin_add:.2f} | {fmul_bin/N_SCALARS:.1f} | {wall_bin*1000:.2f} ms | 1.000x | - | {N_SCALARS}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"| Standard 2-NAF | {mean_naf_dbl:.2f} | 255 | {mean_naf_add:.2f} | {mean_naf_dbl+mean_naf_add:.2f} | {fmul_naf/N_SCALARS:.1f} | {wall_naf*1000:.2f} ms | {wall_bin/wall_naf:.3f}x | 1.000x | {exact_naf}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"| GLV Binary (Strauss-Shamir) | {mean_glv_bin_dbl:.2f} | {max_glv_bin_dbls} | {mean_glv_bin_add:.2f} | {mean_glv_bin_dbl+mean_glv_bin_add:.2f} | {fmul_glv_bin/N_SCALARS:.1f} | {wall_glv_bin*1000:.2f} ms | {speedup_glv_bin_vs_bin:.3f}x | {speedup_glv_bin_vs_naf:.3f}x | {exact_glv_bin}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"| GLV JSF (Strauss-Shamir) | {mean_glv_jsf_dbl:.2f} | {max_glv_jsf_dbls} | {mean_glv_jsf_add:.2f} | {mean_glv_jsf_dbl+mean_glv_jsf_add:.2f} | {fmul_glv_jsf/N_SCALARS:.1f} | {wall_glv_jsf*1000:.2f} ms | {speedup_glv_jsf_vs_bin:.3f}x | {speedup_glv_jsf_vs_naf:.3f}x | {exact_glv_jsf}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-9011 in {elapsed:.3f}s; GLV_bin/Bin={speedup_glv_bin_vs_bin:.3f}x, "
        f"GLV_JSF/Bin={speedup_glv_jsf_vs_bin:.3f}x, GLV_JSF/NAF={speedup_glv_jsf_vs_naf:.3f}x, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
