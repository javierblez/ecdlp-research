#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier and benchmark for T-9038:
BLS12-381 G_2 4-D Frobenius scalar multiplication (k = sum_{i=0}^3 k_i |u|^i).

Parameters derived directly from inline seed u = -0xd201000000010000:
  |u| = 0xd201000000010000 < 2^64
  r   = u^4 - u^2 + 1                     (255-bit prime subgroup order)
  p   = ((u - 1)^2 // 3) * r + u          (381-bit prime, p = u mod r)
  F_{p^2} = F_p[i] / (i^2 + 1),  xi = 1 + i
  E'(F_{p^2}) : y^2 = x^3 + 4 * xi        (sextic M-twist, #E' = r * h_2).

Untwist-Frobenius-twist on the M-twist E':
  psi(x, y) = (xi^{-(p-1)/3} * x^p, xi^{-(p-1)/2} * y^p)
satisfies psi(Q) = [p]Q = [u]Q = [-|u|]Q on G_2.

Decomposing k in [1, r - 1] in base |u| gives four 64-bit digits
  k = k_0 + k_1*|u| + k_2*|u|^2 + k_3*|u|^3,   0 <= k_i < |u| < 2^64,
and
  [k]Q = [k_0]Q + [k_1](-psi(Q)) + [k_2](psi^2(Q)) + [k_3](-psi^3(Q)),
evaluated via 4-scalar simultaneous double-and-add with a 15-point table
(<= 63 doublings vs 254 for standard 255-bit binary scalar mul).

Benchmarks across 50 seeded random 255-bit scalars (interleaved wall timings):
  1. Standard 255-bit Jacobian binary double-and-add
  2. 4-D Frobenius simultaneous double-and-add (precomputed 15-point table)
  3. 4-D Frobenius variable-base (including online 15-point table build + batch inv)

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table + wall-clock timings on stderr.
"""
import json
import math
import random
import sys
import time

SEED = 9038
N_SCALARS = 50

U = -0xd201000000010000
U_ABS = -U
R = U**4 - U**2 + 1
P = (((U - 1) ** 2) // 3) * R + U
T_TRACE = U + 1

EXPECTED_P = (
    0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
)
EXPECTED_R = (
    0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
)

FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)
XI = (1, 1)
B_TWIST = (4, 4)  # 4 * (1 + i)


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


def derive_g2_cofactor():
    """Derive exact G_2 sextic-twist cofactor h_2 = #E'(F_{p^2}) / r from 4p = t^2 + 3*y^2."""
    y2 = (4 * P - T_TRACE * T_TRACE) // 3
    y = math.isqrt(y2)
    assert T_TRACE * T_TRACE + 3 * y * y == 4 * P
    t2 = T_TRACE * T_TRACE - 2 * P
    y2_frob = T_TRACE * y
    # Exclude untwisted +/-t2; check the four proper sextic-twist traces
    candidates = (
        (t2 + 3 * y2_frob) // 2,
        -(t2 + 3 * y2_frob) // 2,
        (t2 - 3 * y2_frob) // 2,
        -(t2 - 3 * y2_frob) // 2,
    )
    for tr in candidates:
        order = P * P + 1 - tr
        if order % R == 0:
            return order // R, order
    raise RuntimeError("failed to derive G_2 cofactor")


# ---------------------------------------------------------------------------
# F_{p^2} = F_p[i] / (i^2 + 1) arithmetic
# ---------------------------------------------------------------------------
def fp2_add(x, y):
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def fp2_sub(x, y):
    return ((x[0] - y[0]) % P, (x[1] - y[1]) % P)


def fp2_neg(x):
    return ((-x[0]) % P, (-x[1]) % P)


def fp2_conj(x):
    return (x[0], (-x[1]) % P)


def fp2_mul(x, y):
    a0, a1 = x
    b0, b1 = y
    v0 = a0 * b0
    v1 = a1 * b1
    return ((v0 - v1) % P, ((a0 + a1) * (b0 + b1) - v0 - v1) % P)


def fp2_sqr(x):
    a0, a1 = x
    return (((a0 + a1) * (a0 - a1)) % P, (2 * a0 * a1) % P)


def fp2_inv(x):
    a0, a1 = x
    den = (a0 * a0 + a1 * a1) % P
    inv_d = pow(den, -1, P)
    return ((a0 * inv_d) % P, (-a1 * inv_d) % P)


def fp2_pow(x, e):
    res = FP2_ONE
    base = x
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base)
        base = fp2_sqr(base)
        e >>= 1
    return res


def fp2_sqrt(alpha):
    a, b = alpha
    if a == 0 and b == 0:
        return FP2_ZERO
    if b == 0:
        if pow(a, (P - 1) // 2, P) == 1:
            return (pow(a, (P + 1) // 4, P), 0)
        return (0, pow((-a) % P, (P + 1) // 4, P))
    norm = (a * a + b * b) % P
    if pow(norm, (P - 1) // 2, P) != 1:
        return None
    delta = pow(norm, (P + 1) // 4, P)
    inv2 = (P + 1) // 2
    x0_sq = ((a + delta) * inv2) % P
    if pow(x0_sq, (P - 1) // 2, P) != 1:
        x0_sq = ((a - delta) * inv2) % P
    x0 = pow(x0_sq, (P + 1) // 4, P)
    if x0 == 0:
        return None
    y0 = (b * pow((2 * x0) % P, -1, P)) % P
    root = (x0, y0)
    return root if fp2_sqr(root) == alpha else None


# Untwist-Frobenius-twist constants on M-twist E': y^2 = x^3 + 4*(1+i)
XI_INV = fp2_inv(XI)
PSI_X_COEFF = fp2_pow(XI_INV, (P - 1) // 3)
PSI_Y_COEFF = fp2_pow(XI_INV, (P - 1) // 2)


def e2_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return fp2_sqr(y) == fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST)


def e2_neg_aff(pt):
    if pt is None:
        return None
    return (pt[0], fp2_neg(pt[1]))


def e2_psi(pt):
    """Frobenius endomorphism psi(x, y) = (xi^{-(p-1)/3} * x^p, xi^{-(p-1)/2} * y^p)."""
    if pt is None:
        return None
    x, y = pt
    return (fp2_mul(PSI_X_COEFF, fp2_conj(x)), fp2_mul(PSI_Y_COEFF, fp2_conj(y)))


class E2JacEngine:
    """BLS12-381 G_2 Jacobian engine (a = 0) over F_{p^2}: dbl-2009-l / madd-2007-bl."""

    def __init__(self):
        self.dbls = 0
        self.adds = 0

    def reset(self):
        self.dbls = 0
        self.adds = 0

    def dbl(self, J):
        if J is None:
            return None
        X, Y, Z = J
        if Z == FP2_ZERO or Y == FP2_ZERO:
            return None
        self.dbls += 1
        p = P
        A = fp2_sqr(X)
        B = fp2_sqr(Y)
        C = fp2_sqr(B)
        xb = ((X[0] + B[0]) % p, (X[1] + B[1]) % p)
        xb2 = fp2_sqr(xb)
        D = (((xb2[0] - A[0] - C[0]) << 1) % p, ((xb2[1] - A[1] - C[1]) << 1) % p)
        E = ((3 * A[0]) % p, (3 * A[1]) % p)
        F = fp2_sqr(E)
        X3 = ((F[0] - (D[0] << 1)) % p, (F[1] - (D[1] << 1)) % p)
        dm = ((D[0] - X3[0]) % p, (D[1] - X3[1]) % p)
        edm = fp2_mul(E, dm)
        Y3 = ((edm[0] - (C[0] << 3)) % p, (edm[1] - (C[1] << 3)) % p)
        yz = fp2_mul(Y, Z)
        Z3 = ((yz[0] << 1) % p, (yz[1] << 1) % p)
        if Z3 == FP2_ZERO:
            return None
        return (X3, Y3, Z3)

    def madd(self, J, Q_aff):
        if J is None:
            return None if Q_aff is None else (Q_aff[0], Q_aff[1], FP2_ONE)
        if Q_aff is None:
            return J
        X1, Y1, Z1 = J
        x2, y2 = Q_aff
        p = P
        Z1Z1 = fp2_sqr(Z1)
        U2 = fp2_mul(x2, Z1Z1)
        S2 = fp2_mul(y2, fp2_mul(Z1, Z1Z1))
        H = ((U2[0] - X1[0]) % p, (U2[1] - X1[1]) % p)
        if H == FP2_ZERO:
            if S2 == Y1:
                return self.dbl(J)
            return None
        self.adds += 1
        HH = fp2_sqr(H)
        I = ((HH[0] << 2) % p, (HH[1] << 2) % p)
        Jval = fp2_mul(H, I)
        r = (((S2[0] - Y1[0]) << 1) % p, ((S2[1] - Y1[1]) << 1) % p)
        V = fp2_mul(X1, I)
        r2 = fp2_sqr(r)
        X3 = ((r2[0] - Jval[0] - (V[0] << 1)) % p, (r2[1] - Jval[1] - (V[1] << 1)) % p)
        vm = ((V[0] - X3[0]) % p, (V[1] - X3[1]) % p)
        rvm = fp2_mul(r, vm)
        y1j = fp2_mul(Y1, Jval)
        Y3 = ((rvm[0] - (y1j[0] << 1)) % p, (rvm[1] - (y1j[1] << 1)) % p)
        zh = ((Z1[0] + H[0]) % p, (Z1[1] + H[1]) % p)
        zh2 = fp2_sqr(zh)
        Z3 = ((zh2[0] - Z1Z1[0] - HH[0]) % p, (zh2[1] - Z1Z1[1] - HH[1]) % p)
        if Z3 == FP2_ZERO:
            return None
        return (X3, Y3, Z3)

    def to_aff(self, J):
        if J is None:
            return None
        X, Y, Z = J
        if Z == FP2_ZERO:
            return None
        zi = fp2_inv(Z)
        z2 = fp2_sqr(zi)
        z3 = fp2_mul(z2, zi)
        return (fp2_mul(X, z2), fp2_mul(Y, z3))


def e2_mul_binary_unreduced(eng, k, Q_aff):
    """Strictly unreduced MSB-first binary scalar mul (no k %= R)."""
    if k == 0 or Q_aff is None:
        return None
    if k < 0:
        k = -k
        Q_aff = e2_neg_aff(Q_aff)
    res = None
    for i in range(k.bit_length() - 1, -1, -1):
        if res is not None:
            res = eng.dbl(res)
        if (k >> i) & 1:
            res = eng.madd(res, Q_aff)
    return res


def build_4d_table_aff(eng, Q):
    """Build 15-point affine table T[1..15] for (Q, -psi(Q), psi^2(Q), -psi^3(Q))
    using Jacobian mixed adds + Montgomery batch inversion (1 single F_{p^2} inv).
    """
    p1 = e2_psi(Q)
    p2 = e2_psi(p1)
    p3 = e2_psi(p2)
    basis = (Q, e2_neg_aff(p1), p2, e2_neg_aff(p3))

    jac_pts = [None] * 16
    # Singletons
    for j in range(4):
        jac_pts[1 << j] = (basis[j][0], basis[j][1], FP2_ONE)
    # Remaining 11 combinations via 1 mixed add each
    for mask in range(3, 16):
        lsb = mask & -mask
        if lsb == mask:
            continue
        prev = mask ^ lsb
        bit_idx = lsb.bit_length() - 1
        jac_pts[mask] = eng.madd(jac_pts[prev], basis[bit_idx])

    # Montgomery batch inversion for all 11 non-affine Jacobian Z coordinates
    idxs = [m for m in range(1, 16) if jac_pts[m][2] != FP2_ONE]
    prods = []
    acc = FP2_ONE
    for m in idxs:
        acc = fp2_mul(acc, jac_pts[m][2])
        prods.append(acc)
    inv_all = fp2_inv(acc)
    z_invs = {}
    for k_i in range(len(idxs) - 1, -1, -1):
        m = idxs[k_i]
        prev_prod = prods[k_i - 1] if k_i > 0 else FP2_ONE
        z_invs[m] = fp2_mul(inv_all, prev_prod)
        inv_all = fp2_mul(inv_all, jac_pts[m][2])

    aff = [None] * 16
    for m in range(1, 16):
        X, Y, Z = jac_pts[m]
        if Z == FP2_ONE:
            aff[m] = (X, Y)
        else:
            zi = z_invs[m]
            z2 = fp2_sqr(zi)
            z3 = fp2_mul(z2, zi)
            aff[m] = (fp2_mul(X, z2), fp2_mul(Y, z3))
    return aff


def decompose_base_u_abs(k):
    """Exact 4-digit base-|u| decomposition: k = k0 + k1*|u| + k2*|u|^2 + k3*|u|^3."""
    k, k0 = divmod(k, U_ABS)
    k, k1 = divmod(k, U_ABS)
    k3, k2 = divmod(k, U_ABS)
    return k0, k1, k2, k3


def e2_mul_4d_frobenius(eng, k, table_aff):
    """4-D Frobenius simultaneous double-and-add (64-bit loop -> <= 63 doublings)."""
    k0, k1, k2, k3 = decompose_base_u_abs(k)
    res = None
    for i in range(63, -1, -1):
        if res is not None:
            res = eng.dbl(res)
        idx = (
            ((k0 >> i) & 1)
            | (((k1 >> i) & 1) << 1)
            | (((k2 >> i) & 1) << 2)
            | (((k3 >> i) & 1) << 3)
        )
        if idx:
            res = eng.madd(res, table_aff[idx])
    return res, (k0, k1, k2, k3)


def find_g2_generator(h2):
    """Find deterministic G_2 generator Q = [h_2]P_0 on E': y^2 = x^3 + 4*(1+i)."""
    eng = E2JacEngine()
    for a in range(1, 50):
        x = (a, 1)
        rhs = fp2_add(fp2_mul(fp2_sqr(x), x), B_TWIST)
        y = fp2_sqrt(rhs)
        if y is None:
            continue
        Q = eng.to_aff(e2_mul_binary_unreduced(eng, h2, (x, y)))
        if Q is not None:
            return Q
    raise RuntimeError("failed to find G_2 generator")


def main():
    t0 = time.perf_counter()
    violations = 0
    eng = E2JacEngine()

    # 1. Certify BLS12-381 G_2 parameters, cofactor h_2, generator Q, and psi(Q) = [u]Q = [p]Q
    p_ok = (P == EXPECTED_P and is_probable_prime(P) and P % 4 == 3 and P % 6 == 1)
    r_ok = (R == EXPECTED_R and is_probable_prime(R) and R.bit_length() == 255)
    p_eq_u_mod_r = ((P - U) % R == 0)
    u_abs_lt_2p64 = (U_ABS < (1 << 64))
    h2, e2_order = derive_g2_cofactor()
    gcd_h2_r_ok = (math.gcd(h2, R) == 1)

    Q = find_g2_generator(h2)
    q_on_curve = e2_on_curve(Q)
    # Strictly unreduced [r]Q = O and [r-1]Q = -Q
    rQ = e2_mul_binary_unreduced(eng, R, Q)
    rm1Q = eng.to_aff(e2_mul_binary_unreduced(eng, R - 1, Q))
    unreduced_rQ_O = (rQ is None)
    unreduced_rm1Q_neg = (rm1Q == e2_neg_aff(Q))

    # Certify psi(Q) == [u]Q == [p]Q (unreduced!)
    psi_Q = e2_psi(Q)
    uQ = eng.to_aff(e2_mul_binary_unreduced(eng, U, Q))
    pQ = eng.to_aff(e2_mul_binary_unreduced(eng, P, Q))
    psi_eq_uQ_ok = (psi_Q == uQ and e2_on_curve(psi_Q))
    psi_eq_pQ_ok = (psi_Q == pQ)

    # Precompute 15-point affine table for fixed-base 4-D Frobenius
    table_fixed = build_4d_table_aff(eng, Q)
    table_all_on_curve = all(e2_on_curve(pt) for pt in table_fixed[1:])

    setup_ok = (
        p_ok and r_ok and p_eq_u_mod_r and u_abs_lt_2p64 and gcd_h2_r_ok
        and q_on_curve and unreduced_rQ_O and unreduced_rm1Q_neg
        and psi_eq_uQ_ok and psi_eq_pQ_ok and table_all_on_curve
    )
    if not setup_ok:
        violations += 1

    # 2. Sample 50 seeded random 255-bit scalars k in [2^254, r - 1]
    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1 << 254, R)
        if k not in seen:
            seen.add(k)
            scalars.append(k)

    # Warmup outside timing
    e2_mul_binary_unreduced(eng, scalars[0], Q)
    e2_mul_4d_frobenius(eng, scalars[0], table_fixed)

    # 3. Interleaved benchmark & exactness verification across 50 scalars
    exact_fixed = 0
    exact_var = 0
    decomp_ok = 0

    std_dbls = std_adds = 0
    frob_fixed_dbls = frob_fixed_adds = 0
    frob_var_dbls = frob_var_adds = 0
    max_frob_dbls = 0
    min_frob_dbls = 999

    wall_std = 0.0
    wall_frob_fixed = 0.0
    wall_frob_var = 0.0

    for idx, k in enumerate(scalars):
        order = ("std", "fixed", "var") if idx % 2 == 0 else ("var", "fixed", "std")
        res_map = {}
        for mode in order:
            eng.reset()
            ts = time.perf_counter()
            if mode == "std":
                J = e2_mul_binary_unreduced(eng, k, Q)
                te = time.perf_counter()
                wall_std += (te - ts)
                std_dbls += eng.dbls
                std_adds += eng.adds
                res_map["std"] = J
            elif mode == "fixed":
                J, digits = e2_mul_4d_frobenius(eng, k, table_fixed)
                te = time.perf_counter()
                wall_frob_fixed += (te - ts)
                frob_fixed_dbls += eng.dbls
                frob_fixed_adds += eng.adds
                if eng.dbls > max_frob_dbls:
                    max_frob_dbls = eng.dbls
                if eng.dbls < min_frob_dbls:
                    min_frob_dbls = eng.dbls
                k0, k1, k2, k3 = digits
                rebuilt = k0 + k1 * U_ABS + k2 * U_ABS**2 + k3 * U_ABS**3
                if rebuilt == k and all(0 <= d < U_ABS for d in digits):
                    decomp_ok += 1
                else:
                    violations += 1
                res_map["fixed"] = J
            elif mode == "var":
                tbl = build_4d_table_aff(eng, Q)
                J, _ = e2_mul_4d_frobenius(eng, k, tbl)
                te = time.perf_counter()
                wall_frob_var += (te - ts)
                frob_var_dbls += eng.dbls
                frob_var_adds += eng.adds
                res_map["var"] = J

        A_std = eng.to_aff(res_map["std"])
        A_fixed = eng.to_aff(res_map["fixed"])
        A_var = eng.to_aff(res_map["var"])
        if A_std is not None and e2_on_curve(A_std) and A_fixed == A_std:
            exact_fixed += 1
        else:
            violations += 1
        if A_std is not None and A_var == A_std:
            exact_var += 1
        else:
            violations += 1

    mean_std_dbl = std_dbls / N_SCALARS
    mean_std_add = std_adds / N_SCALARS
    mean_fixed_dbl = frob_fixed_dbls / N_SCALARS
    mean_fixed_add = frob_fixed_adds / N_SCALARS
    mean_var_dbl = frob_var_dbls / N_SCALARS
    mean_var_add = frob_var_adds / N_SCALARS

    speedup_fixed = wall_std / wall_frob_fixed if wall_frob_fixed > 0 else 0.0
    speedup_var = wall_std / wall_frob_var if wall_frob_var > 0 else 0.0

    # F_{p^2} mul-equivalent ops (dbl-2009-l = 7, madd-2007-bl = 11)
    fmul_std = std_dbls * 7 + std_adds * 11
    fmul_fixed = frob_fixed_dbls * 7 + frob_fixed_adds * 11
    fmul_var = frob_var_dbls * 7 + frob_var_adds * 11

    exact_all_ok = (exact_fixed == N_SCALARS and exact_var == N_SCALARS and decomp_ok == N_SCALARS)
    doublings_le_63_ok = (max_frob_dbls <= 63)
    speedup_ge_1_80_ok = (speedup_fixed >= 1.80 and speedup_var >= 1.80)

    ok = (
        violations == 0
        and setup_ok
        and exact_all_ok
        and doublings_le_63_ok
        and speedup_ge_1_80_ok
    )

    out = {
        "task": "T-9038",
        "seed": SEED,
        "curve": "BLS12-381 G2 M-twist",
        "u_hex": "-0xd201000000010000",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "h2_bits": h2.bit_length(),
        "p_prime_ok": p_ok,
        "r_prime_ok": r_ok,
        "p_eq_u_mod_r_ok": p_eq_u_mod_r,
        "u_abs_lt_2pow64_ok": u_abs_lt_2p64,
        "gcd_h2_r_eq_1_ok": gcd_h2_r_ok,
        "q_on_curve_ok": q_on_curve,
        "unreduced_rQ_O_ok": unreduced_rQ_O,
        "unreduced_rm1Q_neg_ok": unreduced_rm1Q_neg,
        "psi_eq_uQ_ok": psi_eq_uQ_ok,
        "psi_eq_pQ_ok": psi_eq_pQ_ok,
        "table_all_on_curve_ok": table_all_on_curve,
        "setup_ok": setup_ok,
        "scalars_tested": N_SCALARS,
        "decomp_all_ok": (decomp_ok == N_SCALARS),
        "exact_fixed_matches": exact_fixed,
        "exact_var_matches": exact_var,
        "exact_all_50_of_50_ok": exact_all_ok,
        "std_mean_doublings": round(mean_std_dbl, 4),
        "std_mean_additions": round(mean_std_add, 4),
        "frob_fixed_mean_doublings": round(mean_fixed_dbl, 4),
        "frob_fixed_mean_additions": round(mean_fixed_add, 4),
        "frob_min_doublings": min_frob_dbls,
        "frob_max_doublings": max_frob_dbls,
        "frob_var_mean_doublings": round(mean_var_dbl, 4),
        "frob_var_mean_additions": round(mean_var_add, 4),
        "doublings_le_63_ok": doublings_le_63_ok,
        "fmul_ratio_fixed_vs_std": round(fmul_std / fmul_fixed, 4),
        "fmul_ratio_var_vs_std": round(fmul_std / fmul_var, 4),
        "speedup_ge_1_80_ok": speedup_ge_1_80_ok,
        "hypothesis_verdict": "verified" if ok else "falsified",
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print(
        "| Method | Mean dbl | Max dbl | Mean add | Total ops | F_{p^2} muls (7D+11A) | Wall (50 scalars) | Speedup vs Std | Exact |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )
    print(
        f"| Standard 255-bit Binary | {mean_std_dbl:.2f} | 254 | {mean_std_add:.2f} | {mean_std_dbl+mean_std_add:.2f} | "
        f"{fmul_std/N_SCALARS:.1f} | {wall_std*1000:.2f} ms | 1.000x | {N_SCALARS}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"| 4-D Frobenius (precomp 15-pt) | {mean_fixed_dbl:.2f} | {max_frob_dbls} | {mean_fixed_add:.2f} | {mean_fixed_dbl+mean_fixed_add:.2f} | "
        f"{fmul_fixed/N_SCALARS:.1f} | {wall_frob_fixed*1000:.2f} ms | {speedup_fixed:.3f}x | {exact_fixed}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"| 4-D Frobenius (var-base + online tbl) | {mean_var_dbl:.2f} | {max_frob_dbls} | {mean_var_add:.2f} | {mean_var_dbl+mean_var_add:.2f} | "
        f"{fmul_var/N_SCALARS:.1f} | {wall_frob_var*1000:.2f} ms | {speedup_var:.3f}x | {exact_var}/{N_SCALARS} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-9038 in {elapsed:.3f}s; speedup_fixed={speedup_fixed:.3f}x, "
        f"speedup_var={speedup_var:.3f}x, verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
