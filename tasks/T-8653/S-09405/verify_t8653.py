#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8653:
Tests Eisenstein-ring Z[omega] lattice reduction and tau-adic signed-digit
expansions on exact secp256k1 parameters (p, n, G, beta, lambda).
Audits:
  1. Failure of the literal {-1, 0, 1} digit set in base 2 (covers only 2/4
     cosets of Z[omega]/(2) = F_4) and base (1 - omega) (infinite fixed-point
     cycle on units such as 1 + omega = -omega^2, density 2/3 without redundancy).
  2. Base-2*omega (N = 4) with 6-unit digit set D6 = {0, +-1, +-omega, +-omega^2}:
     greedy mod-4 expansion (density ~0.60, exact limit 3/5) and globally optimal
     minimum-weight DP (density ~0.56), plus Shannon lower bound > 0.3983.
  3. Base-(1 - omega) (N = 3) strict Eisenstein NAF mod (1 - omega)^2 = -3*omega
     with D6: 0 adjacent non-zeros, canonical AND globally optimal density ~0.40
     (exact Markov limit 2/5 = 0.400 > 0.36).
  4. Comparison with GLV dual-coordinate binary NAF (NAF(k1), NAF(k2)), whose
     per-coordinate density is ~1/3 < 0.36, and with per-256-bit addition counts
     (nz/256 = 0.300 for base 2*omega and 0.254 for base 1 - omega).
  5. Exact curve certification ([n]G = O, [n-1]G = -G, phi(G) = [lambda]G),
     200/200 scalar reconstructions mod n, and 50/50 exact secp256k1 point
     equalities for all three working CM evaluators against unreduced binary [k]G.
"""
import json
import math
import random

# Exact secp256k1 parameters (y^2 = x^3 + 7 over F_p)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

# 6 Eisenstein units in basis {1, omega} where omega^2 = -1 - omega:
# +-1 = (+-1, 0), +-omega = (0, +-1), +-omega^2 = (-+1, -+1)
DIG6 = ((1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1))
ALL7 = ((0, 0),) + DIG6


# ---------- Jacobian curve arithmetic (a = 0, b = 7) ----------
def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def jac_from_aff(pt):
    return None if pt is None else (pt[0], pt[1], 1)


def aff_from_jac(jpt):
    if jpt is None or jpt[2] == 0:
        return None
    X, Y, Z = jpt
    zi = pow(Z, P - 2, P)
    zi2 = (zi * zi) % P
    zi3 = (zi2 * zi) % P
    return ((X * zi2) % P, (Y * zi3) % P)


def jac_neg(jpt):
    if jpt is None:
        return None
    return (jpt[0], (-jpt[1]) % P, jpt[2])


def jac_phi(jpt):
    if jpt is None:
        return None
    return ((BETA * jpt[0]) % P, jpt[1], jpt[2])


def jac_double(jpt):
    if jpt is None:
        return None
    X1, Y1, Z1 = jpt
    if Y1 == 0 or Z1 == 0:
        return None
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    D = (2 * ((X1 + B) * (X1 + B) - A - C)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 * Z2Z2) % P
    S2 = (Y2 * Z1 * Z1Z1) % P
    if U1 == U2:
        if S1 == S2:
            return jac_double(p1)
        return None
    H = (U2 - U1) % P
    I = (4 * H * H) % P
    J = (H * I) % P
    r = (2 * (S2 - S1)) % P
    V = (U1 * I) % P
    X3 = (r * r - J - 2 * V) % P
    Y3 = (r * (V - X3) - 2 * S1 * J) % P
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % P
    return (X3, Y3, Z3)


def scalar_mul_bin(k: int, pt):
    """Exact unreduced MSB-first binary double-and-add (never reduces k mod n)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = (pt[0], (-pt[1]) % P)
        k = -k
    base = jac_from_aff(pt)
    bits = bin(k)[2:]
    acc = base
    for ch in bits[1:]:
        acc = jac_double(acc)
        if ch == "1":
            acc = jac_add(acc, base)
    return aff_from_jac(acc)


# ---------- Eisenstein ring Z[omega] arithmetic ----------
def emul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def enorm(x) -> int:
    return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]


def esub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def find_pi_inline():
    """Find prime generator pi = u + v*omega in Z[omega] with N(pi) = N and u + v*LAM = 0 (mod N)
    via Cornacchia's algorithm on 4*N = t^2 + 3*y^2.
    """
    x0 = (2 * LAM + 1) % N
    assert (x0 * x0 + 3) % N == 0
    if (x0 & 1) == 0:
        x0 = N - x0
    a, b = 2 * N, x0
    lim = math.isqrt(4 * N)
    while b > lim:
        a, b = b, a % b
    rem = 4 * N - b * b
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert b * b + 3 * y * y == 4 * N
    for su in (1, -1):
        for sv in (1, -1):
            u = su * ((b + sv * y) // 2)
            v = su * (sv * y)
            if u * u - u * v + v * v == N and (u + v * LAM) % N == 0:
                return (u, v)
    raise RuntimeError("Failed to find Eisenstein generator pi")


def eisenstein_reduce(k: int, pi):
    """Exact Eisenstein division-with-rounding: find nearest lattice point q in Z[omega]
    to k / pi = k * conj(pi) / N, returning shortest remainder kappa = k - q*pi.
    """
    u, v = pi
    # conj(u + v*omega) = (u - v) - v*omega
    q0_base = (k * (u - v)) // N
    q1_base = (k * (-v)) // N
    best_nm = None
    best_rem = None
    for dq0 in (0, 1):
        for dq1 in (0, 1):
            q = (q0_base + dq0, q1_base + dq1)
            rem = esub((k, 0), emul(q, pi))
            nm = enorm(rem)
            if best_nm is None or nm < best_nm:
                best_nm = nm
                best_rem = rem
    return best_rem


def expand_base_2w_greedy(z):
    """Base-2*omega signed-digit expansion with digits in D6 = {0, +-1, +-omega, +-omega^2}.
    Dividing (a + b*omega) by 2*omega equals multiplying by omega^2 / 2 = (-1 - omega) / 2:
    ((b - a)/2, (-a)/2).
    """
    a, b = z
    digits = []
    while a != 0 or b != 0:
        r0, r1 = a & 1, b & 1
        if r0 == 0 and r1 == 0:
            digits.append((0, 0))
            a, b = (b - a) >> 1, (-a) >> 1
        else:
            best = None
            for d in DIG6:
                if (d[0] & 1) == r0 and (d[1] & 1) == r1:
                    ta, tb = a - d[0], b - d[1]
                    na, nb = (tb - ta) >> 1, (-ta) >> 1
                    next_nz = 0 if ((na & 1) == 0 and (nb & 1) == 0) else 1
                    score = (next_nz, na * na - na * nb + nb * nb)
                    if best is None or score < best[0]:
                        best = (score, d, na, nb)
            _, d, a, b = best
            digits.append(d)
    return digits


def min_weight_base_2_dig6(z):
    """Globally optimal minimum Hamming weight in base 2 (identical to base 2*omega up to
    unit rotation) over D6 via exact dynamic programming over bounded carries.
    """
    a, b = z
    ref = []
    while a != 0 or b != 0:
        r0, r1 = a & 1, b & 1
        if r0 == 0 and r1 == 0:
            ref.append((0, 0))
            a >>= 1
            b >>= 1
        else:
            cands = [d for d in DIG6 if (d[0] & 1) == r0 and (d[1] & 1) == r1]
            d = min(cands, key=lambda d: enorm(((a - d[0]) >> 1, (b - d[1]) >> 1)))
            ref.append(d)
            a, b = (a - d[0]) >> 1, (b - d[1]) >> 1
    states = {(0, 0): 0}
    for rd in ref + [(0, 0)] * 4:
        nxt = {}
        for (c0, c1), w in states.items():
            u0, u1 = rd[0] + c0, rd[1] + c1
            for d0, d1 in ALL7:
                t0, t1 = u0 - d0, u1 - d1
                if (t0 & 1) == 0 and (t1 & 1) == 0:
                    nc = (t0 >> 1, t1 >> 1)
                    if enorm(nc) <= 4:
                        nw = w + (0 if (d0 == 0 and d1 == 0) else 1)
                        if nc not in nxt or nw < nxt[nc]:
                            nxt[nc] = nw
        states = nxt
    return len(ref), states[(0, 0)]


def expand_base_1mw_naf(z):
    """Canonical strict Eisenstein NAF in base tau = 1 - omega (N(tau) = 3)
    with digits in D6 = {0, +-1, +-omega, +-omega^2}.
    Divisibility by (1 - omega): (a + b) % 3 == 0.
    Divisibility by (1 - omega)^2 = -3*omega: a % 3 == 0 and b % 3 == 0.
    Every nonzero class mod (1 - omega) has a UNIQUE unit d in D6 making z - d divisible by 3,
    guaranteeing strict NAF (no two adjacent nonzero digits).
    """
    a, b = z
    digits = []
    while a != 0 or b != 0:
        if (a + b) % 3 == 0:
            digits.append((0, 0))
            a, b = (2 * a - b) // 3, (a + b) // 3
        else:
            chosen = None
            for d in DIG6:
                if (a - d[0]) % 3 == 0 and (b - d[1]) % 3 == 0:
                    chosen = d
                    break
            assert chosen is not None
            digits.append(chosen)
            ta, tb = a - chosen[0], b - chosen[1]
            a, b = (2 * ta - tb) // 3, (ta + tb) // 3
    return digits


def int_naf(k: int):
    """Standard signed-digit binary NAF for an integer k (digits in {-1, 0, 1})."""
    if k == 0:
        return [0]
    sign = 1 if k > 0 else -1
    n = abs(k)
    digs = []
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)
            n -= d
            digs.append(sign * d)
        else:
            digs.append(0)
        n >>= 1
    return digs


def reconstruct_mod_n(digits, base_mod_n: int) -> int:
    acc = 0
    for d in reversed(digits):
        d_val = (d[0] + d[1] * LAM) % N
        acc = (acc * base_mod_n + d_val) % N
    return acc


def main() -> None:
    violations = 0

    # 1. Exact secp256k1 & endomorphism certification
    g_on_curve = 1 if is_on_curve(G) else 0
    ng = scalar_mul_bin(N, G)
    nm1g = scalar_mul_bin(N - 1, G)
    g_order_ok = 1 if (ng is None and nm1g == (GX, (-GY) % P)) else 0
    phi_g = ((BETA * GX) % P, GY)
    lam_g = scalar_mul_bin(LAM, G)
    endo_ok = 1 if (pow(BETA, 3, P) == 1 and BETA != 1 and (LAM * LAM + LAM + 1) % N == 0 and phi_g == lam_g) else 0
    if not (g_on_curve and g_order_ok and endo_ok):
        violations += 1

    # Check exact non-existence of norm-2 elements in Z[omega]
    norm2_solutions = 0
    for a in range(-3, 4):
        for b in range(-3, 4):
            if a * a - a * b + b * b == 2:
                norm2_solutions += 1
    if norm2_solutions != 0:
        violations += 1

    # Audit literal {-1, 0, 1} digit-set obstructions
    # (a) Modulo 2: Z[omega]/(2) has 4 cosets; {-1, 0, 1} hits only 2 cosets {(0,0), (1,0)}
    cosets_mod2_covered = len({(d & 1, 0) for d in (-1, 0, 1)})
    # (b) Modulo (1 - omega): fixed point alpha = 1 + omega = (1, 1) under {-1, 0, 1}
    fp_a, fp_b = 1, 1
    fp_r = (fp_a + fp_b) % 3  # 2 -> digit -1
    fp_d = -1 if fp_r == 2 else fp_r
    ta, tb = fp_a - fp_d, fp_b
    fp_next = ((2 * ta - tb) // 3, (ta + tb) // 3)
    base1mw_pm1_fixed_point = 1 if fp_next == (fp_a, fp_b) else 0
    if cosets_mod2_covered != 2 or base1mw_pm1_fixed_point != 1:
        violations += 1

    # Find Eisenstein generator pi of norm N
    pi = find_pi_inline()
    pi_norm_ok = 1 if (enorm(pi) == N and (pi[0] + pi[1] * LAM) % N == 0) else 0
    if not pi_norm_ok:
        violations += 1

    # Precompute 6 unit multiples of G in Jacobian coordinates for CM curve evaluation
    jG = jac_from_aff(G)
    jPhiG = jac_phi(jG)
    jPhi2G = jac_phi(jPhiG)
    # Cross-check phi^2(G) + phi(G) + G == O
    if aff_from_jac(jac_add(jac_add(jPhi2G, jPhiG), jG)) is not None:
        violations += 1
    DIGIT_PTS = {
        (1, 0): jG,
        (-1, 0): jac_neg(jG),
        (0, 1): jPhiG,
        (0, -1): jac_neg(jPhiG),
        (-1, -1): jPhi2G,
        (1, 1): jac_neg(jPhi2G),
    }

    def eval_curve_base_2w(digits):
        acc = None
        for d in reversed(digits):
            if acc is not None:
                acc = jac_double(jac_phi(acc))
            if d != (0, 0):
                acc = jac_add(acc, DIGIT_PTS[d])
        return aff_from_jac(acc)

    def eval_curve_base_1mw(digits):
        acc = None
        for d in reversed(digits):
            if acc is not None:
                # Multiply by (1 - omega): Q - phi(Q)
                acc = jac_add(acc, jac_neg(jac_phi(acc)))
            if d != (0, 0):
                acc = jac_add(acc, DIGIT_PTS[d])
        return aff_from_jac(acc)

    def eval_curve_glv_dual_naf(d1, d2):
        L = max(len(d1), len(d2))
        acc = None
        for i in range(L - 1, -1, -1):
            if acc is not None:
                acc = jac_double(acc)
            v1 = d1[i] if i < len(d1) else 0
            v2 = d2[i] if i < len(d2) else 0
            if v1 == 1:
                acc = jac_add(acc, jG)
            elif v1 == -1:
                acc = jac_add(acc, jac_neg(jG))
            if v2 == 1:
                acc = jac_add(acc, jPhiG)
            elif v2 == -1:
                acc = jac_add(acc, jac_neg(jPhiG))
        return aff_from_jac(acc)

    # 2. Sample 200 deterministic random 256-bit scalars in [1, N-1]
    rng = random.Random(20268653)
    n_scalars = 200
    n_curve_checks = 50
    scalars = [rng.randrange(1, N) for _ in range(n_scalars)]

    base_2w_mod_n = (2 * LAM) % N
    base_1mw_mod_n = (1 - LAM) % N

    voronoi_bound_ok = 0
    base2w_recon_ok = 0
    base1mw_recon_ok = 0
    glv_naf_recon_ok = 0
    base1mw_adjacent_nz_total = 0

    b2w_len_sum = 0
    b2w_len_max = 0
    b2w_nz_sum = 0
    b2w_opt_len_sum = 0
    b2w_opt_nz_sum = 0

    b1mw_len_sum = 0
    b1mw_len_max = 0
    b1mw_nz_sum = 0

    glv_naf_len_sum = 0
    glv_naf_len_max = 0
    glv_naf_nz_sum = 0

    bin_len_sum = 0
    bin_nz_sum = 0

    curve_base2w_ok = 0
    curve_base1mw_ok = 0
    curve_glv_naf_ok = 0

    for idx, k in enumerate(scalars):
        # Standard binary baseline
        bin_len_sum += k.bit_length()
        bin_nz_sum += k.bit_count()

        # Exact Eisenstein lattice reduction
        kap = eisenstein_reduce(k, pi)
        if 3 * enorm(kap) <= N and (kap[0] + kap[1] * LAM) % N == k:
            voronoi_bound_ok += 1
        else:
            violations += 1

        # (A) Base-2*omega greedy mod-4 expansion over D6
        d_2w = expand_base_2w_greedy(kap)
        if reconstruct_mod_n(d_2w, base_2w_mod_n) == k:
            base2w_recon_ok += 1
        else:
            violations += 1
        L2w = len(d_2w)
        nz2w = sum(1 for d in d_2w if d != (0, 0))
        b2w_len_sum += L2w
        b2w_len_max = max(b2w_len_max, L2w)
        b2w_nz_sum += nz2w

        # Globally optimal minimum weight in base 2 / 2*omega over D6 (first 50 scalars)
        if idx < n_curve_checks:
            Lopt, Wopt = min_weight_base_2_dig6(kap)
            b2w_opt_len_sum += Lopt
            b2w_opt_nz_sum += Wopt

        # (B) Base-(1 - omega) strict Eisenstein NAF over D6
        d_1mw = expand_base_1mw_naf(kap)
        if reconstruct_mod_n(d_1mw, base_1mw_mod_n) == k:
            base1mw_recon_ok += 1
        else:
            violations += 1
        L1mw = len(d_1mw)
        nz1mw = sum(1 for d in d_1mw if d != (0, 0))
        b1mw_len_sum += L1mw
        b1mw_len_max = max(b1mw_len_max, L1mw)
        b1mw_nz_sum += nz1mw
        for j in range(L1mw - 1):
            if d_1mw[j] != (0, 0) and d_1mw[j + 1] != (0, 0):
                base1mw_adjacent_nz_total += 1
                violations += 1

        # (C) GLV dual-coordinate binary NAF on (k1, k2)
        d1 = int_naf(kap[0])
        d2 = int_naf(kap[1])
        v1 = sum(d << i for i, d in enumerate(d1))
        v2 = sum(d << i for i, d in enumerate(d2))
        if (v1 + v2 * LAM) % N == k:
            glv_naf_recon_ok += 1
        else:
            violations += 1
        Lglv = len(d1) + len(d2)
        nzglv = sum(1 for x in d1 if x != 0) + sum(1 for x in d2 if x != 0)
        glv_naf_len_sum += Lglv
        glv_naf_len_max = max(glv_naf_len_max, Lglv)
        glv_naf_nz_sum += nzglv

        # Curve-point verification on secp256k1 for first 50 scalars
        if idx < n_curve_checks:
            ref_pt = scalar_mul_bin(k, G)
            if eval_curve_base_2w(d_2w) == ref_pt:
                curve_base2w_ok += 1
            else:
                violations += 1
            if eval_curve_base_1mw(d_1mw) == ref_pt:
                curve_base1mw_ok += 1
            else:
                violations += 1
            if eval_curve_glv_dual_naf(d1, d2) == ref_pt:
                curve_glv_naf_ok += 1
            else:
                violations += 1

    # Shannon entropy lower bound for base N=4 over 6 nonzero digits: H2(p) + p*log2(6) = 2
    lo, hi = 0.01, 0.5
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        h = -mid * math.log2(mid) - (1.0 - mid) * math.log2(1.0 - mid) + mid * math.log2(6.0)
        if h < 2.0:
            lo = mid
        else:
            hi = mid
    shannon_lb_base2w = round(0.5 * (lo + hi), 6)

    res = {
        "base1mw_adjacent_nz_total": base1mw_adjacent_nz_total,
        "base1mw_mean_density": round(b1mw_nz_sum / b1mw_len_sum, 6),
        "base1mw_mean_length": round(b1mw_len_sum / n_scalars, 4),
        "base1mw_max_length": b1mw_len_max,
        "base1mw_mean_nz": round(b1mw_nz_sum / n_scalars, 4),
        "base1mw_nz_per_256bits": round(b1mw_nz_sum / (n_scalars * 256), 6),
        "base1mw_pm1_fixed_point": base1mw_pm1_fixed_point,
        "base1mw_recon_ok": base1mw_recon_ok,
        "base2w_mean_density": round(b2w_nz_sum / b2w_len_sum, 6),
        "base2w_mean_length": round(b2w_len_sum / n_scalars, 4),
        "base2w_max_length": b2w_len_max,
        "base2w_mean_nz": round(b2w_nz_sum / n_scalars, 4),
        "base2w_nz_per_256bits": round(b2w_nz_sum / (n_scalars * 256), 6),
        "base2w_opt_dp_density": round(b2w_opt_nz_sum / b2w_opt_len_sum, 6),
        "base2w_opt_dp_mean_nz": round(b2w_opt_nz_sum / n_curve_checks, 4),
        "base2w_recon_ok": base2w_recon_ok,
        "bin_mean_density": round(bin_nz_sum / bin_len_sum, 6),
        "bin_mean_nz": round(bin_nz_sum / n_scalars, 4),
        "cosets_mod2_covered_by_pm1": cosets_mod2_covered,
        "curve_base1mw_ok": curve_base1mw_ok,
        "curve_base2w_ok": curve_base2w_ok,
        "curve_glv_naf_ok": curve_glv_naf_ok,
        "endo_ok": endo_ok,
        "g_on_curve": g_on_curve,
        "g_order_ok": g_order_ok,
        "glv_dual_naf_max_length": glv_naf_len_max,
        "glv_dual_naf_mean_density": round(glv_naf_nz_sum / glv_naf_len_sum, 6),
        "glv_dual_naf_mean_length": round(glv_naf_len_sum / n_scalars, 4),
        "glv_dual_naf_mean_nz": round(glv_naf_nz_sum / n_scalars, 4),
        "glv_naf_recon_ok": glv_naf_recon_ok,
        "n_curve_checks": n_curve_checks,
        "n_scalars": n_scalars,
        "norm2_solutions_in_z_omega": norm2_solutions,
        "pi_norm_ok": pi_norm_ok,
        "shannon_lb_base2w_dig6": shannon_lb_base2w,
        "violations": violations,
        "voronoi_bound_ok": voronoi_bound_ok,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
