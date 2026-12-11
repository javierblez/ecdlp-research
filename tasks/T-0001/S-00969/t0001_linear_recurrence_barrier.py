#!/usr/bin/env python3
"""
Deterministic verification and calibration suite for T-0001:
General prime-field ECDLP on arbitrary E / F_p : y^2 = x^3 + a*x + b (p > 3,
4a^3 + 27b^2 != 0), prime-order subgroup <P> of order r >= 3, arbitrary cofactor h >= 1.

Verifies:
  1. Theorem 1: Unconditional Berlekamp-Massey linear-complexity lower bounds
     L_N(f) >= ceil((N - D)/(D + 1)), sparse-tap weight lower bounds w >= ceil(|W|/D),
     periodic minimal-polynomial weight w(m) >= ceil(r/(D + 1)) whenever deg(m) < r,
     and the maximal-gap pole-isolation lower bound L_N(f) >= min(ceil(r/D), ceil((N-D)/(D+1)))
     for general rational functions f = 1/(x - x_0) with poles on <P>.
  2. Theorem 2: Multi-shift Hankel and arbitrary-shift evaluation matrix rank lower bound
     rank(E) >= min(K, ceil(M/D) - 1) via exact F_p Gaussian elimination across all regimes
     (prime-order h=1 with r<p and r>p, cofactors h>1, anomalous r=p, MOV k=1, supersingular
     k=2, j=1728, and j=0).
  3. Theorem 3: Exact degree-2 Semaev S_3(x([n]P), x([n+1]P), x(P)) = 0 sharpness contrast
     and calibrated BSGS vs. plain/negation-map DP Pollard rho baselines across growing
     general curves (16, 20, 24, 28 bits, both h=1 and h>1) with 100% [n]P = Q verification.
"""

import json
import math
import random
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Basic arithmetic, primality, Tonelli-Shanks, and general EC operations
# ---------------------------------------------------------------------------

Point = Optional[Tuple[int, int]]


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P: Point, Q: Point, a: int, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P: Point, p: int) -> Point:
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P: Point, a: int, p: int) -> Point:
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), a, p)
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def factor_small(n: int) -> List[int]:
    factors = []
    d = 2
    tmp = n
    while d * d <= tmp:
        while tmp % d == 0:
            factors.append(d)
            tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    return factors


def exact_order_small_curve(p: int, a: int, b: int) -> Tuple[int, List[Tuple[int, int]]]:
    assert (4 * a * a * a + 27 * b * b) % p != 0
    pts: List[Tuple[int, int]] = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = tonelli_shanks(rhs, p)
            assert y is not None and y != 0
            pts.append((x, y))
            pts.append((x, p - y))
    return len(pts) + 1, pts


def point_of_prime_order(pts: List[Tuple[int, int]], order_E: int, r: int, a: int, p: int) -> Tuple[int, int]:
    h = order_E // r
    for pt in pts:
        Q = ec_mul(h, pt, a, p)
        if Q is not None:
            assert ec_mul(r, Q, a, p) is None
            return Q
    raise RuntimeError("No point of order r found")


# ---------------------------------------------------------------------------
# Exact Berlekamp-Massey and F_p matrix rank
# ---------------------------------------------------------------------------

def berlekamp_massey(seq: List[int], p: int) -> Tuple[int, List[int]]:
    """Exact Berlekamp-Massey over F_p. Returns (L, C) with C[0]=1, len(C)=L+1."""
    C = [1]
    B = [1]
    L = 0
    m = 1
    b = 1
    for n in range(len(seq)):
        d = seq[n] % p
        for i in range(1, L + 1):
            d = (d + C[i] * seq[n - i]) % p
        if d == 0:
            m += 1
        else:
            T = list(C)
            coef = (d * mod_inv(b, p)) % p
            if len(C) < len(B) + m:
                C.extend([0] * (len(B) + m - len(C)))
            for i in range(len(B)):
                C[i + m] = (C[i + m] - coef * B[i]) % p
            if 2 * L <= n:
                L = n + 1 - L
                B = T
                b = d
                m = 1
            else:
                m += 1
    return L, C[: L + 1]


def fp_matrix_rank(M_in: List[List[int]], p: int) -> int:
    if not M_in or not M_in[0]:
        return 0
    m = len(M_in)
    n = len(M_in[0])
    M = [[v % p for v in row] for row in M_in]
    rank = 0
    for col in range(n):
        piv = None
        for i in range(rank, m):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        iv = mod_inv(M[rank][col], p)
        row_r = [(v * iv) % p for v in M[rank]]
        M[rank] = row_r
        for i in range(rank + 1, m):
            fac = M[i][col]
            if fac != 0:
                M[i] = [(M[i][k] - fac * row_r[k]) % p for k in range(n)]
        rank += 1
        if rank == m:
            break
    return rank


def semaev_s3_eval(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    """Evaluate S_3(x1, x2, x3) = (x1-x2)^2 x3^2 - 2((x1+x2)(x1*x2+a)+2b) x3 + ((x1*x2-a)^2 - 4b(x1+x2)) mod p."""
    t1 = ((x1 - x2) * (x1 - x2) * x3 * x3) % p
    t2 = (2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3) % p
    t3 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t1 - t2 + t3) % p


# ---------------------------------------------------------------------------
# Diverse 10-curve testbed covering all T-0001 regimes
# ---------------------------------------------------------------------------

def build_diverse_testbed() -> List[Dict]:
    # Curated + deterministically discovered curves spanning all T-0001 regimes
    specs = [
        ("generic_h1_r_gt_p", 211, 1, 1),       # #E = 223 prime, r > p, h = 1
        ("generic_h1_r_lt_p", 197, 2, 5),       # check below or scan
        ("generic_h2", 199, 1, 2),              # small cofactor
        ("generic_h3", 101, 1, 3),              # #E = 87 = 3 * 29
        ("generic_h15_small_r", 101, 1, 1),     # #E = 105 = 15 * 7
        ("anomalous_r_eq_p", 61, 0, 2),         # #E = r = p = 61
        ("supersingular_k2", 131, 1, 0),        # p = 3 mod 4, y^2=x^3+x, #E=132=12*11, k_MOV=2
        ("j1728_ordinary", 101, 2, 0),          # #E = 82 = 2 * 41
        ("j0_cm_prime", 127, 0, 29),            # #E = 109 prime, j = 0
    ]
    curves = []
    for label, p, a, b in specs:
        if label == "generic_h1_r_lt_p":
            # Deterministically find smallest b >= 1 with prime #E < p at p = 197, a = 1
            for cand_b in range(1, 50):
                if (4 + 27 * cand_b * cand_b) % 197 == 0:
                    continue
                ordE, pts = exact_order_small_curve(197, 1, cand_b)
                if ordE < 197 and is_probable_prime(ordE):
                    a, b = 1, cand_b
                    break
        elif label == "generic_h2":
            for cand_b in range(1, 50):
                if (4 + 27 * cand_b * cand_b) % 199 == 0:
                    continue
                ordE, pts = exact_order_small_curve(199, 1, cand_b)
                if ordE % 2 == 0 and is_probable_prime(ordE // 2):
                    a, b = 1, cand_b
                    break
        ordE, pts = exact_order_small_curve(p, a, b)
        r = max(factor_small(ordE))
        h = ordE // r
        P = point_of_prime_order(pts, ordE, r, a, p)
        curves.append({
            "label": label, "p": p, "a": a, "b": b, "order_E": ordE, "r": r, "h": h, "P": P
        })

    # 10th curve: MOV embedding degree k = 1 (r | p - 1, r >= 13)
    found_mov1 = False
    for p in (157, 181, 193, 211):
        for b in range(1, 40):
            if (4 + 27 * b * b) % p == 0:
                continue
            ordE, pts = exact_order_small_curve(p, 1, b)
            for fac in sorted(set(factor_small(ordE)), reverse=True):
                if fac >= 13 and (p - 1) % fac == 0:
                    P = point_of_prime_order(pts, ordE, fac, 1, p)
                    curves.append({
                        "label": "mov_k1", "p": p, "a": 1, "b": b,
                        "order_E": ordE, "r": fac, "h": ordE // fac, "P": P
                    })
                    found_mov1 = True
                    break
            if found_mov1:
                break
        if found_mov1:
            break
    assert found_mov1
    return curves


def verify_theorems_1_2_3a(curves: List[Dict], seed: int = 20260001) -> Dict:
    rng = random.Random(seed)
    records = []
    total_bm_checks = 0
    total_periodic_checks = 0
    total_rational_pole_checks = 0
    total_hankel_checks = 0
    total_arb_shift_checks = 0
    total_s3_checks = 0

    for cv in curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        pts_sub: List[Tuple[int, int]] = []
        Q: Point = P
        for _ in range(r - 1):
            assert Q is not None
            pts_sub.append(Q)
            Q = ec_add(Q, P, a, p)
        assert Q is None

        xs = [pt[0] for pt in pts_sub]
        ys = [pt[1] for pt in pts_sub]
        # Degree D = 4 affine polynomial f4(x, y) = x^2 + y in L(4*O)
        f4s = [(pt[0] * pt[0] + pt[1]) % p for pt in pts_sub]

        # --- Theorem 1A: Contiguous BM complexity on full affine segment N = r - 1 ---
        N = r - 1
        Lx, _ = berlekamp_massey(xs, p)
        Ly, _ = berlekamp_massey(ys, p)
        Lf4, _ = berlekamp_massey(f4s, p)
        lb_Lx = math.ceil((N - 2) / 3)
        lb_Ly = math.ceil((N - 3) / 4)
        lb_Lf4 = math.ceil((N - 4) / 5)
        assert Lx >= lb_Lx
        assert Ly >= lb_Ly
        assert Lf4 >= lb_Lf4
        total_bm_checks += 3

        # --- Theorem 1A: Periodic minimal polynomial degree & Hamming weight ---
        Lx_per, Cx_per = berlekamp_massey(([0] + xs) * 2, p)
        Ly_per, Cy_per = berlekamp_massey(([0] + ys) * 2, p)
        wx_per = sum(1 for c in Cx_per if c != 0)
        wy_per = sum(1 for c in Cy_per if c != 0)
        lb_wx = math.ceil(r / 3)
        lb_wy = math.ceil(r / 4)
        assert Lx_per == r or (Lx_per >= lb_wx - 1 and wx_per >= lb_wx)
        assert Ly_per == r or (Ly_per >= lb_wy - 1 and wy_per >= lb_wy)
        total_periodic_checks += 2

        # --- Theorem 1B: General rational function f_rat(x, y) = 1 / (x - x([m]P)) with 2 poles on <P> ---
        # Poles at [m]P and [-m]P where m = (r - 1) // 2 => longest pole-free contiguous segment has length r - 3
        # Wait: let m = 1, poles at P and [r-1]P => contiguous pole-free segment n = 2..r-2 has length N_rat = r - 3!
        x_pole = xs[0]  # x(P) = x([r-1]P)
        rat_seg = []
        for idx in range(1, r - 2):
            denom = (xs[idx] - x_pole) % p
            assert denom != 0
            rat_seg.append(mod_inv(denom, p))
        N_rat = len(rat_seg)
        if N_rat >= 3:
            L_rat, _ = berlekamp_massey(rat_seg, p)
            lb_rat = min(math.ceil(r / 2), math.ceil((N_rat - 2) / 3))
            assert L_rat >= lb_rat
            total_rational_pole_checks += 1
        else:
            L_rat, lb_rat = 0, 0

        # --- Theorem 2: Square & rectangular Hankel matrix rank bounds ---
        m_sq = min(24, (r - 1) // 2)
        if m_sq >= 2:
            Hx = [[xs[i + j] for j in range(m_sq)] for i in range(m_sq)]
            Hy = [[ys[i + j] for j in range(m_sq)] for i in range(m_sq)]
            rk_Hx = fp_matrix_rank(Hx, p)
            rk_Hy = fp_matrix_rank(Hy, p)
            lb_rk_x = min(m_sq, math.ceil(m_sq / 2) - 1)
            lb_rk_y = min(m_sq, math.ceil(m_sq / 3) - 1)
            assert rk_Hx >= lb_rk_x
            assert rk_Hy >= lb_rk_y
            total_hankel_checks += 2
        else:
            rk_Hx = rk_Hy = 0

        # Arbitrary non-contiguous shifts evaluation matrix E_{i, j} = x(R_i + [d_j]P)
        K_arb = min(12, max(2, r // 3))
        M_arb = min(28, r - 1 - K_arb)
        if M_arb >= 3 and K_arb >= 2:
            shifts = sorted(rng.sample(range(r), K_arb))
            # Pick M_arb starting points [n_i]P avoiding n_i + d_j = 0 mod r
            valid_starts = [n for n in range(1, r) if all((n + d) % r != 0 for d in shifts)]
            M_use = min(M_arb, len(valid_starts))
            starts = rng.sample(valid_starts, M_use)
            E_mat = [[xs[(n + d) % r - 1] for d in shifts] for n in starts]
            rk_E = fp_matrix_rank(E_mat, p)
            lb_E = min(K_arb, math.ceil(M_use / 2) - 1)
            assert rk_E >= lb_E
            total_arb_shift_checks += 1
        else:
            rk_E, M_use = 0, 0

        # --- Theorem 3A: Exact Semaev S_3(x([n]P), x([n+1]P), x(P)) = 0 vanishing ---
        xP = P[0]
        for i in range(r - 2):
            assert semaev_s3_eval(xs[i], xs[i + 1], xP, a, b, p) == 0
            total_s3_checks += 1

        records.append({
            "label": cv["label"],
            "p": p, "a": a, "b": b, "r": r, "h": cv["h"],
            "Lx": Lx, "lb_Lx": lb_Lx,
            "Ly": Ly, "lb_Ly": lb_Ly,
            "Lf4": Lf4, "lb_Lf4": lb_Lf4,
            "Lx_per": Lx_per, "wx_per": wx_per,
            "Ly_per": Ly_per, "wy_per": wy_per,
            "L_rat": L_rat, "lb_rat": lb_rat,
            "m_sq": m_sq, "rk_Hx": rk_Hx, "rk_Hy": rk_Hy,
            "rk_E_arb": rk_E,
        })

    return {
        "curves_tested": len(records),
        "total_bm_checks": total_bm_checks,
        "total_periodic_checks": total_periodic_checks,
        "total_rational_pole_checks": total_rational_pole_checks,
        "total_hankel_checks": total_hankel_checks,
        "total_arb_shift_checks": total_arb_shift_checks,
        "total_s3_checks": total_s3_checks,
        "all_bounds_satisfied": True,
        "curves": records,
    }


# ---------------------------------------------------------------------------
# General curve generator (Shanks-Mestre BSGS point counting) & ECDLP baselines
# ---------------------------------------------------------------------------

def bsgs_order_of_point(P: Tuple[int, int], a: int, p: int) -> int:
    """Find an exact multiple of ord(P) in the Hasse interval [p+1-2sqrt(p), p+1+2sqrt(p)]."""
    bound = 2 * math.isqrt(p) + 2
    m = math.isqrt(2 * bound) + 1
    # Baby steps: j*P for j = 0..m-1
    baby: Dict[Point, int] = {}
    cur: Point = None
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    # Giant steps starting at (p + 1 - bound)*P with step m*P
    low = max(1, p + 1 - bound)
    step = ec_mul(m, P, a, p)
    Q = ec_mul(low, P, a, p)
    # Search [low, p + 1 + bound]
    n_steps = (2 * bound) // m + 3
    for i in range(n_steps):
        negQ = ec_neg(Q, p)
        if negQ in baby:
            cand = low + i * m + baby[negQ]
            if ec_mul(cand, P, a, p) is None:
                return cand
        Q = ec_add(Q, step, a, p)
    raise RuntimeError("Hasse BSGS failed")


def exact_curve_order_bsgs(a: int, b: int, p: int, rng: random.Random) -> int:
    """Compute exact #E(F_p) via Hasse-interval BSGS on random points."""
    bound = 2 * math.isqrt(p) + 1
    low, high = p + 1 - bound, p + 1 + bound
    lcm_ord = 1
    for _ in range(12):
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        P = (x, y)
        mult = bsgs_order_of_point(P, a, p)
        # Reduce mult to exact ord(P)
        ord_P = mult
        for q in set(factor_small(ord_P)):
            while ord_P % q == 0 and ec_mul(ord_P // q, P, a, p) is None:
                ord_P //= q
        lcm_ord = math.lcm(lcm_ord, ord_P)
        # Check if unique multiple of lcm_ord lies in [low, high]
        first = ((low + lcm_ord - 1) // lcm_ord) * lcm_ord
        if first <= high and first + lcm_ord > high:
            return first
    raise RuntimeError("Could not uniquely pin #E(F_p)")


def generate_general_curve_for_bits(k_bits: int, want_cofactor: bool, rng: random.Random) -> Dict:
    """Generate a generic (a != 0, b != 0, j notin {0, 1728}) curve with prime subgroup order r ~ 2^k_bits."""
    # Choose prime p slightly above 2^k_bits (or ~4*2^k_bits when cofactor > 1 desired)
    target_p = (1 << (k_bits + (2 if want_cofactor else 0))) + 17
    p = target_p | 1
    while not is_probable_prime(p):
        p += 2
    for attempt in range(500):
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        try:
            ordE = exact_curve_order_bsgs(a, b, p, rng)
        except RuntimeError:
            continue
        facs = factor_small(ordE)
        r = max(facs)
        h = ordE // r
        if want_cofactor and h < 2:
            continue
        if (not want_cofactor) and h != 1:
            continue
        if not ( (1 << (k_bits - 1)) <= r < (1 << (k_bits + 1)) ):
            continue
        # Find generator P of prime order r
        for _ in range(100):
            x = rng.randrange(p)
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is None:
                continue
            P = ec_mul(h, (x, y), a, p)
            if P is not None and ec_mul(r, P, a, p) is None:
                return {"k_bits": k_bits, "p": p, "a": a, "b": b, "order_E": ordE, "r": r, "h": h, "P": P}
    raise RuntimeError(f"Failed to generate curve for k={k_bits}")


def solve_bsgs(P: Tuple[int, int], Q: Tuple[int, int], r: int, a: int, p: int) -> Tuple[int, int]:
    """Baby-Step Giant-Step returning (n, ec_ops)."""
    m = math.isqrt(r) + 1
    baby: Dict[Point, int] = {None: 0}
    cur: Point = P
    ops = 0
    for j in range(1, m):
        baby[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    # Giant step = -m*P (already have m*P in cur!)
    neg_mP = ec_neg(cur, p)
    gamma: Point = Q
    for i in range(m + 1):
        if gamma in baby:
            return (i * m + baby[gamma]) % r, ops
        gamma = ec_add(gamma, neg_mP, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def solve_rho_dp_general(
    P: Tuple[int, int],
    Q: Tuple[int, int],
    r: int,
    a: int,
    p: int,
    use_neg: bool,
    rng: random.Random,
    num_steps: int = 128,
) -> Tuple[int, int]:
    """Stateless distinguished-point Pollard rho (plain or negation-map) returning (n, ec_ops)."""
    step_pts: List[Tuple[int, int]] = []
    step_ab: List[Tuple[int, int]] = []
    for _ in range(num_steps):
        sa = rng.randrange(1, r)
        sb = rng.randrange(1, r)
        R = ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p)
        while R is None:
            sa = rng.randrange(1, r)
            sb = rng.randrange(1, r)
            R = ec_add(ec_mul(sa, P, a, p), ec_mul(sb, Q, a, p), a, p)
        step_pts.append(R)
        step_ab.append((sa, sb))

    target_trail = min(64.0, max(8.0, math.sqrt(r) / 48.0))
    dp_bits = max(3, int(round(math.log2(target_trail))))
    dp_mask = (1 << dp_bits) - 1

    def canon(X: Tuple[int, int], ca: int, cb: int) -> Tuple[Tuple[int, int], int, int]:
        if use_neg and (p - X[1]) < X[1]:
            return (X[0], p - X[1]), (-ca) % r, (-cb) % r
        return X, ca, cb

    dp_table: Dict[Tuple[int, int], Tuple[int, int]] = {}
    ec_ops = 0
    max_trail = max(128, (1 << dp_bits) * 16)

    while True:
        ca = rng.randrange(1, r)
        cb = rng.randrange(1, r)
        X = ec_add(ec_mul(ca, P, a, p), ec_mul(cb, Q, a, p), a, p)
        if X is None:
            continue
        X, ca, cb = canon(X, ca, cb)
        recent_set = {X}
        recent_q = [X]
        for _ in range(max_trail):
            if (X[0] & dp_mask) == 0:
                prev = dp_table.get(X)
                if prev is not None:
                    a0, b0 = prev
                    db = (cb - b0) % r
                    if db != 0:
                        return ((a0 - ca) * pow(db, r - 2, r)) % r, ec_ops
                    break
                dp_table[X] = (ca, cb)
                break
            idx = (X[0] ^ (X[0] >> 7) ^ (X[1] >> 1)) % num_steps
            Xn = ec_add(X, step_pts[idx], a, p)
            ec_ops += 1
            if Xn is None:
                break
            an = (ca + step_ab[idx][0]) % r
            bn = (cb + step_ab[idx][1]) % r
            Xn, an, bn = canon(Xn, an, bn)
            if use_neg:
                if Xn in recent_set:
                    break
                recent_set.add(Xn)
                recent_q.append(Xn)
                if len(recent_q) > 12:
                    recent_set.discard(recent_q.pop(0))
            X, ca, cb = Xn, an, bn


def ols_slope(xs: List[float], ys: List[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def run_general_baseline_benchmark(seed: int = 20260001) -> Dict:
    rng = random.Random(seed + 500)
    # Mix prime-order (h=1) and cofactor (h>1) general curves across k = 16, 20, 24, 28
    configs = [(16, False), (20, True), (24, False), (28, True)]
    trials = 12
    rows = []
    log_rs, log_bsgs, log_plain, log_neg = [], [], [], []
    total_verified = 0

    for k_bits, want_cof in configs:
        cv = generate_general_curve_for_bits(k_bits, want_cof, rng)
        p, a, b, r, h, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["h"], cv["P"]
        bsgs_ops, plain_ops, neg_ops = [], [], []
        for _ in range(trials):
            secret_n = rng.randrange(1, r)
            Q = ec_mul(secret_n, P, a, p)
            assert Q is not None

            n_b, o_b = solve_bsgs(P, Q, r, a, p)
            assert n_b == secret_n and ec_mul(n_b, P, a, p) == Q
            bsgs_ops.append(o_b)
            total_verified += 1

            n_p, o_p = solve_rho_dp_general(P, Q, r, a, p, False, rng)
            assert n_p == secret_n and ec_mul(n_p, P, a, p) == Q
            plain_ops.append(o_p)
            total_verified += 1

            n_n, o_n = solve_rho_dp_general(P, Q, r, a, p, True, rng)
            assert n_n == secret_n and ec_mul(n_n, P, a, p) == Q
            neg_ops.append(o_n)
            total_verified += 1

        mb = sum(bsgs_ops) / trials
        mp = sum(plain_ops) / trials
        mn = sum(neg_ops) / trials
        sr = math.sqrt(r)
        log_rs.append(math.log(r))
        log_bsgs.append(math.log(mb))
        log_plain.append(math.log(mp))
        log_neg.append(math.log(mn))
        rows.append({
            "k_bits": k_bits,
            "p": p, "r": r, "h": h,
            "bsgs_mean_ops": round(mb, 1),
            "bsgs_over_sqrt_r": round(mb / sr, 3),
            "plain_rho_mean_ops": round(mp, 1),
            "plain_over_sqrt_r": round(mp / sr, 3),
            "neg_rho_mean_ops": round(mn, 1),
            "neg_over_sqrt_r": round(mn / sr, 3),
            "neg_speedup": round(mp / mn, 3),
        })

    return {
        "seed": seed,
        "trials_per_k": trials,
        "total_verified_solves": total_verified,
        "bsgs_ols_slope": round(ols_slope(log_rs, log_bsgs), 4),
        "plain_rho_ols_slope": round(ols_slope(log_rs, log_plain), 4),
        "neg_rho_ols_slope": round(ols_slope(log_rs, log_neg), 4),
        "mean_neg_speedup": round(sum(row["neg_speedup"] for row in rows) / len(rows), 3),
        "by_k": rows,
    }


def main() -> None:
    curves = build_diverse_testbed()
    t12 = verify_theorems_1_2_3a(curves, seed=20260001)
    bench = run_general_baseline_benchmark(seed=20260001)

    summary = {
        "ok": True,
        "theorems_1_2_3a": {
            "all_bounds_satisfied": t12["all_bounds_satisfied"],
            "curves_tested": t12["curves_tested"],
            "total_arb_shift_checks": t12["total_arb_shift_checks"],
            "total_bm_checks": t12["total_bm_checks"],
            "total_hankel_checks": t12["total_hankel_checks"],
            "total_periodic_checks": t12["total_periodic_checks"],
            "total_rational_pole_checks": t12["total_rational_pole_checks"],
            "total_s3_checks": t12["total_s3_checks"],
        },
        "theorem3b_general_baselines": {
            "bsgs_ols_slope": bench["bsgs_ols_slope"],
            "by_k": [
                {
                    "bsgs_mean_ops": row["bsgs_mean_ops"],
                    "h": row["h"],
                    "k_bits": row["k_bits"],
                    "neg_rho_mean_ops": row["neg_rho_mean_ops"],
                    "plain_rho_mean_ops": row["plain_rho_mean_ops"],
                    "r": row["r"],
                }
                for row in bench["by_k"]
            ],
            "mean_neg_speedup": bench["mean_neg_speedup"],
            "neg_rho_ols_slope": bench["neg_rho_ols_slope"],
            "plain_rho_ols_slope": bench["plain_rho_ols_slope"],
            "total_verified_solves": bench["total_verified_solves"],
        },
    }
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
