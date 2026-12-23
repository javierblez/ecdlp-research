#!/usr/bin/env python3
"""
T-7584: Simultaneous Diophantine LLL on (x([j*k]G) / p)_{j=1}^m vs. Uniform Random F_p^m.

100% self-contained pure-Python standard-library experiment:
- Explicit 64-bit prime-order elliptic curve E / F_p : y^2 = x^3 + a*x + b (inline parameters)
  with deterministic Miller-Rabin primality, non-singularity, Hasse-bound prime-order
  certificate, and MOV embedding-degree check (> 20).
- Exact integral LLL (de Weger 1987 / Cohen Alg. 2.6.7) using arbitrary-precision integers,
  independently certified by exact fractions.Fraction Gram-Schmidt size-reduction, Lovasz,
  lattice-membership, and determinant checks.
- Primary benchmark: m in {4, 6, 8}, 25 deterministic trials each (75 EC + 75 random lattices)
  for both strong LLL (delta = 99/100) and textbook LLL (delta = 3/4), with exhaustive
  key-recovery checks over coordinates, numerators, ratios, and ternary combinations of b_1.
- High-power confirmation: m in {4, 6, 8}, 150 deterministic trials each (450 EC + 450 random
  lattices, delta = 99/100) to separate finite-sample variance at N=25 from true bias.
"""

import hashlib
import json
import math
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# Explicit 64-bit prime-order curve E / F_p : y^2 = x^3 + a*x + b
# Constructed from CM discriminant D = -163 (j = -640320^3 mod p, generic a != 0, b != 0)
# ---------------------------------------------------------------------------
P_PRIME = 11230000181200000853  # 64-bit prime
A_COEFF = 8389270415604668031
B_COEFF = 5592846943736445354
R_ORDER = 11230000186700000911  # 64-bit prime, #E(F_p) = r (cofactor h = 1)
G_POINT = (2, 3600119236131261052)


# ---------------------------------------------------------------------------
# Deterministic 64-bit primality & elliptic-curve arithmetic
# ---------------------------------------------------------------------------
def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin valid for all n < 2^64 (Sinclair 2011)."""
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def is_on_curve(pt, a: int = A_COEFF, b: int = B_COEFF, p: int = P_PRIME) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P, Q, a: int = A_COEFF, p: int = P_PRIME):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int = A_COEFF, p: int = P_PRIME):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def certify_curve() -> dict:
    """Verify all curve invariants unconditionally in pure Python."""
    assert P_PRIME.bit_length() == 64 and is_prime_64(P_PRIME)
    assert R_ORDER.bit_length() == 64 and is_prime_64(R_ORDER)
    assert R_ORDER != P_PRIME  # non-anomalous
    disc = (4 * pow(A_COEFF, 3, P_PRIME) + 27 * pow(B_COEFF, 2, P_PRIME)) % P_PRIME
    assert disc != 0
    j_inv = (1728 * 4 * pow(A_COEFF, 3, P_PRIME) * pow(disc, P_PRIME - 2, P_PRIME)) % P_PRIME
    assert j_inv not in (0, 1728)
    assert j_inv == (-640320 ** 3) % P_PRIME
    trace = P_PRIME + 1 - R_ORDER
    assert trace != 0  # ordinary (non-supersingular)
    assert abs(trace) <= 2 * math.isqrt(P_PRIME)
    # Unconditional Hasse prime-order proof: G != O, [r]G = O, r prime, and 2*r > (sqrt(p)+1)^2
    assert G_POINT is not None and is_on_curve(G_POINT)
    assert ec_mul(R_ORDER, G_POINT) is None
    assert 2 * R_ORDER > (math.isqrt(P_PRIME) + 2) ** 2
    mov_ok = all(pow(P_PRIME, deg, R_ORDER) != 1 for deg in range(1, 21))
    assert mov_ok
    return {
        "p": str(P_PRIME),
        "p_bits": P_PRIME.bit_length(),
        "a": str(A_COEFF),
        "b": str(B_COEFF),
        "r": str(R_ORDER),
        "r_bits": R_ORDER.bit_length(),
        "G": [str(G_POINT[0]), str(G_POINT[1])],
        "cofactor": 1,
        "frobenius_trace": trace,
        "j_invariant_mod_p": str(j_inv),
        "mov_embedding_degree_gt_20": mov_ok,
        "hasse_prime_order_certified": True,
    }


# ---------------------------------------------------------------------------
# Exact integral LLL (de Weger / Cohen Alg. 2.6.7) & Fraction GS verifier
# ---------------------------------------------------------------------------
def dot(u, v) -> int:
    return sum(a * b for a, b in zip(u, v))


def build_diophantine_lattice(v, p: int):
    """
    Canonical (m+1) x (m+1) simultaneous Diophantine approximation lattice for (v_1/p, ..., v_m/p):
      Row 0: (1, v_1, v_2, ..., v_m)
      Row j: (0, ..., p [col j], ..., 0)  for j = 1..m
    Integral scaling (x p) of Lagarias (1985) lattice with weight eps = 1/p; det(Lambda) = p^m.
    """
    m = len(v)
    rows = [[1] + list(v)]
    for i in range(m):
        row = [0] * (m + 1)
        row[i + 1] = p
        rows.append(row)
    return rows


def exact_integral_lll(basis, delta_num: int = 99, delta_den: int = 100):
    """Exact integral LLL (Cohen Alg. 2.6.7) with arbitrary-precision integers (zero floats)."""
    n = len(basis)
    B = [list(row) for row in basis]
    d = [0] * (n + 1)
    d[0] = 1
    lam = [[0] * n for _ in range(n)]

    def incremental_gs(i: int):
        for j in range(i + 1):
            u = dot(B[i], B[j])
            for k in range(j):
                num = d[k + 1] * u - lam[i][k] * lam[j][k]
                assert num % d[k] == 0
                u = num // d[k]
            if j < i:
                lam[i][j] = u
            else:
                d[i + 1] = u

    def red(k: int, l: int):
        dl1 = d[l + 1]
        if abs(2 * lam[k][l]) > dl1:
            q = (2 * lam[k][l] + dl1) // (2 * dl1)
            bk = B[k]
            bl = B[l]
            for idx in range(len(bk)):
                bk[idx] -= q * bl[idx]
            lam[k][l] -= q * dl1
            for i in range(l):
                lam[k][i] -= q * lam[l][i]

    def swap(k: int, k_max: int):
        B[k], B[k - 1] = B[k - 1], B[k]
        for j in range(k - 1):
            lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
        lam_old = lam[k][k - 1]
        num_b = d[k - 1] * d[k + 1] + lam_old * lam_old
        assert num_b % d[k] == 0
        B_new = num_b // d[k]
        dk = d[k]
        dkm1 = d[k - 1]
        dkp1 = d[k + 1]
        for i in range(k + 1, k_max + 1):
            a = lam[i][k - 1]
            t = lam[i][k]
            n1 = dkp1 * a - lam_old * t
            n2 = dkm1 * t + lam_old * a
            assert n1 % dk == 0 and n2 % dk == 0
            lam[i][k] = n1 // dk
            lam[i][k - 1] = n2 // dk
        d[k] = B_new

    incremental_gs(0)
    k = 1
    k_max = 0
    while k < n:
        if k > k_max:
            k_max = k
            incremental_gs(k)
        red(k, k - 1)
        if delta_den * (d[k + 1] * d[k - 1] + lam[k][k - 1] * lam[k][k - 1]) < delta_num * d[k] * d[k]:
            swap(k, k_max)
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return B


def verify_membership(B, v, p: int) -> bool:
    """Fast exact check that every row of B lies in Lambda(v): b_j == b_0 * v_j (mod p)."""
    m = len(v)
    for row in B:
        q0 = row[0]
        for j in range(m):
            if (row[j + 1] - q0 * v[j]) % p != 0:
                return False
    return True


def verify_lll_fraction(B, v, p: int, delta: Fraction) -> bool:
    """
    Independent exact Fraction certification:
    1. Every row of B belongs to Lambda(v): b_j == b_0 * v_j (mod p).
    2. Exact Gram-Schmidt orthogonalization satisfies |mu_{i,j}| <= 1/2.
    3. Exact Lovasz condition holds at every k = 1..n-1.
    4. Exact det(B)^2 == p^(2m) (unimodular equivalence to the input basis).
    """
    n = len(B)
    m = len(v)
    assert n == m + 1
    if not verify_membership(B, v, p):
        return False

    B_star = []
    norm_sq = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        vec = [Fraction(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = sum(Fraction(B[i][c]) * B_star[j][c] for c in range(n)) / norm_sq[j]
            if abs(mu[i][j]) > Fraction(1, 2):
                return False
            vec = [vec[c] - mu[i][j] * B_star[j][c] for c in range(n)]
        B_star.append(vec)
        ns = sum(x * x for x in vec)
        if ns <= 0:
            return False
        norm_sq.append(ns)

    for k in range(1, n):
        if norm_sq[k] < (delta - mu[k][k - 1] ** 2) * norm_sq[k - 1]:
            return False

    det_sq = Fraction(1)
    for ns in norm_sq:
        det_sq *= ns
    return det_sq == Fraction(p ** (2 * m))


# ---------------------------------------------------------------------------
# Pure-Python statistical helpers (Welch t, Student-t p-value, two-sample KS)
# ---------------------------------------------------------------------------
def _betacf(a: float, b: float, x: float) -> float:
    """Lentz continued fraction for regularized incomplete beta I_x(a, b)."""
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < 1e-30:
        d = 1e-30
    d = 1.0 / d
    h = d
    for m in range(1, 200):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-12:
            break
    return h


def student_t_two_sided_p(t_stat: float, df: float) -> float:
    """Exact two-sided p-value for Student's t distribution via I_x(df/2, 1/2)."""
    if df <= 0:
        return 1.0
    x = df / (df + t_stat * t_stat)
    a = df / 2.0
    b = 0.5
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        + a * math.log(x) + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return min(1.0, max(0.0, bt * _betacf(a, b, x) / a))
    return min(1.0, max(0.0, 1.0 - bt * _betacf(b, a, 1.0 - x) / b))


def welch_two_sample(xs, ys) -> dict:
    n1, n2 = len(xs), len(ys)
    m1 = sum(xs) / n1
    m2 = sum(ys) / n2
    v1 = sum((x - m1) ** 2 for x in xs) / (n1 - 1)
    v2 = sum((y - m2) ** 2 for y in ys) / (n2 - 1)
    se = math.sqrt(v1 / n1 + v2 / n2)
    diff = m1 - m2
    t_stat = diff / se if se > 0 else 0.0
    num = (v1 / n1 + v2 / n2) ** 2
    den = ((v1 / n1) ** 2) / (n1 - 1) + ((v2 / n2) ** 2) / (n2 - 1)
    df = num / den if den > 0 else float(n1 + n2 - 2)
    p_val = student_t_two_sided_p(t_stat, df)
    rel_pct = (diff / m2 * 100.0) if m2 != 0 else 0.0
    return {
        "n_ec": n1,
        "n_rand": n2,
        "ec_mean": round(m1, 6),
        "ec_sd": round(math.sqrt(v1), 6),
        "rand_mean": round(m2, 6),
        "rand_sd": round(math.sqrt(v2), 6),
        "mean_diff": round(diff, 6),
        "rel_diff_pct": round(rel_pct, 4),
        "t_stat": round(t_stat, 4),
        "welch_df": round(df, 2),
        "p_value": round(p_val, 4),
    }


def ks_two_sample(xs, ys) -> dict:
    """Two-sample Kolmogorov-Smirnov D statistic and asymptotic p-value."""
    a = sorted(xs)
    b = sorted(ys)
    n1, n2 = len(a), len(b)
    i = j = 0
    d_max = 0.0
    while i < n1 and j < n2:
        if a[i] <= b[j]:
            v = a[i]
            while i < n1 and a[i] == v:
                i += 1
        else:
            v = b[j]
            while j < n2 and b[j] == v:
                j += 1
        d = abs(i / n1 - j / n2)
        if d > d_max:
            d_max = d
    n_eff = (n1 * n2) / (n1 + n2)
    en = math.sqrt(n_eff)
    lam = (en + 0.12 + 0.11 / en) * d_max
    if lam <= 0:
        p_val = 1.0
    else:
        s = 0.0
        for k in range(1, 100):
            term = 2.0 * ((-1) ** (k - 1)) * math.exp(-2.0 * k * k * lam * lam)
            s += term
            if abs(term) < 1e-12:
                break
        p_val = min(1.0, max(0.0, s))
    return {"ks_stat": round(d_max, 4), "ks_p_value": round(p_val, 4)}


def gaussian_heuristic_hf(dim: int) -> float:
    """Gaussian heuristic for ||b_1|| / det(Lambda)^(1/d) = Gamma(1 + d/2)^(1/d) / sqrt(pi)."""
    return (math.gamma(1.0 + dim / 2.0) ** (1.0 / dim)) / math.sqrt(math.pi)


# ---------------------------------------------------------------------------
# Deterministic generator & exhaustive key-recovery audit
# ---------------------------------------------------------------------------
def det_rand_int(tag: str, bound: int) -> int:
    """Deterministic SHA-256 integer in [0, bound - 1] (mod bias < 2^-192)."""
    h = int.from_bytes(hashlib.sha256(tag.encode("ascii")).digest(), "big")
    return h % bound


def check_key_recovery(B, v_ec, k: int, r: int, p: int, exhaustive_ternary: bool = True) -> dict:
    """
    Post-hoc audit testing whether any coordinate, Diophantine numerator, modular ratio,
    basis vector entry, or ternary linear combination of b_1 recovers +-k or +-k^-1 (mod r).
    NOTE: k and r are NEVER passed to the LLL solver; this function only inspects outputs.
    """
    k_inv = pow(k, r - 2, r)
    targets = {k % r, (-k) % r, k_inv % r, (-k_inv) % r}
    b1 = B[0]
    q0 = b1[0]
    numerators = []
    for j, vj in enumerate(v_ec):
        diff = q0 * vj - b1[j + 1]
        assert diff % p == 0
        numerators.append(diff // p)

    checks = 0
    hits = 0

    # 1. All coordinates of all basis vectors b_1..b_{m+1}
    for row in B:
        for val in row:
            checks += 1
            if (val % r) in targets:
                hits += 1

    # 2. All Diophantine numerators a_1..a_m
    for aj in numerators:
        checks += 1
        if (aj % r) in targets:
            hits += 1

    # 3. Pairwise modular ratios u_i / u_j mod r and a_j / q0 mod r
    inv_u = []
    for val in b1:
        vr = val % r
        inv_u.append(pow(vr, r - 2, r) if vr != 0 else None)
    for i, val in enumerate(b1):
        vr = val % r
        for j, inv_j in enumerate(inv_u):
            if i != j and inv_j is not None:
                checks += 1
                if (vr * inv_j) % r in targets:
                    hits += 1
    if inv_u[0] is not None:
        for aj in numerators:
            checks += 1
            if ((aj % r) * inv_u[0]) % r in targets:
                hits += 1

    # 4. Exhaustive nonzero ternary combinations sum c_i * u_i (mod r) for c_i in {-1, 0, 1}
    if exhaustive_ternary:
        u_mod = [val % r for val in b1]
        sums = [0]
        for u_val in u_mod:
            new_sums = []
            for s in sums:
                new_sums.append(s)
                s_plus = s + u_val
                if s_plus >= r:
                    s_plus -= r
                new_sums.append(s_plus)
                s_minus = s - u_val
                if s_minus < 0:
                    s_minus += r
                new_sums.append(s_minus)
            sums = new_sums
        checks += len(sums) - 1
        for s in sums[1:]:
            if s in targets:
                hits += 1

    return {"hits": hits, "candidates_tested": checks}


# ---------------------------------------------------------------------------
# Experiment runner
# ---------------------------------------------------------------------------
def run_panel(tag_prefix: str, trials_per_m: int, delta_num: int, delta_den: int,
              verify_fraction_all: bool, exhaustive_ternary: bool) -> dict:
    delta_frac = Fraction(delta_num, delta_den)
    per_m = {}
    pooled_ec_hf, pooled_rand_hf = [], []
    pooled_ec_rhf, pooled_rand_rhf = [], []
    pooled_ec_q0, pooled_rand_q0 = [], []
    total_lll_certs = 0
    total_membership_checks = 0
    total_lattices = 0
    total_recoveries = 0
    total_candidates = 0
    nontrivial_q0_count = 0

    for m in (4, 6, 8):
        d = m + 1
        det_root = P_PRIME ** (m / d)
        ec_hf, rand_hf = [], []
        ec_rhf, rand_rhf = [], []
        ec_q0, rand_q0 = [], []
        m_recoveries = 0
        m_candidates = 0

        for trial in range(trials_per_m):
            k = 1 + det_rand_int(f"{tag_prefix}:scalar:m={m}:t={trial}", R_ORDER - 1)
            Q = ec_mul(k, G_POINT)
            assert Q is not None and is_on_curve(Q)
            # Solver input vector v_EC = (x([j]Q))_{j=1}^m built strictly from Q
            v_ec = [Q[0]]
            cur = Q
            for _ in range(2, m + 1):
                cur = ec_add(cur, Q)
                assert cur is not None
                v_ec.append(cur[0])
            v_rand = [
                det_rand_int(f"{tag_prefix}:rand:m={m}:t={trial}:j={j}", P_PRIME)
                for j in range(1, m + 1)
            ]

            B_ec = exact_integral_lll(build_diophantine_lattice(v_ec, P_PRIME), delta_num, delta_den)
            B_rand = exact_integral_lll(build_diophantine_lattice(v_rand, P_PRIME), delta_num, delta_den)
            total_lattices += 2

            if verify_fraction_all:
                assert verify_lll_fraction(B_ec, v_ec, P_PRIME, delta_frac)
                assert verify_lll_fraction(B_rand, v_rand, P_PRIME, delta_frac)
                total_lll_certs += 2
                total_membership_checks += 2
            else:
                assert verify_membership(B_ec, v_ec, P_PRIME)
                assert verify_membership(B_rand, v_rand, P_PRIME)
                total_membership_checks += 2

            # Verify non-trivial simultaneous Diophantine multiplier 0 < |q0| < p
            assert 0 < abs(B_ec[0][0]) < P_PRIME
            assert 0 < abs(B_rand[0][0]) < P_PRIME
            nontrivial_q0_count += 2

            hf_e = math.sqrt(dot(B_ec[0], B_ec[0])) / det_root
            hf_r = math.sqrt(dot(B_rand[0], B_rand[0])) / det_root
            ec_hf.append(hf_e)
            rand_hf.append(hf_r)
            ec_rhf.append(hf_e ** (1.0 / d))
            rand_rhf.append(hf_r ** (1.0 / d))
            ec_q0.append(abs(B_ec[0][0]) / det_root)
            rand_q0.append(abs(B_rand[0][0]) / det_root)

            rec = check_key_recovery(B_ec, v_ec, k, R_ORDER, P_PRIME, exhaustive_ternary=exhaustive_ternary)
            if rec["hits"] > 0:
                m_recoveries += 1
            m_candidates += rec["candidates_tested"]

        pooled_ec_hf.extend(ec_hf)
        pooled_rand_hf.extend(rand_hf)
        pooled_ec_rhf.extend(ec_rhf)
        pooled_rand_rhf.extend(rand_rhf)
        pooled_ec_q0.extend(ec_q0)
        pooled_rand_q0.extend(rand_q0)
        total_recoveries += m_recoveries
        total_candidates += m_candidates

        hf_stats = welch_two_sample(ec_hf, rand_hf)
        rhf_stats = welch_two_sample(ec_rhf, rand_rhf)
        q0_stats = welch_two_sample(ec_q0, rand_q0)
        q0_ks = ks_two_sample(ec_q0, rand_q0)
        hf_ks = ks_two_sample(ec_hf, rand_hf)

        per_m[str(m)] = {
            "dim": d,
            "trials": trials_per_m,
            "gaussian_heuristic_hf": round(gaussian_heuristic_hf(d), 6),
            "minkowski_bound_hf": round(math.sqrt(d), 6),
            "hermite_factor": {**hf_stats, **hf_ks},
            "root_hermite_factor": rhf_stats,
            "first_coord_abs_norm": {**q0_stats, **q0_ks},
            "key_recoveries": m_recoveries,
            "key_candidates_tested": m_candidates,
        }

    total_trials = 3 * trials_per_m
    pooled_hf = welch_two_sample(pooled_ec_hf, pooled_rand_hf)
    pooled_rhf = welch_two_sample(pooled_ec_rhf, pooled_rand_rhf)
    pooled_q0 = welch_two_sample(pooled_ec_q0, pooled_rand_q0)
    pooled_q0_ks = ks_two_sample(pooled_ec_q0, pooled_rand_q0)

    return {
        "delta": f"{delta_num}/{delta_den}",
        "trials_per_m": trials_per_m,
        "total_ec_trials": total_trials,
        "total_lattices": total_lattices,
        "membership_checks": f"{total_membership_checks}/{total_lattices}",
        "fraction_lll_certificates": f"{total_lll_certs}/{total_lattices}",
        "nontrivial_multiplier_lattices": f"{nontrivial_q0_count}/{total_lattices}",
        "key_recoveries": total_recoveries,
        "key_recovery_rate": f"{total_recoveries}/{total_trials}",
        "total_key_candidates_tested": total_candidates,
        "per_dimension": per_m,
        "pooled": {
            "hermite_factor": pooled_hf,
            "root_hermite_factor": pooled_rhf,
            "first_coord_abs_norm": {**pooled_q0, **pooled_q0_ks},
            "within_5pct_pooled_hf": abs(pooled_hf["rel_diff_pct"]) <= 5.0,
            "within_5pct_all_dims_hf": all(
                abs(per_m[str(m)]["hermite_factor"]["rel_diff_pct"]) <= 5.0 for m in (4, 6, 8)
            ),
            "within_5pct_all_dims_rhf": all(
                abs(per_m[str(m)]["root_hermite_factor"]["rel_diff_pct"]) <= 5.0 for m in (4, 6, 8)
            ),
        },
    }


def main():
    t0 = time.perf_counter()
    curve_cert = certify_curve()

    # Primary panel (exact task spec: N=25 per m in {4,6,8}, 75 trials, strong exact LLL delta=99/100)
    primary_99 = run_panel(
        tag_prefix="T-7584",
        trials_per_m=25,
        delta_num=99,
        delta_den=100,
        verify_fraction_all=True,
        exhaustive_ternary=True,
    )

    # Sensitivity check on the exact same 75 EC/random instances with textbook LLL delta=3/4
    primary_34 = run_panel(
        tag_prefix="T-7584",
        trials_per_m=25,
        delta_num=3,
        delta_den=4,
        verify_fraction_all=True,
        exhaustive_ternary=False,
    )

    # High-power confirmation (independent seed, N=150 per m in {4,6,8}, 450 trials, delta=99/100)
    power_150 = run_panel(
        tag_prefix="T-7584-power150",
        trials_per_m=150,
        delta_num=99,
        delta_den=100,
        verify_fraction_all=False,
        exhaustive_ternary=False,
    )

    elapsed = round(time.perf_counter() - t0, 3)

    all_ok = (
        curve_cert["hasse_prime_order_certified"]
        and primary_99["key_recoveries"] == 0
        and primary_34["key_recoveries"] == 0
        and power_150["key_recoveries"] == 0
        and primary_99["pooled"]["within_5pct_pooled_hf"]
        and primary_34["pooled"]["within_5pct_pooled_hf"]
        and power_150["pooled"]["within_5pct_all_dims_hf"]
        and abs(primary_99["pooled"]["hermite_factor"]["t_stat"]) < 1.96
        and abs(power_150["pooled"]["hermite_factor"]["t_stat"]) < 1.96
        and elapsed < 45.0
    )

    result = {
        "ok": all_ok,
        "task": "T-7584",
        "verdict": "supports" if all_ok else "inconclusive",
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
        "key_recoveries_primary_75": primary_99["key_recoveries"],
        "key_recovery_rate_primary": primary_99["key_recovery_rate"],
        "pooled_hf_mean_diff_primary": primary_99["pooled"]["hermite_factor"]["mean_diff"],
        "pooled_hf_rel_diff_pct_primary": primary_99["pooled"]["hermite_factor"]["rel_diff_pct"],
        "pooled_hf_t_stat_primary": primary_99["pooled"]["hermite_factor"]["t_stat"],
        "pooled_hf_rel_diff_pct_power150": power_150["pooled"]["hermite_factor"]["rel_diff_pct"],
        "pooled_hf_t_stat_power150": power_150["pooled"]["hermite_factor"]["t_stat"],
        "curve": curve_cert,
        "primary_n25_delta_99_100": primary_99,
        "sensitivity_n25_delta_3_4": primary_34,
        "high_power_n150_delta_99_100": power_150,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
