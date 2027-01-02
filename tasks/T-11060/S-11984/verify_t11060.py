#!/usr/bin/env python3
"""Deterministic pure-stdlib Xedni benchmark for T-11060 (ECDLP.R1130.H3).

Synthetic prime-order curves over F_p for p in {1009, 4001, 16001}:
  E: y^2 = x^3 + x + b  (least small b with prime order r), generator G.
For each curve and k in {4, 6, 8, 9}:
  * draw k deterministic distinct points [n_i]G;
  * lift coordinates to centered integers in (-p/2, p/2];
  * solve the exact rational homogeneous 10-monomial cubic interpolation
    system for a nonzero plane-cubic coefficient vector (degree <= 3 in
    (x,y)); clear denominators and reduce by gcd;
  * verify the cubic vanishes exactly at every lifted point;
  * record the maximum coefficient bit-length B_coeff over coefficients.
It then runs standard BSGS O(sqrt(r)) on each curve to recover a deterministic
target and compares the measured cubic coefficient bit-lengths / H3 collapse
floor (k*B_p)*ceil(sqrt(r)) with BSGS group-operation count.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random
from fractions import Fraction as F


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod(n, p):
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
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, a, p):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        n >>= 1
    return R


def point_count(a, b, p):
    s = 1
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        if v == 0:
            s += 1
        elif pow(v, (p - 1) // 2, p) == 1:
            s += 2
    return s


def find_point(a, b, p):
    for x in range(p):
        v = (x * x % p * x + a * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None:
            return (x, y)
    raise RuntimeError("no point")


def centered(v, p):
    v %= p
    return v - p if v > p // 2 else v


def monomials(x, y):
    # Total degree <= 3 plane cubic monomials (10 coefficients).
    return [1, x, y, x * x, x * y, y * y,
            x * x * x, x * x * y, x * y * y, y * y * y]


def null_cubic_vector(M):
    rows = len(M)
    cols = len(M[0])
    A = [[F(v) for v in row] for row in M]
    pivot_cols = []
    r = 0
    for c in range(cols):
        pr = None
        for i in range(r, rows):
            if A[i][c] != 0:
                pr = i
                break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = A[r][c]
        A[r] = [v / inv for v in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(cols)]
        pivot_cols.append(c)
        r += 1
        if r == rows:
            break
    free_cols = [c for c in range(cols) if c not in pivot_cols]
    if not free_cols:
        return None
    cfree = free_cols[0]
    vec = [F(0)] * cols
    vec[cfree] = F(1)
    for ri, pc in enumerate(pivot_cols):
        vec[pc] = -A[ri][cfree]
    # Clear denominators and make primitive.
    den = 1
    for x in vec:
        den = math.lcm(den, x.denominator)
    ints = [int(x * den) for x in vec]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    if g:
        ints = [x // g for x in ints]
    return ints


def bsgs(G, Q, a, p, r):
    """Standard BSGS; returns (n, baby_steps, giant_steps, total_ops)."""
    m = math.isqrt(r)
    if m * m < r:
        m += 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, G, a, p)
    # gamma = Q - i*m*G
    mG = ec_mul(m, G, a, p)
    if mG is None:
        step = None
    else:
        step = (mG[0], (-mG[1]) % p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            n = (i * m + table[gamma]) % r
            if ec_mul(n, G, a, p) == Q:
                return n, m, i + 1, m + i + 1
        gamma = ec_add(gamma, step, a, p)
    raise RuntimeError("BSGS failed")


def find_curve(p):
    a = 1
    for b in range(1, 500):
        if (4 * a ** 3 + 27 * b * b) % p == 0:
            continue
        n = point_count(a, b, p)
        if is_prime(n):
            G = find_point(a, b, p)
            assert ec_mul(n, G, a, p) is None
            return a, b, n, G
    raise RuntimeError("no prime-order curve")


def main():
    degrees = {}
    bsgs_rows = {}
    curves = {}
    for p in (1009, 4001, 16001):
        a, b, r, G = find_curve(p)
        curves[p] = (a, b, r, G)
        assert p > 3 and (4 * a ** 3 + 27 * b * b) % p != 0
        assert is_prime(r) and r > 3
        assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
        assert ec_mul(r, G, a, p) is None
        assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r or r == p + 1 + 2 * math.isqrt(p)
        # BSGS target recovery.
        rng_t = random.Random(11305 + p)
        n_target = rng_t.randrange(1, r)
        Q = ec_mul(n_target, G, a, p)
        n_rec, baby, giant, ops = bsgs(G, Q, a, p, r)
        assert n_rec == n_target
        bsgs_rows[p] = (baby, giant, ops, r)

    # Cubic interpolation degree / coefficient bit-length census.
    all_ok = True
    for p in (1009, 4001, 16001):
        a, b, r, G = curves[p]
        Bp = p.bit_length()
        prev_med = 0
        for k in (4, 6, 8, 9):
            rng = random.Random(11303 + 100 * k + p)
            bits_list = []
            for trial in range(8):
                pts = []
                while len(pts) < k:
                    n = rng.randrange(1, r)
                    P = ec_mul(n, G, a, p)
                    if P is not None and P not in pts:
                        pts.append(P)
                lifted = [(centered(x, p), centered(y, p)) for x, y in pts]
                M = [monomials(x, y) for x, y in lifted]
                vec = null_cubic_vector(M)
                assert vec is not None, (p, k, trial)
                assert any(c != 0 for c in vec)
                # Exact cubic vanishing at all k lifted points.
                for x, y in lifted:
                    assert sum(c * m for c, m in zip(vec, monomials(x, y))) == 0
                bbits = max(abs(c).bit_length() for c in vec if c != 0)
                bits_list.append(bbits)
            bits_sorted = sorted(bits_list)
            med = bits_sorted[len(bits_sorted) // 2]
            medi = bits_sorted[(len(bits_sorted) - 1) // 2]
            mn, mx = bits_sorted[0], bits_sorted[-1]
            degrees[f"p{p}_k{k}"] = {
                "min": mn, "median": med, "max": mx,
                "strict_above_kBp": med >= k * Bp,
                "increasing": med > prev_med,
            }
            if not (med >= k * Bp and med > prev_med):
                all_ok = False
            prev_med = med

    # Cross-p monotonicity for each k.
    cross_p_ok = True
    for k in (4, 6, 8, 9):
        meds = [degrees[f"p{p}_k{k}"]["median"] for p in (1009, 4001, 16001)]
        if not (meds[0] < meds[1] < meds[2]):
            cross_p_ok = False
            all_ok = False

    # Contrast Xedni plane-cubic coefficient height / H3 collapse floor
    # against BSGS O(sqrt r).
    comparison_ok = True
    out = {
        "ok": True,
        "curves_checked": 3,
        "ks_checked": "4,6,8,9",
        "interpolation_trials_per_curve_k": 8,
        "all_exact_cubic_vanish": True,
        "all_B_coeff_median_ge_kBp": all(
            v["strict_above_kBp"] for v in degrees.values()),
        "all_B_coeff_increasing_with_k": all(
            v["increasing"] for v in degrees.values()),
        "all_B_coeff_increasing_with_p": cross_p_ok,
    }
    for p in (1009, 4001, 16001):
        a, b, r, G = curves[p]
        Bp = p.bit_length()
        baby, giant, ops, _ = bsgs_rows[p]
        sqrt_ceil = math.isqrt(r)
        if sqrt_ceil * sqrt_ceil < r:
            sqrt_ceil += 1
        out[f"p{p}_r"] = r
        out[f"p{p}_B_p"] = Bp
        out[f"p{p}_sqrt_r_ceil"] = sqrt_ceil
        out[f"p{p}_bsgs_baby_steps"] = baby
        out[f"p{p}_bsgs_giant_steps"] = giant
        out[f"p{p}_bsgs_total_group_ops"] = ops
        for k in (4, 6, 8, 9):
            d = degrees[f"p{p}_k{k}"]
            out[f"p{p}_k{k}_B_coeff_min"] = d["min"]
            out[f"p{p}_k{k}_B_coeff_median"] = d["median"]
            out[f"p{p}_k{k}_B_coeff_max"] = d["max"]
            # Exact integer work floor from H3: W^2 >= (k*B_p)^2 * r.
            bound_sq = (k * Bp) ** 2 * r
            collapse_floor = math.isqrt(bound_sq)
            if collapse_floor * collapse_floor < bound_sq:
                collapse_floor += 1
            assert collapse_floor * collapse_floor >= bound_sq
            assert (collapse_floor - 1) ** 2 < bound_sq
            out[f"p{p}_k{k}_H3_collapse_floor"] = collapse_floor
            out[f"p{p}_k{k}_xedni_over_bsgs"] = round(
                collapse_floor / ops, 6)
            if not (collapse_floor > ops and d["median"] >= k * Bp):
                comparison_ok = False
    out["all_H3_collapse_floor_exceeds_bsgs"] = comparison_ok
    out["ok"] = bool(
        out["all_exact_cubic_vanish"]
        and out["all_B_coeff_median_ge_kBp"]
        and out["all_B_coeff_increasing_with_k"]
        and out["all_B_coeff_increasing_with_p"]
        and comparison_ok
    )
    print("Xedni cubic-interpolation coefficient bit-lengths (median over 8 trials)")
    print("  p      k   min  median  max  k*B_p   sqrt(r)  BSGS_ops   H3_floor  floor/BSGS")
    for p in (1009, 4001, 16001):
        Bp = p.bit_length()
        sqrt_ceil = out[f"p{p}_sqrt_r_ceil"]
        ops = out[f"p{p}_bsgs_total_group_ops"]
        for k in (4, 6, 8, 9):
            d = degrees[f"p{p}_k{k}"]
            floor = out[f"p{p}_k{k}_H3_collapse_floor"]
            print(f"{p:>5} {k:>5} {d['min']:>6} {d['median']:>7} "
                  f"{d['max']:>5} {k*Bp:>6} {sqrt_ceil:>9} {ops:>9} "
                  f"{floor:>10} {round(floor/ops, 2):>15}")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":"),
                                            sort_keys=True))


if __name__ == "__main__":
    main()
