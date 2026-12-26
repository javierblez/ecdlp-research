#!/usr/bin/env python3
"""
T-9483 Verification Script:
Cayley Spectral Gap (1 - lambda_2) and Teske J-Adding Pollard-Rho Collision Efficiency
across J in {4, 8, 16, 32, 64} on 5 Certified Prime-Order Elliptic Curves E/F_p.

Pure Python standard library, deterministic (SEED = 9483), timing-free flat ECDLP_RESULT_JSON.
"""

import json
import math
import random
import sys
import time

SEED = 9483
BRANCH_COUNTS = (4, 8, 16, 32, 64)
DFT_TRIALS_PER_CELL = 5
RHO_TRIALS_PER_CELL = 40


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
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
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add scalar multiplication (no k %= r)."""
    if k < 0:
        raise ValueError("scalar must be nonnegative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def count_points(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        total += 1 + legendre((x * x * x + a * x + b) % p, p)
    return total


def find_generator(a: int, b: int, p: int, r: int):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            P = (x, y)
            if not ec_on_curve(P, a, b, p):
                raise RuntimeError("point not on curve")
            if ec_mul(r, P, a, p) is not None:
                raise RuntimeError("[r]P != O")
            if ec_mul(r - 1, P, a, p) != (x, (-y) % p):
                raise RuntimeError("[r-1]P != -P")
            return P
    raise RuntimeError("no generator found")


def select_curves():
    """
    Deterministically select 5 certified prime-order non-anomalous curves spanning r in [1000, 16000]:
    targets near p ~ 1009, 2003, 4001, 8009, 15013.
    """
    targets = [1009, 2003, 4001, 8009, 15000]
    curves = []
    for lo in targets:
        found = None
        for p in range(lo, lo + 200):
            if not is_prime(p):
                continue
            for a in range(1, 15):
                for b in range(1, 15):
                    if (4 * a * a * a + 27 * b * b) % p == 0:
                        continue
                    r = count_points(a, b, p)
                    if 1000 <= r <= 16000 and r != p and is_prime(r):
                        found = (p, a, b, r)
                        break
                if found is not None:
                    break
            if found is not None:
                break
        if found is None:
            raise RuntimeError(f"no curve found near {lo}")
        curves.append(found)
    return curves


def exact_cayley_spectral_radius(steps, r: int, cos_tab, sin_tab):
    """
    Compute exact nontrivial Fourier spectral radius:
      lambda_2 = max_{1 <= k < r} |(1/J) * sum_{s in steps} exp(2*pi*i*k*s/r)|
    plus Parseval residual check:
      sum_{k=0}^{r-1} |mu_hat(k)|^2 == r * sum_x mu(x)^2.
    Exploits conjugate symmetry |mu_hat(r - k)| == |mu_hat(k)| for exact O(r*J/2) evaluation.
    """
    J = len(steps)
    inv_J = 1.0 / J
    half = (r - 1) // 2
    # Maintain running indices idx[j] = (k * s_j) % r
    idxs = [0] * J
    max_sq = 0.0
    parseval_sum = 1.0  # k = 0 term |mu_hat(0)|^2 = 1

    for _k in range(1, half + 1):
        re = 0.0
        im = 0.0
        for j in range(J):
            nj = idxs[j] + steps[j]
            if nj >= r:
                nj -= r
            idxs[j] = nj
            re += cos_tab[nj]
            im += sin_tab[nj]
        mag_sq = (re * re + im * im) * (inv_J * inv_J)
        if mag_sq > max_sq:
            max_sq = mag_sq
        parseval_sum += 2.0 * mag_sq

    # Exact time-domain Parseval value: r * sum_x (count(x)/J)^2
    freq = {}
    for s in steps:
        freq[s] = freq.get(s, 0) + 1
    parseval_exact = r * sum((c * inv_J) ** 2 for c in freq.values())
    parseval_err = abs(parseval_sum - parseval_exact)
    return math.sqrt(max_sq), parseval_err


def teske_blind_solve(P, Q, a: int, p: int, r: int, J: int, rng: random.Random):
    """
    Blind Teske J-branch r-adding walk Pollard-rho solver (zero knowledge of true discrete log).
    Tracks first collision via birthday table; restarts deterministically on degenerate (db == 0)
    collisions while counting ALL group additions honestly.
    Returns (n_rec, total_ops, restarts).
    """
    total_ops = 0
    restarts = 0
    mask_shift = J - 1  # J is a power of 2 in {4, 8, 16, 32, 64}

    for attempt in range(30):
        # Build J-branch step table M_j = u_j*P + v_j*Q
        us = [rng.randrange(1, r) for _ in range(J)]
        vs = [rng.randrange(1, r) for _ in range(J)]
        M = []
        for j in range(J):
            mj = ec_add(ec_mul(us[j], P, a, p), ec_mul(vs[j], Q, a, p), a, p)
            M.append(mj)

        # Initial walk state X_0 = a0*P + b0*Q
        a_cur = rng.randrange(1, r)
        b_cur = rng.randrange(1, r)
        X = ec_add(ec_mul(a_cur, P, a, p), ec_mul(b_cur, Q, a, p), a, p)
        salt = rng.randrange(1, p)

        seen = {X: (a_cur, b_cur)}
        while True:
            # Partition function on x-coordinate (salted per attempt to avoid repeat degenerate cycles)
            x_val = 0 if X is None else X[0]
            branch = ((x_val * 0x9E3779B1 + salt) >> 4) & mask_shift
            X = ec_add(X, M[branch], a, p)
            a_cur = (a_cur + us[branch]) % r
            b_cur = (b_cur + vs[branch]) % r
            total_ops += 1

            prev = seen.get(X)
            if prev is not None:
                a_prev, b_prev = prev
                db = (b_prev - b_cur) % r
                if db != 0:
                    n_rec = ((a_cur - a_prev) * pow(db, -1, r)) % r
                    return n_rec, total_ops, restarts
                restarts += 1
                break
            seen[X] = (a_cur, b_cur)

    raise RuntimeError("Teske solver exceeded restart cap")


def ols_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    curves = select_curves()

    violations = 0
    max_parseval_err = 0.0
    total_solves = 0
    total_restarts = 0

    # Per-J collectors
    lam2_by_J = {J: [] for J in BRANCH_COUNTS}
    gap_by_J = {J: [] for J in BRANCH_COUNTS}
    norm_ops_by_J = {J: [] for J in BRANCH_COUNTS}
    raw_ops_by_J_curve = {J: [] for J in BRANCH_COUNTS}
    curve_orders = []

    print("=== T-9483: CAYLEY SPECTRAL GAP & TESKE J-ADDING POLLARD-RHO EFFICIENCY ===")
    for c_idx, (p, a, b, r) in enumerate(curves):
        # Certify curve & generator
        if not (1000 <= r <= 16000 and is_prime(p) and is_prime(r) and r != p):
            violations += 1
        if abs(p + 1 - r) > 2 * math.isqrt(p) + 1:
            violations += 1
        P = find_generator(a, b, p, r)
        curve_orders.append(r)
        bday = math.sqrt(math.pi * r / 2.0)

        # Precompute exact trig tables for fast exact DFT on Z/rZ
        two_pi_over_r = 2.0 * math.pi / r
        cos_tab = [math.cos(two_pi_over_r * t) for t in range(r)]
        sin_tab = [math.sin(two_pi_over_r * t) for t in range(r)]

        # Pre-generate 20 blind targets per curve (shared across J for clean paired comparison)
        targets = []
        for _ in range(RHO_TRIALS_PER_CELL):
            n_true = rng.randrange(1, r)
            Q = ec_mul(n_true, P, a, p)
            if Q is None or not ec_on_curve(Q, a, b, p):
                violations += 1
            targets.append((n_true, Q))

        row_parts = []
        for J in BRANCH_COUNTS:
            # 1. Exact DFT spectral radius across DFT_TRIALS_PER_CELL random J-multisets
            c_lam2s = []
            for _ in range(DFT_TRIALS_PER_CELL):
                steps = [rng.randrange(1, r) for _ in range(J)]
                lam2, p_err = exact_cayley_spectral_radius(steps, r, cos_tab, sin_tab)
                if p_err > max_parseval_err:
                    max_parseval_err = p_err
                if p_err > 1e-6 or not (0.0 <= lam2 <= 1.0 + 1e-12):
                    violations += 1
                c_lam2s.append(lam2)
                lam2_by_J[J].append(lam2)
                gap_by_J[J].append(1.0 - lam2)

            # 2. Blind Teske Pollard-rho solves across the 20 targets
            c_ops = []
            for (n_true, Q) in targets:
                n_rec, ops, restarts = teske_blind_solve(P, Q, a, p, r, J, rng)
                total_solves += 1
                total_restarts += restarts
                # Unreduced verification [n_rec]P == Q
                if n_rec != n_true or ec_mul(n_rec, P, a, p) != Q:
                    violations += 1
                c_ops.append(ops)
                norm_ops_by_J[J].append(ops / bday)

            mean_c_lam2 = sum(c_lam2s) / len(c_lam2s)
            mean_c_ops = sum(c_ops) / len(c_ops)
            raw_ops_by_J_curve[J].append(mean_c_ops)
            row_parts.append(f"J={J:2d}: gap={1.0-mean_c_lam2:.3f}, ops/bday={mean_c_ops/bday:.3f}")

        print(f"Curve {c_idx+1}: p={p:5d} (a={a:2d},b={b:2d}) r={r:5d} (bday={bday:6.2f}) | " + " | ".join(row_parts))

    # Aggregate per-J means
    mean_lam2 = {J: sum(lam2_by_J[J]) / len(lam2_by_J[J]) for J in BRANCH_COUNTS}
    mean_gap = {J: sum(gap_by_J[J]) / len(gap_by_J[J]) for J in BRANCH_COUNTS}
    mean_norm_ops = {J: sum(norm_ops_by_J[J]) / len(norm_ops_by_J[J]) for J in BRANCH_COUNTS}

    # Check monotone spectral gap growth with J
    monotone_gap = all(mean_gap[BRANCH_COUNTS[i]] < mean_gap[BRANCH_COUNTS[i + 1]] for i in range(len(BRANCH_COUNTS) - 1))
    # Check J=4 degraded vs J=32, 64 and J>=16 plateau near 1.0
    j4_elevated = (mean_norm_ops[4] > mean_norm_ops[32]) and (mean_norm_ops[4] > mean_norm_ops[64])
    j_ge16_plateau = all(0.85 <= mean_norm_ops[J] <= 1.20 for J in (16, 32, 64))

    # Log-log OLS slope of raw ops vs r confirming invariant Theta(sqrt(r)) scaling
    log_rs = [math.log(r) for r in curve_orders]
    slope_J16 = ols_slope(log_rs, [math.log(v) for v in raw_ops_by_J_curve[16]])
    slope_J32 = ols_slope(log_rs, [math.log(v) for v in raw_ops_by_J_curve[32]])
    slope_J64 = ols_slope(log_rs, [math.log(v) for v in raw_ops_by_J_curve[64]])

    # Alon-Roichman scaling correlation: mean_lam2(J) vs 1/sqrt(J)
    inv_sqrt_J = [1.0 / math.sqrt(J) for J in BRANCH_COUNTS]
    lam2_vec = [mean_lam2[J] for J in BRANCH_COUNTS]
    mx = sum(inv_sqrt_J) / len(inv_sqrt_J)
    my = sum(lam2_vec) / len(lam2_vec)
    ar_corr = sum((x - mx) * (y - my) for x, y in zip(inv_sqrt_J, lam2_vec)) / math.sqrt(
        sum((x - mx) ** 2 for x in inv_sqrt_J) * sum((y - my) ** 2 for y in lam2_vec)
    )

    print(
        f"\n=== PER-J SUMMARY (5 curves x {DFT_TRIALS_PER_CELL} DFT tables; "
        f"5 curves x {RHO_TRIALS_PER_CELL} = {len(curves) * RHO_TRIALS_PER_CELL} blind solves per J) ==="
    )
    for J in BRANCH_COUNTS:
        print(
            f"  J={J:2d}: mean lambda_2={mean_lam2[J]:.4f}, mean gap (1-lambda_2)={mean_gap[J]:.4f}, "
            f"mean ops/sqrt(pi*r/2)={mean_norm_ops[J]:.4f}"
        )
    print(
        f"Monotone spectral gap: {monotone_gap} | J=4 elevated over J=32/64: {j4_elevated} | "
        f"J>=16 plateau in [0.85,1.20]: {j_ge16_plateau}"
    )
    print(
        f"Theta(sqrt(r)) log-log OLS slopes: J=16:{slope_J16:.4f}, J=32:{slope_J32:.4f}, J=64:{slope_J64:.4f} | "
        f"Alon-Roichman corr(lambda_2, 1/sqrt(J))={ar_corr:.4f}"
    )
    print(
        f"Total blind solves={total_solves}, restarts={total_restarts}, "
        f"max_parseval_err={max_parseval_err:.2e}, violations={violations}"
    )

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] elapsed_s={elapsed_s:.4f}", file=sys.stderr)

    ok = (
        violations == 0
        and total_solves == len(curves) * len(BRANCH_COUNTS) * RHO_TRIALS_PER_CELL
        and monotone_gap
        and j4_elevated
        and j_ge16_plateau
    )

    result = {
        "ok": ok,
        "seed": SEED,
        "violations": violations,
        "curves_tested": len(curves),
        "total_blind_solves": total_solves,
        "total_restarts": total_restarts,
        "monotone_spectral_gap": monotone_gap,
        "j4_elevated_over_j32_j64": j4_elevated,
        "j_ge16_plateau_ok": j_ge16_plateau,
        "mean_lam2_J4": round(mean_lam2[4], 6),
        "mean_lam2_J8": round(mean_lam2[8], 6),
        "mean_lam2_J16": round(mean_lam2[16], 6),
        "mean_lam2_J32": round(mean_lam2[32], 6),
        "mean_lam2_J64": round(mean_lam2[64], 6),
        "mean_gap_J4": round(mean_gap[4], 6),
        "mean_gap_J8": round(mean_gap[8], 6),
        "mean_gap_J16": round(mean_gap[16], 6),
        "mean_gap_J32": round(mean_gap[32], 6),
        "mean_gap_J64": round(mean_gap[64], 6),
        "mean_norm_ops_J4": round(mean_norm_ops[4], 6),
        "mean_norm_ops_J8": round(mean_norm_ops[8], 6),
        "mean_norm_ops_J16": round(mean_norm_ops[16], 6),
        "mean_norm_ops_J32": round(mean_norm_ops[32], 6),
        "mean_norm_ops_J64": round(mean_norm_ops[64], 6),
        "loglog_slope_J16": round(slope_J16, 6),
        "loglog_slope_J32": round(slope_J32, 6),
        "loglog_slope_J64": round(slope_J64, 6),
        "alon_roichman_corr": round(ar_corr, 6),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
