#!/usr/bin/env python3
r"""
T-9674 (D-07, experiment): Per-curve 5% Pollard-rho band with 300 paired solves
on the 6 certified j=0 curves E_b -> E_{-27b} from T-9572.

Pure Python standard library, deterministic seeding (SEED = 9674), strictly
unreduced scalar multiplication (no k %= r), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9674
N_SOLVES = 300
L_BUCKETS = 32
POWER_MC_REPS = 5000
BAND_LO = 0.95
BAND_HI = 1.05

# Exact 6 j=0 curves from T-9572 (certified from scratch at runtime).
CURVES = [
    (100129, 25),
    (100153, 4),
    (100207, 4),
    (100213, 4),
    (100237, 9),
    (100267, 25),
]


def is_prime(n: int) -> bool:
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


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b_val = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_val * b_val) % p
        t = (t * c) % p
        r = (r * b_val) % p
    return r


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_on_curve(P, p: int, b: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Strictly unreduced binary double-and-add scalar multiplication."""
    if k < 0:
        raise ValueError("k must be non-negative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def count_points_legendre(p: int, b: int) -> int:
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def velu3(P, b: int, p: int):
    """Velu 3-isogeny phi: E_b -> E_{-27b}, kernel {O, (0, +/-c)}."""
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    inv_x = pow(x, -1, p)
    inv_x2 = (inv_x * inv_x) % p
    inv_x3 = (inv_x2 * inv_x) % p
    nx = ((x3 + 4 * b) % p) * inv_x2 % p
    ny = (y * ((x3 - 8 * b) % p) % p) * inv_x3 % p
    return (nx, ny)


def scale_to_729(P, p: int):
    if P is None:
        return None
    return ((9 * P[0]) % p, (27 * P[1]) % p)


def find_generator_order_r(p: int, b: int, r: int, seed: int):
    rng = random.Random(seed)
    exp = (p - 1) // 2
    for _ in range(50000):
        x = rng.randrange(1, p)
        rhs = (x * x * x + b) % p
        if rhs == 0 or pow(rhs, exp, p) != 1:
            continue
        y = mod_sqrt(rhs, p)
        if y is None:
            continue
        Q = (x, y)
        P = ec_mul(3, Q, p)
        if P is not None and ec_mul(r, P, p) is None and ec_mul(r - 1, P, p) == ec_neg(P, p):
            return P
    raise RuntimeError(f"Failed to find order-r generator for p={p}, b={b}")


def rho_solve_blind(P, Q, r: int, p: int, walk_seed: int, L: int = L_BUCKETS, max_iter: int = 200000):
    """
    Blind L=32 Teske r-adding Pollard-rho solver with precomputed step points
    M_k = [u_k]P + [v_k]Q (mathematically identical to T-9572's walk).
    """
    total_steps = 0
    for attempt in range(30):
        rng = random.Random(walk_seed + attempt * 7919)
        u_tab = [0] * L
        v_tab = [0] * L
        m_tab = [None] * L
        for k in range(L):
            uk = rng.randrange(1, r)
            vk = rng.randrange(0, r)
            u_tab[k] = uk
            v_tab[k] = vk
            m_tab[k] = ec_add(ec_mul(uk, P, p), ec_mul(vk, Q, p), p)

        s0 = attempt + 1
        a = s0 % r
        b = 0
        R = ec_mul(s0, P, p)
        seen = {R: (a, b)}

        for _ in range(max_iter):
            total_steps += 1
            idx = (R[0] & 31) if (L == 32 and R is not None) else ((R[0] % L) if R is not None else 0)
            M = m_tab[idx]
            if R is None:
                R = M
            elif M is not None:
                x1, y1 = R
                x2, y2 = M
                if x1 == x2:
                    if (y1 + y2) % p == 0:
                        R = None
                    else:
                        lam = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
                        x3 = (lam * lam - x1 - x2) % p
                        R = (x3, (lam * (x1 - x3) - y1) % p)
                else:
                    lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
                    x3 = (lam * lam - x1 - x2) % p
                    R = (x3, (lam * (x1 - x3) - y1) % p)

            a = (a + u_tab[idx]) % r
            b = (b + v_tab[idx]) % r
            prev = seen.get(R)
            if prev is not None:
                a0, b0 = prev
                da = (a - a0) % r
                db = (b - b0) % r
                if db != 0:
                    n_rec = ((-da) * pow(db, -1, r)) % r
                    return n_rec, total_steps, attempt
                break
            seen[R] = (a, b)
    raise RuntimeError("Pollard-rho failed to recover discrete log")


def fieller_ratio_ci(xs, ys, z_crit: float):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs) / (n - 1)
    syy = sum((y - my) ** 2 for y in ys) / (n - 1)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / (n - 1)
    vx, vy, vxy = sxx / n, syy / n, sxy / n
    z2 = z_crit * z_crit
    A = mx * mx - z2 * vx
    B = mx * my - z2 * vxy
    C = my * my - z2 * vy
    root = math.sqrt(B * B - A * C)
    ratio = my / mx
    se = math.sqrt(max(0.0, (vy + ratio * ratio * vx - 2.0 * ratio * vxy) / (mx * mx)))
    return ratio, (B - root) / A, (B + root) / A, se


def norm_cdf(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def norm_sf_two_sided(z: float) -> float:
    return math.erfc(abs(z) / math.sqrt(2.0))


def chi2_sf_df5(x: float) -> float:
    if x <= 0.0:
        return 1.0
    return math.erfc(math.sqrt(x / 2.0)) + math.sqrt(2.0 * x / math.pi) * math.exp(-0.5 * x) * (1.0 + x / 3.0)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    violations = 0
    scalar_instances = 0
    isogeny_assertions = 0
    total_solves = 0
    exact_recoveries = 0
    restarts_Eb = 0
    restarts_Eiso = 0

    all_Eb = []
    all_Eiso = []
    norm_pool = []
    per_curve = []

    print(f"T-9674: Per-curve [0.95, 1.05] Pollard-rho band with {N_SOLVES} paired solves/side (SEED={SEED})")
    print("-" * 104)

    for idx, (p, b) in enumerate(CURVES):
        # 1. Curve & 3-torsion certification
        if not (is_prime(p) and p % 3 == 1):
            violations += 1
        c_root = math.isqrt(b)
        if c_root * c_root != b or pow(b, (p - 1) // 2, p) != 1:
            violations += 1
        T3 = (0, c_root)
        if not (ec_on_curve(T3, p, b) and ec_mul(3, T3, p) is None and velu3(T3, b, p) is None):
            violations += 1

        b2 = (-27 * b) % p
        b3 = (729 * b) % p
        n_Eb = count_points_legendre(p, b)
        n_Eiso = count_points_legendre(p, b2)
        if n_Eb != n_Eiso or n_Eb % 3 != 0:
            violations += 1
        r = n_Eb // 3
        if not (is_prime(r) and (1 << 13) <= r <= (1 << 16)):
            violations += 1

        P = find_generator_order_r(p, b, r, seed=SEED + 2000 + idx)
        phiP = velu3(P, b, p)
        if phiP is None or not ec_on_curve(phiP, p, b2):
            violations += 1
        if ec_mul(r, phiP, p) is not None or ec_mul(r - 1, phiP, p) != ec_neg(phiP, p):
            violations += 1

        # 2. 100 scalar Velu 3-isogeny & dual checks per curve (600 instances / 1,800 assertions)
        scalars = [1] + [rng.randrange(2, r) for _ in range(99)]
        for nn in scalars:
            nP = ec_mul(nn, P, p)
            img = velu3(nP, b, p)
            if not ec_on_curve(img, p, b2):
                violations += 1
            if img != ec_mul(nn, phiP, p):
                violations += 1
            dual = velu3(img, b2, p)
            rhs_dual = scale_to_729(ec_mul(3 * nn, P, p), p)
            if not ec_on_curve(dual, p, b3) or dual != rhs_dual:
                violations += 1
            scalar_instances += 1
            isogeny_assertions += 3

        # 3. 300 paired blind L=32 Pollard-rho solves per side
        sb = []
        sph = []
        for _ in range(N_SOLVES):
            secret_n = rng.randrange(1, r)
            Q = ec_mul(secret_n, P, p)
            Q_iso = velu3(Q, b, p)
            if Q_iso != ec_mul(secret_n, phiP, p):
                violations += 1

            seed_b = rng.randrange(1, 1 << 30)
            seed_iso = rng.randrange(1, 1 << 30)

            n1, st1, rs1 = rho_solve_blind(P, Q, r, p, seed_b)
            if n1 != secret_n or ec_mul(n1, P, p) != Q:
                violations += 1
            else:
                exact_recoveries += 1
            total_solves += 1
            restarts_Eb += rs1
            sb.append(st1)

            n2, st2, rs2 = rho_solve_blind(phiP, Q_iso, r, p, seed_iso)
            if n2 != secret_n or ec_mul(n2, phiP, p) != Q_iso:
                violations += 1
            else:
                exact_recoveries += 1
            total_solves += 1
            restarts_Eiso += rs2
            sph.append(st2)

        all_Eb.extend(sb)
        all_Eiso.extend(sph)
        sqrt_r = math.sqrt(r)
        norm_pool.extend(x / sqrt_r for x in sb)
        norm_pool.extend(y / sqrt_r for y in sph)

        mb = statistics.mean(sb)
        miso = statistics.mean(sph)
        sdb = statistics.stdev(sb)
        sdiso = statistics.stdev(sph)
        ratio, ci_lo, ci_hi, se = fieller_ratio_ci(sb, sph, z_crit=1.96792967)
        diffs = [y - x for x, y in zip(sb, sph)]
        paired_t = (sum(diffs) / N_SOLVES) / (statistics.stdev(diffs) / math.sqrt(N_SOLVES))
        in_5pct = (BAND_LO <= ratio <= BAND_HI)
        ci_has_1 = (ci_lo <= 1.0 <= ci_hi)

        rec = {
            "p": p, "b": b, "r": r,
            "mean_Eb": mb, "sd_Eb": sdb,
            "mean_Eiso": miso, "sd_Eiso": sdiso,
            "ratio": ratio, "se_ratio": se,
            "fieller_lo": ci_lo, "fieller_hi": ci_hi,
            "in_5pct_band": in_5pct,
            "ci95_contains_1": ci_has_1,
            "paired_t": paired_t,
            "log_ratio": math.log(ratio),
            "se_log_ratio": se / ratio,
        }
        per_curve.append(rec)
        print(
            f"  C{idx+1} p={p} b={b:2d} r={r} | "
            f"Eb={mb:6.2f} Eiso={miso:6.2f} | ratio={ratio:.4f} (SE={se:.4f}) "
            f"CI95=[{ci_lo:.4f},{ci_hi:.4f}] in_[0.95,1.05]={str(in_5pct):5s} 1_in_CI={str(ci_has_1):5s} "
            f"paired_t={paired_t:+.3f}"
        )

    # 4. Pooled statistics
    pooled_mean_Eb = statistics.mean(all_Eb)
    pooled_mean_Eiso = statistics.mean(all_Eiso)
    pooled_ratio, pooled_lo, pooled_hi, pooled_se = fieller_ratio_ci(all_Eb, all_Eiso, z_crit=1.9612835)
    mean_per_curve_ratio = statistics.mean(c["ratio"] for c in per_curve)
    pooled_diffs = [y - x for x, y in zip(all_Eb, all_Eiso)]
    pooled_paired_t = (sum(pooled_diffs) / len(pooled_diffs)) / (statistics.stdev(pooled_diffs) / math.sqrt(len(pooled_diffs)))
    se_welch = math.sqrt(statistics.variance(all_Eb) / len(all_Eb) + statistics.variance(all_Eiso) / len(all_Eiso))
    pooled_welch_t = (pooled_mean_Eiso - pooled_mean_Eb) / se_welch

    # Cochran Q heterogeneity across the 6 curves
    weights = [1.0 / (c["se_log_ratio"] ** 2) for c in per_curve]
    w_mean = sum(w * c["log_ratio"] for w, c in zip(weights, per_curve)) / sum(weights)
    cochran_Q = sum(w * ((c["log_ratio"] - w_mean) ** 2) for w, c in zip(weights, per_curve))
    cochran_Q_p = chi2_sf_df5(cochran_Q)

    # 5. Band checks
    curves_in_5pct = sum(1 for c in per_curve if c["in_5pct_band"])
    all_per_curve_in_5pct = (curves_in_5pct == len(CURVES))
    pooled_in_5pct = (BAND_LO <= pooled_ratio <= BAND_HI)
    curves_ci95_contain_1 = sum(1 for c in per_curve if c["ci95_contains_1"])
    pooled_ci95_contains_1 = (pooled_lo <= 1.0 <= pooled_hi)

    # 6. Analytical + Monte Carlo power for [0.95, 1.05] under true null R = 1
    rayleigh_cv = math.sqrt((4.0 - math.pi) / math.pi)
    se_single_theory_n300 = rayleigh_cv * math.sqrt(2.0 / N_SOLVES)
    se_pooled_theory_n1800 = rayleigh_cv * math.sqrt(2.0 / (6 * N_SOLVES))
    p_single_in_5pct_theory = 2.0 * norm_cdf(0.05 / se_single_theory_n300) - 1.0
    p_all6_in_5pct_theory = p_single_in_5pct_theory ** 6
    p_pooled_in_5pct_theory = 2.0 * norm_cdf(0.05 / se_pooled_theory_n1800) - 1.0

    # Empirical MC under null R = 1 (resampling normalized X / sqrt(r) pool)
    mc_rng = random.Random(SEED + 88888)
    n_pool = len(norm_pool)
    mc_single_hits = 0
    mc_all6_hits = 0
    mc_pooled_hits = 0
    for _ in range(POWER_MC_REPS):
        all_ok = True
        tot1 = 0.0
        tot2 = 0.0
        for _ in range(6):
            s1 = sum(norm_pool[mc_rng.randrange(n_pool)] for _ in range(N_SOLVES))
            s2 = sum(norm_pool[mc_rng.randrange(n_pool)] for _ in range(N_SOLVES))
            tot1 += s1
            tot2 += s2
            rat = s2 / s1
            if BAND_LO <= rat <= BAND_HI:
                mc_single_hits += 1
            else:
                all_ok = False
        if all_ok:
            mc_all6_hits += 1
        if BAND_LO <= (tot2 / tot1) <= BAND_HI:
            mc_pooled_hits += 1

    mc_p_single = mc_single_hits / (6 * POWER_MC_REPS)
    mc_p_all6 = mc_all6_hits / POWER_MC_REPS
    mc_p_pooled = mc_pooled_hits / POWER_MC_REPS
    # Required N per side per curve for 95% simultaneous 6-curve [0.95, 1.05] coverage (Sidak z = 2.631)
    z_sidak_6_95 = 2.6310
    n_req_all6_95pct = math.ceil(2.0 * ((z_sidak_6_95 * rayleigh_cv / 0.05) ** 2))

    elapsed = time.perf_counter() - t0
    print("-" * 104)
    print(
        f"Pooled (N=1800/side): Eb={pooled_mean_Eb:.2f} Eiso={pooled_mean_Eiso:.2f} | "
        f"pooled_ratio={pooled_ratio:.4f} (SE={pooled_se:.4f}) CI95=[{pooled_lo:.4f},{pooled_hi:.4f}] | "
        f"mean_curve_ratio={mean_per_curve_ratio:.4f}"
    )
    print(
        f"Band [0.95,1.05]: per_curve={curves_in_5pct}/6 (all={all_per_curve_in_5pct}), "
        f"pooled={pooled_in_5pct} | CI95 contains 1: per_curve={curves_ci95_contain_1}/6, "
        f"pooled={pooled_ci95_contains_1} | Cochran Q={cochran_Q:.4f} (p={cochran_Q_p:.4f})"
    )
    print(
        f"Null power for [0.95,1.05] at N=300: single theory={p_single_in_5pct_theory:.4f} (MC={mc_p_single:.4f}), "
        f"all-6 theory={p_all6_in_5pct_theory:.4f} (MC={mc_p_all6:.4f}), "
        f"pooled theory={p_pooled_in_5pct_theory:.4f} (MC={mc_p_pooled:.4f}), "
        f"N_req(95% all-6)={n_req_all6_95pct}/side/curve"
    )
    print(
        f"Exactness: violations={violations}, isogeny_assertions={isogeny_assertions}, "
        f"exact_recoveries={exact_recoveries}/{total_solves}, restarts=(Eb:{restarts_Eb}, Eiso:{restarts_Eiso})"
    )
    print(f"[timing] elapsed_s={elapsed:.3f}", file=sys.stderr)

    ratios = [c["ratio"] for c in per_curve]
    result = {
        "ok": (violations == 0 and exact_recoveries == total_solves),
        "seed": SEED,
        "curves_tested": len(CURVES),
        "solves_per_side_per_curve": N_SOLVES,
        "total_solves": total_solves,
        "exact_recoveries": exact_recoveries,
        "isogeny_scalar_instances": scalar_instances,
        "isogeny_assertions": isogeny_assertions,
        "violations": violations,
        "restarts_Eb": restarts_Eb,
        "restarts_Eiso": restarts_Eiso,
        "c1_ratio": round(per_curve[0]["ratio"], 6),
        "c2_ratio": round(per_curve[1]["ratio"], 6),
        "c3_ratio": round(per_curve[2]["ratio"], 6),
        "c4_ratio": round(per_curve[3]["ratio"], 6),
        "c5_ratio": round(per_curve[4]["ratio"], 6),
        "c6_ratio": round(per_curve[5]["ratio"], 6),
        "c1_in_5pct": per_curve[0]["in_5pct_band"],
        "c2_in_5pct": per_curve[1]["in_5pct_band"],
        "c3_in_5pct": per_curve[2]["in_5pct_band"],
        "c4_in_5pct": per_curve[3]["in_5pct_band"],
        "c5_in_5pct": per_curve[4]["in_5pct_band"],
        "c6_in_5pct": per_curve[5]["in_5pct_band"],
        "curves_within_5pct_count": curves_in_5pct,
        "all_per_curve_within_5pct": all_per_curve_in_5pct,
        "min_per_curve_ratio": round(min(ratios), 6),
        "max_per_curve_ratio": round(max(ratios), 6),
        "per_curve_spread": round(max(ratios) - min(ratios), 6),
        "mean_per_curve_ratio": round(mean_per_curve_ratio, 6),
        "pooled_mean_Eb": round(pooled_mean_Eb, 4),
        "pooled_mean_Eiso": round(pooled_mean_Eiso, 4),
        "pooled_ratio_of_means": round(pooled_ratio, 6),
        "pooled_se_ratio": round(pooled_se, 6),
        "pooled_fieller_lo": round(pooled_lo, 6),
        "pooled_fieller_hi": round(pooled_hi, 6),
        "pooled_within_5pct": pooled_in_5pct,
        "pooled_ci95_contains_1": pooled_ci95_contains_1,
        "curves_ci95_contain_1_count": curves_ci95_contain_1,
        "pooled_paired_t": round(pooled_paired_t, 4),
        "pooled_paired_p": round(norm_sf_two_sided(pooled_paired_t), 4),
        "pooled_welch_t": round(pooled_welch_t, 4),
        "pooled_welch_p": round(norm_sf_two_sided(pooled_welch_t), 4),
        "cochran_Q_df5": round(cochran_Q, 4),
        "cochran_Q_p": round(cochran_Q_p, 4),
        "rayleigh_se_n300_theory": round(se_single_theory_n300, 6),
        "null_p_single_in_5pct_theory": round(p_single_in_5pct_theory, 4),
        "null_p_all6_in_5pct_theory": round(p_all6_in_5pct_theory, 4),
        "null_p_pooled_in_5pct_theory": round(p_pooled_in_5pct_theory, 4),
        "null_p_single_in_5pct_mc": round(mc_p_single, 4),
        "null_p_all6_in_5pct_mc": round(mc_p_all6, 4),
        "null_p_pooled_in_5pct_mc": round(mc_p_pooled, 4),
        "n_solves_req_for_95pct_all6_in_5pct": n_req_all6_95pct,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
