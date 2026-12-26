#!/usr/bin/env python3
r"""
T-9675 (D-07): Paired 300-solve Pollard-rho step-count invariance test under the
Velu 3-isogeny phi: E_b -> E_{-27b} on the 6 certified j=0 curves from T-9572.

Pure Python standard library, deterministic seeding (SEED = 9675), no external
dependencies, no modular reduction inside scalar multiplication.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9675
N_SOLVES = 300
L_BUCKETS = 32
BOOT_REPS = 4000
NULL_MC_REPS = 2000

# The 6 j=0 curves from precursor T-9572 (S-10484), certified from scratch below.
CURVES = [
    (100129, 25),
    (100153, 4),
    (100207, 4),
    (100213, 4),
    (100237, 9),
    (100267, 25),
]


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic on y^2 = x^3 + b over F_p (a = 0)
# ---------------------------------------------------------------------------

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


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
    """Strictly unreduced binary double-and-add scalar multiplication (NO k %= r)."""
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
    """Exact #E_b(F_p) via Legendre symbol summation."""
    exp = (p - 1) // 2
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def velu3(P, b: int, p: int):
    """Velu 3-isogeny phi: E_b -> E_{-27b} with kernel {O, (0, +c), (0, -c)}."""
    if P is None:
        return None
    x, y = P
    if x % p == 0:
        return None
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    inv_x2 = pow(x2, -1, p)
    inv_x3 = (inv_x2 * pow(x, -1, p)) % p
    nx = ((x3 + 4 * b) % p) * inv_x2 % p
    ny = (y * ((x3 - 8 * b) % p) % p) * inv_x3 % p
    return (nx, ny)


def scale_to_729(P, p: int):
    """Scaling isomorphism s: E_b -> E_{729b}, (x, y) -> (9x, 27y)."""
    if P is None:
        return None
    return ((9 * P[0]) % p, (27 * P[1]) % p)


def find_generator_order_r(p: int, b: int, r: int, seed: int):
    """Deterministically find a point P in E_b(F_p) of exact prime order r."""
    rng = random.Random(seed)
    exp = (p - 1) // 2
    for _ in range(50000):
        x = rng.randrange(1, p)
        rhs = (x * x * x + b) % p
        if rhs == 0 or pow(rhs, exp, p) != 1:
            continue
        # Tonelli-Shanks or direct sqrt since we only need one point; use modular sqrt
        y = mod_sqrt(rhs, p)
        if y is None:
            continue
        Q = (x, y)
        if not ec_on_curve(Q, p, b):
            continue
        P = ec_mul(3, Q, p)
        if P is not None and ec_mul(r, P, p) is None and ec_mul(r - 1, P, p) == ec_neg(P, p):
            return P
    raise RuntimeError(f"Failed to find order-r generator for p={p}, b={b}")


def mod_sqrt(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p."""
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


# ---------------------------------------------------------------------------
# Fast blind L=32 Teske r-adding Pollard-rho solver (precomputed step points)
# ---------------------------------------------------------------------------

def rho_solve_blind(P, Q, r: int, p: int, walk_seed: int, L: int = L_BUCKETS, max_iter: int = 200000):
    """
    Blind L-bucket Teske r-adding Pollard-rho solver (takes ONLY P, Q, r, p).
    Precomputes step points M_k = [u_k]P + [v_k]Q once per attempt so each walk
    step executes exactly one EC addition (mathematically identical to T-9572's
    walk R <- R + u_k P + v_k Q). Returns (recovered_n, total_steps, restarts).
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
            # Inline affine EC addition for speed on a=0 curve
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
                break  # fruitless db == 0 repeat; restart cleanly
            seen[R] = (a, b)
    raise RuntimeError("Pollard-rho failed to find non-trivial collision")


# ---------------------------------------------------------------------------
# Pure-stdlib statistics: Fieller/delta CI, paired bootstrap CI, t-tests, KS
# ---------------------------------------------------------------------------

def norm_sf_two_sided(z: float) -> float:
    return math.erfc(abs(z) / math.sqrt(2.0))


def fieller_ratio_ci(xs, ys, z_crit: float = 1.959963984540054):
    """
    Exact Fieller 95% confidence interval for E[Y] / E[X] from paired samples (xs, ys).
    Also returns delta-method SE of Y_bar / X_bar.
    """
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs) / (n - 1)
    syy = sum((y - my) ** 2 for y in ys) / (n - 1)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / (n - 1)

    vx = sxx / n
    vy = syy / n
    vxy = sxy / n

    # Fieller quadratic: A * R^2 - 2 * B * R + C <= 0
    z2 = z_crit * z_crit
    A = mx * mx - z2 * vx
    B = mx * my - z2 * vxy
    C = my * my - z2 * vy
    disc = B * B - A * C
    if A <= 0.0 or disc < 0.0:
        raise RuntimeError("Fieller interval unbounded")
    root = math.sqrt(disc)
    lo = (B - root) / A
    hi = (B + root) / A

    ratio = my / mx
    se_delta = math.sqrt(max(0.0, (vy + ratio * ratio * vx - 2.0 * ratio * vxy) / (mx * mx)))
    return ratio, lo, hi, se_delta


def paired_bootstrap_ratio_ci(xs, ys, reps: int, seed: int):
    """Deterministic percentile 95% bootstrap CI for mean(ys) / mean(xs) using paired resampling."""
    rng = random.Random(seed)
    n = len(xs)
    ratios = []
    for _ in range(reps):
        sx = 0
        sy = 0
        for _ in range(n):
            idx = rng.randrange(n)
            sx += xs[idx]
            sy += ys[idx]
        ratios.append(sy / sx)
    ratios.sort()
    lo_idx = int(0.025 * reps)
    hi_idx = int(0.975 * reps) - 1
    return ratios[lo_idx], ratios[hi_idx]


def paired_and_welch_tests(xs, ys):
    n = len(xs)
    diffs = [y - x for x, y in zip(xs, ys)]
    md = sum(diffs) / n
    sd_d = statistics.stdev(diffs)
    se_d = sd_d / math.sqrt(n)
    paired_t = md / se_d

    mx = sum(xs) / n
    my = sum(ys) / n
    sx = statistics.stdev(xs)
    sy = statistics.stdev(ys)
    se_w = math.sqrt(sx * sx / n + sy * sy / n)
    welch_t = (my - mx) / se_w

    # Pearson correlation between paired step counts (should be ~0)
    cov = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / (n - 1)
    corr = cov / (sx * sy)
    return {
        "paired_t": paired_t,
        "paired_p_norm": norm_sf_two_sided(paired_t),
        "welch_t": welch_t,
        "welch_p_norm": norm_sf_two_sided(welch_t),
        "paired_corr": corr,
    }


def two_sample_ks(xs, ys):
    """Exact two-sample KS statistic D and asymptotic Kolmogorov p-value."""
    a = sorted(xs)
    b = sorted(ys)
    na = len(a)
    nb = len(b)
    i = j = 0
    d_max = 0.0
    while i < na and j < nb:
        if a[i] < b[j]:
            v = a[i]
            while i < na and a[i] == v:
                i += 1
        elif b[j] < a[i]:
            v = b[j]
            while j < nb and b[j] == v:
                j += 1
        else:
            v = a[i]
            while i < na and a[i] == v:
                i += 1
            while j < nb and b[j] == v:
                j += 1
        diff = abs(i / na - j / nb)
        if diff > d_max:
            d_max = diff
    en = math.sqrt(na * nb / (na + nb))
    lam = (en + 0.12 + 0.11 / en) * d_max
    # Asymptotic Kolmogorov survival function 2 * sum_{k>=1} (-1)^{k-1} exp(-2 k^2 lam^2)
    if lam <= 0.0:
        p_val = 1.0
    else:
        s = 0.0
        for k in range(1, 100):
            term = math.exp(-2.0 * k * k * lam * lam)
            s += term if (k % 2 == 1) else -term
            if term < 1e-12:
                break
        p_val = max(0.0, min(1.0, 2.0 * s))
    return d_max, p_val


def chi2_sf_df5(x: float) -> float:
    """Exact survival function P(chi^2_5 >= x) via incomplete gamma (df=5 -> half-integer)."""
    if x <= 0.0:
        return 1.0
    t = math.sqrt(x / 2.0)
    # P(chi^2_5 >= x) = erfc(sqrt(x/2)) + sqrt(2x/pi) * exp(-x/2) * (1 + x/3)
    return math.erfc(t) + math.sqrt(2.0 * x / math.pi) * math.exp(-0.5 * x) * (1.0 + x / 3.0)


# ---------------------------------------------------------------------------
# Main verification & paired experiment
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    master_rng = random.Random(SEED)

    violations = 0
    isogeny_scalar_instances = 0
    isogeny_assertions = 0
    exact_recoveries = 0
    total_solves = 0
    total_restarts_Eb = 0
    total_restarts_Eiso = 0

    all_steps_Eb = []
    all_steps_Eiso = []
    # Normalized steps X / sqrt(r) for cross-curve null distribution calibration
    norm_pool = []
    per_curve_stats = []
    disjoint_n30_ratios = []

    print(f"T-9675: Paired {N_SOLVES}-solve Pollard-rho invariance under Velu 3-isogeny (SEED={SEED})")
    print("-" * 104)

    for c_idx, (p, b) in enumerate(CURVES):
        # 1. Full curve & 3-torsion certification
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

        P = find_generator_order_r(p, b, r, seed=SEED + 1000 + c_idx)
        phiP = velu3(P, b, p)
        if phiP is None or not ec_on_curve(phiP, p, b2):
            violations += 1
        if ec_mul(r, phiP, p) is not None or ec_mul(r - 1, phiP, p) != ec_neg(phiP, p):
            violations += 1

        # 2. Exact Velu 3-isogeny homomorphism & dual composition on 50 scalars (n=1 forced)
        scalars = [1] + [master_rng.randrange(2, r) for _ in range(49)]
        for nn in scalars:
            nP = ec_mul(nn, P, p)
            img = velu3(nP, b, p)
            rhs_hom = ec_mul(nn, phiP, p)
            if not ec_on_curve(img, p, b2):
                violations += 1
            if img != rhs_hom:
                violations += 1
            dual_img = velu3(img, b2, p)
            rhs_dual = scale_to_729(ec_mul(3 * nn, P, p), p)  # strictly unreduced 3*nn
            if not ec_on_curve(dual_img, p, b3) or dual_img != rhs_dual:
                violations += 1
            isogeny_scalar_instances += 1
            isogeny_assertions += 3

        # 3. 300 paired blind Pollard-rho solves with IDENTICAL target secret n on both curves
        sb = []
        sph = []
        for trial in range(N_SOLVES):
            secret_n = master_rng.randrange(1, r)
            Q = ec_mul(secret_n, P, p)
            Q_iso = velu3(Q, b, p)
            if Q_iso != ec_mul(secret_n, phiP, p):
                violations += 1

            seed_b = master_rng.randrange(1, 1 << 30)
            seed_iso = master_rng.randrange(1, 1 << 30)

            n_rec_b, st_b, rst_b = rho_solve_blind(P, Q, r, p, seed_b)
            if n_rec_b != secret_n or ec_mul(n_rec_b, P, p) != Q:
                violations += 1
            else:
                exact_recoveries += 1
            total_solves += 1
            total_restarts_Eb += rst_b
            sb.append(st_b)

            n_rec_iso, st_iso, rst_iso = rho_solve_blind(phiP, Q_iso, r, p, seed_iso)
            if n_rec_iso != secret_n or ec_mul(n_rec_iso, phiP, p) != Q_iso:
                violations += 1
            else:
                exact_recoveries += 1
            total_solves += 1
            total_restarts_Eiso += rst_iso
            sph.append(st_iso)

        all_steps_Eb.extend(sb)
        all_steps_Eiso.extend(sph)
        sqrt_r = math.sqrt(r)
        norm_pool.extend(x / sqrt_r for x in sb)
        norm_pool.extend(y / sqrt_r for y in sph)

        # Disjoint 30-solve sub-blocks (10 blocks per curve = 60 empirical N=30 ratios)
        for blk in range(0, N_SOLVES, 30):
            r30 = sum(sph[blk:blk + 30]) / sum(sb[blk:blk + 30])
            disjoint_n30_ratios.append(r30)

        # Per-curve statistics (t_0.975, df=299 = 1.96792967)
        ratio, fi_lo, fi_hi, se_delta = fieller_ratio_ci(sb, sph, z_crit=1.96792967)
        bt_lo, bt_hi = paired_bootstrap_ratio_ci(sb, sph, BOOT_REPS, SEED + 5000 + c_idx)
        tests = paired_and_welch_tests(sb, sph)
        ks_d, ks_p = two_sample_ks(sb, sph)

        mb = statistics.mean(sb)
        miso = statistics.mean(sph)
        sdb = statistics.stdev(sb)
        sdiso = statistics.stdev(sph)
        cv_b = sdb / mb
        cv_iso = sdiso / miso

        # Log-ratio variance for Cochran Q heterogeneity test
        log_r = math.log(ratio)
        se_log_r = se_delta / ratio

        rec = {
            "p": p,
            "b": b,
            "r": r,
            "mean_Eb": mb,
            "sd_Eb": sdb,
            "cv_Eb": cv_b,
            "mean_Eiso": miso,
            "sd_Eiso": sdiso,
            "cv_Eiso": cv_iso,
            "ratio": ratio,
            "se_ratio": se_delta,
            "fieller_ci95_lo": fi_lo,
            "fieller_ci95_hi": fi_hi,
            "boot_ci95_lo": bt_lo,
            "boot_ci95_hi": bt_hi,
            "fieller_contains_1": (fi_lo <= 1.0 <= fi_hi),
            "boot_contains_1": (bt_lo <= 1.0 <= bt_hi),
            "paired_t": tests["paired_t"],
            "paired_p": tests["paired_p_norm"],
            "welch_t": tests["welch_t"],
            "welch_p": tests["welch_p_norm"],
            "paired_corr": tests["paired_corr"],
            "ks_D": ks_d,
            "ks_p": ks_p,
            "log_ratio": log_r,
            "se_log_ratio": se_log_r,
        }
        per_curve_stats.append(rec)
        print(
            f"  C{c_idx+1} p={p} b={b:2d} r={r} | "
            f"Eb={mb:6.2f}(sd={sdb:5.1f}) Eiso={miso:6.2f}(sd={sdiso:5.1f}) | "
            f"ratio={ratio:.4f} Fieller=[{fi_lo:.4f},{fi_hi:.4f}] Boot=[{bt_lo:.4f},{bt_hi:.4f}] | "
            f"paired_t={tests['paired_t']:+.3f} KS_D={ks_d:.4f}(p={ks_p:.3f})"
        )

    # 4. Pooled statistics across all 1,800 paired solves
    pooled_ratio, pooled_fi_lo, pooled_fi_hi, pooled_se = fieller_ratio_ci(
        all_steps_Eb, all_steps_Eiso, z_crit=1.9612835  # t_{0.975, df=1799}
    )
    pooled_bt_lo, pooled_bt_hi = paired_bootstrap_ratio_ci(
        all_steps_Eb, all_steps_Eiso, BOOT_REPS, SEED + 9000
    )
    pooled_tests = paired_and_welch_tests(all_steps_Eb, all_steps_Eiso)
    pooled_ks_d, pooled_ks_p = two_sample_ks(all_steps_Eb, all_steps_Eiso)
    pooled_mean_Eb = statistics.mean(all_steps_Eb)
    pooled_mean_Eiso = statistics.mean(all_steps_Eiso)
    pooled_cv_Eb = statistics.stdev(all_steps_Eb) / pooled_mean_Eb
    pooled_cv_Eiso = statistics.stdev(all_steps_Eiso) / pooled_mean_Eiso

    # 5. Cochran's Q heterogeneity test across the 6 curves (df = 5)
    weights = [1.0 / (c["se_log_ratio"] ** 2) for c in per_curve_stats]
    w_sum = sum(weights)
    w_mean_log_r = sum(w * c["log_ratio"] for w, c in zip(weights, per_curve_stats)) / w_sum
    cochran_Q = sum(w * ((c["log_ratio"] - w_mean_log_r) ** 2) for w, c in zip(weights, per_curve_stats))
    cochran_Q_p = chi2_sf_df5(cochran_Q)

    # 6. Finite-sample N=30 null spread calibration vs T-9572 observed [0.8053, 1.1489] (spread=0.3436)
    precursor_spread = 1.1489 - 0.8053
    mc_rng = random.Random(SEED + 77777)
    n_pool = len(norm_pool)
    mc_spreads_n30 = []
    mc_mins_n30 = []
    mc_maxs_n30 = []
    mc_spreads_n300 = []
    for _ in range(NULL_MC_REPS):
        r30_six = []
        for _ in range(6):
            s1 = sum(norm_pool[mc_rng.randrange(n_pool)] for _ in range(30))
            s2 = sum(norm_pool[mc_rng.randrange(n_pool)] for _ in range(30))
            r30_six.append(s2 / s1)
        mn30 = min(r30_six)
        mx30 = max(r30_six)
        mc_mins_n30.append(mn30)
        mc_maxs_n30.append(mx30)
        mc_spreads_n30.append(mx30 - mn30)

        r300_six = []
        for _ in range(6):
            s1 = sum(norm_pool[mc_rng.randrange(n_pool)] for _ in range(300))
            s2 = sum(norm_pool[mc_rng.randrange(n_pool)] for _ in range(300))
            r300_six.append(s2 / s1)
        mc_spreads_n300.append(max(r300_six) - min(r300_six))

    mc_spreads_n30.sort()
    mc_spreads_n300.sort()
    p_n30_spread_ge_obs = sum(1 for s in mc_spreads_n30 if s >= precursor_spread) / NULL_MC_REPS
    n30_spread_median = mc_spreads_n30[NULL_MC_REPS // 2]
    n30_spread_q05 = mc_spreads_n30[int(0.05 * NULL_MC_REPS)]
    n30_spread_q95 = mc_spreads_n30[int(0.95 * NULL_MC_REPS)]
    n300_spread_median = mc_spreads_n300[NULL_MC_REPS // 2]
    n300_spread_q95 = mc_spreads_n300[int(0.95 * NULL_MC_REPS)]

    # Disjoint 60 blocks of N=30 from actual experiment
    n30_block_sd = statistics.stdev(disjoint_n30_ratios)
    n30_block_min = min(disjoint_n30_ratios)
    n30_block_max = max(disjoint_n30_ratios)
    # 10 disjoint 6-curve replications at N=30 (taking block k across all 6 curves)
    emp_n30_6curve_spreads = []
    for blk_idx in range(10):
        six = [disjoint_n30_ratios[c_i * 10 + blk_idx] for c_i in range(6)]
        emp_n30_6curve_spreads.append(max(six) - min(six))

    obs_ratios = [c["ratio"] for c in per_curve_stats]
    obs_min_ratio = min(obs_ratios)
    obs_max_ratio = max(obs_ratios)
    obs_spread_n300 = obs_max_ratio - obs_min_ratio
    fieller_contain_cnt = sum(1 for c in per_curve_stats if c["fieller_contains_1"])
    boot_contain_cnt = sum(1 for c in per_curve_stats if c["boot_contains_1"])
    pooled_fieller_contains_1 = (pooled_fi_lo <= 1.0 <= pooled_fi_hi)
    pooled_boot_contains_1 = (pooled_bt_lo <= 1.0 <= pooled_bt_hi)

    # Theoretical Rayleigh CV = sqrt((4 - pi) / pi)
    rayleigh_cv = math.sqrt((4.0 - math.pi) / math.pi)
    # Empirical step / sqrt(r) constant
    mean_c_rho = statistics.mean(norm_pool)

    # Hypothesis verdict:
    # Supported iff zero algebraic/recovery violations, all 6 per-curve 95% CIs
    # (both Fieller and paired bootstrap) and the pooled 95% CI contain 1.0,
    # Cochran Q shows no curve-to-curve heterogeneity (p > 0.05), and N=30 null
    # spread calibration confirms T-9572's spread 0.3436 is typical finite-sample noise.
    hypothesis_supported = (
        violations == 0
        and exact_recoveries == total_solves
        and fieller_contain_cnt == 6
        and boot_contain_cnt == 6
        and pooled_fieller_contains_1
        and pooled_boot_contains_1
        and cochran_Q_p > 0.05
        and p_n30_spread_ge_obs > 0.05
    )

    elapsed = time.perf_counter() - t0
    print("-" * 104)
    print(
        f"Pooled (N={len(all_steps_Eb)}/side): Eb={pooled_mean_Eb:.2f} (CV={pooled_cv_Eb:.4f}) "
        f"Eiso={pooled_mean_Eiso:.2f} (CV={pooled_cv_Eiso:.4f}, Rayleigh={rayleigh_cv:.4f}) "
        f"mean(steps/sqrt(r))={mean_c_rho:.4f}"
    )
    print(
        f"Pooled ratio={pooled_ratio:.4f} (SE={pooled_se:.4f}) "
        f"Fieller95=[{pooled_fi_lo:.4f},{pooled_fi_hi:.4f}] "
        f"Boot95=[{pooled_bt_lo:.4f},{pooled_bt_hi:.4f}]"
    )
    print(
        f"Pooled tests: paired_t={pooled_tests['paired_t']:+.4f} (p={pooled_tests['paired_p_norm']:.4f}), "
        f"welch_t={pooled_tests['welch_t']:+.4f} (p={pooled_tests['welch_p_norm']:.4f}), "
        f"paired_corr={pooled_tests['paired_corr']:+.4f}, "
        f"KS_D={pooled_ks_d:.4f} (p={pooled_ks_p:.4f})"
    )
    print(
        f"Heterogeneity: Cochran Q={cochran_Q:.4f} (df=5, p={cochran_Q_p:.4f}); "
        f"N=300 ratio range=[{obs_min_ratio:.4f}, {obs_max_ratio:.4f}] (spread={obs_spread_n300:.4f})"
    )
    print(
        f"N=30 null calibration (T-9572 spread=0.3436): MC median={n30_spread_median:.4f}, "
        f"90%=[{n30_spread_q05:.4f}, {n30_spread_q95:.4f}], P(spread>=0.3436)={p_n30_spread_ge_obs:.4f}; "
        f"actual 10 disjoint 6-curve N=30 spreads mean={statistics.mean(emp_n30_6curve_spreads):.4f}, "
        f"range=[{min(emp_n30_6curve_spreads):.4f}, {max(emp_n30_6curve_spreads):.4f}]"
    )
    print(
        f"CI containment of 1.0: Fieller={fieller_contain_cnt}/6, Boot={boot_contain_cnt}/6, "
        f"pooled_Fieller={pooled_fieller_contains_1}, pooled_Boot={pooled_boot_contains_1}, "
        f"violations={violations}, exact_recoveries={exact_recoveries}/{total_solves}, "
        f"restarts=(Eb:{total_restarts_Eb}, Eiso:{total_restarts_Eiso})"
    )
    print(f"[timing] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "ok": (violations == 0 and exact_recoveries == total_solves),
        "verdict": "supports" if hypothesis_supported else "refutes",
        "seed": SEED,
        "curves_tested": len(CURVES),
        "solves_per_side_per_curve": N_SOLVES,
        "total_solves": total_solves,
        "exact_recoveries": exact_recoveries,
        "isogeny_scalar_instances": isogeny_scalar_instances,
        "isogeny_assertions": isogeny_assertions,
        "violations": violations,
        "total_restarts_Eb": total_restarts_Eb,
        "total_restarts_Eiso": total_restarts_Eiso,
        "pooled_mean_Eb": round(pooled_mean_Eb, 4),
        "pooled_mean_Eiso": round(pooled_mean_Eiso, 4),
        "pooled_cv_Eb": round(pooled_cv_Eb, 4),
        "pooled_cv_Eiso": round(pooled_cv_Eiso, 4),
        "rayleigh_cv_theory": round(rayleigh_cv, 4),
        "mean_steps_over_sqrt_r": round(mean_c_rho, 4),
        "pooled_ratio": round(pooled_ratio, 6),
        "pooled_se_ratio": round(pooled_se, 6),
        "pooled_fieller_lo": round(pooled_fi_lo, 6),
        "pooled_fieller_hi": round(pooled_fi_hi, 6),
        "pooled_boot_lo": round(pooled_bt_lo, 6),
        "pooled_boot_hi": round(pooled_bt_hi, 6),
        "pooled_fieller_contains_1": pooled_fieller_contains_1,
        "pooled_boot_contains_1": pooled_boot_contains_1,
        "pooled_paired_t": round(pooled_tests["paired_t"], 4),
        "pooled_paired_p": round(pooled_tests["paired_p_norm"], 4),
        "pooled_welch_t": round(pooled_tests["welch_t"], 4),
        "pooled_welch_p": round(pooled_tests["welch_p_norm"], 4),
        "pooled_paired_corr": round(pooled_tests["paired_corr"], 4),
        "pooled_ks_D": round(pooled_ks_d, 6),
        "pooled_ks_p": round(pooled_ks_p, 4),
        "cochran_Q_df5": round(cochran_Q, 4),
        "cochran_Q_p": round(cochran_Q_p, 4),
        "per_curve_fieller_contain_1": fieller_contain_cnt,
        "per_curve_boot_contain_1": boot_contain_cnt,
        "min_curve_ratio_n300": round(obs_min_ratio, 6),
        "max_curve_ratio_n300": round(obs_max_ratio, 6),
        "spread_n300": round(obs_spread_n300, 6),
        "n30_mc_spread_median": round(n30_spread_median, 4),
        "n30_mc_spread_q05": round(n30_spread_q05, 4),
        "n30_mc_spread_q95": round(n30_spread_q95, 4),
        "n30_mc_p_ge_precursor_03436": round(p_n30_spread_ge_obs, 4),
        "n300_mc_spread_median": round(n300_spread_median, 4),
        "n300_mc_spread_q95": round(n300_spread_q95, 4),
        "n30_disjoint60_sd": round(n30_block_sd, 4),
        "n30_disjoint60_min": round(n30_block_min, 4),
        "n30_disjoint60_max": round(n30_block_max, 4),
        "n30_disjoint10_mean_spread": round(statistics.mean(emp_n30_6curve_spreads), 4),
        "c1_ratio": round(per_curve_stats[0]["ratio"], 6),
        "c2_ratio": round(per_curve_stats[1]["ratio"], 6),
        "c3_ratio": round(per_curve_stats[2]["ratio"], 6),
        "c4_ratio": round(per_curve_stats[3]["ratio"], 6),
        "c5_ratio": round(per_curve_stats[4]["ratio"], 6),
        "c6_ratio": round(per_curve_stats[5]["ratio"], 6),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
