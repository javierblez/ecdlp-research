#!/usr/bin/env python3
"""Calibrate sd(rho_2) for proper m=3 decompositions on prime-order curves.

Pure standard library, deterministic, prints one JSON object.

For each certified prime-order non-CM curve E/F_p: y^2 = x^3 + x + b with
N = floor(r^(1/3)), r = |E(F_p)|, we sample 200 seeded uniformly random
negation-symmetric factor bases of 2N points (N distinct x-coordinates) and
enumerate all M_3(N) = 8*C(N,3) proper triples exactly.  For every base we
build the multiplicity multiset over E(F_p), verify the exact conservation
sum_R mult(R) = M_3(N) and negation symmetry mult(R)=mult(-R), and compute

    rho_2 = sum_R mult(R)(mult(R)-1) / (M_3(N)(M_3(N)-1)/r).

The interval base is the 2N points with the N smallest occurring x-coordinates.
The script then fits sd(rho_2) against N by log-log regression and reports
size-aware 95% absolute bands [1 - z*sd_N, 1 + z*sd_N] with z=1.959963984540054.
"""
import json
import math
import random
import time

Z95 = 1.959963984540054
SEED = 10273
N_CONTROLS = 200

# Certified curves: (p, a, b, r, N), all with a = 1, b != 0 mod p.
# Recomputed and asserted by certify_curve() below.
CURVES = [
    (503, 1, 12, 523, 8),
    (691, 1, 157, 733, 9),
    (953, 1, 80, 1009, 10),
    (1297, 1, 133, 1367, 11),
    (1657, 1, 191, 1733, 12),
    (2113, 1, 96, 2203, 13),
    (2657, 1, 242, 2749, 14),
    (3299, 1, 25, 3389, 15),
    (4007, 1, 190, 4129, 16),
    (4783, 1, 290, 4919, 17),
    (5717, 1, 51, 5843, 18),
    (6733, 1, 246, 6863, 19),
    (7853, 1, 105, 8017, 20),
    (9091, 1, 88, 9277, 21),
    (10487, 1, 74, 10657, 22),
    (12037, 1, 76, 12241, 23),
    (13613, 1, 91, 13831, 24),
]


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else (-1 if v == p - 1 else 0)


def curve_order(p, a, b):
    """Exact #E(F_p) by Legendre summation over all x in F_p."""
    s = 0
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def sqrt_mod(a, p):
    """Tonelli-Shanks square root modulo odd prime p."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def add_point(P, Q, p, a):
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def certify_curve(p, a, b, r_stated, N):
    assert is_prime(p), (p, "p not prime")
    assert is_prime(r_stated), (p, r_stated, "r not prime")
    disc = (4 * a ** 3 + 27 * b * b) % p
    assert disc != 0, (p, b, "singular curve")
    r = curve_order(p, a, b)
    assert r == r_stated, (p, r, r_stated)
    assert r != p, (p, "anomalous")
    assert r > 2 and r % 2 == 1, (p, r, "r not odd prime")
    assert N ** 3 <= r < (N + 1) ** 3, (p, r, N)
    # j = 1728 * 4 a^3 / (4 a^3 + 27 b^2); non-CM means j not 0 or 1728.
    j = (1728 * 4 * a ** 3 * pow(disc, -1, p)) % p
    assert j != 0 and j != 1728 % p, (p, b, j, "CM curve")
    return {"p": p, "a": a, "b": b, "r": r, "N": N,
            "discriminant": disc, "j": j,
            "M3": 8 * math.comb(N, 3)}


def build_xlogs(p, a, b, r):
    """Map each x-coordinate with a point to one discrete log in Z/rZ."""
    P = None
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            P = (x, sqrt_mod(rhs, p))
            break
    assert P is not None
    # Any nonzero point generates E(F_p) because r is prime.
    xlog = {}
    Q = None
    for k in range(1, r):
        Q = add_point(Q, P, p, a)
        assert Q is not None
        x, y = Q
        if x not in xlog:
            xlog[x] = k
    assert len(xlog) == (r - 1) // 2
    return xlog


def rho2_and_checks(logs, r, M3):
    """Enumerate all proper triples, return (rho2, total, symmetry_ok)."""
    counts = [0] * r
    n = len(logs)
    for i in range(n - 2):
        ki = logs[i]
        for j in range(i + 1, n - 1):
            kj = logs[j]
            A = (ki + kj) % r
            B = (ki - kj) % r
            p1 = A
            p2 = r - A
            p3 = B
            p4 = r - B
            for k in range(j + 1, n):
                kk = logs[k]
                counts[(p1 + kk) % r] += 1
                counts[(p1 - kk) % r] += 1
                counts[(p2 + kk) % r] += 1
                counts[(p2 - kk) % r] += 1
                counts[(p3 + kk) % r] += 1
                counts[(p3 - kk) % r] += 1
                counts[(p4 + kk) % r] += 1
                counts[(p4 - kk) % r] += 1
    total = sum(counts)
    symmetry_ok = True
    for c in range(r):
        if counts[c] != counts[(r - c) % r]:
            symmetry_ok = False
            break
    assert total == M3, (total, M3)
    assert symmetry_ok
    numerator = sum(c * (c - 1) for c in counts)
    denominator = M3 * (M3 - 1) / r
    return numerator / denominator, total, symmetry_ok


def mean_sd(xs):
    n = len(xs)
    mu = sum(xs) / n
    if n < 2:
        return mu, 0.0
    var = sum((x - mu) ** 2 for x in xs) / (n - 1)
    return mu, math.sqrt(var)


def ols_power_law(ns, sds):
    """Fit log(sd) = intercept + slope*log(N) by ordinary least squares."""
    lnx = [math.log(n) for n in ns]
    logy = [math.log(s) for s in sds]
    mx = sum(lnx) / len(lnx)
    my = sum(logy) / len(logy)
    sxx = sum((x - mx) ** 2 for x in lnx)
    sxy = sum((x - mx) * (y - my) for x, y in zip(lnx, logy))
    slope = sxy / sxx
    intercept = my - slope * mx
    preds = [math.exp(intercept + slope * x) for x in lnx]
    resid = [s - p for s, p in zip(sds, preds)]
    ss_res = sum(e * e for e in resid)
    ss_tot = sum((y - my) ** 2 for y in logy)
    r2 = 1.0 - ss_res / ss_tot if ss_tot > 0 else 1.0
    resid_sd = math.sqrt(ss_res / (len(ns) - 2)) if len(ns) > 2 else 0.0
    # Standard error of the slope.
    if len(ns) > 2 and sxx > 0:
        se_slope = resid_sd / math.sqrt(sxx)
    else:
        se_slope = None
    return {
        "model": "sd(N) = exp(intercept) * N^slope",
        "slope": slope,
        "intercept": intercept,
        "c": math.exp(intercept),
        "r_squared": r2,
        "residual_sd": resid_sd,
        "slope_se": se_slope,
        "predictions": preds,
        "residuals": resid,
    }


def main():
    t0 = time.time()
    curve_rows = []
    ns = []
    sds = []
    interval_rows = []
    total_bases = 0
    conservation_checked = 0
    symmetry_checked = 0
    conservation_failures = 0

    for idx, (p, a, b, r_stated, N) in enumerate(CURVES):
        cert = certify_curve(p, a, b, r_stated, N)
        r = cert["r"]
        M3 = cert["M3"]
        xlog = build_xlogs(p, a, b, r)
        xs_all = list(xlog.keys())
        xs_sorted = sorted(xs_all)
        interval_logs = [xlog[x] for x in xs_sorted[:N]]

        # Fixed interval base.
        interval_rho2, _, _ = rho2_and_checks(interval_logs, r, M3)
        conservation_checked += 1
        symmetry_checked += 1

        rng = random.Random(SEED * 1000003 + idx)
        controls = []
        for _ in range(N_CONTROLS):
            xs = rng.sample(xs_all, N)
            logs = [xlog[x] for x in xs]
            val, _, _ = rho2_and_checks(logs, r, M3)
            controls.append(val)
            total_bases += 1
        conservation_checked += N_CONTROLS
        symmetry_checked += N_CONTROLS

        mu, sd = mean_sd(controls)
        z_int = (interval_rho2 - mu) / sd if sd > 0 else 0.0
        lo95 = 1.0 - Z95 * sd
        hi95 = 1.0 + Z95 * sd
        cov_abs = sum(1 for v in controls if lo95 <= v <= hi95) / len(controls)

        # Honest split-sample calibration: fit the band on the first half,
        # test coverage on the second half.
        half = N_CONTROLS // 2
        mu_tr, sd_tr = mean_sd(controls[:half])
        lo_tr = 1.0 - Z95 * sd_tr
        hi_tr = 1.0 + Z95 * sd_tr
        cov_split = sum(1 for v in controls[half:] if lo_tr <= v <= hi_tr) / (N_CONTROLS - half)

        # Empirical central interval of the controls (descriptive only).
        srt = sorted(controls)
        q05 = srt[int(0.05 * len(srt))]
        q95 = srt[int(0.95 * len(srt)) - 1]

        curve_rows.append({
            "p": p, "a": a, "b": b, "r": r, "N": N,
            "M3": M3, "lambda": M3 / r,
            "certificate": cert,
            "interval_rho2": interval_rho2,
            "control_mean": mu, "control_sd": sd,
            "control_min": min(controls), "control_max": max(controls),
            "control_median": srt[len(srt) // 2],
            "control_q05": q05, "control_q95": q95,
            "interval_z_vs_controls": z_int,
            "abs95_band": [lo95, hi95],
            "empirical_coverage_abs95": cov_abs,
            "split_band_abs95": [lo_tr, hi_tr],
            "split_coverage_heldout": cov_split,
            "interval_in_abs95_band": bool(lo95 <= interval_rho2 <= hi95),
            "interval_within_abs_z2.5": bool(abs(z_int) <= 2.5),
        })
        ns.append(N)
        sds.append(sd)
        interval_rows.append({"N": N, "p": p, "interval_rho2": interval_rho2,
                              "control_mean": mu, "control_sd": sd,
                              "z": z_int, "in_abs95": bool(lo95 <= interval_rho2 <= hi95),
                              "within_z2.5": bool(abs(z_int) <= 2.5)})

    fit = ols_power_law(ns, sds)
    # Attach per-N fitted values and residuals.
    for row, pred, resid in zip(curve_rows, fit["predictions"], fit["residuals"]):
        row["sd_fit"] = pred
        row["sd_residual"] = resid

    all_controls = []
    # Reconstruct pooled mean/sd from per-curve summaries (equal K per curve).
    # The per-curve means are exact; pooled mean uses equal weights.
    pooled_mean = sum(row["control_mean"] for row in curve_rows) / len(curve_rows)
    # Pooled sample sd across all controls (equal K per curve) from per-curve
    # means and sds.
    ss = 0.0
    for row in curve_rows:
        ss += (row["control_mean"] - pooled_mean) ** 2
        ss += (N_CONTROLS - 1) * row["control_sd"] ** 2
    pooled_sd = math.sqrt(ss / (len(curve_rows) * N_CONTROLS - 1))
    interval_in_band = sum(1 for row in curve_rows if row["interval_in_abs95_band"])
    interval_z25 = sum(1 for row in curve_rows if row["interval_within_abs_z2.5"])
    split_cov = sum(row["split_coverage_heldout"] for row in curve_rows) / len(curve_rows)
    abs_cov = sum(row["empirical_coverage_abs95"] for row in curve_rows) / len(curve_rows)

    result = {
        "ok": True,
        "task": "T-10273",
        "seed": SEED,
        "controls_per_curve": N_CONTROLS,
        "n_curves": len(curve_rows),
        "N_values": ns,
        "bases_checked": total_bases + len(curve_rows),
        "conservation_checked": conservation_checked,
        "conservation_failures": conservation_failures,
        "negation_symmetry_checked": symmetry_checked,
        "negation_symmetry_all_ok": symmetry_checked == conservation_checked,
        "scaling_fit": fit,
        "curves": curve_rows,
        "summary": {
            "pooled_control_mean": pooled_mean,
            "pooled_control_sd": pooled_sd,
            "interval_in_abs95_band": interval_in_band,
            "interval_total_curves": len(curve_rows),
            "interval_within_abs_z2.5": interval_z25,
            "mean_abs95_coverage_controls": abs_cov,
            "mean_split_heldout_coverage_abs95": split_cov,
            "nominal_coverage": 0.95,
            "z_95": Z95,
        },
    }
    print(json.dumps(result, separators=(",", ":"), sort_keys=False))


if __name__ == "__main__":
    main()
