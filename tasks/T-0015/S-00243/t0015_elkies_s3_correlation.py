#!/usr/bin/env python3
"""
T-0015: Frobenius Trace and Elkies-Prime Splitting Correlation with Semaev S_3
Relation Yield over Small-x Factor Bases on Prime-Order Curves E/F_p.

Pure Python 3 + NumPy (deterministic, zero other external dependencies).
Implements:
  1. Exhaustive combinatorial verification (r in {7, 11, 13, 17}) of exact closed-form
     finite-population expectations for uniformly random negation-symmetric factor bases
     of K pairs (M = 2K) in Z/rZ \\ {0}:
       - Exact Semaev S_3 coverage: mu_exact(r, K) = 1 - ((r-1)/r) * C(N-K, K) / C(N, K)
       - Exact additive energy:     E_exact(r, K) via the path P_N representation.
  2. Direct psi_3(x) F_p-root cross-validation on 40 prime-order curves confirming
     Kronecker Elkies classification ((t^2 - 4p) / ell) >= 0.
  3. Three complementary experimental designs totaling 4,000 prime-order curves:
       - Design A1 (Primary, i.i.d. across primes): N = 1,500 distinct primes
         (even-indexed primes in [3001, 33000]), 1 uniformly random prime-order curve
         per prime (zero prime-level clustering).
       - Design A2 (Disjoint-prime matched-distribution replication): N = 1,500
         completely disjoint primes (odd-indexed primes in [3001, 33000]), 1 curve
         per prime (identical field-size distribution, independent seed).
       - Combined A1 + A2: N = 3,000 completely disjoint primes (1 curve/prime, i.i.d.).
       - Design B (Within-prime stratified sensitivity): P = 20 fixed primes (10 with
         p = 1 mod 3, 10 with p = 2 mod 3) x 50 random prime-order curves per prime
         (N = 1,000), isolating within-prime Frobenius-trace and Elkies-count variation
         with STRICTLY within-prime block permutations (5,000), within-prime stratified
         bootstrap (2,000), and within-prime demeaned fixed-effects correlation.
  4. Exact statistical inference:
       - Primary outcome: exact yield residual Y_res = cov_small_x(E) - mu_exact(r, K)
         (and variance-stabilized Z_res = sqrt(r) * Y_res) at K = round(0.75 * sqrt(r));
         secondary outcomes: K = round(0.50 * sqrt(r)) and additive energy excess rho_E - 1.
       - Primary predictor: N_Elkies (count of odd primes ell <= 23 with ((t^2-4p)/ell) >= 0);
         secondary predictors: N_Elkies_split (Legendre = +1), normalized trace t/(2*sqrt(p)),
         and |t|/(2*sqrt(p)), plus per-prime breakdown for each ell in {3,5,7,11,13,17,19,23}.
       - Pearson r, Spearman rho_S, two-sided permutation p-values (5,000 perms),
         95% Fisher-z and bootstrap CIs, and formal Schuirmann TOST equivalence tests
         at alpha = 0.05 against pre-declared small-effect margin |rho| < Delta_eq = 0.10
         (90% CI strictly inside (-0.10, +0.10)).
"""

import itertools
import json
import math
import random
import time
import numpy as np


ELKIES_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
DELTA_EQ = 0.10  # Pre-declared Cohen small-effect equivalence margin |rho| < 0.10


# ---------------------------------------------------------------------------
# Number theory & exact finite-population combinatorial baselines
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def legendre(a: int, ell: int) -> int:
    a %= ell
    if a == 0:
        return 0
    v = pow(a, (ell - 1) // 2, ell)
    return -1 if v == ell - 1 else v


def mu_exact_s3_coverage(r: int, K: int) -> float:
    """Exact expected Semaev S_3 coverage of a uniformly random negation-symmetric
    subset S of K pairs (M = 2K) in Z/rZ \\ {0} for odd prime r."""
    N = (r - 1) // 2
    if 2 * K > N:
        return 1.0
    log_ratio = sum(math.log(N - K - i) - math.log(N - i) for i in range(K))
    return 1.0 - ((r - 1) / r) * math.exp(log_ratio)


def exact_energy_sym(r: int, K: int) -> float:
    """Exact expected additive energy E(S) = sum_g r_{S+S}(g)^2 for a uniformly random
    negation-symmetric subset S of K pairs (M = 2K) in Z/rZ \\ {0}."""
    N = (r - 1) // 2
    M = 2 * K

    def p_sub(s: int) -> float:
        if s > K:
            return 0.0
        res = 1.0
        for i in range(s):
            res *= (K - i) / (N - i)
        return res

    p1, p2, p3, p4 = p_sub(1), p_sub(2), p_sub(3), p_sub(4)
    er2 = (
        p1
        + 4.0 * (p2 + max(0, N - 2) * p3)
        + 4.0 * (max(0, N - 1) * p2 + 2.0 * max(0, N - 2) * p3 + max(0, N - 2) * max(0, N - 3) * p4)
    )
    return M * M + (r - 1) * er2


def verify_exact_baselines_exhaustively():
    max_cov_err = 0.0
    max_eng_err = 0.0
    for r in (7, 11, 13, 17):
        N = (r - 1) // 2
        for K in (1, 2, 3):
            if K > N:
                continue
            tot_cov = 0.0
            tot_eng = 0.0
            cnt = 0
            for chosen in itertools.combinations(range(1, N + 1), K):
                S = list(chosen) + [r - x for x in chosen]
                counts = [0] * r
                for x in S:
                    for y in S:
                        counts[(x + y) % r] += 1
                tot_cov += sum(1 for c in counts if c > 0) / r
                tot_eng += sum(c * c for c in counts)
                cnt += 1
            max_cov_err = max(max_cov_err, abs(tot_cov / cnt - mu_exact_s3_coverage(r, K)))
            max_eng_err = max(max_eng_err, abs(tot_eng / cnt - exact_energy_sym(r, K)))
    return max_cov_err, max_eng_err


# ---------------------------------------------------------------------------
# Fast curve sampling & full-group exact S_3 / additive-energy measurement
# ---------------------------------------------------------------------------

def tonelli_shanks(n: int, p: int, qr_arr):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while qr_arr[z] != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        c2 = (b * b) % p
        m = i
        c = c2
        t = (t * c2) % p
        r = (r * b) % p
    return r


def measure_curve(p: int, a: int, b: int, r: int, qr_arr):
    """Enumerate all (r-1)/2 negation pairs of E(F_p) and compute exact full-group
    Semaev S_3 coverage & additive energy at K75 = round(0.75*sqrt(r)) and K50 = round(0.50*sqrt(r))."""
    x0 = y0 = 0
    for x in range(p):
        y2 = (x * x * x + a * x + b) % p
        if qr_arr[y2] == 1:
            y0 = tonelli_shanks(y2, p, qr_arr)
            x0 = x
            break

    half = (r - 1) // 2
    dlog_x = [0] * half
    cx, cy = x0, y0
    dlog_x[0] = x0
    for step in range(1, half):
        if cx == x0:
            lam = ((3 * cx * cx + a) * pow((2 * cy) % p, -1, p)) % p
        else:
            lam = ((cy - y0) * pow((cx - x0) % p, -1, p)) % p
        nx = (lam * lam - cx - x0) % p
        cy = (lam * (cx - nx) - cy) % p
        cx = nx
        dlog_x[step] = cx

    order = np.argsort(dlog_x)
    t = p + 1 - r
    delta = t * t - 4 * p
    leg_vals = {ell: legendre(delta, ell) for ell in ELKIES_PRIMES}
    n_elkies = sum(1 for ell in ELKIES_PRIMES if leg_vals[ell] >= 0)
    n_split = sum(1 for ell in ELKIES_PRIMES if leg_vals[ell] == 1)
    norm_t = t / (2.0 * math.sqrt(p))

    out = {
        "p": p, "r": r, "t": t, "norm_t": norm_t, "abs_norm_t": abs(norm_t),
        "n_elkies": n_elkies, "n_split": n_split,
        "has_sq_div": any(delta % (ell * ell) == 0 for ell in ELKIES_PRIMES),
    }
    for ell in ELKIES_PRIMES:
        out[f"elk_{ell}"] = 1 if leg_vals[ell] >= 0 else 0

    for tag, frac in (("75", 0.75), ("50", 0.50)):
        K = int(round(frac * math.sqrt(r)))
        v = np.zeros(r, dtype=np.float64)
        idx = order[:K] + 1
        v[idx] = 1.0
        v[r - idx] = 1.0
        fv = np.fft.rfft(v)
        conv = np.rint(np.fft.irfft(fv * fv, n=r)).astype(np.int64)
        cov = float(np.count_nonzero(conv)) / r
        mu = mu_exact_s3_coverage(r, K)
        y_res = cov - mu
        z_res = math.sqrt(r) * y_res
        eng = float(np.sum(conv * conv))
        eng_ex = exact_energy_sym(r, K)
        rho_e_excess = (eng / eng_ex) - 1.0
        out[f"cov_{tag}"] = cov
        out[f"y_res_{tag}"] = y_res
        out[f"z_res_{tag}"] = z_res
        out[f"rho_e_excess_{tag}"] = rho_e_excess
    return out


def sample_prime_order_curves_for_prime(p: int, count: int, rng: random.Random):
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    xarr = np.arange(p, dtype=np.int64)
    x3 = (xarr * xarr % p * xarr) % p

    seen = set()
    records = []
    while len(records) < count:
        a = rng.randrange(1, p)  # a != 0 excludes j = 0
        b = rng.randrange(1, p)  # b != 0 excludes j = 1728
        if (a, b) in seen:
            continue
        seen.add((a, b))
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        rhs = (x3 + a * xarr + b) % p
        r = int(1 + p + int(qr[rhs].sum()))
        if r != p and r > 23 and is_prime(r):
            records.append(measure_curve(p, a, b, r, qr))
    return records


# Cross-check Kronecker Elkies classification against explicit psi_3(x) roots mod p
def poly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_mod(f, g, p):
    f = f[:]
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    while len(f) - 1 >= dg and not (len(f) == 1 and f[0] == 0):
        sh = len(f) - 1 - dg
        c = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[sh + i] = (f[sh + i] - c * g[i]) % p
        poly_trim(f)
    return f


def poly_mul_mod(a, b, modp, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod(poly_trim(res), modp, p)


def poly_pow_mod(base, exp, modp, p):
    res = [1]
    cur = poly_mod(base[:], modp, p)
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, cur, modp, p)
        cur = poly_mul_mod(cur, cur, modp, p)
        exp >>= 1
    return res


def poly_gcd(a, b, p):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv_lc = pow(a[-1], -1, p)
    return [(c * inv_lc) % p for c in a]


def has_fp_root(f, p):
    f = poly_trim([c % p for c in f])
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]
    xp = poly_pow_mod([0, 1], p, f, p)
    diff = xp[:]
    if len(diff) < 2:
        diff += [0] * (2 - len(diff))
    diff[1] = (diff[1] - 1) % p
    g = poly_gcd(f, poly_trim(diff), p)
    return len(g) - 1


def verify_psi3_elkies_agreement(rng: random.Random, n_curves: int = 40):
    primes = [p for p in range(1009, 2000, 2) if is_prime(p)]
    agree = 0
    total = 0
    for p in primes[:n_curves]:
        qr = np.full(p, -1, dtype=np.int8)
        qr[0] = 0
        xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
        qr[(xs * xs) % p] = 1
        xarr = np.arange(p, dtype=np.int64)
        x3 = (xarr * xarr % p * xarr) % p
        while True:
            a, b = rng.randrange(1, p), rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = int(1 + p + int(qr[(x3 + a * xarr + b) % p].sum()))
            if r != p and r > 7 and is_prime(r):
                break
        t = p + 1 - r
        delta = t * t - 4 * p
        kronecker_elkies = (legendre(delta, 3) >= 0)
        psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]
        n_roots = has_fp_root(psi3, p)
        if (n_roots > 0) == kronecker_elkies:
            agree += 1
        total += 1
    return agree, total


# ---------------------------------------------------------------------------
# Exact statistical inference (Fisher-z, TOST, Spearman, permutation & bootstrap)
# ---------------------------------------------------------------------------

def rankdata_average_ties(x: np.ndarray) -> np.ndarray:
    order = np.argsort(x, kind="mergesort")
    ranks = np.empty(len(x), dtype=np.float64)
    sx = x[order]
    i = 0
    n = len(x)
    while i < n:
        j = i + 1
        while j < n and sx[j] == sx[i]:
            j += 1
        avg_rank = 0.5 * (i + j - 1) + 1.0
        ranks[order[i:j]] = avg_rank
        i = j
    return ranks


def pearson_r(x: np.ndarray, y: np.ndarray) -> float:
    xc = x - np.mean(x)
    yc = y - np.mean(y)
    denom = math.sqrt(float(np.dot(xc, xc) * np.dot(yc, yc)))
    return float(np.dot(xc, yc) / denom) if denom > 0 else 0.0


def norm_cdf(z: float) -> float:
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def fisher_z_ci_and_tost(r_val: float, n: int, delta_eq: float = DELTA_EQ):
    r_clamped = max(-0.999999, min(0.999999, r_val))
    z = math.atanh(r_clamped)
    se = 1.0 / math.sqrt(n - 3)
    ci95 = [math.tanh(z - 1.959963984540054 * se), math.tanh(z + 1.959963984540054 * se)]
    ci90 = [math.tanh(z - 1.6448536269514722 * se), math.tanh(z + 1.6448536269514722 * se)]
    p_two_sided = 2.0 * (1.0 - norm_cdf(abs(z) / se))
    z_eq = math.atanh(delta_eq)
    p_low = 1.0 - norm_cdf((z - (-z_eq)) / se)
    p_high = norm_cdf((z - z_eq) / se)
    p_tost = max(p_low, p_high)
    return {
        "ci95_fisher": [round(ci95[0], 5), round(ci95[1], 5)],
        "ci90_fisher": [round(ci90[0], 5), round(ci90[1], 5)],
        "p_fisher": round(p_two_sided, 5),
        "p_tost": round(p_tost, 6),
        "tost_equivalent": bool(p_tost < 0.05),
    }


def analyze_correlation(
    x: np.ndarray,
    y: np.ndarray,
    np_rng: np.random.Generator,
    strata: np.ndarray = None,
    n_perm: int = 5000,
    n_boot: int = 2000,
    delta_eq: float = DELTA_EQ,
):
    n = len(x)
    r_obs = pearson_r(x, y)
    rx = rankdata_average_ties(x)
    ry = rankdata_average_ties(y)
    rho_obs = pearson_r(rx, ry)

    xc = x - np.mean(x)
    yc = y - np.mean(y)
    x_norm = xc / math.sqrt(float(np.dot(xc, xc)))
    y_norm_denom = math.sqrt(float(np.dot(yc, yc)))

    rxc = rx - np.mean(rx)
    ryc = ry - np.mean(ry)
    rx_norm = rxc / math.sqrt(float(np.dot(rxc, rxc)))
    ry_norm_denom = math.sqrt(float(np.dot(ryc, ryc)))

    batch = 500
    if strata is None:
        perm_ge_p = 0
        perm_ge_s = 0
        for start in range(0, n_perm, batch):
            b = min(batch, n_perm - start)
            idx = np.argsort(np_rng.random((b, n)), axis=1)
            rp = (yc[idx] @ x_norm) / y_norm_denom
            perm_ge_p += int(np.sum(np.abs(rp) >= abs(r_obs) - 1e-15))
            rsp = (ryc[idx] @ rx_norm) / ry_norm_denom
            perm_ge_s += int(np.sum(np.abs(rsp) >= abs(rho_obs) - 1e-15))

        boot_r = np.empty(n_boot, dtype=np.float64)
        for start in range(0, n_boot, batch):
            b = min(batch, n_boot - start)
            idx = np_rng.integers(0, n, size=(b, n))
            xb = x[idx]
            yb = y[idx]
            xb -= xb.mean(axis=1, keepdims=True)
            yb -= yb.mean(axis=1, keepdims=True)
            num = np.sum(xb * yb, axis=1)
            den = np.sqrt(np.sum(xb * xb, axis=1) * np.sum(yb * yb, axis=1))
            boot_r[start:start + b] = np.where(den > 0, num / den, 0.0)
    else:
        uniq = np.unique(strata)
        blocks = [np.where(strata == u)[0] for u in uniq]
        perm_ge_p = 0
        perm_ge_s = 0
        for start in range(0, n_perm, batch):
            b = min(batch, n_perm - start)
            yp = np.empty((b, n), dtype=np.float64)
            ryp = np.empty((b, n), dtype=np.float64)
            for blk in blocks:
                m = len(blk)
                idx = np.argsort(np_rng.random((b, m)), axis=1)
                yp[:, blk] = yc[blk][idx]
                ryp[:, blk] = ryc[blk][idx]
            rp = (yp @ x_norm) / y_norm_denom
            perm_ge_p += int(np.sum(np.abs(rp) >= abs(r_obs) - 1e-15))
            rsp = (ryp @ rx_norm) / ry_norm_denom
            perm_ge_s += int(np.sum(np.abs(rsp) >= abs(rho_obs) - 1e-15))

        boot_r = np.empty(n_boot, dtype=np.float64)
        for start in range(0, n_boot, batch):
            b = min(batch, n_boot - start)
            xb = np.empty((b, n), dtype=np.float64)
            yb = np.empty((b, n), dtype=np.float64)
            for blk in blocks:
                m = len(blk)
                idx = np_rng.integers(0, m, size=(b, m))
                xb[:, blk] = x[blk][idx]
                yb[:, blk] = y[blk][idx]
            xb -= xb.mean(axis=1, keepdims=True)
            yb -= yb.mean(axis=1, keepdims=True)
            num = np.sum(xb * yb, axis=1)
            den = np.sqrt(np.sum(xb * xb, axis=1) * np.sum(yb * yb, axis=1))
            boot_r[start:start + b] = np.where(den > 0, num / den, 0.0)

    p_perm_pearson = (perm_ge_p + 1.0) / (n_perm + 1.0)
    p_perm_spearman = (perm_ge_s + 1.0) / (n_perm + 1.0)
    b95 = [float(np.quantile(boot_r, 0.025)), float(np.quantile(boot_r, 0.975))]
    b90 = [float(np.quantile(boot_r, 0.05)), float(np.quantile(boot_r, 0.95))]
    fz = fisher_z_ci_and_tost(r_obs, n, delta_eq)
    boot_tost_ok = (b90[0] > -delta_eq and b90[1] < delta_eq)

    return {
        "n": n,
        "margin": delta_eq,
        "pearson_r": round(r_obs, 5),
        "spearman_rho": round(rho_obs, 5),
        "p_perm_pearson": round(p_perm_pearson, 5),
        "p_perm_spearman": round(p_perm_spearman, 5),
        "ci95_fisher": fz["ci95_fisher"],
        "ci90_fisher": fz["ci90_fisher"],
        "ci95_boot": [round(b95[0], 5), round(b95[1], 5)],
        "ci90_boot": [round(b90[0], 5), round(b90[1], 5)],
        "p_tost_fisher": fz["p_tost"],
        "tost_equivalent": bool(fz["tost_equivalent"] and boot_tost_ok),
    }


def within_prime_demean(arr: np.ndarray, strata: np.ndarray) -> np.ndarray:
    out = np.empty_like(arr, dtype=np.float64)
    for u in np.unique(strata):
        mask = (strata == u)
        out[mask] = arr[mask] - np.mean(arr[mask])
    return out


def main():
    t0 = time.time()
    rng_A1 = random.Random(202612081)
    rng_A2 = random.Random(202612082)
    rng_B = random.Random(202612083)
    rng_check = random.Random(202612084)
    np_rng = np.random.default_rng(202612085)

    # 1. Exhaustive verification of exact closed-form S_3 coverage & additive energy baselines
    max_cov_err, max_eng_err = verify_exact_baselines_exhaustively()
    psi3_agree, psi3_total = verify_psi3_elkies_agreement(rng_check, n_curves=40)

    # 2. Interleaved completely disjoint prime sets (1,500 + 1,500 = 3,000 distinct primes)
    #    Identical field-size distribution across [3001, ~33000], 1 curve per prime (strictly i.i.d.)
    all_primes = [p for p in range(3001, 36000, 2) if is_prime(p)]
    primes_A1 = all_primes[0::2][:1500]
    primes_A2 = all_primes[1::2][:1500]
    assert len(primes_A1) == 1500 and len(primes_A2) == 1500
    assert set(primes_A1).isdisjoint(primes_A2)

    recs_A1 = []
    for p in primes_A1:
        recs_A1.extend(sample_prime_order_curves_for_prime(p, 1, rng_A1))

    recs_A2 = []
    for p in primes_A2:
        recs_A2.extend(sample_prime_order_curves_for_prime(p, 1, rng_A2))

    # 3. Design B: Within-prime stratified sensitivity (20 fixed primes x 50 curves = 1,000)
    p1mod3 = [p for p in range(5001, 7000, 2) if is_prime(p) and p % 3 == 1][:10]
    p2mod3 = [p for p in range(5001, 7000, 2) if is_prime(p) and p % 3 == 2][:10]
    primes_B = sorted(p1mod3 + p2mod3)
    assert len(primes_B) == 20
    recs_B = []
    strata_B = []
    for idx_p, p in enumerate(primes_B):
        recs_B.extend(sample_prime_order_curves_for_prime(p, 50, rng_B))
        strata_B.extend([idx_p] * 50)
    strata_B = np.array(strata_B, dtype=np.int64)

    def extract(recs, key):
        return np.array([r[key] for r in recs], dtype=np.float64)

    recs_A_all = recs_A1 + recs_A2

    # Per-prime Elkies indicator breakdown on combined 3,000 disjoint primes
    per_ell = {}
    y_all = extract(recs_A_all, "y_res_75")
    for ell in ELKIES_PRIMES:
        x_ell = extract(recs_A_all, f"elk_{ell}")
        r_ell = pearson_r(x_ell, y_all)
        fz = fisher_z_ci_and_tost(r_ell, len(y_all), DELTA_EQ)
        per_ell[str(ell)] = {
            "elkies_frac": round(float(np.mean(x_ell)), 4),
            "pearson_r": round(r_ell, 5),
            "p_fisher": fz["p_fisher"],
            "ci95_fisher": fz["ci95_fisher"],
        }

    design_A1 = {
        "n_curves": len(recs_A1),
        "n_distinct_primes": len(primes_A1),
        "prime_range": [primes_A1[0], primes_A1[-1]],
        "mean_cov_75": round(float(np.mean(extract(recs_A1, "cov_75"))), 6),
        "mean_y_res_75": round(float(np.mean(extract(recs_A1, "y_res_75"))), 6),
        "primary_elkies_vs_y_res_75": analyze_correlation(
            extract(recs_A1, "n_elkies"), extract(recs_A1, "y_res_75"), np_rng
        ),
        "elkies_vs_z_res_75": analyze_correlation(
            extract(recs_A1, "n_elkies"), extract(recs_A1, "z_res_75"), np_rng
        ),
        "norm_trace_vs_y_res_75": analyze_correlation(
            extract(recs_A1, "norm_t"), extract(recs_A1, "y_res_75"), np_rng
        ),
    }

    design_A2 = {
        "n_curves": len(recs_A2),
        "n_distinct_primes": len(primes_A2),
        "prime_range": [primes_A2[0], primes_A2[-1]],
        "mean_cov_75": round(float(np.mean(extract(recs_A2, "cov_75"))), 6),
        "mean_y_res_75": round(float(np.mean(extract(recs_A2, "y_res_75"))), 6),
        "primary_elkies_vs_y_res_75": analyze_correlation(
            extract(recs_A2, "n_elkies"), extract(recs_A2, "y_res_75"), np_rng
        ),
        "elkies_vs_z_res_75": analyze_correlation(
            extract(recs_A2, "n_elkies"), extract(recs_A2, "z_res_75"), np_rng
        ),
        "norm_trace_vs_y_res_75": analyze_correlation(
            extract(recs_A2, "norm_t"), extract(recs_A2, "y_res_75"), np_rng
        ),
    }

    design_A_combined = {
        "n_curves": len(recs_A_all),
        "n_distinct_primes": 3000,
        "mean_cov_75": round(float(np.mean(extract(recs_A_all, "cov_75"))), 6),
        "mean_y_res_75": round(float(np.mean(extract(recs_A_all, "y_res_75"))), 6),
        "mean_rho_e_excess_75": round(float(np.mean(extract(recs_A_all, "rho_e_excess_75"))), 6),
        "frac_sq_div_le23": round(sum(1 for r in recs_A_all if r["has_sq_div"]) / len(recs_A_all), 4),
        "primary_elkies_vs_y_res_75": analyze_correlation(
            extract(recs_A_all, "n_elkies"), extract(recs_A_all, "y_res_75"), np_rng, delta_eq=DELTA_EQ
        ),
        "elkies_vs_z_res_75": analyze_correlation(
            extract(recs_A_all, "n_elkies"), extract(recs_A_all, "z_res_75"), np_rng, delta_eq=DELTA_EQ
        ),
        "elkies_vs_y_res_50": analyze_correlation(
            extract(recs_A_all, "n_elkies"), extract(recs_A_all, "y_res_50"), np_rng, delta_eq=DELTA_EQ
        ),
        "elkies_vs_energy_excess_75": analyze_correlation(
            extract(recs_A_all, "n_elkies"), extract(recs_A_all, "rho_e_excess_75"), np_rng, delta_eq=DELTA_EQ
        ),
        "split_elkies_vs_y_res_75": analyze_correlation(
            extract(recs_A_all, "n_split"), extract(recs_A_all, "y_res_75"), np_rng, delta_eq=DELTA_EQ
        ),
        "norm_trace_vs_y_res_75": analyze_correlation(
            extract(recs_A_all, "norm_t"), extract(recs_A_all, "y_res_75"), np_rng, delta_eq=DELTA_EQ
        ),
        "abs_norm_trace_vs_y_res_75": analyze_correlation(
            extract(recs_A_all, "abs_norm_t"), extract(recs_A_all, "y_res_75"), np_rng, delta_eq=DELTA_EQ
        ),
        "per_elkies_prime_breakdown": per_ell,
    }

    # Design B: Within-prime stratified sensitivity
    x_B_raw = extract(recs_B, "n_elkies")
    y_B_raw = extract(recs_B, "y_res_75")
    t_B_raw = extract(recs_B, "norm_t")
    e_B_raw = extract(recs_B, "rho_e_excess_75")
    x_B_dm = within_prime_demean(x_B_raw, strata_B)
    y_B_dm = within_prime_demean(y_B_raw, strata_B)
    t_B_dm = within_prime_demean(t_B_raw, strata_B)
    e_B_dm = within_prime_demean(e_B_raw, strata_B)

    elk_p1 = [r["n_elkies"] for r in recs_B if r["p"] % 3 == 1]
    elk_p2 = [r["n_elkies"] for r in recs_B if r["p"] % 3 == 2]

    design_B = {
        "n_curves": len(recs_B),
        "n_primes": len(primes_B),
        "curves_per_prime": 50,
        "mean_elkies_p1mod3": round(float(np.mean(elk_p1)), 4),
        "mean_elkies_p2mod3": round(float(np.mean(elk_p2)), 4),
        "within_prime_elkies_vs_y_res_75": analyze_correlation(
            x_B_dm, y_B_dm, np_rng, strata=strata_B
        ),
        "raw_stratified_elkies_vs_y_res_75": analyze_correlation(
            x_B_raw, y_B_raw, np_rng, strata=strata_B
        ),
        "within_prime_trace_vs_y_res_75": analyze_correlation(
            t_B_dm, y_B_dm, np_rng, strata=strata_B
        ),
        "within_prime_elkies_vs_energy_75": analyze_correlation(
            x_B_dm, e_B_dm, np_rng, strata=strata_B
        ),
    }

    checks = {
        "exact_baselines_verified_exhaustively": (max_cov_err < 1e-12 and max_eng_err < 1e-11),
        "psi3_kronecker_elkies_100pct_agreement": (psi3_agree == psi3_total and psi3_total == 40),
        "sample_sizes_exact_4000_curves": (len(recs_A1) == 1500 and len(recs_A2) == 1500 and len(recs_B) == 1000),
        "combined_3000_disjoint_primes_no_sig_and_tost_010": (
            design_A_combined["primary_elkies_vs_y_res_75"]["p_perm_pearson"] > 0.05
            and design_A_combined["primary_elkies_vs_y_res_75"]["tost_equivalent"]
        ),
        "combined_3000_all_secondary_tost_010": all(
            design_A_combined[k]["tost_equivalent"]
            for k in (
                "elkies_vs_z_res_75",
                "elkies_vs_y_res_50",
                "elkies_vs_energy_excess_75",
                "split_elkies_vs_y_res_75",
                "norm_trace_vs_y_res_75",
                "abs_norm_trace_vs_y_res_75",
            )
        ),
        "design_B_within_prime_no_sig_and_tost_010": (
            design_B["within_prime_elkies_vs_y_res_75"]["p_perm_pearson"] > 0.05
            and design_B["within_prime_elkies_vs_y_res_75"]["tost_equivalent"]
            and design_B["within_prime_trace_vs_y_res_75"]["tost_equivalent"]
            and design_B["within_prime_elkies_vs_energy_75"]["tost_equivalent"]
        ),
        "design_A2_disjoint_replication_tost_010": (
            design_A2["primary_elkies_vs_y_res_75"]["p_perm_pearson"] > 0.05
            and design_A2["primary_elkies_vs_y_res_75"]["tost_equivalent"]
        ),
    }
    elapsed = round(time.time() - t0, 2)

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "total_prime_order_curves": len(recs_A1) + len(recs_A2) + len(recs_B),
        "total_distinct_primes": len(set(primes_A1) | set(primes_A2) | set(primes_B)),
        "equivalence_margin": DELTA_EQ,
        "exact_baseline_max_err": {"coverage": max_cov_err, "energy": max_eng_err},
        "psi3_elkies_check": f"{psi3_agree}/{psi3_total}",
        "checks": checks,
        "design_A1_iid_1500": design_A1,
        "design_A2_disjoint_rep_1500": design_A2,
        "design_A_combined_3000": design_A_combined,
        "design_B_within_prime_stratified_1000": design_B,
    }
    print(f"T-0015 completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
