#!/usr/bin/env python3
"""Deterministic sextic-twist prime-order indicator census for T-10782.

For each even k in [52, 80] and every c in [3, 3003] with c == 3 (mod 6):
  * p = 2^k - c (necessarily p == 1 mod 6); primality tested by deterministic
    Miller-Rabin with the first 13 prime bases (exact below 2^81).
  * For prime p: Cornacchia solves p = x^2 + 3 y^2; convert to
    4p = A^2 + 27 B^2 with A == 1 (mod 3).
  * Form six j=0 sextic-twist orders N = p + 1 - t for
    t in {A, -A, (A+9B)/2, -(A+9B)/2, (A-9B)/2, -(A-9B)/2}.
  * m(c) = number of prime N among the six.
Report per-k prime-p counts, histograms m=0..6, mean/variance, all 15 pairwise
co-occurrence counts, and comparisons with Binomial(6, 1/ln p) (varying and
constant-rate) and Poisson(6/ln p) independent models, with chi-square/TV.

Last stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
from itertools import combinations

SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)


def is_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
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
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def cornacchia_p_x2_3y2(p):
    t = sqrt_mod((-3) % p, p)
    if t is None:
        return None
    for root in (t, p - t):
        r0, r1 = p, root
        while r1 * r1 > p:
            r0, r1 = r1, r0 % r1
        x = r1
        rem = p - x * x
        if rem >= 0 and rem % 3 == 0:
            y = math.isqrt(rem // 3)
            if 3 * y * y == rem:
                return x, y
    return None


def convert_to_A27B2(p, x, y):
    cands = []
    for sy in (1, -1):
        A0 = 2 * x
        B0 = 2 * y * sy
        cands.append((A0, B0))
        cands.append(((A0 + 3 * B0) // 2, (A0 - B0) // 2))
        cands.append(((A0 - 3 * B0) // 2, (A0 + B0) // 2))
    for A, B in cands:
        if B % 3 != 0:
            continue
        Bq = B // 3
        if A * A + 27 * Bq * Bq != 4 * p:
            continue
        if A % 3 == 2:
            A = -A
        if A % 3 == 1:
            return A, Bq
    raise RuntimeError(f"no A^2+27B^2 conversion for p={p}, x={x}, y={y}")


def six_traces(p, A, B):
    half_plus = (A + 9 * B) // 2
    half_minus = (A - 9 * B) // 2
    return [A, -A, half_plus, -half_plus, half_minus, -half_minus]


def chi2_tv(hist, probs):
    n = sum(hist)
    chi2 = 0.0
    tv = 0.0
    for h, q in zip(hist, probs):
        chi2 += (h - n * q) ** 2 / (n * q)
        tv += abs(h / n - q)
    return chi2, 0.5 * tv


def binomial_probs(q):
    return [math.comb(6, j) * (q ** j) * ((1 - q) ** (6 - j))
            for j in range(7)]


def poisson6_probs(lam):
    probs = [math.exp(-lam) * lam ** j / math.factorial(j)
             for j in range(6)]
    probs.append(max(0.0, 1.0 - sum(probs)))
    return probs


def main():
    ks = list(range(52, 81, 2))
    out = {
        "task": "T-10782",
        "ks": ",".join(str(k) for k in ks),
        "c_min": 3,
        "c_max": 3003,
        "c_step": 6,
        "primality_bases": ",".join(str(x) for x in SMALL_BASES),
        "k_row_count": len(ks),
    }
    pair_labels = [f"{i}_{j}" for i, j in combinations(range(6), 2)]
    agg_hist = [0] * 7
    agg_pairs = {pair: 0 for pair in pair_labels}
    agg_bin_chi2 = 0.0
    agg_pois_chi2 = 0.0
    total_candidates = 0
    total_prime_p = 0
    total_trace_orders = 0
    total_prime_trace = 0
    all_pair_pred = {pair: 0.0 for pair in pair_labels}
    rows = []

    for k in ks:
        candidates = []
        hist = [0] * 7
        pair_counts = {pair: 0 for pair in pair_labels}
        pvals = []
        for c in range(3, 3004, 6):
            p = (1 << k) - c
            if not is_prime(p):
                continue
            assert p % 6 == 1
            total_prime_p += 1
            pvals.append(p)
            xy = cornacchia_p_x2_3y2(p)
            if xy is None:
                raise RuntimeError(f"Cornacchia failed at p={p}")
            x, y = xy
            assert x * x + 3 * y * y == p
            A, B = convert_to_A27B2(p, x, y)
            assert A * A + 27 * B * B == 4 * p and A % 3 == 1
            traces = six_traces(p, A, B)
            assert len(traces) == 6
            flags = []
            for t in traces:
                N = p + 1 - t
                assert N > 0
                total_trace_orders += 1
                pr = is_prime(N)
                if pr:
                    total_prime_trace += 1
                flags.append(pr)
            m = sum(flags)
            hist[m] += 1
            candidates.append((p, m, flags))
            for i, j in combinations(range(6), 2):
                if flags[i] and flags[j]:
                    pair_counts[f"{i}_{j}"] += 1

        N = len(candidates)
        mean_m = sum(m for _, m, _ in candidates) / N
        var_m = sum((m - mean_m) ** 2 for _, m, _ in candidates) / N
        # Varying-p binomial model: average over candidates q=1/ln(p).
        probs_bin_var = [0.0] * 7
        for p, _, _ in candidates:
            q = 1.0 / math.log(p)
            pb = binomial_probs(q)
            for j in range(7):
                probs_bin_var[j] += pb[j] / N
        chi2_var, tv_var = chi2_tv(hist, probs_bin_var)
        # Constant-rate models at window midpoint p0 = 2^k - 1503.
        p0 = (1 << k) - 1503
        q_const = 1.0 / math.log(p0)
        probs_bin_const = binomial_probs(q_const)
        chi2_const, tv_const = chi2_tv(hist, probs_bin_const)
        lam_const = 6.0 / math.log(p0)
        probs_pois = poisson6_probs(lam_const)
        chi2_pois, tv_pois = chi2_tv(hist, probs_pois)
        # Pair expected counts under constant independent q_ct.
        pair_exp_const = N * q_const * q_const
        pair_exp_var = sum(1.0 / (math.log(p) ** 2) for p in pvals)
        pair_obs_total = sum(pair_counts.values())
        pair_pred_total = 15 * pair_exp_const

        pref = f"k{k}"
        out[f"{pref}_prime_p_count"] = N
        for j in range(7):
            out[f"{pref}_hist_{j}"] = hist[j]
        out[f"{pref}_mean_m"] = round(mean_m, 8)
        out[f"{pref}_variance_m"] = round(var_m, 8)
        out[f"{pref}_chi2_binomial_varying"] = round(chi2_var, 6)
        out[f"{pref}_tv_binomial_varying"] = round(tv_var, 8)
        out[f"{pref}_chi2_binomial_constant"] = round(chi2_const, 6)
        out[f"{pref}_tv_binomial_constant"] = round(tv_const, 8)
        out[f"{pref}_chi2_poisson_constant"] = round(chi2_pois, 6)
        out[f"{pref}_tv_poisson_constant"] = round(tv_pois, 8)
        out[f"{pref}_pair_obs_total"] = pair_obs_total
        out[f"{pref}_pair_pred_constant_total"] = round(pair_pred_total, 6)
        out[f"{pref}_pair_pred_varying_total"] = round(15 * pair_exp_var, 6)
        for pair in pair_labels:
            out[f"{pref}_pair_{pair}"] = pair_counts[pair]
            agg_pairs[pair] += pair_counts[pair]
            all_pair_pred[pair] += pair_exp_const

        for j in range(7):
            agg_hist[j] += hist[j]
        agg_bin_chi2 += chi2_var
        agg_pois_chi2 += chi2_pois
        total_candidates += N
        rows.append({
            "k": k, "N": N, "hist": hist, "mean": mean_m, "var": var_m,
            "chi2_var": chi2_var, "tv_var": tv_var,
            "chi2_const": chi2_const, "tv_const": tv_const,
            "chi2_pois": chi2_pois, "tv_pois": tv_pois,
            "pair_obs": pair_obs_total, "pair_pred": pair_pred_total,
        })

    # Aggregate histogram/statistics.
    Ntot = sum(agg_hist)
    mean_agg = sum(j * agg_hist[j] for j in range(7)) / Ntot
    var_agg = sum(((j - mean_agg) ** 2) * agg_hist[j]
                  for j in range(7)) / Ntot
    out["total_prime_p"] = total_prime_p
    out["total_trace_orders_tested"] = total_trace_orders
    out["total_prime_trace_orders"] = total_prime_trace
    out["total_orders_with_prime"] = total_prime_trace
    out["aggregate_hist_0"] = agg_hist[0]
    for j in range(1, 7):
        out[f"aggregate_hist_{j}"] = agg_hist[j]
    out["aggregate_mean_m"] = round(mean_agg, 8)
    out["aggregate_variance_m"] = round(var_agg, 8)
    out["aggregate_chi2_binomial_varying_sum"] = round(agg_bin_chi2, 6)
    out["aggregate_chi2_poisson_sum"] = round(agg_pois_chi2, 6)
    out["total_pair_obs"] = sum(agg_pairs.values())
    out["total_pair_pred_constant"] = round(sum(all_pair_pred.values()), 6)
    for pair in pair_labels:
        out[f"aggregate_pair_{pair}"] = agg_pairs[pair]
        out[f"aggregate_pair_pred_{pair}"] = round(
            all_pair_pred[pair], 6)

    out["ok"] = (
        len(rows) == 15
        and all(sum(r["hist"]) == r["N"] for r in rows)
        and all(sum(agg_pairs.values()) == sum(
            j * (j - 1) // 2 * agg_hist[j] for j in range(7)) for _ in [0])
        and all(isinstance(v, (bool, int, float, str)) for v in out.values())
    )
    print("T-10782 sextic-twist prime indicator census")
    print(" k   N    h0 h1 h2 h3 h4 h5 h6   mean     var    chi2_bin   tv_bin   "
          "chi2_pois  pairs_obs pairs_exp")
    for r in rows:
        print(f"{r['k']:>2} {r['N']:>4} " +
              " ".join(f"{h:>3}" for h in r["hist"]) +
              f" {r['mean']:>6.3f} {r['var']:>7.3f} "
              f"{r['chi2_var']:>9.3f} {r['tv_var']:>8.4f} "
              f"{r['chi2_pois']:>10.3f} {r['pair_obs']:>9} "
              f"{r['pair_pred']:>9.2f}")
    print("Aggregate hist:", agg_hist,
          "mean", round(mean_agg, 6), "var", round(var_agg, 6))
    print("Aggregate pairs:", agg_pairs)
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
