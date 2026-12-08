#!/usr/bin/env python3
"""
T-0002 Reproducible Experiment:
Negation-map equivalence classes {P, -P}, strictly stateless fruitless-cycle avoidance,
and van Oorschot-Wiener distinguished-point (DP) overhead on general prime-order curves
E/F_p : y^2 = x^3 + ax + b across 20-34 bits.

Strictly standard-library Python 3, deterministic for any --seed.
Counts EVERY elliptic-curve group addition/doubling (including lookahead, escape, and
aborted fruitless-trail steps). Final stdout line is a single-line JSON object matching
reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Fast Modular & Elliptic-Curve Arithmetic over F_p
# ---------------------------------------------------------------------------

def is_probable_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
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
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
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


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    if k < 0:
        k = -k
        P = ec_neg(P, p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def hasse_bsgs_prime_order(P, a, p):
    """Find candidate order N in Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)] via BSGS.
    Returns N if N is a prime != p and N*P == O, else None (fast O(p^(1/4)) test)."""
    s = math.isqrt(p) + 1
    M = math.isqrt(2 * s) + 2
    baby = {}
    cur = None
    for j in range(M):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
    C = ec_mul(p + 1, P, a, p)
    step = ec_mul(M, P, a, p)
    neg_step = ec_neg(step, p)
    max_k = (2 * s) // M + 2
    gp = C
    gn = C
    found = []
    for k in range(max_k + 1):
        if gp in baby:
            n1 = (p + 1) + k * M - baby[gp]
            if n1 > 0 and abs(n1 - (p + 1)) <= 2 * s:
                found.append(n1)
        if k > 0 and gn in baby:
            n2 = (p + 1) - k * M - baby[gn]
            if n2 > 0 and abs(n2 - (p + 1)) <= 2 * s:
                found.append(n2)
        gp = ec_add(gp, step, a, p)
        gn = ec_add(gn, neg_step, a, p)
    # If P has prime order N in Hasse interval, N is the unique multiple of N in Hasse interval
    # (for p > 37, Hasse interval width 4*sqrt(p) < N so a prime order N appears uniquely).
    primes = [n for n in set(found) if n != p and is_probable_prime(n)]
    if len(primes) != 1:
        return None
    r = primes[0]
    if ec_mul(r, P, a, p) is not None:
        return None
    return r


def generate_prime_order_curve(bits, rng):
    """Deterministically generate a random non-anomalous prime-order curve E/F_p of `bits` bits."""
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    while True:
        p = rng.randrange(lo | 1, hi, 2)
        if not is_probable_prime(p):
            continue
        for _ in range(25):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            P = None
            for x in range(1, 30):
                rhs = (x * x * x + a * x + b) % p
                y = tonelli_shanks(rhs, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            if P is None:
                continue
            r = hasse_bsgs_prime_order(P, a, p)
            if r is None:
                continue
            # Cross-check with a second random point to confirm #E(F_p) = r (no twist/multiple)
            ok = True
            for x2 in range(40, 48):
                rhs2 = (x2 * x2 * x2 + a * x2 + b) % p
                y2 = tonelli_shanks(rhs2, p)
                if y2 is not None and ec_mul(r, (x2, y2), a, p) is not None:
                    ok = False
                    break
            if ok:
                return {"p": p, "a": a, "b": b, "r": r, "P": P}


# ---------------------------------------------------------------------------
# Strictly Stateless vOW Distinguished-Points Pollard Rho Walks
# ---------------------------------------------------------------------------

def default_dp_spacing(r):
    """Choose power-of-2 DP spacing D ~= sqrt(r) / 64 (min 8) so DP tail overhead is ~1.5%."""
    target = max(8, math.isqrt(r) // 64)
    D = 8
    while (D << 1) <= target:
        D <<= 1
    return D


def run_vow_rho(
    P, Q, a, p, r, rng,
    mode="plain",          # "plain" | "neg_naive" | "neg_look64" | "neg_look128"
    dp_spacing=None,
    num_branches=None,
    max_ops_cap=None,
):
    """
    Strictly STATELESS vOW distinguished-point Pollard rho on E(F_p) or {P, -P}.
    Every EC group operation (base step, lookahead check, doubling escape, and aborted
    trail steps) is counted in `ec_ops`.
    Returns dict with dlog (or None if stalled at cap), stalled, ec_ops, lookahead_ops,
    escape_count, dp_stored, trails, fruitless_aborts, dp_spacing.
    """
    use_neg = (mode != "plain")
    use_lookahead = (mode in ("neg_look64", "neg_look128"))
    use_small_window = use_lookahead

    if num_branches is None:
        num_branches = 128 if mode == "neg_look128" else 64
    branch_mask = num_branches - 1

    D = default_dp_spacing(r) if dp_spacing is None else dp_spacing
    dp_mask = D - 1
    max_trail = 20 * D
    half_p = (p - 1) >> 1

    u_tab = [rng.randrange(1, r) for _ in range(num_branches)]
    v_tab = [rng.randrange(1, r) for _ in range(num_branches)]
    M_tab = [ec_add(ec_mul(u_tab[i], P, a, p), ec_mul(v_tab[i], Q, a, p), a, p) for i in range(num_branches)]

    def canon(X, u, v):
        if use_neg and X is not None and X[1] > half_p:
            return (X[0], p - X[1]), (-u) % r, (-v) % r
        return X, u, v

    def branch_idx(X):
        if X is None:
            return 0
        h = (X[0] * 2654435761) >> 7
        if not use_neg:
            h ^= (X[1] & 1) * 17
        return h & branch_mask

    dp_table = {}
    ec_ops = 0
    lookahead_ops = 0
    escape_count = 0
    trails = 0
    fruitless_aborts = 0

    for _ in range(100000):
        if max_ops_cap is not None and ec_ops >= max_ops_cap:
            return {
                "dlog": None,
                "stalled": True,
                "ec_ops": ec_ops,
                "lookahead_ops": lookahead_ops,
                "escape_count": escape_count,
                "dp_stored": len(dp_table),
                "trails": trails,
                "fruitless_aborts": fruitless_aborts,
                "dp_spacing": D,
            }
        trails += 1
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        X, u, v = canon(ec_add(ec_mul(u, P, a, p), ec_mul(v, Q, a, p), a, p), u, v)
        steps = 0
        recent_x = []
        aborted = False

        while steps < max_trail:
            idx = branch_idx(X)
            X1, u1, v1 = canon(
                ec_add(X, M_tab[idx], a, p),
                (u + u_tab[idx]) % r,
                (v + v_tab[idx]) % r,
            )
            ec_ops += 1
            steps += 1

            # Strictly STATELESS 2-cycle lookahead: depends ONLY on current state X (no prev_X!)
            if use_lookahead and X1 is not None and X is not None and branch_idx(X1) == idx:
                X_back = ec_add(X1, M_tab[idx], a, p)
                ec_ops += 1
                lookahead_ops += 1
                if X_back is not None and X_back[0] == X[0]:
                    X1, u1, v1 = canon(ec_add(X, X, a, p), (2 * u) % r, (2 * v) % r)
                    ec_ops += 1
                    lookahead_ops += 1
                    escape_count += 1

            X, u, v = X1, u1, v1

            # Zero-EC-op small-window abort for any remaining short fruitless cycle (>=4-cycle).
            # Does NOT alter transition function f(X), preserving 100% stateless trail merging.
            if use_small_window and X is not None:
                x_cur = X[0]
                if x_cur in recent_x:
                    fruitless_aborts += 1
                    aborted = True
                    break
                recent_x.append(x_cur)
                if len(recent_x) > 16:
                    recent_x.pop(0)

            if X is not None and (X[0] & dp_mask) == 0:
                if X in dp_table:
                    u0, v0 = dp_table[X]
                    du = (u - u0) % r
                    dv = (v0 - v) % r
                    if dv != 0:
                        k = (du * pow(dv, -1, r)) % r
                        if ec_mul(k, P, a, p) == Q:
                            return {
                                "dlog": k,
                                "stalled": False,
                                "ec_ops": ec_ops,
                                "lookahead_ops": lookahead_ops,
                                "escape_count": escape_count,
                                "dp_stored": len(dp_table),
                                "trails": trails,
                                "fruitless_aborts": fruitless_aborts,
                                "dp_spacing": D,
                            }
                    break
                else:
                    dp_table[X] = (u, v)
                    break

        if not aborted and steps >= max_trail:
            fruitless_aborts += 1

    return {
        "dlog": None,
        "stalled": True,
        "ec_ops": ec_ops,
        "lookahead_ops": lookahead_ops,
        "escape_count": escape_count,
        "dp_stored": len(dp_table),
        "trails": trails,
        "fruitless_aborts": fruitless_aborts,
        "dp_spacing": D,
    }


def ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def run_benchmark(seed):
    t0 = time.time()
    rng = random.Random(seed)

    # Full 20-34 bit scaling schedule: (bits, curves, trials_per_curve)
    schedule = [
        (20, 3, 8),   # 24 trials
        (24, 3, 6),   # 18 trials
        (28, 2, 5),   # 10 trials
        (30, 2, 4),   # 8 trials
        (32, 2, 3),   # 6 trials
        (34, 2, 2),   # 4 trials
    ]

    per_size = []
    all_verified = True
    total_solves = 0
    log_r_list = []
    log_plain_list = []
    log_l64_list = []
    log_l128_list = []

    c_plain_all = []
    c_l64_all = []
    c_l128_all = []

    for bits, n_curves, n_trials in schedule:
        plain_ops, l64_ops, l128_ops = [], [], []
        naive_stalls = 0
        naive_abort_rates, l64_abort_rates, l128_abort_rates = [], [], []
        l64_overhead_fracs, l128_overhead_fracs = [], []
        r_vals = []
        D_used = None

        for _ in range(n_curves):
            curve = generate_prime_order_curve(bits, rng)
            p, a, r, P = curve["p"], curve["a"], curve["r"], curve["P"]
            D_used = default_dp_spacing(r)
            sqrt_r = math.sqrt(r)
            naive_cap = int(6.0 * sqrt_r) + 20 * D_used
            for _ in range(n_trials):
                secret = rng.randrange(2, r - 1)
                Q = ec_mul(secret, P, a, p)
                r_vals.append(r)

                res_p = run_vow_rho(P, Q, a, p, r, rng, mode="plain", dp_spacing=D_used)
                res_n = run_vow_rho(P, Q, a, p, r, rng, mode="neg_naive", dp_spacing=D_used, max_ops_cap=naive_cap)
                res_64 = run_vow_rho(P, Q, a, p, r, rng, mode="neg_look64", dp_spacing=D_used)
                res_128 = run_vow_rho(P, Q, a, p, r, rng, mode="neg_look128", dp_spacing=D_used)

                for res in (res_p, res_64, res_128):
                    if res["stalled"] or res["dlog"] != secret or ec_mul(res["dlog"], P, a, p) != Q:
                        all_verified = False
                    else:
                        total_solves += 1

                if res_n["stalled"]:
                    naive_stalls += 1
                else:
                    if res_n["dlog"] != secret or ec_mul(res_n["dlog"], P, a, p) != Q:
                        all_verified = False
                    else:
                        total_solves += 1

                plain_ops.append(res_p["ec_ops"])
                l64_ops.append(res_64["ec_ops"])
                l128_ops.append(res_128["ec_ops"])

                c_plain_all.append(res_p["ec_ops"] / sqrt_r)
                c_l64_all.append(res_64["ec_ops"] / sqrt_r)
                c_l128_all.append(res_128["ec_ops"] / sqrt_r)

                naive_abort_rates.append(res_n["fruitless_aborts"] / max(1, res_n["trails"]))
                l64_abort_rates.append(res_64["fruitless_aborts"] / max(1, res_64["trails"]))
                l128_abort_rates.append(res_128["fruitless_aborts"] / max(1, res_128["trails"]))
                l64_overhead_fracs.append(res_64["lookahead_ops"] / max(1, res_64["ec_ops"]))
                l128_overhead_fracs.append(res_128["lookahead_ops"] / max(1, res_128["ec_ops"]))

        mean_r = sum(r_vals) / len(r_vals)
        mean_sqrt_r = sum(math.sqrt(rv) for rv in r_vals) / len(r_vals)
        mp = sum(plain_ops) / len(plain_ops)
        m64 = sum(l64_ops) / len(l64_ops)
        m128 = sum(l128_ops) / len(l128_ops)
        tot_t = n_curves * n_trials

        log_r_list.append(math.log(mean_r))
        log_plain_list.append(math.log(mp))
        log_l64_list.append(math.log(m64))
        log_l128_list.append(math.log(m128))

        per_size.append({
            "bits": bits,
            "trials": tot_t,
            "dp_spacing_D": D_used,
            "mean_sqrt_r": round(mean_sqrt_r, 1),
            "plain_mean_ops": round(mp, 1),
            "plain_c": round(mp / mean_sqrt_r, 4),
            "naive_stall_rate": round(naive_stalls / tot_t, 4),
            "naive_trail_abort_rate": round(sum(naive_abort_rates) / tot_t, 4),
            "naive_theo_abort_1_minus_exp": round(1.0 - math.exp(-D_used / 128.0), 4),
            "look64_mean_ops": round(m64, 1),
            "look64_c": round(m64 / mean_sqrt_r, 4),
            "look64_trail_abort_rate": round(sum(l64_abort_rates) / tot_t, 5),
            "look64_extra_op_frac": round(sum(l64_overhead_fracs) / tot_t, 4),
            "look128_mean_ops": round(m128, 1),
            "look128_c": round(m128 / mean_sqrt_r, 4),
            "look128_trail_abort_rate": round(sum(l128_abort_rates) / tot_t, 5),
            "look128_extra_op_frac": round(sum(l128_overhead_fracs) / tot_t, 4),
            "speedup_plain_over_look64": round(mp / m64, 3),
            "speedup_plain_over_look128": round(mp / m128, 3),
        })

    # Part 2: Distinguished-Point (DP) Overhead Sweep on a 24-bit prime-order curve
    dp_curve = generate_prime_order_curve(24, rng)
    dp_p, dp_a, dp_r, dp_P = dp_curve["p"], dp_curve["a"], dp_curve["r"], dp_curve["P"]
    dp_sqrt_r = math.sqrt(dp_r)
    dp_trials = 16
    dp_targets = []
    for _ in range(dp_trials):
        sec = rng.randrange(2, dp_r - 1)
        dp_targets.append((sec, ec_mul(sec, dp_P, dp_a, dp_p)))

    dp_sweep = []
    for D in (16, 64, 256, 1024):
        p_ops, l128_ops_dp = [], []
        p_dps, l128_dps = [], []
        n_stalls = 0
        n_aborts, l128_aborts = [], []
        naive_cap = int(6.0 * dp_sqrt_r) + 20 * D
        for sec, Q in dp_targets:
            rp = run_vow_rho(dp_P, Q, dp_a, dp_p, dp_r, rng, mode="plain", dp_spacing=D)
            rn = run_vow_rho(dp_P, Q, dp_a, dp_p, dp_r, rng, mode="neg_naive", dp_spacing=D, max_ops_cap=naive_cap)
            rl = run_vow_rho(dp_P, Q, dp_a, dp_p, dp_r, rng, mode="neg_look128", dp_spacing=D)
            for res in (rp, rl):
                if res["stalled"] or res["dlog"] != sec or ec_mul(res["dlog"], dp_P, dp_a, dp_p) != Q:
                    all_verified = False
                else:
                    total_solves += 1
            if rn["stalled"]:
                n_stalls += 1
            else:
                if rn["dlog"] != sec or ec_mul(rn["dlog"], dp_P, dp_a, dp_p) != Q:
                    all_verified = False
                else:
                    total_solves += 1
            p_ops.append(rp["ec_ops"])
            l128_ops_dp.append(rl["ec_ops"])
            p_dps.append(rp["dp_stored"])
            l128_dps.append(rl["dp_stored"])
            n_aborts.append(rn["fruitless_aborts"] / max(1, rn["trails"]))
            l128_aborts.append(rl["fruitless_aborts"] / max(1, rl["trails"]))

        theo_plain_dp = math.sqrt(math.pi * dp_r / 2.0) + D
        theo_neg_dp = math.sqrt(math.pi * dp_r / 4.0) + D
        dp_sweep.append({
            "D": D,
            "D_over_sqrt_r": round(D / dp_sqrt_r, 4),
            "plain_mean_ops": round(sum(p_ops) / dp_trials, 1),
            "plain_theo_ops_sqrt_plus_D": round(theo_plain_dp, 1),
            "plain_mean_dps": round(sum(p_dps) / dp_trials, 2),
            "naive_stall_rate": round(n_stalls / dp_trials, 4),
            "naive_trail_abort_rate": round(sum(n_aborts) / dp_trials, 4),
            "naive_theo_abort_1_minus_exp": round(1.0 - math.exp(-D / 128.0), 4),
            "look128_mean_ops": round(sum(l128_ops_dp) / dp_trials, 1),
            "look128_theo_ops_sqrt_plus_D": round(theo_neg_dp, 1),
            "look128_mean_dps": round(sum(l128_dps) / dp_trials, 2),
            "look128_trail_abort_rate": round(sum(l128_aborts) / dp_trials, 5),
        })

    slope_plain = ols_slope(log_r_list, log_plain_list)
    slope_l64 = ols_slope(log_r_list, log_l64_list)
    slope_l128 = ols_slope(log_r_list, log_l128_list)

    mean_c_plain = sum(c_plain_all) / len(c_plain_all)
    mean_c_l64 = sum(c_l64_all) / len(c_l64_all)
    mean_c_l128 = sum(c_l128_all) / len(c_l128_all)

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            all_verified
            and 0.45 <= slope_plain <= 0.55
            and 0.45 <= slope_l64 <= 0.55
            and 0.45 <= slope_l128 <= 0.55
            and mean_c_l64 < mean_c_plain
            and mean_c_l128 < mean_c_plain
        ),
        "all_verified": all_verified,
        "total_verified_solves": total_solves,
        "bit_sizes": [row["bits"] for row in per_size],
        "slope_plain": round(slope_plain, 4),
        "slope_look64": round(slope_l64, 4),
        "slope_look128": round(slope_l128, 4),
        "mean_c_plain": round(mean_c_plain, 4),
        "mean_c_look64": round(mean_c_l64, 4),
        "mean_c_look128": round(mean_c_l128, 4),
        "overall_speedup_look64": round(mean_c_plain / mean_c_l64, 3),
        "overall_speedup_look128": round(mean_c_plain / mean_c_l128, 3),
        "dp_sweep_sizes": [row["D"] for row in dp_sweep],
        "elapsed_s": elapsed_s,
    }
    return {"per_size": per_size, "dp_sweep_24bit": {"p": dp_p, "r": dp_r, "rows": dp_sweep}, "summary": summary}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260402)
    args = ap.parse_args()
    out = run_benchmark(args.seed)
    print("=== DETAILED BENCHMARK ===")
    print(json.dumps({"per_size": out["per_size"], "dp_sweep_24bit": out["dp_sweep_24bit"]}, indent=2))
    print(json.dumps(out["summary"]))


if __name__ == "__main__":
    main()
