#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9057:
Pollard rho collision-step Rayleigh survival exp(-t^2/(2r)) KS-test (N = 400 trials on r ~ 2^16).

Curve: E/F_65521 : y^2 = x^3 + 17 (prime order r = 65353 in [40000, 80000]).
Certified via exact O(p) Legendre summation, primality tests on p and r (r != p),
and strictly unreduced [r]P = O and [r-1]P = -P.

Runs N = 400 independent seeded 16-partition Teske R-adding Pollard rho trials
(recording exact first-collision step count T via hash table and verifying [k_rec]P == Q
on every non-trivial collision). Computes exact one-sample Kolmogorov-Smirnov statistic
D_400 = sup_t |F_hat_400(t) - (1 - exp(-t^2/(2r)))| and compares empirical mean, median,
and 90th percentile against Rayleigh theory.

Emits flat timing-free scalar ECDLP_RESULT_JSON on stdout; raw wall-clock on stderr.
"""

import json
import math
import random
import sys
import time

SEED = 9057
P = 65521
A_CURVE = 0
B_CURVE = 17
R_EXPECTED = 65353
R_PARTITIONS = 16
N_TRIALS = 400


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


def inv_mod(a, mod):
    a %= mod
    if a == 0:
        raise ZeroDivisionError("Zero inverse")
    return pow(a, mod - 2, mod)


def sqrt_mod(a, p):
    """Tonelli-Shanks deterministic square root mod odd prime p."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return min(r, p - r)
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
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return min(r, p - r)


def ec_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B_CURVE)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(pt1, pt2):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * inv_mod(2 * y1, P)) % P
    else:
        lam = ((y2 - y1) * inv_mod(x2 - x1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, pt):
    """Unreduced double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def exact_curve_order(p, b):
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def find_generator(p, b):
    for x in range(1, p):
        rhs = (x * x * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("No affine point found")


def rayleigh_cdf(t, r):
    return 1.0 - math.exp(-(t * t) / (2.0 * r))


def ks_pvalue_asymptotic(d_stat, n):
    """Exact Kolmogorov survival function 2 * sum_{k=1}^inf (-1)^(k-1) exp(-2 k^2 z^2)
    with Stephens continuity-corrected z = (sqrt(n) + 0.12 + 0.11/sqrt(n)) * D_n.
    """
    sn = math.sqrt(n)
    z = (sn + 0.12 + 0.11 / sn) * d_stat
    if z <= 0.0:
        return 1.0
    acc = 0.0
    for k in range(1, 100):
        term = math.exp(-2.0 * k * k * z * z)
        if k % 2 == 1:
            acc += term
        else:
            acc -= term
        if term < 1e-15:
            break
    return max(0.0, min(1.0, 2.0 * acc))


def quantile_linear(sorted_vals, q):
    """Standard linear-interpolated quantile (NumPy/R type-7) on sorted list."""
    n = len(sorted_vals)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    frac = pos - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Curve & generator certification
    p_prime = is_prime(P)
    r_count = exact_curve_order(P, B_CURVE)
    r_prime = is_prime(r_count)
    in_range = (40000 <= r_count <= 80000) and (r_count == R_EXPECTED) and (r_count != P)
    G = find_generator(P, B_CURVE)
    g_on = ec_on_curve(G)
    g_order_ok = (ec_mul(r_count, G) is None) and (ec_mul(r_count - 1, G) == ec_neg(G))
    curve_ok = p_prime and r_prime and in_range and g_on and g_order_ok
    if not curve_ok:
        violations += 1

    r = r_count
    rng = random.Random(SEED)

    # 2. Run 400 independent seeded 16-partition Teske R-adding Pollard rho trials
    steps_list = []
    nontrivial_collisions = 0
    trivial_collisions = 0
    verified_recoveries = 0

    for _ in range(N_TRIALS):
        k_true = rng.randint(1, r - 1)
        Q = ec_mul(k_true, G)

        # Independent 16-branch Teske adding table M_j = u_j * G + v_j * Q
        us = []
        vs = []
        Ms = []
        for _j in range(R_PARTITIONS):
            while True:
                uj = rng.randint(1, r - 1)
                vj = rng.randint(1, r - 1)
                Mj = ec_add(ec_mul(uj, G), ec_mul(vj, Q))
                if Mj is not None:
                    us.append(uj)
                    vs.append(vj)
                    Ms.append(Mj)
                    break

        # Random starting state X_0 = a_0 * G + b_0 * Q
        a = rng.randint(1, r - 1)
        b = rng.randint(1, r - 1)
        X = ec_add(ec_mul(a, G), ec_mul(b, Q))
        seen = {X: (0, a, b)}
        step = 0
        while True:
            idx = 0 if X is None else (X[0] & 15)
            X = ec_add(X, Ms[idx])
            a = (a + us[idx]) % r
            b = (b + vs[idx]) % r
            step += 1
            if X in seen:
                _t_prev, a_prev, b_prev = seen[X]
                steps_list.append(step)
                db = (b - b_prev) % r
                if db != 0:
                    nontrivial_collisions += 1
                    k_rec = ((a_prev - a) * inv_mod(db, r)) % r
                    if k_rec == k_true and ec_mul(k_rec, G) == Q:
                        verified_recoveries += 1
                    else:
                        violations += 1
                else:
                    trivial_collisions += 1
                break
            seen[X] = (step, a, b)

    # 3. Exact one-sample KS statistic D_400 against Rayleigh CDF F(t) = 1 - exp(-t^2 / (2r))
    steps_sorted = sorted(steps_list)
    n = len(steps_sorted)
    d_plus = 0.0
    d_minus = 0.0
    d_max = 0.0
    t_at_dmax = 0
    for i, t_val in enumerate(steps_sorted, start=1):
        ft = rayleigh_cdf(t_val, r)
        dp = (i / n) - ft
        dm = ft - ((i - 1) / n)
        if dp > d_plus:
            d_plus = dp
        if dm > d_minus:
            d_minus = dm
        local_max = dp if dp >= dm else dm
        if local_max > d_max:
            d_max = local_max
            t_at_dmax = t_val

    ks_p = ks_pvalue_asymptotic(d_max, n)

    # 4. Empirical vs theoretical Rayleigh summary statistics
    theo_mean = math.sqrt(math.pi * r / 2.0)
    theo_median = math.sqrt(2.0 * r * math.log(2.0))
    theo_p90 = math.sqrt(2.0 * r * math.log(10.0))
    theo_std = math.sqrt((2.0 - math.pi / 2.0) * r)

    emp_mean = sum(steps_sorted) / float(n)
    emp_var = sum((t - emp_mean) ** 2 for t in steps_sorted) / float(n - 1)
    emp_std = math.sqrt(emp_var)
    emp_median = quantile_linear(steps_sorted, 0.50)
    emp_p90 = quantile_linear(steps_sorted, 0.90)
    emp_p90_order_stat = float(steps_sorted[int(math.ceil(0.90 * n)) - 1])

    mean_ratio = emp_mean / theo_mean
    median_ratio = emp_median / theo_median
    p90_ratio = emp_p90 / theo_p90
    p90_os_ratio = emp_p90_order_stat / theo_p90

    # Also check survival probabilities S(t) = exp(-t^2/(2r)) at 0.5, 1.0, 1.5, 2.0 * sqrt(r)
    surv_checks = {}
    sqrt_r = math.sqrt(r)
    for mult_label, mult in (("0p5", 0.5), ("1p0", 1.0), ("1p5", 1.5), ("2p0", 2.0)):
        thresh = mult * sqrt_r
        emp_surv = sum(1 for t in steps_sorted if t > thresh) / float(n)
        theo_surv = math.exp(-(mult * mult) / 2.0)
        surv_checks[mult_label] = (round(emp_surv, 6), round(theo_surv, 6))

    ks_ok = d_max < 0.085
    mean_ok = 0.93 <= mean_ratio <= 1.07
    p90_ok = 0.90 <= p90_ratio <= 1.10
    p90_os_ok = 0.90 <= p90_os_ratio <= 1.10
    recoveries_ok = verified_recoveries == nontrivial_collisions

    hypothesis_ok = (violations == 0 and curve_ok and recoveries_ok and ks_ok and mean_ok and p90_ok)

    res = {
        "task": "T-9057",
        "seed": SEED,
        "p": P,
        "b": B_CURVE,
        "r": r,
        "g_x": G[0],
        "g_y": G[1],
        "curve_certified": curve_ok,
        "r_partitions": R_PARTITIONS,
        "n_trials": N_TRIALS,
        "nontrivial_collisions": nontrivial_collisions,
        "trivial_collisions": trivial_collisions,
        "verified_recoveries": verified_recoveries,
        "min_steps": steps_sorted[0],
        "max_steps": steps_sorted[-1],
        "ks_d400": round(d_max, 6),
        "ks_d_plus": round(d_plus, 6),
        "ks_d_minus": round(d_minus, 6),
        "ks_t_at_dmax": t_at_dmax,
        "ks_p_value": round(ks_p, 6),
        "ks_lt_0p085": ks_ok,
        "emp_mean": round(emp_mean, 4),
        "theo_mean": round(theo_mean, 4),
        "mean_ratio": round(mean_ratio, 6),
        "mean_in_band": mean_ok,
        "emp_std": round(emp_std, 4),
        "theo_std": round(theo_std, 4),
        "emp_median": round(emp_median, 4),
        "theo_median": round(theo_median, 4),
        "median_ratio": round(median_ratio, 6),
        "emp_p90": round(emp_p90, 4),
        "emp_p90_order_stat": round(emp_p90_order_stat, 4),
        "theo_p90": round(theo_p90, 4),
        "p90_ratio": round(p90_ratio, 6),
        "p90_os_ratio": round(p90_os_ratio, 6),
        "p90_in_band": p90_ok,
        "p90_os_in_band": p90_os_ok,
        "surv_0p5_emp": surv_checks["0p5"][0],
        "surv_0p5_theo": surv_checks["0p5"][1],
        "surv_1p0_emp": surv_checks["1p0"][0],
        "surv_1p0_theo": surv_checks["1p0"][1],
        "surv_1p5_emp": surv_checks["1p5"][0],
        "surv_1p5_theo": surv_checks["1p5"][1],
        "surv_2p0_emp": surv_checks["2p0"][0],
        "surv_2p0_theo": surv_checks["2p0"][1],
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "violations": violations,
    }

    assert violations == 0, f"Found {violations} violations"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(
        f"[timing] verify_t9057.py elapsed={elapsed:.3f}s "
        f"D_400={d_max:.6f} (p={ks_p:.4f}) mean_ratio={mean_ratio:.4f} "
        f"median_ratio={median_ratio:.4f} p90_ratio={p90_ratio:.4f} "
        f"verdict={res['hypothesis_verdict']}\n"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
