#!/usr/bin/env python3
r"""
T-9753 (D-09): Exact Cayley-graph spectral gap of 16-regular smallest-x
generators vs. random symmetric generators on 4 prime-order curves E(F_p).

Pure Python standard library, deterministic (SEED = 20261226), strictly
unreduced scalar multiplication (NO k %= r), exact Parseval verification on
every Cayley spectrum, arithmetic-progression positive control, and flat
timing-free ECDLP_RESULT_JSON. (Makes no o(sqrt(r)) general ECDLP claim.)
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 20261226
ROBUST_SEED = 20261227
T_PRIMARY = 30
T_ROBUST = 200

CURVES = [
    ("E1", 4001, 1, 27, 4019),
    ("E2", 8009, 1, 77, 7919),
    ("E3", 12007, 1, 28, 12043),
    ("E4", 16001, 1, 26, 15859),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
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


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add (NO k %= r)."""
    assert k >= 0
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def exact_point_count_and_smallest_x(p: int, a: int, b: int, k_small: int = 8):
    """Exact brute-force count |E(F_p)| and the k_small smallest-x points (y in [0, (p-1)//2])."""
    count = 1  # point at infinity O
    half_p = (p - 1) // 2
    smallest = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            count += 1
            if len(smallest) < k_small:
                smallest.append((x, 0))
        else:
            leg = pow(rhs, (p - 1) // 2, p)
            if leg == 1:
                count += 2
                if len(smallest) < k_small:
                    y = sqrt_mod(rhs, p)
                    assert y is not None
                    if y > half_p:
                        y = p - y
                    smallest.append((x, y))
    return count, smallest


def exact_mu_and_parseval(ds, r: int, cos_tab):
    """
    Compute exact mu(S) = max_{1 <= t <= r - 1} |(1/8) * sum_{j=1}^8 cos(2*pi*t*d_j/r)|
    and exact Parseval sum sum_{t=0}^{r-1} lambda_t^2 (must equal r/16 when +-d_j are distinct).
    Uses exact symmetry cos(2*pi*(r-t)*d/r) = cos(2*pi*t*d/r) over t = 1..(r-1)//2.
    """
    d0, d1, d2, d3, d4, d5, d6, d7 = ds
    a0 = a1 = a2 = a3 = a4 = a5 = a6 = a7 = 0
    half_r = (r - 1) // 2
    max_abs = 0.0
    argmax_t = 0
    sum_sq_half = 0.0
    ct = cos_tab
    for t in range(1, half_r + 1):
        a0 += d0
        if a0 >= r:
            a0 -= r
        a1 += d1
        if a1 >= r:
            a1 -= r
        a2 += d2
        if a2 >= r:
            a2 -= r
        a3 += d3
        if a3 >= r:
            a3 -= r
        a4 += d4
        if a4 >= r:
            a4 -= r
        a5 += d5
        if a5 >= r:
            a5 -= r
        a6 += d6
        if a6 >= r:
            a6 -= r
        a7 += d7
        if a7 >= r:
            a7 -= r
        val = 0.125 * (ct[a0] + ct[a1] + ct[a2] + ct[a3] + ct[a4] + ct[a5] + ct[a6] + ct[a7])
        av = -val if val < 0.0 else val
        if av > max_abs:
            max_abs = av
            argmax_t = t
        sum_sq_half += val * val
    # Full Parseval sum: t=0 contributes 1.0^2 = 1.0; t and r-t contribute identically
    parseval_sum = 1.0 + 2.0 * sum_sq_half
    parseval_err = abs(parseval_sum - r / 16.0)
    return max_abs, argmax_t, parseval_err


def main():
    t0 = time.perf_counter()
    rng_primary = random.Random(SEED)
    rng_robust = random.Random(ROBUST_SEED)

    violations = 0
    parseval_checks = 0
    max_parseval_err = 0.0
    dlog_checks = 0
    curves_z_ge_3 = 0
    curves_z_ge_3_robust = 0

    result = {
        "seed": SEED,
        "robust_seed": ROBUST_SEED,
        "t_primary": T_PRIMARY,
        "t_robust": T_ROBUST,
        "curves_tested": len(CURVES),
    }

    print("=== T-9753: 16-Regular Cayley Spectral Gap (Smallest-x vs Random Generators) ===")
    for cname, p, a, b, r in CURVES:
        # 1. Certify prime-order non-anomalous curve
        disc = (4 * a * a * a + 27 * b * b) % p
        if not (is_prime(p) and is_prime(r) and r != p and disc != 0):
            violations += 1
            raise RuntimeError(f"Curve parameter failure on {cname}")

        cnt, smallest = exact_point_count_and_smallest_x(p, a, b, 8)
        if cnt != r or len(smallest) != 8:
            violations += 1
            raise RuntimeError(f"Point count mismatch on {cname}: got {cnt}, expected {r}")

        P = smallest[0]
        if ec_mul_unreduced(r, P, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, P, a, p) != (P[0], (-P[1]) % p):
            violations += 1

        # Build complete discrete-log table k*P -> k for k = 1..r-1
        dlog = {}
        cur = P
        for k in range(1, r):
            dlog[cur] = k
            cur = ec_add(cur, P, a, p)
        if cur is not None or len(dlog) != r - 1:
            violations += 1
            raise RuntimeError(f"Discrete-log table incomplete on {cname}")

        # 2. Extract discrete logs d_1..d_8 of Q_1..Q_8 and certify [d_j]P == Q_j unreduced
        ds = [dlog[Q] for Q in smallest]
        for Q, dj in zip(smallest, ds):
            if ec_mul_unreduced(dj, P, a, p) != Q:
                violations += 1
            dlog_checks += 1
        # Verify the 16 symmetric generators +-d_j are pairwise distinct mod r
        sym16 = set()
        for dj in ds:
            sym16.add(dj % r)
            sym16.add((-dj) % r)
        if len(sym16) != 16:
            violations += 1

        # Precompute exact cosine table for this prime order r
        two_pi_over_r = 2.0 * math.pi / r
        cos_tab = [math.cos(two_pi_over_r * u) for u in range(r)]

        # 3. Exact mu(S_I) and spectral gap for smallest-x generators
        mu_si, argmax_t, perr = exact_mu_and_parseval(ds, r, cos_tab)
        parseval_checks += 1
        max_parseval_err = max(max_parseval_err, perr)
        if perr > 1e-8:
            violations += 1
        gap_si = 1.0 - mu_si

        # Positive control: arithmetic progression {1, 2, 3, 4, 5, 6, 7, 8}
        mu_ap, _, perr_ap = exact_mu_and_parseval((1, 2, 3, 4, 5, 6, 7, 8), r, cos_tab)
        parseval_checks += 1
        max_parseval_err = max(max_parseval_err, perr_ap)
        if perr_ap > 1e-8:
            violations += 1

        # 4. Primary baseline: T = 30 random 8-tuples from {1..(r-1)//2} (SEED = 20261226)
        half_r = (r - 1) // 2
        pop = range(1, half_r + 1)
        rand_mus = []
        for _ in range(T_PRIMARY):
            tup = rng_primary.sample(pop, 8)
            mu_t, _, perr_t = exact_mu_and_parseval(tup, r, cos_tab)
            parseval_checks += 1
            max_parseval_err = max(max_parseval_err, perr_t)
            if perr_t > 1e-8:
                violations += 1
            rand_mus.append(mu_t)

        mean_mu = statistics.mean(rand_mus)
        sd_mu = statistics.stdev(rand_mus)
        z_i = (mu_si - mean_mu) / sd_mu
        z_ap = (mu_ap - mean_mu) / sd_mu
        if z_i >= 3.0:
            curves_z_ge_3 += 1

        # High-power robustness baseline: T = 200 random 8-tuples (ROBUST_SEED = 20261227)
        rob_mus = []
        for _ in range(T_ROBUST):
            tup = rng_robust.sample(pop, 8)
            mu_t, _, perr_t = exact_mu_and_parseval(tup, r, cos_tab)
            parseval_checks += 1
            max_parseval_err = max(max_parseval_err, perr_t)
            if perr_t > 1e-8:
                violations += 1
            rob_mus.append(mu_t)
        mean_rob = statistics.mean(rob_mus)
        sd_rob = statistics.stdev(rob_mus)
        z_rob = (mu_si - mean_rob) / sd_rob
        emp_p_rob = (1 + sum(1 for x in rob_mus if x >= mu_si)) / (T_ROBUST + 1)
        if z_rob >= 3.0:
            curves_z_ge_3_robust += 1

        print(
            f"{cname} (p={p}, b={b}, r={r}, P={P}): d={ds}\n"
            f"  mu(S_I)={mu_si:.6f} (gap={gap_si:.6f}, t*={argmax_t}) | "
            f"T=30 rand: mean={mean_mu:.6f}, sd={sd_mu:.6f}, z={z_i:+.4f} | "
            f"T=200 rand: mean={mean_rob:.6f}, sd={sd_rob:.6f}, z={z_rob:+.4f}, emp_p={emp_p_rob:.4f} | "
            f"AP ctrl mu={mu_ap:.6f} (z={z_ap:+.1f})"
        )

        result[f"{cname}_p"] = p
        result[f"{cname}_b"] = b
        result[f"{cname}_r"] = r
        result[f"{cname}_P_x"] = P[0]
        result[f"{cname}_P_y"] = P[1]
        result[f"{cname}_dlogs"] = ",".join(str(x) for x in ds)
        result[f"{cname}_xs"] = ",".join(str(pt[0]) for pt in smallest)
        result[f"{cname}_mu_si"] = round(mu_si, 6)
        result[f"{cname}_gap_si"] = round(gap_si, 6)
        result[f"{cname}_argmax_t"] = argmax_t
        result[f"{cname}_rand_mean"] = round(mean_mu, 6)
        result[f"{cname}_rand_sd"] = round(sd_mu, 6)
        result[f"{cname}_z"] = round(z_i, 4)
        result[f"{cname}_rob_mean"] = round(mean_rob, 6)
        result[f"{cname}_rob_sd"] = round(sd_rob, 6)
        result[f"{cname}_rob_z"] = round(z_rob, 4)
        result[f"{cname}_rob_emp_p"] = round(emp_p_rob, 4)
        result[f"{cname}_ap_mu"] = round(mu_ap, 6)
        result[f"{cname}_ap_z"] = round(z_ap, 2)

    confirmed = (curves_z_ge_3 >= 3)
    verdict = "CONFIRMED" if confirmed else "REFUTED"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9753_cayley_gap] elapsed={elapsed:.3f}s\n")
    print(
        f"\nSummary: curves_z_ge_3={curves_z_ge_3}/4 (robust T=200: {curves_z_ge_3_robust}/4), "
        f"verdict={verdict}, parseval_checks={parseval_checks}, max_parseval_err={max_parseval_err:.2e}, "
        f"dlog_checks={dlog_checks}, violations={violations}"
    )

    result.update({
        "ok": violations == 0,
        "curves_z_ge_3": curves_z_ge_3,
        "curves_z_ge_3_robust": curves_z_ge_3_robust,
        "hypothesis_confirmed": confirmed,
        "verdict": verdict,
        "parseval_checks": parseval_checks,
        "dlog_checks": dlog_checks,
        "violations": violations,
    })
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()
