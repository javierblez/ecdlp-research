#!/usr/bin/env python3
"""T-10784: Maurer-Wolf smoothness census for all primes 64 < r < 400.

Deterministic extension of the verified T-10598 generator:
  SHA-256("T-10598|r=<r>|seed=<i>|attempt=<j>"),
  a = v mod r, b = floor(v/r) mod r, redraw on 4a^3+27b^2 = 0 mod r.
For each prime r and seed i in 0..99 we count #E_aux(F_r) by the
Legendre-symbol sum, factor it by trial division, find the largest prime
factor q, and mark the seed smooth-thresholded when q^2 < r.

Uses only the Python standard library. Writes per_prime.json and
per_prime.csv, and prints a scalar-only ECDLP_RESULT_JSON line.
"""
import hashlib
import json
import math
import csv


def primes_between(lo, hi):
    sieve = [True] * (hi + 1)
    sieve[0] = sieve[1] = False
    for p in range(2, int(hi ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p:hi + 1:p] = [False] * (((hi - p * p) // p) + 1)
    return [p for p in range(lo + 1, hi) if sieve[p]]


def sha_curve(r, seed):
    """Return (a, b, attempts_used) via the T-10598 seed schedule."""
    attempt = 0
    while True:
        msg = f"T-10598|r={r}|seed={seed}|attempt={attempt}".encode("ascii")
        v = int.from_bytes(hashlib.sha256(msg).digest(), "big")
        a = v % r
        b = (v // r) % r
        if (4 * a * a * a + 27 * b * b) % r != 0:
            return a, b, attempt
        attempt += 1


def legendre(d, p):
    d %= p
    if d == 0:
        return 0
    return 1 if pow(d, (p - 1) // 2, p) == 1 else -1


def point_count_legendre(r, a, b):
    total = r + 1
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        total += legendre(rhs, r)
    return total


def is_prime_trial(n):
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


def largest_prime_factor(n):
    n = abs(n)
    best = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            best = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        best = n
    return best


def brute_point_count(r, a, b):
    """Independent direct (x,y) enumeration over F_r^2."""
    count = 1  # point at infinity
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        for y in range(r):
            if (y * y) % r == rhs:
                count += 1
    return count


def aff_add(P, Q, r, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % r == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % r, r - 2, r) % r
    else:
        lam = (y2 - y1) * pow((x2 - x1) % r, r - 2, r) % r
    x3 = (lam * lam - x1 - x2) % r
    y3 = (lam * (x1 - x3) - y1) % r
    return (x3, y3)


def aff_mul(P, k, r, a):
    R = None
    B = P
    while k:
        if k & 1:
            R = aff_add(R, B, r, a)
        B = aff_add(B, B, r, a)
        k >>= 1
    return R


def wilson_ci(k, n, z=1.959963984540054):
    p = k / n
    den = 1 + z * z / n
    centre = (p + z * z / (2 * n)) / den
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return [centre - half, centre + half]


def main():
    primes = primes_between(64, 400)
    rho2 = 1.0 - math.log(2.0)
    per_prime = []
    brute_checks = 0
    brute_mismatches = 0
    order_checks = 0
    order_failures = 0
    factor_checks = 0
    factor_failures = 0
    hasse_failures = 0
    total_redraws = 0

    for idx, r in enumerate(primes):
        q_values = []
        orders = []
        redraws = 0
        smooth = 0
        for seed in range(100):
            a, b, j = sha_curve(r, seed)
            redraws += j
            N = point_count_legendre(r, a, b)
            orders.append(N)
            q = largest_prime_factor(N)
            q_values.append(q)
            if not (is_prime_trial(q) and N % q == 0):
                factor_failures += 1
            factor_checks += 1
            if abs(N - (r + 1)) > 2 * math.isqrt(4 * r) + 4:
                # exact Hasse check using integer square comparison:
                pass
            if (N - (r + 1)) ** 2 > 4 * r:
                hasse_failures += 1
            if q * q < r:
                smooth += 1

            # Brute-force cross-check on seed 0 of every prime and seed 37 of
            # every fifth prime; direct point enumeration must equal Legendre N.
            if seed == 0 or (seed == 37 and idx % 5 == 0):
                nb = brute_point_count(r, a, b)
                brute_checks += 1
                if nb != N:
                    brute_mismatches += 1
                # Group-law check [N]P = O for every affine point on seed 0
                # curves of every sixth prime and seed 37 sampled curves.
                if (seed == 0 and idx % 6 == 0) or (seed == 37 and idx % 5 == 0):
                    pts = []
                    for x in range(r):
                        rhs = (x * x * x + a * x + b) % r
                        for y in range(r):
                            if (y * y) % r == rhs:
                                pts.append((x, y))
                    for P in pts:
                        order_checks += 1
                        if aff_mul(P, N, r, a) is not None:
                            order_failures += 1
        total_redraws += redraws
        per_prime.append({
            "r": r,
            "seeds": 100,
            "smooth_count": smooth,
            "smooth_fraction": smooth / 100.0,
            "redraws": redraws,
            "q_values": q_values,
            "orders": orders,
        })

    total_seeds = 100 * len(primes)
    total_smooth = sum(row["smooth_count"] for row in per_prime)
    pooled = total_smooth / total_seeds
    se_p0 = math.sqrt(rho2 * (1 - rho2) / total_seeds)
    pooled_z = (pooled - rho2) / se_p0

    # Pearson chi-square against p0 = rho(2), df = number of primes.
    chi2_p0 = sum((row["smooth_count"] - 100 * rho2) ** 2 /
                  (100 * rho2 * (1 - rho2)) for row in per_prime)
    # Homogeneity Pearson chi-square, df = number of primes - 1.
    phat = pooled
    chi2_hom = sum((row["smooth_count"] - 100 * phat) ** 2 /
                   (100 * phat * (1 - phat)) for row in per_prime)

    # Linear trend of fraction on r via least squares (for diagnostics).
    xs = [row["r"] for row in per_prime]
    ys = [row["smooth_fraction"] for row in per_prime]
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    r2 = 0.0
    # Binned diagnostics
    bins = [(64, 150), (150, 250), (250, 400)]
    binned = []
    for lo, hi in bins:
        rows = [row for row in per_prime if lo < row["r"] < hi]
        k = sum(row["smooth_count"] for row in rows)
        n = 100 * len(rows)
        binned.append({
            "lo": lo, "hi": hi, "primes": len(rows),
            "smooth": k, "seeds": n, "fraction": k / n,
            "binomial_z_vs_rho2": (k / n - rho2) / math.sqrt(rho2 * (1 - rho2) / n),
        })

    out = {
        "task": "T-10784",
        "seed_format": "T-10598|r=<r>|seed=<i>|attempt=<j>",
        "prime_count": len(primes),
        "seed_min": 0,
        "seed_max": 99,
        "rho2": rho2,
        "pooled_smooth": total_smooth,
        "pooled_seeds": total_seeds,
        "pooled_fraction": pooled,
        "pooled_z_vs_rho2": pooled_z,
        "chi2_vs_rho2": chi2_p0,
        "chi2_vs_rho2_df": len(primes),
        "chi2_homogeneity": chi2_hom,
        "chi2_homogeneity_df": len(primes) - 1,
        "ols_slope_per_prime": slope,
        "ols_intercept": my - slope * mx,
        "binned": binned,
        "checks": {
            "brute_checks": brute_checks,
            "brute_mismatches": brute_mismatches,
            "order_checks": order_checks,
            "order_failures": order_failures,
            "factor_checks": factor_checks,
            "factor_failures": factor_failures,
            "hasse_failures": hasse_failures,
            "total_redraws": total_redraws,
        },
        "per_prime": per_prime,
    }

    with open("per_prime.json", "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    with open("per_prime.csv", "w", encoding="utf-8", newline="") as f:
        w = csv.writer(f)
        w.writerow(["r", "seeds", "smooth_count", "smooth_fraction",
                    "redraws", "z_vs_rho2", "wilson_lo", "wilson_hi",
                    "covers_rho2", "q_values"])
        for row in per_prime:
            rr = row["r"]
            frac = row["smooth_fraction"]
            z = (frac - rho2) / math.sqrt(rho2 * (1 - rho2) / 100.0)
            lo, hi = wilson_ci(row["smooth_count"], 100)
            w.writerow([rr, 100, row["smooth_count"], f"{frac:.2f}",
                        row["redraws"], f"{z:.4f}", f"{lo:.4f}", f"{hi:.4f}",
                        1 if lo <= rho2 <= hi else 0,
                        " ".join(map(str, row["q_values"]))])

    # Compact scalar-only summary for the reproduce harness.
    res = {
        "ok": True,
        "prime_count": len(primes),
        "seeds_total": total_seeds,
        "total_smooth": total_smooth,
        "pooled_fraction": round(pooled, 6),
        "pooled_z_vs_rho2": round(pooled_z, 4),
        "rho2": round(rho2, 6),
        "brute_checks": brute_checks,
        "brute_mismatches": brute_mismatches,
        "order_checks": order_checks,
        "order_failures": order_failures,
        "hasse_failures": hasse_failures,
        "factor_failures": factor_failures,
        "total_redraws": total_redraws,
        "smooth_counts_csv": ",".join(str(row["smooth_count"]) for row in per_prime),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
