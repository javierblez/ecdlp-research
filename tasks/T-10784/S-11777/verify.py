#!/usr/bin/env python3
"""T-10784 independent verifier.

Re-derives the entire census from scratch without importing census.py:
 - regenerates every curve from the SHA-256 T-10598 seed schedule,
 - counts points using a precomputed quadratic-residue set (different path
   from the Legendre-symbol power sum),
 - refactors every order independently and re-checks primality of q,
 - compares every per-prime count with per_prime.json and per_prime.csv,
 - direct (x,y) enumeration on sampled curves and [N]P = O group-law checks,
 - recomputes pooled/binomial/chi-square statistics against rho(2).
Uses only the Python standard library.
"""
import csv
import hashlib
import json
import math


def prime_list(lo, hi):
    sieve = bytearray(b"\x01") * (hi + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(hi ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p:hi + 1:p] = b"\x00" * (((hi - p * p) // p) + 1)
    return [n for n in range(lo + 1, hi) if sieve[n]]


def gen_curve(r, seed):
    att = 0
    while True:
        h = hashlib.sha256(
            ("T-10598|r=%d|seed=%d|attempt=%d" % (r, seed, att)).encode("ascii")
        ).digest()
        v = int.from_bytes(h, "big")
        a, b = v % r, (v // r) % r
        if (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r != 0:
            return a, b, att
        att += 1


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


def largest_factor_and_check(N):
    n = N
    largest = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            largest = d
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        largest = n
    assert is_prime(largest), (N, largest)
    assert N % largest == 0
    return largest


def count_by_qr(r, a, b, qr):
    # Number of affine solutions summed over x, plus the point at infinity.
    n = 1
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        if rhs == 0:
            n += 1
        elif rhs in qr:
            n += 2
    return n


def direct_count_and_points(r, a, b):
    pts = []
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        for y in range(r):
            if y * y % r == rhs:
                pts.append((x, y))
    return len(pts) + 1, pts


def group_add(P, Q, r, a, b):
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


def scalar_mul(P, k, r, a, b):
    R = None
    B = P
    while k:
        if k & 1:
            R = group_add(R, B, r, a, b)
        B = group_add(B, B, r, a, b)
        k >>= 1
    return R


def gammainc_q(a, x):
    """Regularized upper incomplete gamma Q(a,x), pure stdlib."""
    if x <= 0:
        return 1.0
    if x < a + 1.0:
        # series for P(a,x)
        ap = a
        s = 1.0 / a
        delta = s
        for _ in range(1000):
            ap += 1.0
            delta *= x / ap
            s += delta
            if abs(delta) < abs(s) * 1e-15:
                break
        P = s * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return 1.0 - P
    # Lentz continued fraction for Q(a,x)
    tiny = 1e-300
    b = x + 1.0 - a
    c = 1.0 / tiny
    d = 1.0 / b
    h = d
    for i in range(1, 1000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < tiny:
            d = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-15:
            break
    return math.exp(-x + a * math.log(x) - math.lgamma(a)) * h


def main():
    primes = prime_list(64, 400)
    rho2 = 1.0 - math.log(2.0)
    data = json.load(open("per_prime.json", encoding="utf-8"))
    rows = {row["r"]: row for row in data["per_prime"]}
    assert set(rows) == set(primes), "prime set mismatch"

    # Optional published CSV cross-check.
    csv_rows = {}
    with open("per_prime.csv", encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            csv_rows[int(row["r"])] = int(row["smooth_count"])
    assert csv_rows == {r: rows[r]["smooth_count"] for r in primes}, "CSV mismatch"

    qr_cache = {r: {x * x % r for x in range(r)} for r in primes}
    total_smooth = 0
    recomputed_counts = []
    count_mismatches = 0
    q_mismatches = 0
    order_mismatches = 0
    direct_checks = 0
    direct_mismatch = 0
    group_checks = 0
    group_failures = 0
    redraw_total = 0

    for idx, r in enumerate(primes):
        qr = qr_cache[r]
        smooth = 0
        redraws = 0
        qs = []
        ns = []
        for seed in range(100):
            a, b, att = gen_curve(r, seed)
            redraws += att
            N = count_by_qr(r, a, b, qr)
            q = largest_factor_and_check(N)
            qs.append(q)
            ns.append(N)
            if q * q < r:
                smooth += 1
            if abs(N - (r + 1)) ** 2 > 4 * r:
                order_mismatches += 1
            if seed == 0 or seed == 59:
                nb, pts = direct_count_and_points(r, a, b)
                direct_checks += 1
                if nb != N:
                    direct_mismatch += 1
                if seed == 59 and idx % 10 == 0:
                    for P in pts:
                        group_checks += 1
                        if scalar_mul(P, N, r, a, b) is not None:
                            group_failures += 1
        total_smooth += smooth
        redraw_total += redraws
        recomputed_counts.append(smooth)
        if rows[r]["smooth_count"] != smooth:
            count_mismatches += 1
        if rows[r]["q_values"] != qs:
            q_mismatches += 1
        if rows[r]["redraws"] != redraws:
            count_mismatches += 1
        if rows[r]["orders"] != ns:
            count_mismatches += 1

    n_total = 100 * len(primes)
    pooled = total_smooth / n_total
    z = (pooled - rho2) / math.sqrt(rho2 * (1 - rho2) / n_total)
    chi2 = sum((k - 100 * rho2) ** 2 / (100 * rho2 * (1 - rho2)) for k in recomputed_counts)
    p_val = gammainc_q(len(primes) / 2.0, chi2 / 2.0)
    phat = pooled
    chi2_hom = sum((k - 100 * phat) ** 2 / (100 * phat * (1 - phat)) for k in recomputed_counts)
    p_hom = gammainc_q((len(primes) - 1) / 2.0, chi2_hom / 2.0)

    res = {
        "ok": True,
        "primes_checked": len(primes),
        "seeds_checked": n_total,
        "recomputed_total_smooth": total_smooth,
        "pooled_fraction": round(pooled, 6),
        "pooled_z_vs_rho2": round(z, 4),
        "chi2_vs_rho2": round(chi2, 4),
        "chi2_p_value": round(p_val, 8),
        "chi2_homogeneity": round(chi2_hom, 4),
        "chi2_homogeneity_p_value": round(p_hom, 8),
        "count_mismatches": count_mismatches,
        "q_mismatches": q_mismatches,
        "hasse_order_mismatches": order_mismatches,
        "direct_brute_checks": direct_checks,
        "direct_brute_mismatches": direct_mismatch,
        "group_law_checks": group_checks,
        "group_law_failures": group_failures,
        "redraws_total": redraw_total,
        "smooth_counts_csv": ",".join(str(x) for x in recomputed_counts),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, separators=(",", ":"), sort_keys=True))
    if any([count_mismatches, q_mismatches, order_mismatches, direct_mismatch, group_failures]):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
