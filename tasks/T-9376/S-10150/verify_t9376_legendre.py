#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9376 (D-02):
x-coordinate Legendre-symbol mean bias, lag-1 autocorrelation, and scalar-parity
correlation along consecutive multiples [k]P (k = 1..10000) across 10 certified
general prime-order short-Weierstrass curves with p in [2^18, 2^22]."""

import json
import math
import random
import sys
import time

SEED = 9376
N_CURVES = 10
M_STEPS = 10000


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


def legendre(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul(k: int, P, a: int, p: int):
    # Intentionally NO k %= r so [r]P = O is genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = ec_add(res, acc, a, p)
        acc = ec_add(acc, acc, a, p)
        k >>= 1
    return res


def shanks_mestre_order(a: int, b: int, p: int, rng: random.Random) -> int:
    bound = 2 * math.isqrt(p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    span = hi - lo + 1
    m = math.isqrt(span) + 1
    cands = None
    for _ in range(30):
        P = None
        while P is None:
            x = rng.randrange(0, p)
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
        baby = {}
        cur = None
        for j in range(m):
            baby.setdefault(ec_neg(cur, p), []).append(j)
            cur = ec_add(cur, P, a, p)
        step = cur
        giant = ec_mul(lo, P, a, p)
        hits = set()
        steps = (span + m - 1) // m + 1
        for i in range(steps):
            if giant in baby:
                for j in baby[giant]:
                    N = lo + i * m + j
                    if lo <= N <= hi:
                        hits.add(N)
            giant = ec_add(giant, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands))
    raise RuntimeError(f"Order failed for p={p}, a={a}, b={b}")


def find_10_prime_order_curves(rng: random.Random):
    lo, hi = 1 << 18, 1 << 22
    step = (hi - lo) // (N_CURVES + 1)
    curves = []
    used_p = set()
    for idx in range(N_CURVES):
        p = (lo + (idx + 1) * step) | 1
        while True:
            if p not in used_p and is_prime(p):
                found = None
                for a in range(1, 20):
                    for b in range(1, 20):
                        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
                        if disc == 0:
                            continue
                        j = (1728 * 4 * pow(a, 3, p) * pow(disc, -1, p)) % p
                        if j in (0, 1728 % p):
                            continue
                        r = shanks_mestre_order(a, b, p, rng)
                        if is_prime(r) and r != p:
                            # Pick deterministic random generator P on E(F_p)
                            G = None
                            while G is None:
                                x = rng.randrange(1, p)
                                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                                if y is not None and y != 0:
                                    G = (x, y)
                            assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                            assert ec_mul(r, G, a, p) is None
                            assert ec_mul(r - 1, G, a, p) == ec_neg(G, p)
                            found = {"p": p, "a": a, "b": b, "r": r, "G": G}
                            break
                    if found is not None:
                        break
                if found is not None:
                    used_p.add(p)
                    curves.append(found)
                    break
            p += 2
    return curves


def normal_two_sided_p(z: float) -> float:
    return math.erfc(abs(z) / math.sqrt(2.0))


def chi2_even_sf(x: float, df: int) -> float:
    """Exact survival function P(chi^2_df >= x) for even df = 2*m."""
    assert df % 2 == 0 and df >= 2
    m = df // 2
    half_x = 0.5 * x
    term = 1.0
    total = 1.0
    for j in range(1, m):
        term *= half_x / j
        total += term
    return math.exp(-half_x) * total


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    curves = find_10_prime_order_curves(rng)
    violations = 0

    z_means = []
    z_lag1s = []
    z_parities = []
    abs_means = []
    abs_lag1s = []
    zero_x_count = 0

    for cv in curves:
        p, a, b, r, G = cv["p"], cv["a"], cv["b"], cv["r"], cv["G"]
        half_p_minus_1 = (p - 1) >> 1
        gx, gy = G

        sum_chi = 0
        sum_lag1 = 0
        sum_parity = 0
        prev_chi = None

        cx, cy = gx, gy
        for k in range(1, M_STEPS + 1):
            if cx == 0:
                chi = 0
                zero_x_count += 1
            else:
                chi = 1 if pow(cx, half_p_minus_1, p) == 1 else -1

            sum_chi += chi
            sum_parity += chi if (k & 1) == 0 else -chi
            if prev_chi is not None:
                sum_lag1 += prev_chi * chi
            prev_chi = chi

            # Cross-check incremental stepping against ec_mul at k in {100, 1000, 10000}
            if k in (100, 1000, M_STEPS):
                if (cx, cy) != ec_mul(k, G, a, p):
                    violations += 1

            # Step [k]G -> [k+1]G
            if k < M_STEPS:
                if cx == gx:
                    lam = ((3 * cx * cx + a) * pow((2 * cy) % p, -1, p)) % p
                else:
                    lam = ((gy - cy) * pow((gx - cx) % p, -1, p)) % p
                nx = (lam * lam - cx - gx) % p
                ny = (lam * (cx - nx) - cy) % p
                cx, cy = nx, ny

        mean_chi = sum_chi / M_STEPS
        rho1 = sum_lag1 / (M_STEPS - 1)
        parity_corr = sum_parity / M_STEPS

        zm = math.sqrt(M_STEPS) * mean_chi
        zl = math.sqrt(M_STEPS - 1) * rho1
        zp = math.sqrt(M_STEPS) * parity_corr

        z_means.append(zm)
        z_lag1s.append(zl)
        z_parities.append(zp)
        abs_means.append(abs(mean_chi))
        abs_lag1s.append(abs(rho1))

        print(
            f"[p={p} a={a} b={b} r={r}] mean={mean_chi:+.5f} (z={zm:+.3f}) "
            f"lag1={rho1:+.5f} (z={zl:+.3f}) parity_z={zp:+.3f}",
            file=sys.stderr,
        )

    # Combined tests across all 10 curves:
    # 1. Stouffer combined Z
    stouffer_z_mean = sum(z_means) / math.sqrt(N_CURVES)
    stouffer_p_mean = normal_two_sided_p(stouffer_z_mean)
    stouffer_z_lag1 = sum(z_lag1s) / math.sqrt(N_CURVES)
    stouffer_p_lag1 = normal_two_sided_p(stouffer_z_lag1)
    stouffer_z_parity = sum(z_parities) / math.sqrt(N_CURVES)
    stouffer_p_parity = normal_two_sided_p(stouffer_z_parity)

    # 2. Combined chi^2_10 = sum(z_i^2)
    chi2_mean = sum(z * z for z in z_means)
    chi2_p_mean = chi2_even_sf(chi2_mean, N_CURVES)
    chi2_lag1 = sum(z * z for z in z_lag1s)
    chi2_p_lag1 = chi2_even_sf(chi2_lag1, N_CURVES)
    chi2_parity = sum(z * z for z in z_parities)
    chi2_p_parity = chi2_even_sf(chi2_parity, N_CURVES)

    # 3. Fisher combined test -2 * sum(ln p_i) ~ chi^2_20
    fisher_stat_mean = -2.0 * sum(math.log(max(normal_two_sided_p(z), 1e-300)) for z in z_means)
    fisher_p_mean = chi2_even_sf(fisher_stat_mean, 2 * N_CURVES)
    fisher_stat_lag1 = -2.0 * sum(math.log(max(normal_two_sided_p(z), 1e-300)) for z in z_lag1s)
    fisher_p_lag1 = chi2_even_sf(fisher_stat_lag1, 2 * N_CURVES)

    min_combined_p = min(
        stouffer_p_mean,
        stouffer_p_lag1,
        chi2_p_mean,
        chi2_p_lag1,
        fisher_p_mean,
        fisher_p_lag1,
    )
    supports = min_combined_p > 0.01

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9376_legendre.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "steps_per_curve": M_STEPS,
        "total_points_tested": len(curves) * M_STEPS,
        "zero_x_occurrences": zero_x_count,
        "max_abs_mean": round(max(abs_means), 5),
        "max_abs_lag1": round(max(abs_lag1s), 5),
        "max_abs_z_mean": round(max(abs(z) for z in z_means), 4),
        "max_abs_z_lag1": round(max(abs(z) for z in z_lag1s), 4),
        "stouffer_z_mean": round(stouffer_z_mean, 4),
        "stouffer_p_mean": round(stouffer_p_mean, 4),
        "stouffer_z_lag1": round(stouffer_z_lag1, 4),
        "stouffer_p_lag1": round(stouffer_p_lag1, 4),
        "stouffer_z_parity": round(stouffer_z_parity, 4),
        "stouffer_p_parity": round(stouffer_p_parity, 4),
        "chi2_10_mean": round(chi2_mean, 4),
        "chi2_10_p_mean": round(chi2_p_mean, 4),
        "chi2_10_lag1": round(chi2_lag1, 4),
        "chi2_10_p_lag1": round(chi2_p_lag1, 4),
        "chi2_10_p_parity": round(chi2_p_parity, 4),
        "fisher_20_mean": round(fisher_stat_mean, 4),
        "fisher_20_p_mean": round(fisher_p_mean, 4),
        "fisher_20_lag1": round(fisher_stat_lag1, 4),
        "fisher_20_p_lag1": round(fisher_p_lag1, 4),
        "min_combined_p_value": round(min_combined_p, 4),
        "hypothesis_supported": supports,
        "verdict": "supports" if supports else "refutes",
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
