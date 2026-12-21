#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2827: Width-4 TNAF nonzero-digit density on K-163/K-233."""
from fractions import Fraction
import json
import math
import random
import time


def ztau_mul(x, y, mu):
    a, b = x
    c, d = y
    return (a * c - 2 * b * d, a * d + b * c + mu * b * d)


def ztau_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def ztau_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def ztau_conj(x, mu):
    return (x[0] + mu * x[1], -x[1])


def ztau_norm(x, mu):
    a, b = x
    return a * a + mu * a * b + 2 * b * b


def ztau_div_tau(x, mu):
    assert x[0] % 2 == 0
    k = x[0] // 2
    return (x[1] + mu * k, -k)


def ztau_pow(x, n, mu):
    res = (1, 0)
    base = x
    while n > 0:
        if n & 1:
            res = ztau_mul(res, base, mu)
        base = ztau_mul(base, base, mu)
        n >>= 1
    return res


def ztau_div_exact(num, den, mu):
    """Exact division num / den in Z[tau]."""
    nd = ztau_norm(den, mu)
    prod = ztau_mul(num, ztau_conj(den, mu), mu)
    assert prod[0] % nd == 0 and prod[1] % nd == 0
    q = (prod[0] // nd, prod[1] // nd)
    assert ztau_mul(q, den, mu) == num
    return q


def lucas_uv(m, mu):
    u0, u1 = 0, 1
    v0, v1 = 2, mu
    for _ in range(m):
        u0, u1 = u1, mu * u1 - 2 * u0
        v0, v1 = v1, mu * v1 - 2 * v0
    return u0, v0


def is_probable_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71):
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


def solinas_round_exact(l0, l1, mu):
    """Exact Voronoi rounding of (l0, l1) in Q^2 to nearest point in Z[tau]."""
    f0 = round(l0)
    f1 = round(l1)
    best = None
    best_n = None
    for d0 in (-1, 0, 1):
        for d1 in (-1, 0, 1):
            q0, q1 = f0 + d0, f1 + d1
            e0, e1 = l0 - q0, l1 - q1
            n = e0 * e0 + mu * e0 * e1 + 2 * e1 * e1
            if best_n is None or n < best_n:
                best_n = n
                best = (q0, q1)
    return best, best_n


def solinas_reduce(k, delta, r, mu):
    """Reduce integer k modulo delta in Z[tau] via exact Voronoi rounding of k / delta."""
    cd = ztau_conj(delta, mu)
    l0 = Fraction(k * cd[0], r)
    l1 = Fraction(k * cd[1], r)
    q, qn = solinas_round_exact(l0, l1, mu)
    assert qn <= Fraction(4, 7)
    rho = ztau_sub((k, 0), ztau_mul(q, delta, mu))
    assert ztau_add(rho, ztau_mul(q, delta, mu)) == (k, 0)
    assert 7 * ztau_norm(rho, mu) <= 4 * r
    return rho


def tnaf_w4(alpha, mu, t4):
    """Width-4 TNAF (Solinas 2000, Algorithm 3.5) with digits in {0, +-1, +-3, +-5, +-7}."""
    c0, c1 = alpha
    digits = []
    while c0 != 0 or c1 != 0:
        if c0 & 1:
            u = (c0 + c1 * t4) & 15
            if u >= 8:
                u -= 16
            c0 -= u
        else:
            u = 0
        digits.append(u)
        c0, c1 = ztau_div_tau((c0, c1), mu)
    return digits


def tnaf_eval(digits, mu):
    acc = (0, 0)
    tp = (1, 0)
    for d in digits:
        if d:
            acc = (acc[0] + d * tp[0], acc[1] + d * tp[1])
        tp = ztau_mul(tp, (0, 1), mu)
    return acc


def check_window_w4(digits):
    for i in range(len(digits)):
        if digits[i] != 0:
            for j in range(i + 1, min(i + 4, len(digits))):
                assert digits[j] == 0, f"Window violation at {i}, {j}"


def wilson_ci_95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 5), round(min(1.0, mid + half), 5)]


def main():
    t0 = time.monotonic()
    rng = random.Random(0x5432383237)
    curves = [
        ("K-163", 163, 1, 2),
        ("K-233", 233, -1, 4),
    ]
    n_scalars = 200
    threshold = 0.215
    summary = {}
    all_densities = []

    for name, m, mu, h_expected in curves:
        um, vm = lucas_uv(m, mu)
        tau_m = ztau_pow((0, 1), m, mu)
        num = ztau_sub(tau_m, (1, 0))
        order = (1 << m) + 1 - vm
        assert ztau_norm(num, mu) == order
        assert order % h_expected == 0
        r = order // h_expected
        assert is_probable_prime(r)
        delta = ztau_div_exact(num, (-1, 1), mu)
        assert ztau_norm(delta, mu) == r

        # Compute exact Solinas t_4 = 2 * U_3 * U_4^-1 mod 16
        u3, _ = lucas_uv(3, mu)
        u4, _ = lucas_uv(4, mu)
        t4 = (2 * u3 * pow(u4, -1, 16)) % 16
        # Verify tau^4 | (tau - t4)
        tau4 = ztau_pow((0, 1), 4, mu)
        _ = ztau_div_exact((-t4, 1), tau4, mu)

        lens = []
        nzs = []
        densities = []
        digit_hist = {d: 0 for d in (-7, -5, -3, -1, 1, 3, 5, 7)}
        for _ in range(n_scalars):
            k = rng.randrange(1, r)
            rho = solinas_reduce(k, delta, r, mu)
            ds = tnaf_w4(rho, mu, t4)
            assert ds and ds[-1] != 0
            assert tnaf_eval(ds, mu) == rho
            check_window_w4(ds)
            for d in ds:
                assert d in (0, -7, -5, -3, -1, 1, 3, 5, 7)
                if d != 0:
                    digit_hist[d] += 1
            nz = sum(1 for d in ds if d != 0)
            L = len(ds)
            lens.append(L)
            nzs.append(nz)
            densities.append(nz / L)
            all_densities.append(nz / L)

        mean_d = sum(densities) / n_scalars
        sd_d = math.sqrt(sum((x - mean_d) ** 2 for x in densities) / (n_scalars - 1))
        se_d = sd_d / math.sqrt(n_scalars)
        mean_len = sum(lens) / n_scalars
        mean_nz = sum(nzs) / n_scalars
        # Pooled digit-level density across all positions
        pooled_d = sum(nzs) / sum(lens)
        summary[name] = {
            "m": m,
            "mu": mu,
            "cofactor": h_expected,
            "r_bits": r.bit_length(),
            "t4": t4,
            "n_scalars": n_scalars,
            "mean_density": round(mean_d, 5),
            "ci95_mean_density": [round(mean_d - 1.95996 * se_d, 5), round(mean_d + 1.95996 * se_d, 5)],
            "pooled_density": round(pooled_d, 5),
            "mean_len": round(mean_len, 2),
            "max_len": max(lens),
            "min_len": min(lens),
            "mean_nonzero": round(mean_nz, 2),
            "total_nonzero": sum(nzs),
            "total_positions": sum(lens),
            "asymp_1_over_5": 0.2,
            "digit_counts": digit_hist,
            "reconstructed_ok": n_scalars,
            "window4_ok": n_scalars,
            "below_0215_frac": round(sum(1 for x in densities if x <= threshold) / n_scalars, 4),
            "below_0215_wilson95": wilson_ci_95(sum(1 for x in densities if x <= threshold), n_scalars),
        }

    pooled_mean = sum(all_densities) / len(all_densities)
    both_le = (summary["K-163"]["mean_density"] <= threshold) and (summary["K-233"]["mean_density"] <= threshold)
    verdict = "supports" if both_le else "refutes"

    out = {
        "task": "T-2827",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "threshold": threshold,
        "verdict": verdict,
        "pooled_mean_density": round(pooled_mean, 5),
        "curves": summary,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()
