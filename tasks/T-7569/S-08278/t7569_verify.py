#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7569 (canonical-lift p-adic log leakage test).

Tests whether the exact canonical lift p-adic logarithm
    psi_p(X:Y:Z) = (-X / (p Y)) mod p
of [r]P~ and [r]Q~ leaks any correlation with ECDLP scalar k on three
non-anomalous prime-order j=0 curves (16, 20, 24-bit primes inline), against
an anomalous control r=p where the same code recovers k exactly.

For 500 deterministic scalars per curve:
  * lift E_b: y^2 = x^3+b canonically via x~=x and one Hensel step for y~;
  * compute [r]P~, [r]Q~ in Jacobian projective coordinates mod p^2;
  * extract psi_p, form k_hat = psi_Q * psi_P^{-1} mod p;
  * measure exact match rate vs k mod p, Pearson correlation between
    k_hat/p and k/r, and 16-bin chi-square uniformity.

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import math
import time

NONANOMALOUS = [
    # (bits, p, b, r, G)
    (16, 32803, 2, 32497, (2, 32398)),
    (20, 524983, 6, 526429, (4, 427337)),
    (24, 8389519, 3, 8392207, (1, 2)),
]
ANOMALOUS = (45763, 1, 18163, 45763, (1, 12049))
TRIALS = 500


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add_aff(P, Q, p: int, A: int = 0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul_aff(k: int, P, p: int, A: int = 0):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add_aff(R, Q, p, A)
        Q = ec_add_aff(Q, Q, p, A)
        k >>= 1
    return R


def jac_double(Pt, mod: int, At: int):
    X, Y, Z = Pt
    if Y == 0 or Z == 0:
        return 0, 1, 0
    Y2 = Y * Y % mod
    S = 4 * X * Y2 % mod
    Z2 = Z * Z % mod
    Z4 = Z2 * Z2 % mod
    M = (3 * X * X + At * Z4) % mod
    X3 = (M * M - 2 * S) % mod
    Y4 = Y2 * Y2 % mod
    Y3 = (M * (S - X3) - 8 * Y4) % mod
    Z3 = 2 * Y * Z % mod
    return X3, Y3, Z3


def jac_add(Pt, Qt, mod: int, At: int):
    X1, Y1, Z1 = Pt
    X2, Y2, Z2 = Qt
    if Z1 == 0:
        return Qt
    if Z2 == 0:
        return Pt
    Z1s = Z1 * Z1 % mod
    Z2s = Z2 * Z2 % mod
    U1 = X1 * Z2s % mod
    U2 = X2 * Z1s % mod
    S1 = Y1 * Z2s % mod * Z2 % mod
    S2 = Y2 * Z1s % mod * Z1 % mod
    H = (U2 - U1) % mod
    R = (S2 - S1) % mod
    if H == 0:
        if R == 0:
            return jac_double(Pt, mod, At)
        return 0, 1, 0
    H2 = H * H % mod
    H3 = H2 * H % mod
    U1H2 = U1 * H2 % mod
    X3 = (R * R - H3 - 2 * U1H2) % mod
    Y3 = (R * (U1H2 - X3) - S1 * H3) % mod
    Z3 = H * Z1 % mod * Z2 % mod
    return X3, Y3, Z3


def jac_mul(k: int, P, mod: int, At: int):
    R = (0, 1, 0)
    Q = P
    while k:
        if k & 1:
            R = jac_add(R, Q, mod, At)
        Q = jac_double(Q, mod, At)
        k >>= 1
    return R


def canonical_lift_point(p: int, A: int, b: int, x: int, y: int, mod: int):
    xt = x % mod
    rhs = (xt * xt % mod * xt + A * xt + b) % mod
    diff = (rhs - y * y) % mod
    assert diff % p == 0
    d1 = (diff // p) % p
    yt = (y + p * (d1 * pow((2 * y) % p, -1, p) % p)) % mod
    assert (yt * yt - rhs) % mod == 0
    return xt, yt


def psi_canonical(p: int, A: int, b: int, r: int, x: int, y: int) -> int:
    mod = p * p
    xt, yt = canonical_lift_point(p, A, b, x, y, mod)
    At = A % mod
    X, Y, Z = jac_mul(r, (xt, yt, 1), mod, At)
    assert Y % p != 0
    t = (-(X * Z % mod) * pow(Y, -1, mod)) % mod
    assert t % p == 0
    return (t // p) % p


def pearson(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    denx = sum((x - mx) ** 2 for x in xs)
    deny = sum((y - my) ** 2 for y in ys)
    return num / math.sqrt(denx * deny)


def chi2_uniform_bins(values, bins=16):
    counts = [0] * bins
    for v in values:
        idx = int(v * bins)
        if idx >= bins:
            idx = bins - 1
        if idx < 0:
            idx = 0
        counts[idx] += 1
    expected = len(values) / bins
    chi2 = sum((c - expected) ** 2 / expected for c in counts)
    return chi2, counts


def audit_non_anomalous(idx, bits, p, b, r, G):
    assert p.bit_length() == bits and is_prime64(p) and is_prime64(r)
    assert r != p
    assert (G[1] * G[1] - (G[0] ** 3 + b)) % p == 0
    assert ec_mul_aff(r, G, p) is None
    assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2
    psiP = psi_canonical(p, 0, b, r, G[0], G[1])
    assert psiP != 0
    seed = hashlib.sha256(
        f"ECDLP-R337-T7569-non-{idx}-{bits}-{p}".encode()
    ).digest()
    xvals = []
    yvals = []
    khat_norm = []
    matches = 0
    for i in range(TRIALS):
        h = hashlib.sha256(seed + i.to_bytes(4, "big")).digest()
        k = int.from_bytes(h, "big") % (r - 1) + 1
        Q = ec_mul_aff(k, G, p)
        assert Q is not None
        psiQ = psi_canonical(p, 0, b, r, Q[0], Q[1])
        khat = psiQ * pow(psiP, -1, p) % p
        if khat == k % p:
            matches += 1
        xvals.append(khat / p)
        yvals.append(k / r)
        khat_norm.append(khat / p)
    corr = pearson(xvals, yvals)
    chi2, counts = chi2_uniform_bins(khat_norm, 16)
    thresh = 3.0 / math.sqrt(TRIALS)
    return {
        "bits": bits,
        "p": p,
        "b": b,
        "r": r,
        "G": list(G),
        "trials": TRIALS,
        "matches_k_hat_eq_k_mod_p": matches,
        "match_rate": round(matches / TRIALS, 9),
        "chance_rate_1_over_p": round(1.0 / p, 12),
        "pearson_r_khat_vs_k": round(corr, 6),
        "pearson_abs_lt_3_over_sqrt_500": abs(corr) < thresh,
        "chi2_16_bins": round(chi2, 6),
        "bin_counts": counts,
    }, khat_norm, xvals, yvals


def main() -> None:
    t0 = time.time()
    curve_reports = []
    all_khat = []
    all_x = []
    all_y = []
    total_matches = 0
    for idx, (bits, p, b, r, G) in enumerate(NONANOMALOUS):
        rep, kh, xs, ys = audit_non_anomalous(idx, bits, p, b, r, G)
        assert rep["pearson_abs_lt_3_over_sqrt_500"]
        curve_reports.append(rep)
        all_khat.extend(kh)
        all_x.extend(xs)
        all_y.extend(ys)
        total_matches += rep["matches_k_hat_eq_k_mod_p"]
    assert len(all_khat) == 3 * TRIALS == 1500
    agg_corr = pearson(all_x, all_y)
    agg_chi2, agg_counts = chi2_uniform_bins(all_khat, 16)
    assert abs(agg_corr) < 3.0 / math.sqrt(1500)
    expected_matches = sum(TRIALS / rep["p"] for rep in curve_reports)

    # Anomalous control: identical projective/psi arithmetic with r=p.
    ap, aa, ab, ar, aG = ANOMALOUS
    assert is_prime64(ap) and ar == ap
    assert (aG[1] * aG[1] - (aG[0] ** 3 + aa * aG[0] + ab)) % ap == 0
    assert ec_mul_aff(ar, aG, ap, aa) is None
    psiPa = psi_canonical(ap, aa, ab, ar, aG[0], aG[1])
    assert psiPa != 0
    seed_a = hashlib.sha256(b"ECDLP-R337-T7569-anomalous-control").digest()
    anom_recovered = 0
    for i in range(TRIALS):
        h = hashlib.sha256(seed_a + i.to_bytes(4, "big")).digest()
        k = int.from_bytes(h, "big") % (ar - 1) + 1
        Q = ec_mul_aff(k, aG, ap, aa)
        psiQ = psi_canonical(ap, aa, ab, ar, Q[0], Q[1])
        khat = psiQ * pow(psiPa, -1, ap) % ap
        if khat == k % ap:
            anom_recovered += 1
    assert anom_recovered == TRIALS
    assert time.time() - t0 < 45.0

    result = {
        "ok": True,
        "non_anomalous_curves": curve_reports,
        "non_anomalous_total_trials": 1500,
        "non_anomalous_total_matches": total_matches,
        "non_anomalous_observed_match_rate": round(total_matches / 1500, 9),
        "non_anomalous_expected_chance_matches": round(expected_matches, 9),
        "aggregate_pearson_r": round(agg_corr, 6),
        "aggregate_pearson_abs_lt_3_over_sqrt_1500": abs(agg_corr) < 3.0 / math.sqrt(1500),
        "aggregate_chi2_16_bins": round(agg_chi2, 6),
        "aggregate_bin_counts": agg_counts,
        "anomalous_control": {
            "p": ap,
            "a": aa,
            "b": ab,
            "r": ar,
            "G": list(aG),
            "trials": TRIALS,
            "recovered": anom_recovered,
            "recovery_rate": round(anom_recovered / TRIALS, 6),
            "all_recovered": True,
        },
        "hypothesis_verdict": "confirmed_zero_signal_non_anomalous_canonical_lift",
        "no_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
