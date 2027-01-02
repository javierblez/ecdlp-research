#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11311.

Canonical Hensel p-adic lift defect on three certified non-anomalous
prime-order curves E/F_p: y^2=x^3+a x+b:
  E1: p=1009, a=1, b=14, r=1013
  E2: p=2003, a=2, b=15, r=1933
  E3: p=3001, a=2, b=13, r=3037

For each curve:
  * certify p,r prime, r!=p, nonzero discriminant, exact Legendre point
    count #E(F_p)=r, lexicographically smallest affine generator P, [r]P=O;
  * over all affine points Q_k=[k]P, k=1..r-1, form the canonical Hensel lift
    tilde{y}=y+(x^3+a x+b-y^2)(2y)^-1 mod p^2, verify tilde{y}^2 curve
    equation mod p^2, and compute [r]tilde{Q} in Jacobian coordinates over
    Z/p^2Z; extract delta(Q)=(-X*Z/Y)/(p*r) mod p (formal parameter
    z=-X*Z/Y=-X*Z/Y for Jacobian [X:Y:Z]);
  * verify [r]tilde{Q} lies in the kernel (Z divisible p, Y unit, formal
    parameter divisible p) and exact anti-symmetry delta(-Q)=-delta(Q) mod p
    for all r-1 affine points;
  * over the half-orbit k=1..M=(r-1)/2 compute the four hypothesis statistics:
      chi2_9 over 10 equal-width bins of delta in {0,...,p-1},
      max low-frequency exponential sum m=1..10,
      lag-1 circular correlation,
      max Smart-leakage linear cross-correlation c=1..5,
    and compare against 100 deterministic SHA-256 uniform control sequences
    per curve (same sample size M) with matching control summaries.

Decision: supports iff all algebraic/anti-symmetry checks pass with 0
violations and every curve satisfies chi2_9<=23.59, low<=3.5, lag<=3.0,
smart<=3.5.  Final stdout line: flat timing-free scalar ECDLP_RESULT_JSON.
"""
import cmath
import hashlib
import json
import math

N_CONTROLS = 100
CURVES = [
    (1, 1009, 1, 14, 1013, (0, 425)),
    (2, 2003, 2, 15, 1933, (2, 848)),
    (3, 3001, 2, 13, 3037, (1, 4)),
]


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


def ec_add_mod(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_mod(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add_mod(R, A, a, p)
        A = ec_add_mod(A, A, a, p)
        k >>= 1
    return R


def point_count_legendre(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    return p + 1 + sum(
        chi[(x * x % p * x + a * x + b) % p] for x in range(p))


def find_lex_min_point(p, a, b):
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                return (x, y)
    return None


def jac_dbl(P, a, mod):
    if P is None:
        return None
    X, Y, Z = P
    if Y % mod == 0:
        return None
    XX = X * X % mod
    YY = Y * Y % mod
    YYYY = YY * YY % mod
    ZZ = Z * Z % mod
    S = 2 * (((X + YY) * (X + YY) - XX - YYYY) % mod) % mod
    M = (3 * XX + a * ZZ * ZZ) % mod
    T = (M * M - 2 * S) % mod
    X3 = T
    Y3 = (M * (S - T) - 8 * YYYY) % mod
    Z3 = ((Y + Z) * (Y + Z) - YY - ZZ) % mod
    return (X3, Y3, Z3)


def jac_add_aff(P1, x2, y2, a, mod):
    if P1 is None:
        return (x2 % mod, y2 % mod, 1)
    X1, Y1, Z1 = P1
    Z1Z1 = Z1 * Z1 % mod
    U2 = x2 * Z1Z1 % mod
    S2 = y2 * Z1 % mod * Z1Z1 % mod
    H = (U2 - X1) % mod
    R = (S2 - Y1) % mod
    if H == 0:
        if R == 0:
            return jac_dbl(P1, a, mod)
        return None
    HH = H * H % mod
    HHH = HH * H % mod
    V = X1 * HH % mod
    X3 = (R * R - HHH - 2 * V) % mod
    Y3 = (R * (V - X3) - Y1 * HHH) % mod
    Z3 = Z1 * H % mod
    return (X3, Y3, Z3)


def jac_mul_aff(k, x, y, a, mod):
    R = None
    for bit in bin(k)[2:]:
        if R is not None:
            R = jac_dbl(R, a, mod)
        if bit == '1':
            R = jac_add_aff(R, x, y, a, mod)
    return R


def defect_for_point(p, a, b, r, x, y):
    mod = p * p
    c = (x * x % mod * x + a * x + b - y * y) % mod
    yt = (y + c * pow((2 * y) % mod, -1, mod)) % mod
    curve_ok = ((yt * yt - (x * x % mod * x + a * x + b)) % mod == 0)
    R = jac_mul_aff(r, x, yt, a, mod)
    if R is None:
        return None, False, False, False, False
    X, Y, Z = R
    jac_on_curve = ((Y * Y - (X * X % mod * X +
                              a * X % mod * pow(Z, 4, mod) +
                              b * pow(Z, 6, mod))) % mod == 0)
    kernel_ok = (Z % p == 0 and Y % p != 0)
    if not kernel_ok:
        return None, curve_ok, jac_on_curve, False, False
    invY = pow(Y % mod, -1, mod)
    z = (-X * Z * invY) % mod
    z_p_ok = (z % p == 0)
    if not z_p_ok:
        return None, curve_ok, jac_on_curve, kernel_ok, False
    delta = (z // p) * pow(r % p, -1, p) % p
    identity_ok = ((z - (p * r * delta) % mod) % mod == 0)
    return delta, curve_ok, jac_on_curve, kernel_ok, identity_ok


def compute_stats(seq, p, r, exp_table, smart_phase):
    M = len(seq)
    bins = [0] * 10
    for d in seq:
        b = min(9, d * 10 // p)
        bins[b] += 1
    E = M / 10.0
    chi2 = sum((o - E) ** 2 / E for o in bins)
    sqrtM = math.sqrt(M)
    low = 0.0
    for m in range(1, 11):
        s = sum(exp_table[(m * d) % p] for d in seq)
        val = abs(s) / sqrtM
        if val > low:
            low = val
    lag_sum = sum(exp_table[(seq[i + 1] - seq[i]) % p]
                  for i in range(M - 1))
    lag = abs(lag_sum) / (M - 1) * math.sqrt(M - 1)
    smart = 0.0
    for c in range(1, 6):
        phase = smart_phase[c - 1]
        s = sum(exp_table[seq[k]] * phase[k] for k in range(M))
        val = abs(s) / sqrtM
        if val > smart:
            smart = val
    return chi2, low, lag, smart, bins


def sha_control_sequence(curve_idx, p, M, control_idx):
    seed = (f"T-11311|curve={curve_idx}|p={p}|control={control_idx}"
            .encode())
    limit = ((1 << 32) // p) * p
    vals = []
    ctr = 0
    hashes = 0
    while len(vals) < M:
        dig = hashlib.sha256(seed + b"|ctr=" + str(ctr).encode()).digest()
        ctr += 1
        hashes += 1
        for off in (0, 4, 8, 12, 16, 20, 24, 28):
            if len(vals) == M:
                break
            val = int.from_bytes(dig[off:off + 4], "big")
            if val < limit:
                vals.append(val % p)
    return vals, hashes


def main():
    out = {
        "task": "T-11311",
        "deterministic": True,
        "controls_per_curve": N_CONTROLS,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "total_affine_points_checked": 0,
        "total_defect_invariant_checks": 0,
        "total_defect_invariant_violations": 0,
        "total_anti_symmetry_checks": 0,
        "total_anti_symmetry_violations": 0,
        "total_control_sha256_hashes": 0,
        "threshold_chi2": 23.59,
        "threshold_low": 3.5,
        "threshold_lag": 3.0,
        "threshold_smart": 3.5,
        "all_statistics_within_thresholds": True,
        "hypothesis_supported": False,
        "violations": 0,
    }
    for (ci, p, a, b, r, P_decl) in CURVES:
        pref = f"p{p}"
        mod = p * p
        exact_order = point_count_legendre(p, a, b)
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        P_lex = find_lex_min_point(p, a, b)
        P = P_decl
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        P_lex_ok = (P_lex == P)
        rP = ec_mul_mod(r, P, a, p)
        cert = bool(is_prime(p) and is_prime(r) and r != p and r > 3
                    and disc_ok and P_on and exact_order == r and
                    rP is None and P_lex_ok)
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        out[f"{pref}_certified"] = cert
        out[f"{pref}_exact_point_count"] = exact_order
        out[f"{pref}_r"] = r
        out[f"{pref}_Px"] = P[0]
        out[f"{pref}_Py"] = P[1]
        # Enumerate all affine points and defects.
        deltas_full = []
        Q = None
        inv_ok = 0
        curve_ok_count = 0
        jac_ok_count = 0
        identity_ok_count = 0
        for k in range(1, r):
            Q = P if Q is None else ec_add_mod(Q, P, a, p)
            d, cok, jok, kok, iok = defect_for_point(
                p, a, b, r, Q[0], Q[1])
            deltas_full.append(d)
            if cok:
                curve_ok_count += 1
            if jok:
                jac_ok_count += 1
            if iok:
                identity_ok_count += 1
            if d is None or not (cok and jok and kok and iok):
                out["total_defect_invariant_violations"] += 1
                out["violations"] += 1
            out["total_defect_invariant_checks"] += 1
        # Anti-symmetry Q_k vs Q_{r-k}: indices j=0 -> k=1, counterpart index r-k-1.
        anti_ok = 0
        for j in range(r - 1):
            k = j + 1
            other_idx = r - k - 1
            d = deltas_full[j]
            dneg = deltas_full[other_idx]
            if d is not None and dneg is not None and dneg == (-d) % p:
                anti_ok += 1
            else:
                out["total_anti_symmetry_violations"] += 1
                out["violations"] += 1
            out["total_anti_symmetry_checks"] += 1
        out["total_affine_points_checked"] += r - 1
        out[f"{pref}_affine_points_checked"] = r - 1
        out[f"{pref}_curve_eq_mod_p2_ok"] = curve_ok_count
        out[f"{pref}_jacobian_curve_ok"] = jac_ok_count
        out[f"{pref}_kernel_formal_identity_ok"] = identity_ok_count
        out[f"{pref}_anti_symmetry_ok"] = anti_ok
        out[f"{pref}_anti_symmetry_violations"] = (r - 1) - anti_ok
        # Half-orbit statistics.
        M = (r - 1) // 2
        seq = deltas_full[:M]
        exp_table = [cmath.exp(2j * math.pi * d / p) for d in range(p)]
        smart_phase = [
            [cmath.exp(-2j * math.pi * c * (k + 1) / r)
             for k in range(M)]
            for c in range(1, 6)]
        chi2, low, lag, smart, bins = compute_stats(
            seq, p, r, exp_table, smart_phase)
        out[f"{pref}_M"] = M
        out[f"{pref}_chi2_9"] = round(chi2, 6)
        out[f"{pref}_low_freq_max"] = round(low, 6)
        out[f"{pref}_lag1_corr"] = round(lag, 6)
        out[f"{pref}_smart_cross_max"] = round(smart, 6)
        out[f"{pref}_chi2_pass"] = bool(chi2 <= 23.59)
        out[f"{pref}_low_pass"] = bool(low <= 3.5)
        out[f"{pref}_lag_pass"] = bool(lag <= 3.0)
        out[f"{pref}_smart_pass"] = bool(smart <= 3.5)
        if not (chi2 <= 23.59 and low <= 3.5 and
                lag <= 3.0 and smart <= 3.5):
            out["all_statistics_within_thresholds"] = False
        out[f"{pref}_bins_csv"] = ",".join(str(v) for v in bins)
        # SHA-256 uniform controls (100 sequences per curve).
        c_chi = []
        c_low = []
        c_lag = []
        c_smart = []
        for m in range(N_CONTROLS):
            cseq, nh = sha_control_sequence(ci, p, M, m)
            out["total_control_sha256_hashes"] += nh
            cc, cl, clg, cs, _ = compute_stats(
                cseq, p, r, exp_table, smart_phase)
            c_chi.append(cc)
            c_low.append(cl)
            c_lag.append(clg)
            c_smart.append(cs)
        def mean(xs):
            return sum(xs) / len(xs)
        def std(xs):
            mu = mean(xs)
            return math.sqrt(sum((x - mu) ** 2 for x in xs) /
                             (len(xs) - 1))
        out[f"{pref}_control_chi2_mean"] = round(mean(c_chi), 6)
        out[f"{pref}_control_chi2_std"] = round(std(c_chi), 6)
        out[f"{pref}_control_chi2_max"] = round(max(c_chi), 6)
        out[f"{pref}_control_low_mean"] = round(mean(c_low), 6)
        out[f"{pref}_control_low_std"] = round(std(c_low), 6)
        out[f"{pref}_control_low_max"] = round(max(c_low), 6)
        out[f"{pref}_control_lag_mean"] = round(mean(c_lag), 6)
        out[f"{pref}_control_lag_std"] = round(std(c_lag), 6)
        out[f"{pref}_control_lag_max"] = round(max(c_lag), 6)
        out[f"{pref}_control_smart_mean"] = round(mean(c_smart), 6)
        out[f"{pref}_control_smart_std"] = round(std(c_smart), 6)
        out[f"{pref}_control_smart_max"] = round(max(c_smart), 6)
        # Observed z-score vs controls (descriptive).
        out[f"{pref}_chi2_z_vs_control"] = round(
            (chi2 - mean(c_chi)) / std(c_chi), 6)
        out[f"{pref}_low_z_vs_control"] = round(
            (low - mean(c_low)) / std(c_low), 6)
        out[f"{pref}_lag_z_vs_control"] = round(
            (lag - mean(c_lag)) / std(c_lag), 6)
        out[f"{pref}_smart_z_vs_control"] = round(
            (smart - mean(c_smart)) / std(c_smart), 6)
    out["hypothesis_supported"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["total_anti_symmetry_violations"] == 0
        and out["total_defect_invariant_violations"] == 0
        and out["all_statistics_within_thresholds"])
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["total_defect_invariant_violations"] == 0
        and out["total_anti_symmetry_violations"] == 0)
    print("T-11311 canonical Hensel p-adic lift defect census")
    for (ci, p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        print(f"p={p} r={r} P={P}: anti={out[pref+'_anti_symmetry_ok']}/"
              f"{r-1} chi2={out[pref+'_chi2_9']:.4f} "
              f"low={out[pref+'_low_freq_max']:.4f} "
              f"lag={out[pref+'_lag1_corr']:.4f} "
              f"smart={out[pref+'_smart_cross_max']:.4f} "
              f"chi_ctrl={out[pref+'_control_chi2_mean']:.2f}+/-"
              f"{out[pref+'_control_chi2_std']:.2f}")
    print(f"curves={out['curves_certified']}/{len(CURVES)} "
          f"points={out['total_affine_points_checked']} "
          f"anti_viol={out['total_anti_symmetry_violations']} "
          f"supported={out['hypothesis_supported']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
