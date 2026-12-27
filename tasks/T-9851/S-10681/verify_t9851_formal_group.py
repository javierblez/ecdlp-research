#!/usr/bin/env python3
r"""
T-9851 (D-08): Non-anomalous formal-group lift residual delta(k) mod p
uniformity and correlation test across 4 certified prime-order curves E/F_p
plus an anomalous Smart-attack positive control.

Pure Python standard library, deterministic, strictly unreduced scalar
multiplication (NO k %= r), complete RCB-2016 projective arithmetic over Z/p^2Z,
exact closed-form chi-squared(df=15) p-value, and flat timing-free
ECDLP_RESULT_JSON. (Makes no o(sqrt(r)) general ECDLP claim.)
"""

import json
import math
import statistics
import sys
import time

K_MAX = 1000
N_BINS = 16

CURVES = [
    ("E1", 4001, 1, 27, 4019),
    ("E2", 8009, 1, 77, 7919),
    ("E3", 12007, 1, 28, 12043),
    ("E4", 16001, 1, 26, 15859),
]
ANOM_CONTROL = ("E_anom", 2003, 1, 93, 2003)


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


def count_and_canonical_generator(p: int, a: int, b: int):
    """Exact Legendre point count |E(F_p)| and canonical generator (smallest x>=0, 0<y<p/2)."""
    cnt = 1
    half = (p - 1) // 2
    gen = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
            if gen is None:
                y = sqrt_mod(rhs, p)
                assert y is not None and y != 0
                if y > half:
                    y = p - y
                gen = (x, y)
    return cnt, gen


def ec_add_fp(P, Q, a: int, p: int):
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
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul_fp_unreduced(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_fp(R, Q, a, p)
        Q = ec_add_fp(Q, Q, a, p)
        k >>= 1
    return R


def hensel_lift(x: int, y: int, a: int, b: int, p: int):
    """Minimal Hensel lift (x, y_tilde) in E(Z/p^2Z) via one Newton step."""
    p2 = p * p
    rhs = (x * x * x + a * x + b) % p2
    diff = (rhs - y * y) % p2
    assert diff % p == 0
    inv2y = pow((2 * y) % p, -1, p)
    yt = (y + (diff * inv2y)) % p2
    assert (yt * yt - rhs) % p2 == 0
    return (x, yt, 1)


def rcb_add(P, Q, a: int, b3: int, mod: int):
    """Renes-Costello-Batina (2016) Algorithm 1 complete projective addition over Z/modZ."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (a * (t0 - t2)) % mod
    t4 = (t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_mul_unreduced(k: int, P, a: int, b: int, mod: int):
    """Strictly unreduced binary double-and-add using complete RCB-2016 projective addition."""
    b3 = (3 * b) % mod
    R = (0, 1, 0)  # projective point at infinity
    Q = P
    while k > 0:
        if k & 1:
            R = rcb_add(R, Q, a, b3, mod)
        Q = rcb_add(Q, Q, a, b3, mod)
        k >>= 1
    return R


def chi2_sf_df15(x: float) -> float:
    """Exact upper-tail p-value P(chi^2_15 >= x) = Q(15/2, x/2) via erfc + exact Gamma recurrence."""
    if x <= 0.0:
        return 1.0
    z = x / 2.0
    # Q(1/2, z) = erfc(sqrt(z)); Q(s+1, z) = Q(s, z) + z^s * exp(-z) / Gamma(s+1)
    q = math.erfc(math.sqrt(z))
    log_z = math.log(z)
    for j in range(7):  # s = 1/2, 3/2, ..., 13/2 -> reaches Q(15/2, z)
        s = j + 0.5
        term = math.exp(s * log_z - z - math.lgamma(s + 1.0))
        q += term
    return max(0.0, min(1.0, q))


def pearson(u, v) -> float:
    n = len(u)
    mu = sum(u) / n
    mv = sum(v) / n
    su = sum((a - mu) ** 2 for a in u)
    sv = sum((b - mv) ** 2 for b in v)
    if su == 0.0 or sv == 0.0:
        return 0.0
    return sum((a - mu) * (b - mv) for a, b in zip(u, v)) / math.sqrt(su * sv)


def analyze_curve(cname: str, p: int, a: int, b: int, r: int, k_max: int):
    p2 = p * p
    violations = 0

    disc = (4 * a ** 3 + 27 * b * b) % p
    cnt, P = count_and_canonical_generator(p, a, b)
    if not (is_prime(p) and is_prime(r) and disc != 0 and cnt == r and P is not None):
        violations += 1
        raise RuntimeError(f"Curve certification failed on {cname}: cnt={cnt}, r={r}")
    if ec_mul_fp_unreduced(r, P, a, p) is not None:
        violations += 1
    if ec_mul_fp_unreduced(r - 1, P, a, p) != (P[0], (-P[1]) % p):
        violations += 1

    # Enumerate Q_k = kP for k = 1..k_max
    ell_P = None
    deltas = []
    xs = []
    cur = P
    formal_checks = 0
    for k in range(1, k_max + 1):
        xk, yk = cur
        if yk == 0:
            violations += 1
        Q_lift = hensel_lift(xk, yk, a, b, p)
        R = rcb_mul_unreduced(r, Q_lift, a, b, p2)
        X, Y, Z = R
        # Verify R lies on projective E(Z/p^2Z) and in formal group E_1(Z/p^2Z)
        proj_eq = (Y * Y * Z - (X * X * X + a * X * Z * Z + b * Z * Z * Z)) % p2
        if proj_eq != 0 or Z % p2 != 0 or Y % p == 0:
            violations += 1
        xy_inv = (X * pow(Y, -1, p2)) % p2
        if xy_inv % p != 0:
            violations += 1
        formal_checks += 1
        ell_k = xy_inv // p
        if k == 1:
            ell_P = ell_k
        delta_k = (ell_k - k * ell_P) % p
        if k == 1 and delta_k != 0:
            violations += 1
        deltas.append(delta_k)
        xs.append(xk)
        cur = ec_add_fp(cur, P, a, p)

    # Metrics on delta(k)/p for k = 1..k_max
    u_vals = [d / p for d in deltas]
    x_vals = [x / p for x in xs]

    # (a) 16-bin uniform chi-squared statistic (df=15) and exact p-value
    obs = [0] * N_BINS
    for d in deltas:
        obs[(N_BINS * d) // p] += 1
    exp_eq = k_max / N_BINS
    chi2_equal = sum((o - exp_eq) ** 2 / exp_eq for o in obs)
    pval_equal = chi2_sf_df15(chi2_equal)

    masses = [0] * N_BINS
    for v in range(p):
        masses[(N_BINS * v) // p] += 1
    chi2_exact = sum((o - k_max * m / p) ** 2 / (k_max * m / p) for o, m in zip(obs, masses))
    pval_exact = chi2_sf_df15(chi2_exact)

    # (b) Pearson correlation rho(delta(k)/p, x_k/p)
    rho_dx = pearson(u_vals, x_vals)

    # (c) Even-k vs odd-k mean difference of delta(k)/p (k=1 is index 0 -> odd; k=2 is index 1 -> even)
    odd_u = [u_vals[i] for i in range(0, k_max, 2)]   # k = 1, 3, ..., 999
    even_u = [u_vals[i] for i in range(1, k_max, 2)]  # k = 2, 4, ..., 1000
    mean_even = statistics.mean(even_u)
    mean_odd = statistics.mean(odd_u)
    diff_even_odd = mean_even - mean_odd
    se_diff = math.sqrt(statistics.variance(even_u) / len(even_u) + statistics.variance(odd_u) / len(odd_u))
    t_even_odd = diff_even_odd / se_diff if se_diff > 0 else 0.0

    # Also check excluding k=1 (where delta(1)=0 identically) for sensitivity transparency
    rho_dx_k2 = pearson(u_vals[1:], x_vals[1:])
    diff_eo_k2 = mean_even - statistics.mean(odd_u[1:])

    return {
        "name": cname,
        "p": p,
        "b": b,
        "r": r,
        "P": P,
        "ell_P": ell_P,
        "formal_checks": formal_checks,
        "chi2_equal": chi2_equal,
        "pval_equal": pval_equal,
        "chi2_exact": chi2_exact,
        "pval_exact": pval_exact,
        "bins": obs,
        "rho_dx": rho_dx,
        "rho_dx_k2": rho_dx_k2,
        "mean_even": mean_even,
        "mean_odd": mean_odd,
        "diff_even_odd": diff_even_odd,
        "t_even_odd": t_even_odd,
        "diff_eo_k2": diff_eo_k2,
        "zero_count": sum(1 for d in deltas if d == 0),
        "violations": violations,
    }


def main():
    t0 = time.perf_counter()
    violations = 0
    total_formal_checks = 0
    curves_pass = 0
    curves_pass_exact = 0

    result = {"k_max": K_MAX, "n_bins": N_BINS, "curves_tested": len(CURVES)}
    print("=== T-9851: Non-Anomalous Formal-Group Lift Residual delta(k) mod p ===")

    for cname, p, a, b, r in CURVES:
        if r == p:
            violations += 1
        st = analyze_curve(cname, p, a, b, r, K_MAX)
        violations += st["violations"]
        total_formal_checks += st["formal_checks"]

        pass_eq = (st["pval_equal"] > 0.01) and (abs(st["rho_dx"]) < 0.08)
        pass_ex = (st["pval_exact"] > 0.01) and (abs(st["rho_dx"]) < 0.08)
        if pass_eq:
            curves_pass += 1
        if pass_ex:
            curves_pass_exact += 1

        print(
            f"{cname} (p={p}, b={b}, r={r}, P={st['P']}, ell(P~)={st['ell_P']}): "
            f"chi2_15={st['chi2_equal']:.4f} (p={st['pval_equal']:.4f}; exact-mass chi2={st['chi2_exact']:.4f}, p={st['pval_exact']:.4f}) | "
            f"rho(d,x)={st['rho_dx']:+.5f} (k>=2: {st['rho_dx_k2']:+.5f}) | "
            f"even-odd={st['diff_even_odd']:+.5f} (t={st['t_even_odd']:+.3f}) | "
            f"zeros={st['zero_count']} | pass={pass_eq}"
        )

        result.update({
            f"{cname}_p": p,
            f"{cname}_b": b,
            f"{cname}_r": r,
            f"{cname}_P_x": st["P"][0],
            f"{cname}_P_y": st["P"][1],
            f"{cname}_ell_P": st["ell_P"],
            f"{cname}_formal_checks": st["formal_checks"],
            f"{cname}_chi2_15": round(st["chi2_equal"], 4),
            f"{cname}_pval_15": round(st["pval_equal"], 6),
            f"{cname}_chi2_15_exact_mass": round(st["chi2_exact"], 4),
            f"{cname}_pval_15_exact_mass": round(st["pval_exact"], 6),
            f"{cname}_bins": ",".join(str(x) for x in st["bins"]),
            f"{cname}_rho_dx": round(st["rho_dx"], 6),
            f"{cname}_rho_dx_k2": round(st["rho_dx_k2"], 6),
            f"{cname}_mean_even": round(st["mean_even"], 6),
            f"{cname}_mean_odd": round(st["mean_odd"], 6),
            f"{cname}_diff_even_odd": round(st["diff_even_odd"], 6),
            f"{cname}_t_even_odd": round(st["t_even_odd"], 4),
            f"{cname}_zero_count": st["zero_count"],
            f"{cname}_pass": pass_eq,
        })

    # Anomalous positive control (Smart's attack linearity: delta(k) == 0 for all k!)
    ac = analyze_curve(*ANOM_CONTROL, 200)
    violations += ac["violations"]
    anom_all_zero = (ac["zero_count"] == 200 and ac["ell_P"] != 0)
    if not anom_all_zero:
        violations += 1
    print(
        f"Anomalous control {ac['name']} (p=r={ac['p']}, b={ac['b']}, P={ac['P']}, ell(P~)={ac['ell_P']}): "
        f"zeros={ac['zero_count']}/200 (Smart linearity verified={anom_all_zero}), chi2_15={ac['chi2_equal']:.1f}, p={ac['pval_equal']:.2e}"
    )

    confirmed = (curves_pass == len(CURVES))
    verdict = "CONFIRMED" if confirmed else "REFUTED"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9851_formal_group] elapsed={elapsed:.3f}s\n")
    print(
        f"\nSummary: curves_pass={curves_pass}/4 (exact-mass: {curves_pass_exact}/4), "
        f"verdict={verdict}, formal_checks={total_formal_checks}, "
        f"anom_ctrl_ok={anom_all_zero}, violations={violations}"
    )

    result.update({
        "ok": violations == 0 and anom_all_zero,
        "curves_pass": curves_pass,
        "curves_pass_exact_mass": curves_pass_exact,
        "hypothesis_confirmed": confirmed,
        "verdict": verdict,
        "total_formal_checks": total_formal_checks,
        "anom_ctrl_p": ac["p"],
        "anom_ctrl_ell_P": ac["ell_P"],
        "anom_ctrl_zeros": ac["zero_count"],
        "anom_ctrl_ok": anom_all_zero,
        "violations": violations,
    })
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if result["ok"] else 1)


if __name__ == "__main__":
    main()
