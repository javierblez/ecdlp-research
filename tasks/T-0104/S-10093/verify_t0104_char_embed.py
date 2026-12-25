#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-0104 (Character Non-Leakage,
Unconditional Embedding-Degree k >= 3 Barrier, Anomalous Locus 4p - 1 = 3v^2,
and Cubic-Character Mod-9 Orbit Dichotomy on Prime-Order Pseudo-Mersenne j=0 Curves).
"""

import json
import math
import random
import sys
import time

SEED = 1049
BIT_SIZES = (14, 16, 18, 20, 22)
SAMPLE_PTS = 600


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def factor_int(n: int) -> dict:
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def sqrt_mod_p(a: int, p: int):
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
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    """Unreduced binary double-and-add scalar multiplication."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def cornacchia_4p(p: int):
    r0 = sqrt_mod_p(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    v = math.isqrt(rem // 3)
    assert b * b + 3 * v * v == 4 * p
    traces = {b, -b}
    if (b + 3 * v) % 2 == 0:
        traces.add((b + 3 * v) // 2)
        traces.add(-(b + 3 * v) // 2)
    if (b - 3 * v) % 2 == 0:
        traces.add((b - 3 * v) // 2)
        traces.add(-(b - 3 * v) // 2)
    return sorted(traces), b, v


def find_cube_root_unity(p: int) -> int:
    for g in range(2, p):
        beta = pow(g, (p - 1) // 3, p)
        if beta != 1 and (beta * beta + beta + 1) % p == 0:
            return beta
    raise RuntimeError(f"No cube root mod {p}")


def mult_order(a: int, mod: int) -> int:
    """Exact multiplicative order of a mod prime mod."""
    a %= mod
    assert a != 0
    ord_v = mod - 1
    for q, e in factor_int(ord_v).items():
        for _ in range(e):
            if pow(a, ord_v // q, mod) == 1:
                ord_v //= q
            else:
                break
    return ord_v


def generate_pm_j0_curve(k: int, target_mod9=None):
    base = 1 << k
    for c in range(1, 5000):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        if target_mod9 is not None and p % 9 != target_mod9:
            continue
        traces, _, _ = cornacchia_4p(p)
        cand_orders = [p + 1 - t for t in traces if is_prime(p + 1 - t) and (p + 1 - t) != p]
        if not cand_orders:
            continue
        for b in range(1, 200):
            pts = []
            x = 1
            while len(pts) < 3:
                rhs = (x * x * x + b) % p
                y = sqrt_mod_p(rhs, p)
                if y is not None and y != 0:
                    pts.append((x, y))
                x += 1
            matched = [r for r in cand_orders if all(ec_mul(r, pt, p) is None for pt in pts)]
            if len(matched) == 1:
                r = matched[0]
                assert r * r > 16 * p
                beta = find_cube_root_unity(p)
                P = pts[0]
                lam = find_cube_root_unity(r)
                if ec_mul(lam, P, p) != ((beta * P[0]) % p, P[1]):
                    lam = (r - 1 - lam) % r
                assert ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1])
                t_tr = p + 1 - r
                assert (4 * p - t_tr * t_tr) % 3 == 0
                v_cm = math.isqrt((4 * p - t_tr * t_tr) // 3)
                assert t_tr * t_tr + 3 * v_cm * v_cm == 4 * p
                return {
                    "k": k,
                    "c": c,
                    "p": p,
                    "b": b,
                    "r": r,
                    "t": t_tr,
                    "v": v_cm,
                    "beta": beta,
                    "lam": lam,
                    "P": P,
                }
    raise RuntimeError(f"No PM j=0 curve for k={k}, mod9={target_mod9}")


def exact_order_legendre_j0(p: int, b: int) -> int:
    total = 1 + p
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            continue
        total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def main() -> int:
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Certify the sparse anomalous j=0 witness p = 2^6 - 3 = 61 (4*61 - 1 = 243 = 3 * 9^2)
    p_anom = 61
    assert p_anom == (1 << 6) - 3 and is_prime(p_anom) and 4 * p_anom - 1 == 3 * 9 * 9
    anom_b = None
    for b_cand in range(1, p_anom):
        if exact_order_legendre_j0(p_anom, b_cand) == p_anom:
            anom_b = b_cand
            break
    if anom_b is None:
        violations += 1

    # 2. Generate 6 certified prime-order pseudo-Mersenne j=0 curves:
    #    - 5 smallest-c curves for k in {14, 16, 18, 20, 22} (covering p == 1 and 4 mod 9)
    #    - 1 explicit p == 7 (mod 9) curve at k=18 so ALL THREE classes {1, 4, 7} mod 9 are tested!
    specs = [(k, None, f"k{k}") for k in BIT_SIZES] + [(18, 7, "k18_mod9_7")]
    flat = {}
    mod9_1_count = 0
    mod9_47_count = 0
    total_embed_ge3 = 0
    total_orbit_checks = 0
    total_orbit_passed = 0
    max_chi2_stat = 0.0

    for k, target_m9, tag in specs:
        curve = generate_pm_j0_curve(k, target_m9)
        p, r, b_coeff, P, beta = curve["p"], curve["r"], curve["b"], curve["P"], curve["beta"]
        exp3 = (p - 1) // 3
        chi3_beta = pow(beta, exp3, p)
        embed_deg = mult_order(p, r)

        # Verify unconditional barriers: t != 0, r != p, r ∤ (p-1), r ∤ (p+1), embed_deg >= 3
        if curve["t"] == 0 or r == p or (p - 1) % r == 0 or (p + 1) % r == 0 or embed_deg < 3:
            violations += 1
        else:
            total_embed_ge3 += 1

        # Verify mod-9 cubic-character dichotomy across SAMPLE_PTS uniform points Q = [n]P
        if p % 9 == 1:
            mod9_1_count += 1
            if chi3_beta != 1:
                violations += 1
        else:
            mod9_47_count += 1
            if chi3_beta == 1 or chi3_beta not in (beta, (beta * beta) % p):
                violations += 1

        # Sample uniform scalars n in [1, r-1]: test orbit cubic-character law AND
        # chi-squared independence of chi_3(x(Q)) vs (n mod 3) when p == 1 (mod 9)
        beta2 = (beta * beta) % p
        char_vals = [1, beta, beta2]
        char_idx = {v: i for i, v in enumerate(char_vals)}
        contingency = [[0, 0, 0] for _ in range(3)]  # [n % 3][chi3_idx]
        orbit_pass_k = 0

        for _ in range(SAMPLE_PTS):
            n = rng.randrange(1, r)
            Q = ec_mul(n, P, p)
            x, _y = Q
            if x == 0:
                continue
            total_orbit_checks += 1
            c0 = pow(x, exp3, p)
            c1 = pow((beta * x) % p, exp3, p)
            c2 = pow((beta2 * x) % p, exp3, p)
            if p % 9 == 1:
                if c0 == c1 == c2:
                    orbit_pass_k += 1
                    total_orbit_passed += 1
                else:
                    violations += 1
            else:
                if {c0, c1, c2} == {1, beta, beta2}:
                    orbit_pass_k += 1
                    total_orbit_passed += 1
                else:
                    violations += 1
            contingency[n % 3][char_idx[c0]] += 1

        # Compute Pearson chi-square statistic (df=4) testing independence of chi_3(x(Q)) and n mod 3
        N_tot = sum(sum(row) for row in contingency)
        row_sums = [sum(row) for row in contingency]
        col_sums = [sum(contingency[i][j] for i in range(3)) for j in range(3)]
        chi2 = 0.0
        for i in range(3):
            for j in range(3):
                exp_ij = row_sums[i] * col_sums[j] / N_tot
                if exp_ij > 0:
                    chi2 += (contingency[i][j] - exp_ij) ** 2 / exp_ij
        if chi2 > max_chi2_stat:
            max_chi2_stat = chi2

        flat[f"{tag}_p"] = p
        flat[f"{tag}_c"] = curve["c"]
        flat[f"{tag}_p_mod9"] = p % 9
        flat[f"{tag}_b"] = b_coeff
        flat[f"{tag}_r"] = r
        flat[f"{tag}_embed_deg"] = embed_deg
        flat[f"{tag}_embed_ratio_r"] = round(embed_deg / (r - 1), 4)
        flat[f"{tag}_chi3_beta_is_1"] = chi3_beta == 1
        flat[f"{tag}_chi2_df4"] = round(chi2, 4)

        print(
            f"[{tag}] p=2^{k}-{curve['c']}={p} (mod9={p%9}) b={b_coeff} r={r} "
            f"ord_r(p)={embed_deg} ({embed_deg/(r-1):.3f}*(r-1)) "
            f"chi3(beta)==1:{chi3_beta==1} chi2(df=4)={chi2:.3f}",
            file=sys.stderr,
        )

    elapsed_s = time.perf_counter() - t0
    print(
        f"[verify_t0104_char_embed] anom_p61_b={anom_b} orbits={total_orbit_passed}/{total_orbit_checks} "
        f"embed>=3:{total_embed_ge3}/{len(specs)} max_chi2={max_chi2_stat:.3f} elapsed_s={elapsed_s:.4f}",
        file=sys.stderr,
    )

    result = {
        "task": "T-0104",
        "seed": SEED,
        "curves_tested": len(specs),
        "mod9_eq1_curves": mod9_1_count,
        "mod9_eq47_curves": mod9_47_count,
        "anomalous_witness_p": p_anom,
        "anomalous_witness_b": anom_b,
        "embed_deg_ge3_count": total_embed_ge3,
        "orbit_dichotomy_checks": total_orbit_checks,
        "orbit_dichotomy_passed": total_orbit_passed,
        "max_chi2_df4": round(max_chi2_stat, 4),
        "violations": violations,
        "ok": (
            violations == 0
            and anom_b is not None
            and total_embed_ge3 == len(specs)
            and total_orbit_passed == total_orbit_checks
        ),
    }
    result.update(flat)
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
