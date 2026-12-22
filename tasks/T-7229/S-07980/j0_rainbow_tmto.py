import json
import math
import random
import time
from math import isqrt


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        l = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        l = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (l * l - x1 - x2) % p
    return (x3, (l * (x1 - x3) - y1) % p)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


def rand_point(b, p, rng):
    while True:
        x = rng.randrange(p)
        y = sqrt_mod((x * x * x + b) % p, p)
        if y is not None and y != 0:
            return (x, y)


def bsgs_order_candidates(P, p):
    w = isqrt(4 * p) // 2 + 2
    lo = p + 1 - w
    span = 2 * w
    s = isqrt(span) + 1
    baby = {}
    R = None
    for j in range(s):
        baby.setdefault(R, []).append(j)
        R = ec_add(R, P, p)
    nsP = ec_neg(ec_mul(s, P, p), p)
    G = ec_neg(ec_mul(lo, P, p), p)
    out = set()
    i = 0
    while i * s <= span:
        for j in baby.get(G, ()):
            m = i * s + j
            if m <= span:
                out.add(lo + m)
        G = ec_add(G, nsP, p)
        i += 1
    return sorted(out)


def find_cube_root(mod, rng):
    # Find primitive cube root of unity mod prime `mod` == 1 (mod 3)
    exp = (mod - 1) // 3
    while True:
        g = rng.randrange(2, mod)
        w = pow(g, exp, mod)
        if w != 1:
            return w


def gen_j0_curves(seed, count):
    rng = random.Random(seed)
    curves = []
    while len(curves) < count:
        p = rng.randrange(1 << 15, 1 << 17) | 1
        if p % 3 != 1 or not is_prime(p):
            continue
        b = rng.randrange(1, p)
        P = rand_point(b, p, rng)
        cands = bsgs_order_candidates(P, p)
        if len(cands) != 1:
            continue
        r = cands[0]
        if r < (1 << 15) or r >= (1 << 17) or not is_prime(r):
            continue
        if ec_mul(r, P, p) is not None:
            continue
        # Verify with a second point
        P2 = rand_point(b, p, rng)
        if ec_mul(r, P2, p) is not None:
            continue
        beta = find_cube_root(p, rng)
        lam = find_cube_root(r, rng)
        # Ensure phi(x,y) = (beta*x, y) corresponds to lam (not lam^2)
        if ec_mul(lam, P, p) != ((beta * P[0]) % p, P[1]):
            lam = (lam * lam) % r
            assert ec_mul(lam, P, p) == ((beta * P[0]) % p, P[1])
        curves.append({
            "p": p,
            "b": b,
            "r": r,
            "P": P,
            "beta": beta,
            "lam": lam,
        })
    return curves


def canonicalize(R, g_size, p, r, beta, beta2, lam, lam2):
    x, y = R
    if g_size == 1:
        return R, 1
    ny = (p - y) % p
    if g_size == 2:
        if ny < y:
            return (x, ny), r - 1
        return R, 1
    # g_size == 6
    best_x, best_y = x, y
    best_m = 1
    bx1 = (beta * x) % p
    bx2 = (beta2 * x) % p
    # Check all 6 orbit elements
    for cx, cm in ((x, 1), (bx1, lam), (bx2, lam2)):
        if (cx, y) < (best_x, best_y):
            best_x, best_y, best_m = cx, y, cm
        if (cx, ny) < (best_x, best_y):
            best_x, best_y, best_m = cx, ny, r - cm
    return (best_x, best_y), best_m


def oechslin_predict(M, T, N_eff):
    m = float(M)
    log_miss = 0.0
    for _ in range(T):
        # 1 - m / N_eff
        p_hit = m / N_eff
        if p_hit >= 1.0:
            return 1.0
        log_miss += math.log1p(-p_hit)
        # m_{k+1} = N_eff * (1 - (1 - 1/N_eff)**m)
        m = -N_eff * math.expm1(m * math.log1p(-1.0 / N_eff))
    return -math.expm1(log_miss)


def run_rainbow(cv, g_size, M, T, J, rng):
    p, r, P = cv["p"], cv["r"], cv["P"]
    beta = cv["beta"]
    beta2 = (beta * beta) % p
    lam = cv["lam"]
    lam2 = (lam * lam) % r
    N_eff = (r - 1) // g_size

    # Precompute jump table
    u_vals = [rng.randrange(1, r) for _ in range(J)]
    J_pts = [ec_mul(u, P, p) for u in u_vals]

    # Per-column salts for independent step functions
    salts = [rng.randrange(1, 1 << 30) for _ in range(T)]

    distinct_states = set()
    endpoints = set()
    all_tracked = True

    for _ in range(M):
        a = rng.randrange(1, r)
        R = ec_mul(a, P, p)
        R, mult = canonicalize(R, g_size, p, r, beta, beta2, lam, lam2)
        a = (a * mult) % r
        for k in range(T):
            distinct_states.add(R)
            h = ((R[0] * 0x9E3779B1 + R[1] * 0x85EBCA77) ^ salts[k]) % J
            R_next = ec_add(R, J_pts[h], p)
            if R_next is None:
                h = (h + 1) % J
                R_next = ec_add(R, J_pts[h], p)
                if R_next is None:
                    h = (h + 1) % J
                    R_next = ec_add(R, J_pts[h], p)
            R, mult = canonicalize(R_next, g_size, p, r, beta, beta2, lam, lam2)
            a = ((a + u_vals[h]) * mult) % r
        endpoints.add(R)
        if ec_mul(a, P, p) != R:
            all_tracked = False

    c_emp = len(distinct_states) / N_eff
    c_pred = oechslin_predict(M, T, N_eff)
    rel_err = (c_emp - c_pred) / c_pred if c_pred > 0 else 0.0
    survival = len(endpoints) / M
    return {
        "c_emp": c_emp,
        "c_pred": c_pred,
        "rel_err": rel_err,
        "survival": survival,
        "distinct_orbits": len(distinct_states),
        "covered_z_r": (len(distinct_states) * g_size) / (r - 1),
        "all_tracked": all_tracked,
    }


def main():
    t0 = time.time()
    curves = gen_j0_curves(87202, 8)
    rng = random.Random(87202 + 999)

    by_quotient_rho = {}
    all_tracked = True
    max_rel_err_j128 = 0.0

    for g_size in (1, 2, 6):
        g_key = f"G_{g_size}"
        by_quotient_rho[g_key] = {}
        for rho in (0.5, 1.0, 2.0):
            rows = []
            for cv in curves:
                N_eff = (cv["r"] - 1) // g_size
                T = max(1, round(math.sqrt(N_eff / 4.0)))
                M = max(1, round(rho * N_eff / T))
                res = run_rainbow(cv, g_size, M, T, 128, rng)
                all_tracked = all_tracked and res["all_tracked"]
                rows.append(res)
            mean_c_emp = sum(x["c_emp"] for x in rows) / len(rows)
            mean_c_pred = sum(x["c_pred"] for x in rows) / len(rows)
            mean_rel_err = (mean_c_emp - mean_c_pred) / mean_c_pred
            mean_survival = sum(x["survival"] for x in rows) / len(rows)
            max_rel_err_j128 = max(max_rel_err_j128, abs(mean_rel_err))
            by_quotient_rho[g_key][str(rho)] = {
                "mean_c_emp": round(mean_c_emp, 5),
                "mean_c_pred": round(mean_c_pred, 5),
                "rel_err": round(mean_rel_err, 5),
                "mean_survival": round(mean_survival, 5),
            }

    # Matched absolute budget test (small-rho regime where G_6 is ~50% covered)
    matched_ratios_g6_g1 = []
    matched_ratios_g6_g2 = []
    for cv in curves:
        N6 = (cv["r"] - 1) // 6
        T_abs = max(1, round(math.sqrt(N6 / 4.0)))
        M_abs = max(1, round(0.7 * N6 / T_abs))
        r1 = run_rainbow(cv, 1, M_abs, T_abs, 128, rng)
        r2 = run_rainbow(cv, 2, M_abs, T_abs, 128, rng)
        r6 = run_rainbow(cv, 6, M_abs, T_abs, 128, rng)
        all_tracked = all_tracked and r1["all_tracked"] and r2["all_tracked"] and r6["all_tracked"]
        matched_ratios_g6_g1.append(r6["covered_z_r"] / r1["covered_z_r"])
        matched_ratios_g6_g2.append(r6["covered_z_r"] / r2["covered_z_r"])

    # J-sweep on G_6 at rho = 1.0
    j_sweep = {}
    for J in (16, 64, 256):
        gaps = []
        c_emps = []
        c_preds = []
        for cv in curves:
            N6 = (cv["r"] - 1) // 6
            T = max(1, round(math.sqrt(N6 / 4.0)))
            M = max(1, round(1.0 * N6 / T))
            res = run_rainbow(cv, 6, M, T, J, rng)
            all_tracked = all_tracked and res["all_tracked"]
            gaps.append(res["c_pred"] - res["c_emp"])
            c_emps.append(res["c_emp"])
            c_preds.append(res["c_pred"])
        j_sweep[str(J)] = {
            "mean_c_emp": round(sum(c_emps) / len(c_emps), 5),
            "mean_c_pred": round(sum(c_preds) / len(c_preds), 5),
            "mean_deficit": round(sum(gaps) / len(gaps), 5),
        }

    ok = bool(all_tracked and max_rel_err_j128 < 0.05)
    out = {
        "ok": ok,
        "curves": len(curves),
        "r_range": [min(c["r"] for c in curves), max(c["r"] for c in curves)],
        "all_tracked": all_tracked,
        "max_rel_err_j128": round(max_rel_err_j128, 5),
        "by_quotient_rho": by_quotient_rho,
        "matched_budget": {
            "mean_g6_over_g1": round(sum(matched_ratios_g6_g1) / len(matched_ratios_g6_g1), 4),
            "mean_g6_over_g2": round(sum(matched_ratios_g6_g2) / len(matched_ratios_g6_g2), 4),
        },
        "j_sweep": j_sweep,
        "no_sub_sqrt_claim": True,
        "secs": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out))


if __name__ == "__main__":
    main()
