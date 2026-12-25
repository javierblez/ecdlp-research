#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9331 (Wave R1067 on T-0001):
Division polynomial degree growth vs. r and Brent Pollard-rho Omega(sqrt(r)) scaling
across 8 certified prime-order subgroups over:
  p in {1009, 2017, 4001, 8009, 10007, 20011, 40009, 80021}.

1. Certifies 8 prime-order short-Weierstrass curves E/F_p : y^2 = x^3 + x + b via exact
   Legendre counts (p <= 20011) or Shanks-Mestre BSGS (p = 40009, 80021) + unreduced
   [r]P = O and [r-1]P = -P.
2. Computes exact symbolic reduced division polynomials f_1..f_15 over F_p[x] on all 8
   curves verifying deg(f_n) = (n^2-1)/2 (odd) and (n^2-4)/2 (even, deg(psi_n^2) = n^2-1,
   asymptotic ~n^2/2), plus numerical division-polynomial scalar-mul x([n]P) = phi_n/psi_n^2
   checks up to n = min(r_min//2, 200).
3. Runs 8 curves x 20 uniform ECDLP instances = 160 solves via Pollard's rho with Brent's
   cycle-finding algorithm (plus BSGS reference), writes deterministic results.csv
   (160 data rows), verifies 160/160 unreduced [n]P = Q recoveries (violations = 0), and
   confirms log-log regression slope in [0.45, 0.55] with R^2 > 0.95.
"""

import csv
import json
import math
import random
import sys
import time

SEED = 9331
PRIMES = [1009, 2017, 4001, 8009, 10007, 20011, 40009, 80021]
SOLVES_PER_CURVE = 20
SYM_MAX_N = 15


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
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


def tonelli_shanks(n: int, p: int):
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
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact binary double-and-add with NO modular reduction of k."""
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def exact_order(a: int, b: int, p: int) -> int:
    if p <= 20011:
        exp = (p - 1) // 2
        total = p + 1
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            if rhs != 0:
                total += 1 if pow(rhs, exp, p) == 1 else -1
        return total

    # Shanks-Mestre BSGS over Hasse interval
    bound = int(2 * math.isqrt(p)) + 2
    lo = p + 1 - bound
    hi = p + 1 + bound
    rng = random.Random(p * 103 + a * 17 + b)
    cands = None
    for _ in range(30):
        x = rng.randrange(p)
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is None:
            continue
        P = (x, y)
        m = math.isqrt(2 * bound) + 2
        baby = {}
        cur = None
        for j in range(m):
            baby.setdefault(ec_neg(cur, p), []).append(j)
            cur = ec_add(cur, P, a, p)
        step = cur
        cur = ec_mul_unreduced(lo, P, a, p)
        hits = []
        for i in range((hi - lo) // m + 2):
            if cur in baby:
                for j in baby[cur]:
                    n = lo + i * m + j
                    if lo <= n <= hi:
                        hits.append(n)
            cur = ec_add(cur, step, a, p)
        cands = set(hits) if cands is None else (cands & set(hits))
        if len(cands) == 1:
            return next(iter(cands))
    raise RuntimeError(f"Could not determine exact order for p={p}, a={a}, b={b}")


def find_prime_order_curve(p: int):
    a = 1
    for b in range(1, 200):
        if (4 * a ** 3 + 27 * b ** 2) % p == 0:
            continue
        r = exact_order(a, b, p)
        if r != p and is_prime(r):
            P = None
            for x in range(1, p):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P = (x, y)
                    break
            assert P is not None
            assert ec_mul_unreduced(r, P, a, p) is None
            assert ec_mul_unreduced(r - 1, P, a, p) == ec_neg(P, p)
            return a, b, r, P
    raise RuntimeError(f"No prime-order curve found for p={p}")


# Symbolic F_p[x] arithmetic for division polynomials
def poly_trim(f, p):
    f = [c % p for c in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def poly_sub(f, g, p):
    n = max(len(f), len(g))
    res = [0] * n
    for i in range(len(f)):
        res[i] = (res[i] + f[i]) % p
    for i in range(len(g)):
        res[i] = (res[i] - g[i]) % p
    return poly_trim(res, p)


def poly_mul(f, g, p):
    if not f or not g:
        return []
    res = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                res[i + j] = (res[i + j] + a * b) % p
    return poly_trim(res, p)


def verify_symbolic_divpolys(a: int, b: int, p: int, max_n: int):
    four_y2 = poly_trim([4 * b, 4 * a, 0, 4], p)
    sixteen_y4 = poly_mul(four_y2, four_y2, p)
    f = {
        0: [],
        1: [1],
        2: [1],
        3: poly_trim([(-a * a) % p, 12 * b, 6 * a, 0, 3], p),
        4: poly_trim(
            [(-2 * a ** 3 - 16 * b ** 2) % p, (-8 * a * b) % p, (-10 * a ** 2) % p, 40 * b, 10 * a, 0, 2],
            p,
        ),
    }
    for n in range(5, max_n + 1):
        if n % 2 == 1:
            m = n // 2
            t1 = poly_mul(f[m + 2], poly_mul(f[m], poly_mul(f[m], f[m], p), p), p)
            t2 = poly_mul(f[m - 1], poly_mul(f[m + 1], poly_mul(f[m + 1], f[m + 1], p), p), p)
            if m % 2 == 0:
                f[n] = poly_sub(poly_mul(sixteen_y4, t1, p), t2, p)
            else:
                f[n] = poly_sub(t1, poly_mul(sixteen_y4, t2, p), p)
        else:
            m = n // 2
            t1 = poly_mul(f[m + 2], poly_mul(f[m - 1], f[m - 1], p), p)
            t2 = poly_mul(f[m - 2], poly_mul(f[m + 1], f[m + 1], p), p)
            f[n] = poly_mul(f[m], poly_sub(t1, t2, p), p)

    v = 0
    for n in range(1, max_n + 1):
        deg = len(f[n]) - 1
        exp_deg = (n * n - 1) // 2 if n % 2 == 1 else (n * n - 4) // 2
        if deg != exp_deg:
            v += 1
    return v, len(f[max_n]) - 1


def verify_numerical_divpoly_eval(P, a: int, b: int, p: int, max_n: int) -> int:
    """Evaluate psi_n(x_P, y_P) numerically up to max_n and check x([n]P) = phi_n / psi_n^2."""
    x, y = P
    y2 = (x * x * x + a * x + b) % p
    four_y2 = (4 * y2) % p
    sixteen_y4 = (four_y2 * four_y2) % p
    # Reduced values f_n(x) where psi_n = f_n (odd) and psi_n = 2*y*f_n (even)
    f = [0] * (max_n + 3)
    f[1] = 1
    f[2] = 1
    f[3] = (3 * x ** 4 + 6 * a * x ** 2 + 12 * b * x - a ** 2) % p
    f[4] = (
        2 * x ** 6
        + 10 * a * x ** 4
        + 40 * b * x ** 3
        - 10 * a ** 2 * x ** 2
        - 8 * a * b * x
        - 2 * a ** 3
        - 16 * b ** 2
    ) % p
    for n in range(5, max_n + 2):
        if n % 2 == 1:
            m = n // 2
            t1 = (f[m + 2] * pow(f[m], 3, p)) % p
            t2 = (f[m - 1] * pow(f[m + 1], 3, p)) % p
            f[n] = (sixteen_y4 * t1 - t2) % p if m % 2 == 0 else (t1 - sixteen_y4 * t2) % p
        else:
            m = n // 2
            t1 = (f[m + 2] * f[m - 1] * f[m - 1]) % p
            t2 = (f[m - 2] * f[m + 1] * f[m + 1]) % p
            f[n] = (f[m] * (t1 - t2)) % p

    # Full psi_n values
    two_y = (2 * y) % p
    psi = [0] * (max_n + 2)
    for n in range(1, max_n + 2):
        psi[n] = f[n] if n % 2 == 1 else (two_y * f[n]) % p

    violations = 0
    cur = P
    for n in range(2, max_n + 1):
        cur = ec_add(cur, P, a, p)
        if cur is None:
            if psi[n] != 0:
                violations += 1
            continue
        psi_n2 = (psi[n] * psi[n]) % p
        if psi_n2 == 0:
            violations += 1
            continue
        phi_n = (x * psi_n2 - psi[n - 1] * psi[n + 1]) % p
        x_div = (phi_n * pow(psi_n2, -1, p)) % p
        if x_div != cur[0]:
            violations += 1
    return violations


def solve_brent_pollard_rho(P, Q, a: int, p: int, r: int, rng: random.Random):
    """Pollard's rho with Brent's cycle-finding algorithm (Teske-16 additive walk)."""
    L = 16
    total_ops = 0
    for _ in range(30):
        branches = []
        for _ in range(L):
            aj = rng.randrange(1, r)
            bj = rng.randrange(1, r)
            Mj = ec_add(ec_mul_unreduced(aj, P, a, p), ec_mul_unreduced(bj, Q, a, p), a, p)
            if Mj is None:
                aj = (aj + 1) % r or 1
                Mj = ec_add(ec_mul_unreduced(aj, P, a, p), ec_mul_unreduced(bj, Q, a, p), a, p)
            branches.append((aj, bj, Mj))

        def step(R, ca, cb):
            idx = R[0] % L if R is not None else 0
            aj, bj, Mj = branches[idx]
            return ec_add(R, Mj, a, p), (ca + aj) % r, (cb + bj) % r

        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        R0 = ec_add(ec_mul_unreduced(a0, P, a, p), ec_mul_unreduced(b0, Q, a, p), a, p)

        # Brent's cycle-finding: tortoise = R0, hare advances in powers of 2
        power = 1
        lam_len = 1
        tort_R, tort_a, tort_b = R0, a0, b0
        hare_R, hare_a, hare_b = step(R0, a0, b0)
        total_ops += 1
        cap = int(16 * math.sqrt(r)) + 400
        steps_used = 1
        found = False
        while steps_used < cap:
            if hare_R == tort_R:
                db = (hare_b - tort_b) % r
                if db != 0:
                    n = ((tort_a - hare_a) * pow(db, -1, r)) % r
                    if ec_mul_unreduced(n, P, a, p) == Q:
                        return n, total_ops
                found = True
                break
            if power == lam_len:
                tort_R, tort_a, tort_b = hare_R, hare_a, hare_b
                power <<= 1
                lam_len = 0
            hare_R, hare_a, hare_b = step(hare_R, hare_a, hare_b)
            total_ops += 1
            steps_used += 1
            lam_len += 1
        if found:
            continue
    raise RuntimeError("Brent Pollard rho failed to solve")


def solve_bsgs(P, Q, a: int, p: int, r: int):
    m = math.isqrt(r) + 1
    baby = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    neg_mP = ec_neg(cur, p)
    gamma = Q
    for i in range(m + 1):
        if gamma in baby:
            return (i * m + baby[gamma]) % r, ops
        gamma = ec_add(gamma, neg_mP, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def ols_loglog(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    slope = sxy / sxx
    intercept = my - slope * mx
    r2 = (sxy * sxy) / (sxx * syy) if syy > 0 else 1.0
    return slope, intercept, r2


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curves = []
    for p in PRIMES:
        a, b, r, P = find_prime_order_curve(p)
        curves.append((p, a, b, r, P))
    r_min = min(c[3] for c in curves)
    num_check_n = min(r_min // 2, 200)

    csv_rows = []
    log_rs = []
    log_brent_means = []
    log_bsgs_means = []

    results = {
        "task": "T-9331",
        "seed": SEED,
        "curves_tested": len(curves),
        "solves_per_curve": SOLVES_PER_CURVE,
        "r_min": r_min,
        "sym_max_n": SYM_MAX_N,
        "num_divpoly_max_n": num_check_n,
    }

    total_sym_checks = 0
    total_num_checks = 0
    total_solves_verified = 0

    for idx, (p, a, b, r, P) in enumerate(curves):
        v_sym, deg_max = verify_symbolic_divpolys(a, b, p, SYM_MAX_N)
        v_num = verify_numerical_divpoly_eval(P, a, b, p, num_check_n)
        violations += v_sym + v_num
        total_sym_checks += SYM_MAX_N
        total_num_checks += num_check_n - 1

        brent_ops_list = []
        bsgs_ops_list = []
        divpoly_r_deg = (r * r - 1) // 2

        for j in range(SOLVES_PER_CURVE):
            n_true = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n_true, P, a, p)
            n_brent, ops_brent = solve_brent_pollard_rho(P, Q, a, p, r, rng)
            n_bsgs, ops_bsgs = solve_bsgs(P, Q, a, p, r)
            ok_row = (
                n_brent == n_true
                and n_bsgs == n_true
                and ec_mul_unreduced(n_brent, P, a, p) == Q
            )
            if not ok_row:
                violations += 1
            brent_ops_list.append(ops_brent)
            bsgs_ops_list.append(ops_bsgs)
            total_solves_verified += 1
            csv_rows.append({
                "curve_idx": idx,
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "instance_idx": j,
                "n_true": n_true,
                "n_recovered": n_brent,
                "verified": 1 if ok_row else 0,
                "brent_rho_ops": ops_brent,
                "bsgs_ops": ops_bsgs,
                "divpoly_r_deg": divpoly_r_deg,
            })

        mean_brent = sum(brent_ops_list) / len(brent_ops_list)
        mean_bsgs = sum(bsgs_ops_list) / len(bsgs_ops_list)
        log_rs.append(math.log(r))
        log_brent_means.append(math.log(mean_brent))
        log_bsgs_means.append(math.log(mean_bsgs))

        pfx = f"p{p}"
        results[f"{pfx}_b"] = b
        results[f"{pfx}_r"] = r
        results[f"{pfx}_brent_mean_ops"] = round(mean_brent, 2)
        results[f"{pfx}_brent_over_sqrt_r"] = round(mean_brent / math.sqrt(r), 4)
        results[f"{pfx}_bsgs_mean_ops"] = round(mean_bsgs, 2)
        results[f"{pfx}_divpoly_max_deg"] = deg_max

        print(
            f"[p={p:5d}] b={b:2d} r={r:5d} | divpoly(f_{SYM_MAX_N})={deg_max} num_eval(1..{num_check_n}) ok "
            f"| brent_rho={mean_brent:6.1f} ({mean_brent/math.sqrt(r):.3f}*sqrt(r)) bsgs={mean_bsgs:6.1f}",
            file=sys.stderr,
        )

    # Write deterministic results.csv (160 data rows)
    fieldnames = [
        "curve_idx", "p", "a", "b", "r", "instance_idx",
        "n_true", "n_recovered", "verified", "brent_rho_ops", "bsgs_ops", "divpoly_r_deg",
    ]
    with open("results.csv", "w", newline="") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(csv_rows)

    slope_brent, _, r2_brent = ols_loglog(log_rs, log_brent_means)
    slope_bsgs, _, r2_bsgs = ols_loglog(log_rs, log_bsgs_means)

    results["csv_rows"] = len(csv_rows)
    results["total_sym_divpoly_checks"] = total_sym_checks
    results["total_num_divpoly_checks"] = total_num_checks
    results["total_solves_verified"] = total_solves_verified
    results["loglog_slope_brent_rho"] = round(slope_brent, 4)
    results["loglog_r2_brent_rho"] = round(r2_brent, 6)
    results["loglog_slope_bsgs"] = round(slope_bsgs, 4)
    results["loglog_r2_bsgs"] = round(r2_bsgs, 6)
    results["violations"] = violations
    results["ok"] = (
        violations == 0
        and len(csv_rows) == 160
        and total_solves_verified == 160
        and 0.45 <= slope_brent <= 0.55
        and r2_brent > 0.95
        and 0.45 <= slope_bsgs <= 0.55
        and r2_bsgs > 0.95
    )

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_r1067] csv_rows={len(csv_rows)} solves={total_solves_verified} "
        f"brent_slope={slope_brent:.4f} (R2={r2_brent:.5f}) bsgs_slope={slope_bsgs:.4f} "
        f"(R2={r2_bsgs:.5f}) violations={violations} elapsed_s={elapsed:.4f}",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
