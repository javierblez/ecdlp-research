#!/usr/bin/env python3
"""
Deterministic pure-stdlib cost-accounting calibrator for T-9295 (closing Wave R964 on T-0104):
Directly compares on the 5 certified prime-order pseudo-Mersenne j = 0 curves from T-9294
(k in {12, 14, 16, 18, 20}):
  1. Plain Pollard rho (0 preprocessing, O(1) memory, ~sqrt(pi*r/2) ops/instance);
  2. Calibrated G_6 order-6 automorphism Pollard rho baseline with window-6 doubling escape
     (0 preprocessing, O(1) memory, ~sqrt(pi*r/12) ops/instance, sqrt(6) speedup);
  3. Beta-symmetric CM factor-base 2-split index calculus (separating one-time factor-base
     build + relation collection + sparse linear algebra preprocessing from per-instance
     2-split descent cost and O(sqrt(r)) memory).

All scalar multiplications are unreduced (no k %= r). Every solved instance verifies
[n]P = Q and every 2-split verifies U + V = Q (violations = 0).
"""

import json
import math
import random
import sys
import time

SEED = 9295
K_LIST = [12, 14, 16, 18, 20]
RHO_SOLVES_PER_CURVE = 30
FB_TARGETS_PER_CURVE = 50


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


def find_beta(p: int) -> int:
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1:
            return b
    raise RuntimeError("No primitive cube root")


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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul_unreduced(n: int, P, p: int):
    if n == 0 or P is None:
        return None
    if n < 0:
        P = ec_neg(P, p)
        n = -n
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def cornacchia_4p(p: int):
    r0 = tonelli_shanks(p - 3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    s = math.isqrt((4 * p - b * b) // 3)
    assert b * b + 3 * s * s == 4 * p
    return b, s


def exact_order_j0(b: int, p: int) -> int:
    L, S = cornacchia_4p(p)
    t1, t2, t3 = L, (L + 3 * S) // 2, (L - 3 * S) // 2
    alive = sorted(set([
        p + 1 - t1, p + 1 + t1,
        p + 1 - t2, p + 1 + t2,
        p + 1 - t3, p + 1 + t3,
    ]))
    rng = random.Random(p * 43 + b)
    for _ in range(30):
        x = rng.randrange(1, p)
        y = tonelli_shanks((x * x * x + b) % p, p)
        if y is None:
            continue
        P = (x, y)
        alive = [N for N in alive if ec_mul_unreduced(N, P, p) is None]
        if len(alive) == 1:
            return alive[0]
    raise RuntimeError("Ambiguous order")


def find_certified_curve(k: int):
    for c in range(1, 500, 2):
        p = (1 << k) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        for b in range(1, 50):
            r = exact_order_j0(b, p)
            if r != p and is_prime(r) and r % 6 == 1:
                beta = find_beta(p)
                P = None
                for x in range(1, p):
                    y = tonelli_shanks((x * x * x + b) % p, p)
                    if y is not None and y != 0:
                        P = (x, y)
                        break
                assert P is not None
                assert ec_mul_unreduced(r, P, p) is None
                assert ec_mul_unreduced(r - 1, P, p) == ec_neg(P, p)
                phiP = ((beta * P[0]) % p, P[1])
                lam = None
                for g in range(2, r):
                    c1 = pow(g, (r - 1) // 3, r)
                    if c1 != 1:
                        if ec_mul_unreduced(c1, P, p) == phiP:
                            lam = c1
                            break
                        c2 = (c1 * c1) % r
                        if ec_mul_unreduced(c2, P, p) == phiP:
                            lam = c2
                            break
                        break
                assert lam is not None and (lam * lam + lam + 1) % r == 0
                return p, c, b, r, beta, lam, P
    raise RuntimeError(f"No curve for k={k}")


def g6_canon(R, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    if R is None:
        return None, 1
    x, y = R
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x <= x1 and x <= x2:
        cx, u = x, 1
    elif x1 <= x and x1 <= x2:
        cx, u = x1, lam
    else:
        cx, u = x2, lam2
    ny = (p - y) % p
    if ny < y:
        cy = ny
        u = (r - u) % r
    else:
        cy = y
    return (cx, cy), u


def solve_plain_rho(P, Q, p: int, r: int, rng: random.Random):
    L = 16
    total_ops = 0
    for _ in range(25):
        branches = []
        for _ in range(L):
            aj = rng.randrange(1, r)
            bj = rng.randrange(1, r)
            Mj = ec_add(ec_mul_unreduced(aj, P, p), ec_mul_unreduced(bj, Q, p), p)
            if Mj is None:
                aj = (aj + 1) % r or 1
                Mj = ec_add(ec_mul_unreduced(aj, P, p), ec_mul_unreduced(bj, Q, p), p)
            branches.append((aj, bj, Mj))
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = ec_add(ec_mul_unreduced(a, P, p), ec_mul_unreduced(b, Q, p), p)
        visited = {}
        cap = int(12 * math.sqrt(r)) + 200
        for _ in range(cap):
            if R in visited:
                a0, b0 = visited[R]
                db = (b - b0) % r
                if db != 0:
                    n = ((a0 - a) * pow(db, -1, r)) % r
                    if ec_mul_unreduced(n, P, p) == Q:
                        return n, total_ops
                break
            visited[R] = (a, b)
            idx = R[0] % L if R is not None else 0
            aj, bj, Mj = branches[idx]
            R = ec_add(R, Mj, p)
            a = (a + aj) % r
            b = (b + bj) % r
            total_ops += 1
    raise RuntimeError("Plain rho failed")


def solve_g6_rho(P, Q, p: int, r: int, beta: int, lam: int, rng: random.Random):
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    L = 16
    total_ops = 0
    for _ in range(25):
        branches = []
        for _ in range(L):
            aj = rng.randrange(1, r)
            bj = rng.randrange(1, r)
            Mj = ec_add(ec_mul_unreduced(aj, P, p), ec_mul_unreduced(bj, Q, p), p)
            if Mj is None:
                aj = (aj + 1) % r or 1
                Mj = ec_add(ec_mul_unreduced(aj, P, p), ec_mul_unreduced(bj, Q, p), p)
            branches.append((aj, bj, Mj))
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = ec_add(ec_mul_unreduced(a, P, p), ec_mul_unreduced(b, Q, p), p)
        R, u = g6_canon(R, beta, beta2, lam, lam2, p, r)
        a = (a * u) % r
        b = (b * u) % r
        visited = {}
        recent = []
        cap = int(12 * math.sqrt(r)) + 200
        for _ in range(cap):
            if R in visited:
                a0, b0 = visited[R]
                db = (b - b0) % r
                if db != 0:
                    n = ((a0 - a) * pow(db, -1, r)) % r
                    if ec_mul_unreduced(n, P, p) == Q:
                        return n, total_ops
                break
            visited[R] = (a, b)
            idx = R[0] % L if R is not None else 0
            aj, bj, Mj = branches[idx]
            R_next = ec_add(R, Mj, p)
            a_next = (a + aj) % r
            b_next = (b + bj) % r
            total_ops += 1
            R_next, u = g6_canon(R_next, beta, beta2, lam, lam2, p, r)
            a_next = (a_next * u) % r
            b_next = (b_next * u) % r
            if R_next in recent:
                R_next = ec_add(R, R, p)
                a_next = (2 * a) % r
                b_next = (2 * b) % r
                total_ops += 1
                R_next, u = g6_canon(R_next, beta, beta2, lam, lam2, p, r)
                a_next = (a_next * u) % r
                b_next = (b_next * u) % r
            recent.append(R)
            if len(recent) > 6:
                recent.pop(0)
            R, a, b = R_next, a_next, b_next
    raise RuntimeError("G_6 rho failed")


def linreg_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    results = {
        "task": "T-9295",
        "seed": SEED,
        "curves_tested": len(K_LIST),
        "rho_solves_per_curve": RHO_SOLVES_PER_CURVE,
        "fb_targets_per_curve": FB_TARGETS_PER_CURVE,
    }

    log_rs = []
    log_plain = []
    log_g6 = []
    log_fb_per_inst = []
    log_fb_preproc = []
    rho_speedups = []
    total_rho_verified = 0
    total_fb_verified = 0

    for k in K_LIST:
        p, c, b, r, beta, lam, P = find_certified_curve(k)
        beta2 = (beta * beta) % p
        sqrt_r = math.sqrt(r)

        # 1. Plain & G_6-folded Pollard rho solves
        plain_ops = []
        g6_ops = []
        for _ in range(RHO_SOLVES_PER_CURVE):
            n_true = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n_true, P, p)
            np, op_p = solve_plain_rho(P, Q, p, r, rng)
            ng, op_g = solve_g6_rho(P, Q, p, r, beta, lam, rng)
            if np != n_true or ng != n_true or ec_mul_unreduced(ng, P, p) != Q:
                violations += 1
            plain_ops.append(op_p)
            g6_ops.append(op_g)
            total_rho_verified += 1

        mean_plain = sum(plain_ops) / len(plain_ops)
        mean_g6 = sum(g6_ops) / len(g6_ops)
        speedup = mean_plain / mean_g6
        rho_speedups.append(speedup)

        # 2. Beta-symmetric CM factor base (M_rep = floor(0.25*sqrt(r)))
        m_rep = max(8, int(0.25 * sqrt_r))
        beta_reps = []
        rep_set = set()
        beta_pts = {}
        x_cur = 1
        while len(beta_reps) < m_rep and x_cur < p:
            cx = min(x_cur, (beta * x_cur) % p, (beta2 * x_cur) % p)
            if cx not in rep_set:
                y = tonelli_shanks((cx * cx * cx + b) % p, p)
                if y is not None and y != 0:
                    pair = (min(y, p - y), max(y, p - y))
                    rep_set.add(cx)
                    beta_reps.append(cx)
                    for ox in (cx, (beta * cx) % p, (beta2 * cx) % p):
                        beta_pts[ox] = pair
            x_cur += 1

        base_pts = []
        for cx in beta_reps:
            y0, y1 = beta_pts[cx]
            base_pts.append((cx, y0))
            base_pts.append((cx, y1))
        fb_set = set()
        for ox, (y0, y1) in beta_pts.items():
            fb_set.add((ox, y0))
            fb_set.add((ox, y1))

        # Measure per-instance 2-split descent cost (ops per successful smooth relation)
        fb_hits = 0
        fb_ops = 0
        for _ in range(FB_TARGETS_PER_CURVE):
            n_t = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n_t, P, p)
            Q_orbs = ((0, Q), (1, ((beta * Q[0]) % p, Q[1])), (2, ((beta2 * Q[0]) % p, Q[1])))
            found = None
            for shift, Qs in Q_orbs:
                for U0 in base_pts:
                    fb_ops += 1
                    V0 = ec_add(Qs, ec_neg(U0, p), p)
                    if V0 in fb_set:
                        inv_b = 1 if shift == 0 else (beta2 if shift == 1 else beta)
                        U = ((inv_b * U0[0]) % p, U0[1])
                        V = ((inv_b * V0[0]) % p, V0[1])
                        found = (U, V)
                        break
                if found is not None:
                    break
            if found is not None:
                U, V = found
                if U not in fb_set or V not in fb_set or ec_add(U, V, p) != Q:
                    violations += 1
                fb_hits += 1
                total_fb_verified += 1

        ops_per_rel = fb_ops / fb_hits
        # Total one-time preprocessing ops to collect M_rep relations + sparse Wiedemann O(M_rep^2):
        # Relation collection alone costs ~ M_rep * ops_per_rel = Theta(r)!
        est_preproc_rel_ops = m_rep * ops_per_rel
        # Per-instance descent ratio vs G_6 Pollard rho:
        fb_descent_over_g6 = ops_per_rel / mean_g6

        log_rs.append(math.log(r))
        log_plain.append(math.log(mean_plain))
        log_g6.append(math.log(mean_g6))
        log_fb_per_inst.append(math.log(ops_per_rel))
        log_fb_preproc.append(math.log(est_preproc_rel_ops))

        pfx = f"k{k}"
        results[f"{pfx}_p"] = p
        results[f"{pfx}_c"] = c
        results[f"{pfx}_r"] = r
        results[f"{pfx}_m_rep"] = m_rep
        results[f"{pfx}_plain_rho_ops"] = round(mean_plain, 2)
        results[f"{pfx}_g6_rho_ops"] = round(mean_g6, 2)
        results[f"{pfx}_g6_rho_over_sqrt_pi_r_12"] = round(mean_g6 / math.sqrt(math.pi * r / 12.0), 4)
        results[f"{pfx}_rho_speedup"] = round(speedup, 4)
        results[f"{pfx}_fb_per_instance_ops"] = round(ops_per_rel, 2)
        results[f"{pfx}_fb_preproc_rel_ops"] = round(est_preproc_rel_ops, 1)
        results[f"{pfx}_fb_descent_over_g6_rho"] = round(fb_descent_over_g6, 4)

        print(
            f"[k={k}] r={r:7d} | plain_rho={mean_plain:6.1f} g6_rho={mean_g6:6.1f} "
            f"(speedup={speedup:.2f}x) | fb_inst={ops_per_rel:6.1f} ({fb_descent_over_g6:.2f}x g6_rho) "
            f"fb_preproc={est_preproc_rel_ops:9.0f} (O(r))",
            file=sys.stderr,
        )

    slope_plain = linreg_slope(log_rs, log_plain)
    slope_g6 = linreg_slope(log_rs, log_g6)
    slope_fb_inst = linreg_slope(log_rs, log_fb_per_inst)
    slope_fb_preproc = linreg_slope(log_rs, log_fb_preproc)
    mean_speedup = sum(rho_speedups) / len(rho_speedups)

    results["total_rho_solves_verified"] = total_rho_verified
    results["total_fb_decomps_verified"] = total_fb_verified
    results["mean_g6_rho_speedup"] = round(mean_speedup, 4)
    results["sqrt_6_theory"] = round(math.sqrt(6.0), 4)
    results["slope_plain_rho"] = round(slope_plain, 4)
    results["slope_g6_rho"] = round(slope_g6, 4)
    results["slope_fb_per_instance"] = round(slope_fb_inst, 4)
    results["slope_fb_preprocessing"] = round(slope_fb_preproc, 4)
    results["o_sqrt_r_claim"] = False
    results["violations"] = violations
    results["ok"] = (
        violations == 0
        and total_rho_verified == len(K_LIST) * RHO_SOLVES_PER_CURVE
        and 0.42 <= slope_g6 <= 0.58
        and 0.42 <= slope_fb_inst <= 0.58
        and slope_fb_preproc >= 0.85
    )

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9295] rho_solves={total_rho_verified} fb_decomps={total_fb_verified} "
        f"mean_g6_speedup={mean_speedup:.4f}x slopes(plain/g6/fb_inst/fb_pre)="
        f"{slope_plain:.3f}/{slope_g6:.3f}/{slope_fb_inst:.3f}/{slope_fb_preproc:.3f} "
        f"violations={violations} elapsed_s={elapsed:.4f}",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True))


if __name__ == "__main__":
    main()
