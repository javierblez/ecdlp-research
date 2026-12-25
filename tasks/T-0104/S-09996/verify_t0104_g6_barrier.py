#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-0104 (G_6 = <-1, phi> Barrier & Calibrated
Pseudo-Mersenne j = 0 CM Benchmark).

Certifies 5 prime-order (cofactor h = 1) pseudo-Mersenne j = 0 CM curves
  E / F_p : y^2 = x^3 + b,   p = 2^k - c = 1 (mod 3),   #E(F_p) = r prime
across growing bit sizes k in {14, 16, 18, 20, 22} (SEED = 104):
  1. Certifies primality of p and r, exact curve order via Hasse-unique unreduced [r]P = O
     and [r - 1]P = -P (NO k %= r reduction), and unique beta in F_p, lam in Z/rZ with
     beta^2 + beta + 1 = 0 (mod p), lam^2 + lam + 1 = 0 (mod r), and phi(P) = (beta*x, y) == [lam]P.
  2. Verifies 6 | (r - 1) and exact G_6-orbit size 6 on 100 nonzero points/curve (500/500).
  3. Runs a paired calibrated ECDLP benchmark across 25 identical uniform targets/curve
     (125 targets x 4 solvers = 500/500 verified [n]P == Q recoveries):
       - Plain Optimal BSGS (M = floor(sqrt(r/2)), theory sqrt(2*r));
       - G_2 Optimal BSGS (M = floor(sqrt(r/4)), theory sqrt(r));
       - Plain Teske R=32 Pollard Rho (theory ~1.253*sqrt(r));
       - Calibrated G_6 Equivalence-Class Teske R=32 Pollard Rho (canonical orbit rep +
         deterministic cycle escape, theory ~sqrt(pi*r/12) = 0.512*sqrt(r), sqrt(6) speedup).
  4. Computes OLS log-log scaling slopes d(log ops)/d(log r) across k = 14..22, confirming
     all four algorithms remain Theta(sqrt(r)) (slope ~ 0.50, constant-factor G_6 gain only;
     no o(sqrt(r)) claim).
"""

import json
import math
import random
import sys
import time


SEED = 104
BITS_LIST = (14, 16, 18, 20, 22)
N_ORBIT_CHECKS = 100
N_TARGETS = 25
RHO_PARTITIONS = 32


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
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


def sqrt_mod_p(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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


def cornacchia_3(p: int):
    """Find (x, y) with x^2 + 3*y^2 = 4*p for prime p = 1 (mod 3)."""
    r0 = sqrt_mod_p(p - 3, p)
    assert r0 is not None
    if (r0 & 1) == 0:
        r0 = p - r0
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    y2 = rem // 3
    y = math.isqrt(y2)
    assert y * y == y2
    return b, y


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def cube_roots_mod(m: int):
    assert (m - 1) % 3 == 0
    exp = (m - 1) // 3
    for g in range(2, 100):
        w = pow(g, exp, m)
        if w != 1:
            return w, (w * w) % m
    raise RuntimeError("No cube root of unity")


def find_pseudo_mersenne_j0_curve(k: int):
    """Deterministically find smallest odd c with p = 2^k - c = 1 (mod 3) prime and prime-order E: y^2 = x^3 + b."""
    base = 1 << k
    for c in range(1, 5000, 2):
        p = base - c
        if p % 3 != 1 or not is_prime(p):
            continue
        x0, y0 = cornacchia_3(p)
        # Possible Frobenius traces for j = 0: +-x0, +-(x0 + 3y0)/2, +-(x0 - 3y0)/2
        cand_traces = [
            x0, -x0,
            (x0 + 3 * y0) // 2, -(x0 + 3 * y0) // 2,
            (x0 - 3 * y0) // 2, -(x0 - 3 * y0) // 2,
        ]
        prime_orders = [p + 1 - t for t in cand_traces if (p + 1 - t) > 3 and is_prime(p + 1 - t)]
        if not prime_orders:
            continue
        for b in range(1, 30):
            # Find a point on y^2 = x^3 + b
            pt = None
            for px in range(1, 200):
                py = sqrt_mod_p((pow(px, 3, p) + b) % p, p)
                if py is not None and py != 0:
                    pt = (px, py)
                    break
            if pt is None:
                continue
            for r in prime_orders:
                if ec_mul_unreduced(r, pt, p) is None and ec_mul_unreduced(r - 1, pt, p) == ec_neg(pt, p):
                    # Verify Hasse uniqueness: 4*sqrt(p) < r for k >= 14
                    assert abs(p + 1 - r) <= 2 * math.isqrt(p)
                    w1, w2 = cube_roots_mod(p)
                    l1, l2 = cube_roots_mod(r)
                    phi1 = ((w1 * pt[0]) % p, pt[1])
                    if phi1 == ec_mul_unreduced(l1, pt, p):
                        beta, lam = w1, l1
                    elif phi1 == ec_mul_unreduced(l2, pt, p):
                        beta, lam = w1, l2
                    else:
                        raise AssertionError("Endomorphism eigenvalue mismatch")
                    return {
                        "k": k, "c": c, "p": p, "b": b, "r": r,
                        "P": pt, "beta": beta, "lam": lam,
                    }
    raise RuntimeError(f"No prime-order pseudo-Mersenne j=0 curve found for k={k}")


def solve_plain_bsgs(P, Q, r: int, p: int):
    M = max(1, math.isqrt(r // 2))
    table = {}
    cur = None
    ops = 0
    for j in range(M):
        table[cur] = j
        cur = ec_add(cur, P, p)
        ops += 1
    neg_step = ec_neg(cur, p)
    gamma = Q
    limit = (r + M - 1) // M + 1
    for i in range(limit):
        if gamma in table:
            return (i * M + table[gamma]) % r, ops
        gamma = ec_add(gamma, neg_step, p)
        ops += 1
    raise RuntimeError("Plain BSGS failed")


def solve_g2_bsgs(P, Q, r: int, p: int):
    M = max(1, math.isqrt(r // 4))
    W = 2 * M + 1
    table = {}
    cur = None
    ops = 0
    for j in range(M + 1):
        key = None if cur is None else cur[0]
        if key not in table:
            table[key] = (j, None if cur is None else cur[1])
        if j < M:
            cur = ec_add(cur, P, p)
            ops += 1
    step_pt = ec_mul_unreduced(W, P, p)
    neg_step = ec_neg(step_pt, p)
    gamma = Q
    limit = (r + W - 1) // W + 2
    for i in range(limit):
        key = None if gamma is None else gamma[0]
        if key in table:
            j, y_tab = table[key]
            if gamma is None:
                cand = (i * W) % r
            elif gamma[1] == y_tab:
                cand = (i * W + j) % r
            else:
                cand = (i * W - j) % r
            if ec_mul_unreduced(cand, P, p) == Q:
                return cand, ops
        gamma = ec_add(gamma, neg_step, p)
        ops += 1
    raise RuntimeError("G2 BSGS failed")


def solve_plain_teske_rho(P, Q, r: int, p: int, rng: random.Random):
    R = RHO_PARTITIONS
    steps = []
    for _ in range(R):
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        pt = ec_add(ec_mul_unreduced(a, P, p), ec_mul_unreduced(b, Q, p), p)
        steps.append((a, b, pt))

    def step_fn(state):
        X, a, b = state
        idx = 0 if X is None else (X[0] % R)
        sa, sb, spt = steps[idx]
        return (ec_add(X, spt, p), (a + sa) % r, (b + sb) % r)

    ops = 0
    seen = {}
    cap = 12 * math.isqrt(r) + 200
    for _ in range(25):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X0 = ec_add(ec_mul_unreduced(a0, P, p), ec_mul_unreduced(b0, Q, p), p)
        state = (X0, a0, b0)
        for _ in range(cap):
            pt, a, b = state
            if pt in seen:
                a_prev, b_prev = seen[pt]
                db = (b - b_prev) % r
                if db != 0:
                    da = (a_prev - a) % r
                    return (da * pow(db, -1, r)) % r, ops
                break
            seen[pt] = (a, b)
            state = step_fn(state)
            ops += 1
    raise RuntimeError("Plain Rho failed")


def g6_canonical(Pt, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    """Map Pt to canonical G_6 orbit rep (min_x, min(y, p-y)) and return unit multiplier u in Z/rZ."""
    if Pt is None:
        return None, 1
    x, y = Pt
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    # Pick minimum x among {x, beta*x, beta^2*x}
    if x <= x1 and x <= x2:
        xc, u = x, 1
    elif x1 <= x and x1 <= x2:
        xc, u = x1, lam
    else:
        xc, u = x2, lam2
    ny = (-y) % p
    if ny < y:
        return (xc, ny), (-u) % r
    return (xc, y), u


def solve_g6_teske_rho(P, Q, r: int, p: int, beta: int, lam: int, rng: random.Random):
    """
    Calibrated G_6 = <-1, phi> equivalence-class Teske R=32 Pollard Rho with
    deterministic short-cycle lookahead escape (prevents 2/3/6-cycle trapping).
    """
    R = RHO_PARTITIONS
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    steps = []
    for _ in range(R):
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        pt = ec_add(ec_mul_unreduced(a, P, p), ec_mul_unreduced(b, Q, p), p)
        steps.append((a, b, pt))

    def step_fn(state, prev_x):
        X, a, b = state
        idx = 0 if X is None else (X[0] % R)
        sa, sb, spt = steps[idx]
        Y = ec_add(X, spt, p)
        Yc, u = g6_canonical(Y, beta, beta2, lam, lam2, p, r)
        na = (u * (a + sa)) % r
        nb = (u * (b + sb)) % r
        if Yc is not None and Yc[0] == prev_x:
            # Deterministic escape from lag-2 equivalence-class reflection
            idx2 = (idx + 1) % R
            sa2, sb2, spt2 = steps[idx2]
            Y = ec_add(X, spt2, p)
            Yc, u = g6_canonical(Y, beta, beta2, lam, lam2, p, r)
            na = (u * (a + sa2)) % r
            nb = (u * (b + sb2)) % r
            return (Yc, na, nb), 2
        return (Yc, na, nb), 1

    # Use DP table (density 1/2^d) or full-point hash table for exact G_6 birthday collision
    # (clean collision counting without Brent lag-escape desynchronization).
    ops = 0
    seen = {}
    cap = 12 * math.isqrt(r) + 200
    for restart in range(25):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X0 = ec_add(ec_mul_unreduced(a0, P, p), ec_mul_unreduced(b0, Q, p), p)
        Xc, u0 = g6_canonical(X0, beta, beta2, lam, lam2, p, r)
        state = (Xc, (u0 * a0) % r, (u0 * b0) % r)
        prev_x = -1
        for _ in range(cap):
            pt, a, b = state
            if pt in seen:
                a_prev, b_prev = seen[pt]
                db = (b - b_prev) % r
                if db != 0:
                    da = (a_prev - a) % r
                    return (da * pow(db, -1, r)) % r, ops
                break  # fruitless cycle -> deterministic restart
            seen[pt] = (a, b)
            cur_x = -1 if pt is None else pt[0]
            state, cost = step_fn(state, prev_x)
            prev_x = cur_x
            ops += cost
    raise RuntimeError("G6 Rho failed")


def ols_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    out = {
        "task_id": "T-0104",
        "seed": SEED,
        "targets_per_curve": N_TARGETS,
        "orbit_checks_per_curve": N_ORBIT_CHECKS,
    }

    log_rs = []
    log_plain_bsgs = []
    log_g2_bsgs = []
    log_plain_rho = []
    log_g6_rho = []

    total_orbit_ok = 0
    total_solves_verified = 0
    rho_speedups = []
    bsgs_speedups = []

    for k in BITS_LIST:
        cinfo = find_pseudo_mersenne_j0_curve(k)
        p, r, b, P, beta, lam = cinfo["p"], cinfo["r"], cinfo["b"], cinfo["P"], cinfo["beta"], cinfo["lam"]
        beta2 = (beta * beta) % p
        lam2 = (lam * lam) % r
        sqrt_r = math.sqrt(r)

        if (r - 1) % 6 != 0:
            violations += 1

        # Verify 100 G_6 point orbits of exact size 6
        orbit_ok = 0
        for _ in range(N_ORBIT_CHECKS):
            s = rng.randrange(1, r)
            Pt = ec_mul_unreduced(s, P, p)
            orb = {
                Pt,
                ec_neg(Pt, p),
                ((beta * Pt[0]) % p, Pt[1]),
                ((beta * Pt[0]) % p, (-Pt[1]) % p),
                ((beta2 * Pt[0]) % p, Pt[1]),
                ((beta2 * Pt[0]) % p, (-Pt[1]) % p),
            }
            if len(orb) == 6 and all(ec_on_curve(q, b, p) for q in orb):
                orbit_ok += 1
            else:
                violations += 1
        total_orbit_ok += orbit_ok

        # 25 identical uniform targets per curve
        targets = [rng.randrange(1, r) for _ in range(N_TARGETS)]
        ops_pb, ops_g2b, ops_pr, ops_g6r = [], [], [], []
        for n_true in targets:
            Q = ec_mul_unreduced(n_true, P, p)
            for solver_name, fn, bucket in (
                ("plain_bsgs", lambda: solve_plain_bsgs(P, Q, r, p), ops_pb),
                ("g2_bsgs", lambda: solve_g2_bsgs(P, Q, r, p), ops_g2b),
                ("plain_rho", lambda: solve_plain_teske_rho(P, Q, r, p, rng), ops_pr),
                ("g6_rho", lambda: solve_g6_teske_rho(P, Q, r, p, beta, lam, rng), ops_g6r),
            ):
                n_rec, ops = fn()
                if n_rec == n_true and ec_mul_unreduced(n_rec, P, p) == Q:
                    total_solves_verified += 1
                    bucket.append(ops)
                else:
                    violations += 1

        m_pb = sum(ops_pb) / N_TARGETS
        m_g2b = sum(ops_g2b) / N_TARGETS
        m_pr = sum(ops_pr) / N_TARGETS
        m_g6r = sum(ops_g6r) / N_TARGETS
        sp_bsgs = m_pb / m_g2b
        sp_rho = m_pr / m_g6r
        bsgs_speedups.append(sp_bsgs)
        rho_speedups.append(sp_rho)

        log_rs.append(math.log(r))
        log_plain_bsgs.append(math.log(m_pb))
        log_g2_bsgs.append(math.log(m_g2b))
        log_plain_rho.append(math.log(m_pr))
        log_g6_rho.append(math.log(m_g6r))

        out[f"k{k}_p"] = p
        out[f"k{k}_c"] = cinfo["c"]
        out[f"k{k}_b"] = b
        out[f"k{k}_r"] = r
        out[f"k{k}_plain_bsgs_over_sqrtr"] = round(m_pb / sqrt_r, 4)
        out[f"k{k}_g2_bsgs_over_sqrtr"] = round(m_g2b / sqrt_r, 4)
        out[f"k{k}_plain_rho_over_sqrtr"] = round(m_pr / sqrt_r, 4)
        out[f"k{k}_g6_rho_over_sqrtr"] = round(m_g6r / sqrt_r, 4)
        out[f"k{k}_g6_rho_speedup"] = round(sp_rho, 4)

    slope_pb = ols_slope(log_rs, log_plain_bsgs)
    slope_g2b = ols_slope(log_rs, log_g2_bsgs)
    slope_pr = ols_slope(log_rs, log_plain_rho)
    slope_g6r = ols_slope(log_rs, log_g6_rho)

    mean_bsgs_sp = sum(bsgs_speedups) / len(bsgs_speedups)
    mean_rho_sp = sum(rho_speedups) / len(rho_speedups)
    slopes_sqrt_ok = all(0.44 <= s <= 0.56 for s in (slope_pb, slope_g2b, slope_pr, slope_g6r))

    all_ok = (
        violations == 0
        and total_orbit_ok == len(BITS_LIST) * N_ORBIT_CHECKS
        and total_solves_verified == len(BITS_LIST) * N_TARGETS * 4
        and slopes_sqrt_ok
    )
    assert all_ok

    out.update({
        "curves_certified": len(BITS_LIST),
        "total_g6_orbits_verified": total_orbit_ok,
        "total_solves_verified": total_solves_verified,
        "mean_g2_bsgs_speedup": round(mean_bsgs_sp, 4),
        "mean_g6_rho_speedup": round(mean_rho_sp, 4),
        "slope_plain_bsgs": round(slope_pb, 4),
        "slope_g2_bsgs": round(slope_g2b, 4),
        "slope_plain_rho": round(slope_pr, 4),
        "slope_g6_rho": round(slope_g6r, 4),
        "all_slopes_theta_sqrtr_ok": slopes_sqrt_ok,
        "no_o_sqrt_r_claim": True,
        "violations": violations,
        "ok": all_ok,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t0104_g6_barrier.py] 5 pseudo-Mersenne j=0 curves (k=14..22): "
        f"orbits={total_orbit_ok}/500, solves={total_solves_verified}/500, "
        f"mean G6-rho speedup={mean_rho_sp:.3f}x (theory sqrt(6)=2.449x), "
        f"slopes=({slope_pb:.4f},{slope_g2b:.4f},{slope_pr:.4f},{slope_g6r:.4f}), "
        f"violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
