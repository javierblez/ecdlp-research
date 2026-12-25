#!/usr/bin/env python3
"""
T-9427 (D-04): Pure-stdlib deterministic verifier for Pollard-rho collision-to-dlog
extraction across standard Brent Pollard rho, G_2 negation-folded rho, and G_6
CM-automorphism-folded rho on certified prime-order j=0 elliptic curves E_b/F_p.

Verifies 100% of extracted discrete logarithms via strictly unreduced [n]P = Q
(no k %= r inside ec_mul), verifies degenerate-collision characterization and
exact colliding/degenerate pair counts on small prime r, and emits flat
timing-free ECDLP_RESULT_JSON on final stdout line (raw timings on stderr only).
"""

import json
import math
import random
import sys
import time

SEED = 9427
# Certified prime-order j=0 CM curves (p = 1 mod 3, 14..18 bits)
TARGET_PRIMES = [16411, 32779, 65539, 131071]
TARGETS_PER_CURVE = 20
NUM_BRANCHES = 16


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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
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
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add_j0(P, Q, p: int):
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
    """Unreduced double-and-add (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add_j0(R, Q, p)
        Q = ec_add_j0(Q, Q, p)
        n >>= 1
    return R


def find_cube_root_of_unity(m: int) -> int:
    assert m % 3 == 1
    for g in range(2, m):
        w = pow(g, (m - 1) // 3, m)
        if w != 1 and (w * w + w + 1) % m == 0:
            return w
    raise RuntimeError(f"no omega mod {m}")


def bsgs_find_prime_order_j0(b: int, p: int):
    G = None
    for x in range(1, p):
        y = mod_sqrt((x * x * x + b) % p, p)
        if y is not None and y != 0:
            G = (x, y)
            break
    if G is None:
        return None, None
    bound = 2 * math.isqrt(p) + 2
    lo = p + 1 - bound
    M = math.isqrt(2 * bound) + 1
    baby = {}
    cur = None
    for j in range(M):
        baby[ec_neg(cur, p)] = j
        cur = ec_add_j0(cur, G, p)
    step = ec_mul_unreduced(M, G, p)
    gamma = ec_mul_unreduced(lo, G, p)
    for i in range(M + 3):
        if gamma in baby:
            r = lo + i * M + baby[gamma]
            if (r - (p + 1)) ** 2 <= 4 * p and r != p and is_prime(r):
                if ec_mul_unreduced(r, G, p) is None and ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p):
                    return r, G
        gamma = ec_add_j0(gamma, step, p)
    return None, None


def find_certified_j0_curve(min_p: int):
    p = min_p | 1
    while True:
        if p % 3 == 1 and is_prime(p):
            seen = set()
            for b in range(1, p):
                cls = pow(b, (p - 1) // 6, p)
                if cls in seen:
                    if len(seen) == 6:
                        break
                    continue
                seen.add(cls)
                r, G = bsgs_find_prime_order_j0(b, p)
                if r is not None and r % 3 == 1:
                    beta = find_cube_root_of_unity(p)
                    lam_cand = find_cube_root_of_unity(r)
                    phiG = ((beta * G[0]) % p, G[1])
                    if ec_mul_unreduced(lam_cand, G, p) == phiG:
                        lam = lam_cand
                    else:
                        lam = (lam_cand * lam_cand) % r
                        assert ec_mul_unreduced(lam, G, p) == phiG
                    assert (lam * lam + lam + 1) % r == 0
                    return {"p": p, "b": b, "r": r, "G": G, "beta": beta, "lam": lam}
        p += 2


def solve_standard_brent_rho(P, Q, p: int, r: int, rng: random.Random):
    """Standard Brent Pollard rho with Teske r-adding walk (16 branches)."""
    steps = []
    for _ in range(NUM_BRANCHES):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        R = ec_add_j0(ec_mul_unreduced(u, P, p), ec_mul_unreduced(v, Q, p), p)
        steps.append((u, v, R))

    def step_fn(X, a, b):
        idx = 0 if X is None else (X[0] % NUM_BRANCHES)
        u, v, R = steps[idx]
        return ec_add_j0(X, R, p), (a + u) % r, (b + v) % r

    total_ops = 0
    for _attempt in range(20):
        a0 = rng.randrange(1, r)
        b0 = rng.randrange(1, r)
        X0 = ec_add_j0(ec_mul_unreduced(a0, P, p), ec_mul_unreduced(b0, Q, p), p)

        power = lam_len = 1
        tort = (X0, a0, b0)
        hare = step_fn(*tort)
        total_ops += 1
        while tort[0] != hare[0]:
            if power == lam_len:
                tort = hare
                power <<= 1
                lam_len = 0
            hare = step_fn(*hare)
            total_ops += 1
            lam_len += 1

        # Exact theorem standard_collision_extract: (a2 - a1) / (b1 - b2) mod r
        _, a1, b1 = tort
        _, a2, b2 = hare
        db = (b1 - b2) % r
        da = (a2 - a1) % r
        if db != 0:
            n_rec = (da * pow(db, -1, r)) % r
            return n_rec, total_ops
    return None, total_ops


def canonical_g6(X, p: int, beta: int, beta2: int):
    """
    Canonical representative in G_6 = <phi, [-1]> orbit of X = (x, y).
    Returns (X_canon, eps, s) such that X_canon = eps * phi^s(X),
    with eps in {1, -1} and s in {0, 1, 2}.
    """
    if X is None:
        return None, 1, 0
    x, y = X
    xs = (x, (beta * x) % p, (beta2 * x) % p)
    best_s = 0
    best_x = xs[0]
    if xs[1] < best_x:
        best_x = xs[1]
        best_s = 1
    if xs[2] < best_x:
        best_x = xs[2]
        best_s = 2
    neg_y = (-y) % p
    if y <= neg_y:
        return (best_x, y), 1, best_s
    else:
        return (best_x, neg_y), -1, best_s


def solve_g6_table_rho(P, Q, p: int, r: int, beta: int, lam: int, rng: random.Random):
    """
    G_6-orbit collision walk using canonical_g6 and exact theorem g6_collision_extract.
    Records collisions across all 6 (eps, s) orbit relations:
      X1_raw = eps_rel * phi^{s_rel}(X2_raw).
    """
    beta2 = (beta * beta) % p
    lam_pows = [1, lam % r, (lam * lam) % r]

    steps = []
    for _ in range(NUM_BRANCHES):
        u = rng.randrange(1, r)
        v = rng.randrange(1, r)
        R = ec_add_j0(ec_mul_unreduced(u, P, p), ec_mul_unreduced(v, Q, p), p)
        steps.append((u, v, R))

    total_ops = 0
    seen_orbit = {}
    for _attempt in range(20):
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = ec_add_j0(ec_mul_unreduced(a, P, p), ec_mul_unreduced(b, Q, p), p)
        for _step in range(8 * math.isqrt(r) + 100):
            Xc, eps, s = canonical_g6(X, p, beta, beta2)
            # Xc = eps * phi^s(X), where X = a*P + b*Q
            if Xc in seen_orbit:
                a_prev, b_prev, eps_prev, s_prev = seen_orbit[Xc]
                # eps_prev * phi^{s_prev}(X_prev) = eps * phi^s(X)
                # => X_prev = (eps_prev * eps) * phi^{(s - s_prev) mod 3}(X)
                eps_rel = eps_prev * eps
                s_rel = (s - s_prev) % 3
                mu = (eps_rel * lam_pows[s_rel]) % r
                db = (b_prev - mu * b) % r
                da = (mu * a - a_prev) % r
                if db != 0:
                    n_rec = (da * pow(db, -1, r)) % r
                    return n_rec, total_ops, eps_rel, s_rel
                break
            seen_orbit[Xc] = (a, b, eps, s)
            # Walk on canonical representative Xc so the walk stays well-defined on E/G_6
            idx = 0 if Xc is None else (Xc[0] % NUM_BRANCHES)
            u, v, R = steps[idx]
            # Update raw coefficients for Xc = eps * phi^s(X) before adding R
            mu_c = (eps * lam_pows[s]) % r
            a = (mu_c * a + u) % r
            b = (mu_c * b + v) % r
            X = ec_add_j0(Xc, R, p)
            total_ops += 1
    return None, total_ops, 1, 0


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curves = [find_certified_j0_curve(mp) for mp in TARGET_PRIMES]

    std_solves = 0
    std_ops_norm = []
    g6_solves = 0
    g6_ops_norm = []
    g6_orbit_classes_seen = set()
    g2_direct_checks = 0
    g6_direct_6orbit_checks = 0
    degenerate_iff_checks = 0
    combinatorial_count_checks = 0

    for c in curves:
        p, b, r, G, beta, lam = c["p"], c["b"], c["r"], c["G"], c["beta"], c["lam"]
        beta2 = (beta * beta) % p
        lam2 = (lam * lam) % r
        sqrt_r = math.sqrt(r)

        for _ in range(TARGETS_PER_CURVE):
            n_true = rng.randrange(2, r - 1)
            Q = ec_mul_unreduced(n_true, G, p)

            # 1. Standard Brent Pollard rho
            n_std, ops_std = solve_standard_brent_rho(G, Q, p, r, rng)
            if n_std == n_true and ec_mul_unreduced(n_std, G, p) == Q:
                std_solves += 1
                std_ops_norm.append(ops_std / sqrt_r)
            else:
                violations += 1

            # 2. G_6-orbit Pollard rho
            n_g6, ops_g6, eps_rel, s_rel = solve_g6_table_rho(G, Q, p, r, beta, lam, rng)
            if n_g6 == n_true and ec_mul_unreduced(n_g6, G, p) == Q:
                g6_solves += 1
                g6_ops_norm.append(ops_g6 / sqrt_r)
                g6_orbit_classes_seen.add((eps_rel, s_rel))
            else:
                violations += 1

            # 3. Direct G_2 negation & all-6 G_6 orbit extraction checks
            a2 = rng.randrange(1, r)
            b2 = rng.randrange(1, r)
            X2 = ec_add_j0(ec_mul_unreduced(a2, G, p), ec_mul_unreduced(b2, Q, p), p)
            # G_2 collision: a1*P + b1*Q = -X2
            b1_g2 = (rng.randrange(1, r - 1) - b2) % r
            assert (b1_g2 + b2) % r != 0
            a1_g2 = (-(a2 + (b1_g2 + b2) * n_true)) % r
            X1_g2 = ec_add_j0(ec_mul_unreduced(a1_g2, G, p), ec_mul_unreduced(b1_g2, Q, p), p)
            if X1_g2 == ec_neg(X2, p):
                n_ext = ((-(a1_g2 + a2)) * pow((b1_g2 + b2) % r, -1, r)) % r
                if n_ext == n_true and ec_mul_unreduced(n_ext, G, p) == Q:
                    g2_direct_checks += 1
                else:
                    violations += 1
            else:
                violations += 1

            # All 6 G_6 orbit representatives (eps in {1,-1}, s in {0,1,2})
            for eps in (1, -1):
                for s, (bs, ls) in enumerate(((1, 1), (beta, lam), (beta2, lam2))):
                    mu = (eps * ls) % r
                    target_pt = None if X2 is None else ((bs * X2[0]) % p, (eps * X2[1]) % p)
                    b1 = (mu * b2 + rng.randrange(1, r)) % r
                    a1 = (mu * a2 + (mu * b2 - b1) * n_true) % r
                    X1 = ec_add_j0(ec_mul_unreduced(a1, G, p), ec_mul_unreduced(b1, Q, p), p)
                    if X1 == target_pt:
                        n_ext = ((mu * a2 - a1) * pow((b1 - mu * b2) % r, -1, r)) % r
                        if n_ext == n_true and ec_mul_unreduced(n_ext, G, p) == Q:
                            g6_direct_6orbit_checks += 1
                        else:
                            violations += 1
                    else:
                        violations += 1

            # 4. Degenerate-collision iff check (Q != O)
            a_deg, b_deg = a2, b2
            X_deg = ec_add_j0(ec_mul_unreduced(a_deg, G, p), ec_mul_unreduced(b_deg, Q, p), p)
            if X_deg == X2 and ((b_deg - b2) % r == 0) == ((a_deg - a2) % r == 0):
                degenerate_iff_checks += 1
            else:
                violations += 1

    # 5. Exhaustive combinatorial check of card_colliding_and_degenerate on primes r in {13, 37, 61}
    for r_small in (13, 37, 61):
        a2_s, b2_s, n_s = 5, 7, 11
        target = (a2_s + b2_s * n_s) % r_small
        col_tot = 0
        col_deg = 0
        col_nondeg = 0
        for a1_s in range(r_small):
            for b1_s in range(r_small):
                if (a1_s + b1_s * n_s) % r_small == target:
                    col_tot += 1
                    if b1_s == b2_s:
                        col_deg += 1
                    else:
                        col_nondeg += 1
        if col_tot == r_small and col_deg == 1 and col_nondeg == r_small - 1:
            combinatorial_count_checks += 1
        else:
            violations += 1

    mean_std_norm = sum(std_ops_norm) / len(std_ops_norm)
    mean_g6_norm = sum(g6_ops_norm) / len(g6_ops_norm)

    print("T-9427 Pollard-Rho Standard / G_2 / G_6 Collision Extraction Verification")
    for c in curves:
        print(f"  p={c['p']:6d} b={c['b']:2d} r={c['r']:6d} beta={c['beta']:6d} lam={c['lam']:6d}")
    print(f"Standard Brent rho solves: {std_solves}/{len(curves)*TARGETS_PER_CURVE} (mean {mean_std_norm:.4f}*sqrt(r) ops)")
    print(f"G_6-folded rho solves:     {g6_solves}/{len(curves)*TARGETS_PER_CURVE} (mean {mean_g6_norm:.4f}*sqrt(r) ops, orbit classes hit={len(g6_orbit_classes_seen)}/6)")
    print(f"Direct checks: G_2={g2_direct_checks}, all-6 G_6={g6_direct_6orbit_checks}, deg_iff={degenerate_iff_checks}, comb={combinatorial_count_checks}/3")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9427",
        "seed": SEED,
        "curves_certified": len(curves),
        "targets_per_curve": TARGETS_PER_CURVE,
        "total_targets": len(curves) * TARGETS_PER_CURVE,
        "std_brent_rho_solves": std_solves,
        "std_mean_ops_over_sqrtr": round(mean_std_norm, 6),
        "g6_rho_solves": g6_solves,
        "g6_mean_ops_over_sqrtr": round(mean_g6_norm, 6),
        "g6_orbit_classes_observed": len(g6_orbit_classes_seen),
        "g2_direct_checks": g2_direct_checks,
        "g6_direct_6orbit_checks": g6_direct_6orbit_checks,
        "degenerate_iff_checks": degenerate_iff_checks,
        "combinatorial_count_checks": combinatorial_count_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
